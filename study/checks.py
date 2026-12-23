"""Custom violation checks that the generic program types of cov.py cannot express.

Each check is selected in a mapping by {"program": "check", "params": {"name": <check>, ...}} and returns a set of
locations in the same units as the convention's coverage program, so satisfaction can intersect the two:
code locations (file, line, col) at the same positions the coverage program reports, or file locations (file,).
Each check's docstring states the violation it flags and its approximation.
"""
import os
import re
from bisect import bisect_right
from collections import Counter, defaultdict

DOC_START = re.compile(r"/--|/-!")
def _first_code(s, i):
    """Offset of the first non-blank code character at or after i (len if none)."""
    m = re.compile(r"\S").search(s.code, i)
    return m.start() if m else len(s.code)


def _comment_end(s, i):
    """End offset of the comment starting at i (comments are kept verbatim in s.comments)."""
    depth, j = 0, i
    rx = re.compile(r"/-|-/")
    while True:
        m = rx.search(s.text, j)
        if not m:
            return len(s.text)
        depth += 1 if m.group(0) == "/-" else -1
        j = m.end()
        if depth == 0:
            return j


def _code_positions(s, rx):
    """Positions of regex matches in code, at the first non-blank character (as cov.py's regex program)."""
    out = []
    for m in rx.finditer(s.code):
        g = m.group(0)
        off = m.start() + (len(g) - len(g.lstrip()) if g.strip() else 0)
        out.append((off, m))
    return out


def _doc_before(s, off):
    """The `/--` docstring immediately before code offset off (only blanks between), or None."""
    j = off
    while j > 0 and s.text[j - 1].isspace():
        j -= 1
    if not s.text.endswith("-/", 0, j):
        return None
    # find the opening of that comment: last `/-` whose comment ends at j
    k = s.text.rfind("/-", 0, j - 1)
    while k >= 0 and _comment_end(s, k) != j:
        k = s.text.rfind("/-", 0, k)
    if k < 0 or not s.text.startswith("/--", k):
        return None
    return s.text[k:j]


# ------------------------------------------------------------------ comment + code together

def doc_comment_placement(files, sources, idx, root, p, run):
    """388: a `/-!` followed directly (no blank line) by declaration code; a `/--` followed by a blank line,
    the end of the file, or a command that takes no docstring; the first `/-!` of a file not directly after the
    imports. Positions are the comment starts (the coverage program's positions)."""
    locs = set()
    no_doc = re.compile(r"(end|namespace|section|open|variable|universe|import|set_option|attribute|export|"
                        r"omit|include|suppress_compilation|assert_not_exists|assert_not_imported)\b")
    imp = re.compile(r"^[ \t]*(?:(?:public|meta)[ \t]+)*import[ \t]+(?:all[ \t]+)?\S+.*$", re.M)
    for f in files:
        s = sources[f]
        first_mod, prev_end = None, 0
        for m in DOC_START.finditer(s.comments):
            st = m.start()
            if st < prev_end:  # inside another comment's text
                continue
            e = prev_end = _comment_end(s, st)
            nxt = _first_code(s, e)
            gap = s.text[e:nxt]
            if m.group(0) == "/-!":
                if first_mod is None:
                    first_mod = st
                    last = None
                    for im in imp.finditer(s.code):
                        last = im
                    if last and s.text[last.end():st].strip():
                        locs.add((f,) + s.pos(st))
                if nxt < len(s.code) and not gap.strip() and gap.count("\n") <= 1 and not no_doc.match(s.code, nxt):
                    locs.add((f,) + s.pos(st))
            else:
                before = s.code[:st].rstrip()
                if re.search(r"(#adaptation_note|library_note\s*«[^»]*»)$", before[-300:]):
                    continue  # `#adaptation_note /-- ... -/`, `library_note «name» /-- ... -/`: the doc follows
                if "--" in s.text[s.line_starts[s.pos(st)[0] - 1]:st]:
                    continue  # inside a line comment (commented-out docstring)
                if nxt >= len(s.code) or re.search(r"\n[ \t]*\n", gap) or no_doc.match(s.code, nxt):
                    locs.add((f,) + s.pos(st))
    return locs


SYNTAX_DECL = re.compile(r"^[ \t]*(@\[[^\]]*\]\s*)*((protected|scoped(\[[^\]]*\])?)\s+)*"
                         r"(syntax|macro|elab|declare_syntax_cat|register_simp_attr|register_label_attr)\b", re.M)


def undocumented_syntax(files, sources, idx, root, p, run):
    """401: user-facing syntax/macro/elab/category/simp-attribute declarations with neither a `/--` docstring
    nor `@[inherit_doc]`. Syntax abbreviations (`syntax foo := ...`) are not user-facing and are skipped;
    `register*Attribute` calls are skipped (their docs live in the `descr` field)."""
    locs = set()
    for f in files:
        s = sources[f]
        for off, m in _code_positions(s, SYNTAX_DECL):
            head = s.code[m.start():m.end() + 200].split("\n", 1)[0]
            if re.search(r"inherit_doc|tactic_alt", head) or re.search(r"\bsyntax\s+[\w.']+\s*:=", head):
                continue
            if _doc_before(s, off) is None:
                locs.add((f,) + s.pos(off))
    return locs


TACTIC_DECL = re.compile(r"^[ \t]*(@\[[^\]]*\]\s*)*((private|protected|local|scoped(\[[^\]]*\])?|noncomputable)\s+)*"
                         r"(syntax|macro|elab|declare_syntax_cat|notation\d*|infixl?|infixr|prefix|postfix)\b", re.M)


def syntax_doc_without_example(files, sources, idx, root, p, run):
    """409: tactic or command `syntax`/`macro`/`elab` declarations (category `: tactic`, `: command` or `: conv`
    on the declaration's first line) whose docstring has no code example (no ``` block, no word "example", and
    no inline `…` span showing the syntax in use, see _inline_usage), including undocumented ones. Notation and
    term syntax are not flagged."""
    locs = set()
    for f in files:
        s = sources[f]
        for off, m in _code_positions(s, TACTIC_DECL):
            if m.group(5) not in ("syntax", "macro", "elab"):
                continue
            line = s.code[m.start():s.code.find("\n", m.end()) if "\n" in s.code[m.end():] else len(s.code)]
            if not re.search(r":\s*(tactic|command|conv)\b", line.split("=>", 1)[0]):
                continue
            if re.search(r"inherit_doc|tactic_alt", line):
                continue
            doc = _doc_before(s, off)
            if doc is None or not re.search(r"```|\bexamples?\b", doc, re.I):
                if doc is not None and _inline_usage(s, m, doc):
                    continue
                locs.add((f,) + s.pos(off))
    return locs


# the declaration's leading atom: the first string literal after the keyword and any `(name := …)`,
# `(priority := …)` or `:prec` (raw text; the code mask blanks string contents)
LEADING_ATOM = re.compile(r'\s*(?:\([^()"]*\)\s*|:\s*\w+\s*)*"\s*([^"\s]+)\s*"')


def _inline_usage(s, m, doc):
    """True if the docstring shows the syntax in use inline: a `…` span that starts with the
    declaration's leading atom followed by at least one more token (`rename' h => hnew` for
    `syntax "rename' " …`). Added (C409 good_2); a span such as `tac₁ says tac₂` for
    `syntax tactic " says" …` does not count, since that syntax does not start with an atom."""
    a = LEADING_ATOM.match(s.text, m.end())
    if not a:
        return False
    kw = a.group(1)
    return any(sp.startswith(kw) and sp[len(kw):len(kw) + 1].isspace() and sp[len(kw):].strip()
               for sp in re.findall(r"`([^`\n]+)`", doc))


SCOPED_NOTATION = re.compile(r"(?m)^[ \t]*(@\[[^\]]*\]\s*)*scoped(\[[^\]]*\])?\s+(notation\d*|infixl?|infixr|prefix|"
                             r"postfix)\b")


def scoped_notation_no_section(files, sources, idx, root, p, run):
    """410: files declaring scoped notation whose module docstrings (`/-!`) have no heading with the word
    `Notation`/`Notations` in it (`## Notation`, and since a revision (C410 good_2), also a title such as
    `# Set Notation`)."""
    locs = set()
    for f in files:
        s = sources[f]
        if not SCOPED_NOTATION.search(s.code):
            continue
        mods = [s.text[m.start():_comment_end(s, m.start())] for m in re.finditer(r"/-!", s.comments)]
        if not any(re.search(r"(?mi)^\s*#+[^\n]*\bNotations?\b", t) for t in mods):
            locs.add((f,))
    return locs


def suppression_without_comment(files, sources, idx, root, p, run):
    """419: the coverage locations (@[nolint] uses, `set_option linter.* false`/`warningAsError false`) with no
    comment on the same line, the line above, or the line below. A docstring ending on the line above counts as
    a comment (lenient, keeps this a (B) under-approximation)."""
    locs = set()
    cov = run(p["coverage"], files, sources, idx, root)
    for l in cov:
        if len(l) != 3:
            continue
        s = sources[l[0]]
        ln = l[1]
        a = s.line_starts[max(ln - 2, 0)]
        b = s.line_starts[ln + 1] if ln + 1 < len(s.line_starts) else len(s.text)
        if not s.comments[a:b].strip():
            locs.add(l)
    return locs


def autogenerated_instance_refs(files, sources, idx, root, p, run):
    """422: references in comments/docstrings to the auto-generated name of a Mathlib instance declared without a
    name (`instance : ...`). Positions are the start of the referenced name (as the coverage comment program).
    Auto-generated names of instances outside Mathlib (Lean core) are not detected."""
    unnamed = run(p["unnamed_instances"], files, sources, idx, root)  # declaration locations (file, line, col)
    names = set()
    for k, ds in idx.written.items():
        if k[:3] in unnamed:
            for d in ds:
                last = d["name"].split(".")[-1]
                if last.startswith("inst"):
                    names.add(last)
    rx = re.compile(r"\binst[A-Z][\w']*")
    locs = set()
    for f in files:
        s = sources[f]
        for m in rx.finditer(s.comments):
            if m.group(0) in names:
                locs.add((f,) + s.pos(m.start()))
    return locs


HAND_NAMED = re.compile(r"(?<![\w'.])(?:instance[ \t]+(?:\(priority[ \t]*:=[^)\n]*\)[ \t]*)?|"
                        r"(?:def|abbrev|theorem|lemma)[ \t]+)(?:[\w'.«»]*\.)?(inst[A-Z][\w']*)(?![\w'.])")


def refs_not_declared_in_file(files, sources, idx, root, p, run):
    """681 (B): matches of p["regex"] in code (position: first non-blank character, as cov.py's regex program),
    where the regex's `DECLARED` stands for the `inst…` names this file declares by hand, anywhere in it,
    before or after the match (HAND_NAMED: `instance [(priority := …)] [Prefix.]instFoo`, or
    `def`/`abbrev`/`theorem`/`lemma` with such a name). The regex puts DECLARED in a negative lookahead at the
    name, so such a name is never the one matched (another name on the same line still can be).
    The last name component counts, whatever the qualifier: `Pi.instFoo` is skipped in a file declaring its
    own `Bar.instFoo`. Telling these apart would flag hand-named instances of other files (two such new
    false flags on Mathlib, e.g. Analysis/CStarAlgebra/CStarMatrix.lean:709 `Pi.instBornology`), so B keeps
    the coarser rule, which only removes flags.
    Added: a regex alone sees only the names declared later in the file (C681 good_2: line 103
    refers to `carrier.instSemilatticeInf`, declared by hand at line 87)."""
    locs = set()
    for f in files:
        s = sources[f]
        names = sorted({m.group(1) for m in HAND_NAMED.finditer(s.code)}, key=len, reverse=True)
        alt = "|".join(re.escape(n) for n in names) if names else r"(?!)"
        rx = re.compile(p["regex"].replace("DECLARED", alt), re.M)
        locs.update((f,) + s.pos(off) for off, _ in _code_positions(s, rx))
    return locs


# ------------------------------------------------------------------ blank lines between declarations (281)

# A top-level declaration's keyword line (at column 0), with attributes and modifiers in front.
TOP_DECL = re.compile(r"(?:@\[(?:[^\[\]]|\[[^\[\]]*\])*\]\s*)*"
                      r"(?:(?:private|protected|noncomputable|nonrec|partial|unsafe|public|meta|scoped|local)\s+)*"
                      r"(?:theorem|lemma|def|abbrev|instance|structure|class|inductive|opaque|axiom|example|alias|"
                      r"irreducible_def)(?![\w'])")
# A command prefix that belongs to the declaration below it (`open Foo in`, `set_option … in`).
IN_PREFIX = re.compile(r"(?:open|set_option|attribute|variable|omit|include|unif_hint)\b[\s\S]*\bin[ \t]*$")
# A line at column 0 that continues the declaration above it rather than starting a command.
CONTINUATION = re.compile(r"[|)\]}⟩]|(?:where|termination_by|decreasing_by|with|fun|by)(?![\w'])|:=|"
                          r"deriving(?![\w'])(?![ \t]+instance\b)")


def _comment_spans(text):
    """Sorted (start, end) offsets of every comment of text, scanned as cov.py's mask_code scans."""
    spans, i, n = [], 0, len(text)
    special, block = re.compile(r'--|/-|"'), re.compile(r"/-|-/")
    while i < n:
        m = special.search(text, i)
        if not m:
            break
        j, tok = m.start(), m.group(0)
        if tok == "--":
            e = text.find("\n", j)
            e = n if e < 0 else e
        elif tok == "/-":
            depth, e = 1, j + 2
            while depth:
                mm = block.search(text, e)
                if not mm:
                    e = n
                    break
                depth += 1 if mm.group(0) == "/-" else -1
                e = mm.end()
        else:                                     # string literal: skipped, not a comment
            e = j + 1
            while e < n and text[e] != '"':
                e += 2 if text[e] == "\\" else 1
            i = min(e + 1, n)
            continue
        spans.append((j, e))
        i = e
    return spans


def blank_lines_between_decls(files, sources, idx, root, p, run):
    """281 (full): "Flag consecutive top-level declarations separated by zero or two-plus blank lines."
    Text only. For each declaration keyword line at column 0 (TOP_DECL), its block starts at the doc comment,
    comments, attribute lines and `open … in` lines right above it (no blank line between). Above the block,
    count the blank lines (only spaces or tabs). The line above them is the end of the previous declaration if
    the nearest column-0 line at or above it that is not a continuation (CONTINUATION: `|`, `where`,
    `termination_by`, `deriving`, a closing bracket, ...) is a TOP_DECL line; lines in between are indented,
    blank or comments inside it. Then the pair is consecutive: flag the block's first line if the count is 0
    or 2+. A pair is not consecutive, and is skipped, when anything else is between them: a command (`end`,
    `variable`, `namespace`, `section`, `open`, notation, ...) or a comment starting at column 0 that is
    separated from the second declaration by a blank line (a section header `/-! … -/`, a `--` note).
    Added (C281 bad_2: two blank lines); the earlier regex flagged only zero blank lines after a
    multi-line declaration."""
    locs = set()
    for f in files:
        s = sources[f]
        raw, code = s.text.split("\n"), s.code.split("\n")
        spans = _comment_spans(s.text)
        starts = [a for a, _ in spans]

        def comment_start_line(ln):
            """Line (1-based) where the comment holding line ln's last non-blank character starts, and whether
            that comment opens its line (only blanks before it); None if no comment holds it."""
            off = s.line_starts[ln - 1] + len(raw[ln - 1].rstrip()) - 1
            i = bisect_right(starts, off) - 1
            if i < 0 or not spans[i][0] <= off < spans[i][1]:
                return None
            a = spans[i][0]
            cl = s.pos(a)[0]
            return cl, not s.text[s.line_starts[cl - 1]:a].strip()

        def is_blank(ln):
            return not raw[ln - 1].strip()

        def code_blank(ln):
            return not code[ln - 1].strip()

        is_decl = lambda ln: bool(TOP_DECL.match(s.code, s.line_starts[ln - 1]))
        for ln in range(1, len(raw) + 1):
            if not code[ln - 1][:1].strip() or not is_decl(ln):
                continue
            # the block: comments, attribute lines and `open … in` lines right above the keyword line
            b = ln
            while b > 1 and not is_blank(b - 1):
                if code_blank(b - 1):
                    c = comment_start_line(b - 1)
                    if c is None or not c[1]:
                        break
                    b = c[0]
                else:
                    # attribute or modifier lines of this declaration (`@[simp]`, `noncomputable`, an attribute
                    # list over several lines): the header starting at the nearest column-0 line above runs
                    # on into line b
                    j = b - 1
                    while j > 1 and code[j - 1][:1].isspace() and not is_blank(j - 1):
                        j -= 1
                    m = TOP_DECL.match(s.code, s.line_starts[j - 1]) if code[j - 1][:1].strip() else None
                    if m and m.end() > s.line_starts[b - 1] or IN_PREFIX.match("\n".join(code[j - 1:b - 1])):
                        b = j        # (or an `… in` prefix over several lines)
                    else:
                        break
            # blank lines above the block
            k, last = 0, b - 1
            while last >= 1 and is_blank(last):
                k, last = k + 1, last - 1
            if last < 1:
                continue
            if code_blank(last):
                c = comment_start_line(last)
                if c is None or (c[1] and not raw[c[0] - 1][:1].isspace()):
                    continue                     # a comment at column 0 between the two: not consecutive
            # the previous declaration: the nearest column-0 command at or above `last`
            h = last
            while h >= 1 and (not code[h - 1][:1].strip() or CONTINUATION.match(code[h - 1])):
                h -= 1
            if h < 1 or not is_decl(h):
                continue
            # a stack of one-line declarations (Mathlib writes runs of one-line `@[simp]` lemmas and
            # `@[deprecated] alias` lines with no blank line between): zero blank lines are allowed when
            # the previous declaration and this one each end on their keyword line
            if k == 0 and h == last and (ln == len(raw) or is_blank(ln + 1) or code[ln][:1].strip() and
                                         not CONTINUATION.match(code[ln]) or
                                         code_blank(ln + 1) and raw[ln][:1].strip()):
                continue
            if k != 1:
                locs.add((f, b, 0))
    return locs


# ------------------------------------------------------------------ simple file and repository structure

def header_order(files, sources, idx, root, p, run):
    """753: files whose start is not, in order: the copyright block comment, optionally `module`, the imports
    (line comments allowed between them), the module docstring `/-!`, then code. File locations."""
    locs = set()
    for f in files:
        if re.search(r"(?m)^deprecated_module\b", sources[f].code):
            continue  # deprecated stub modules (imports + `deprecated_module`) have no docstring by design
        t = sources[f].text.lstrip("﻿")
        m = re.match(r"\s*/-[^!-][\s\S]*?Copyright[\s\S]*?-/\s*", t)
        if not m:
            locs.add((f,))
            continue
        rest = t[m.end():]
        rest = re.sub(r"^(?:--[^\n]*\n\s*)*(?:module\b[^\n]*\n\s*)?", "", rest)
        # `set_option doc.verso ...` must precede the module docstring to apply to it
        rest = re.sub(r"^(?:(?:(?:public|meta)[ \t]+)*import[ \t][^\n]*\n|--[^\n]*\n|[ \t]*\n|"
                      r"set_option[ \t]+doc\.[^\n]*\n)*", "", rest)
        if not rest.startswith("/-!"):
            locs.add((f,))
    return locs


def missing_from_umbrella(files, sources, idx, root, p, run):
    """496, 744: Mathlib/**/*.lean modules not imported by Mathlib.lean (what `lake exe mk_all` would add)."""
    txt = open(os.path.join(root, "Mathlib.lean"), encoding="utf-8").read()
    listed = set(re.findall(r"(?m)^\s*(?:(?:public|meta)\s+)*import\s+(Mathlib\.[\w.']+)", txt))
    return {(f,) for f in files if f[:-len(".lean")].replace("/", ".") not in listed}


def umbrella_with_declarations(files, sources, idx, root, p, run):
    """749 (A): files `Foo.lean` with a sibling directory `Foo/` that contain any written declaration.
    File locations, to match the coverage program (every such file)."""
    with_decl = {k[0] for k in idx.written}
    return {(f,) for f in files if f in with_decl and os.path.isdir(os.path.join(root, f[:-len(".lean")]))}


def unsorted_imports(files, sources, idx, root, p, run):
    """726 (A): files whose public imports or whose ordinary imports are not sorted by module name, or with a
    `public import` after an ordinary one. File locations."""
    rx = re.compile(r"(?m)^[ \t]*((?:(?:public|meta)[ \t]+)*)import[ \t]+(?:all[ \t]+)?([\w.']+)")
    locs = set()
    for f in files:
        ims = rx.findall(sources[f].code)
        mods = [m for _, m in ims]
        pub = ["public" in q for q, _ in ims]
        groups = [[m for m, q in zip(mods, pub) if q == g] for g in (True, False)]
        if any(g != sorted(g) for g in groups) or any(not a and b for a, b in zip(pub, pub[1:])):
            locs.add((f,))
    return locs


SCOPE = re.compile(r"(?m)^[ \t]*(?:(?:noncomputable|public|private|meta)\s+)*(namespace|section|mutual)\b[ \t]*([^\s]*)"
                   r"|^[ \t]*end\b[ \t]*([\w.'«»]*)")
SCOPE_COV = re.compile(r"^\s*((noncomputable|public|private|meta)\s+)*(namespace|section)\b", re.M)


def unclosed_scopes(files, sources, idx, root, p, run):
    """448: `namespace X` and named `section X` never closed by a matching `end`. Anonymous sections left open
    until the end of the file (`noncomputable section`, `public section`) are the standard file-wide idiom and
    are not flagged. Positions as the coverage regex."""
    locs = set()
    for f in files:
        s = sources[f]
        cov = {m.start() + len(m.group(0)) - len(m.group(0).lstrip()) for m in SCOPE_COV.finditer(s.code)}
        stack = []
        for m in SCOPE.finditer(s.code):
            off = m.start() + len(m.group(0)) - len(m.group(0).lstrip())
            if m.group(1):
                name = m.group(2) if m.group(1) != "mutual" else ""
                stack.append((m.group(1), name, off))
            elif stack:
                # `end A.B` closes `namespace A.B`, or `namespace A` and `namespace B` together
                n = len(m.group(3).split(".")) if m.group(3) else 1
                while n > 0 and stack:
                    _, name, _ = stack.pop()
                    n -= len(name.split(".")) if name else 1
        for kind, name, off in stack:
            if kind != "mutual" and name and off in cov:
                locs.add((f,) + s.pos(off))
    return locs



# SCOPE, also when an attribute comes first (`@[expose] public section Foo`, common in Mathlib)
SCOPE_ATTR = re.compile(r"(?m)^[ \t]*(?:@\[[^\]\n]*\][ \t]*)?(?:(?:noncomputable|public|private|meta)\s+)*"
                        r"(namespace|section|mutual)\b[ \t]*([^\s]*)|^[ \t]*end\b[ \t]*([\w.'«»]*)")
UNNAMED_SECTION = re.compile(r"(?m)^[ \t]*((?:(?:noncomputable|public|private|meta)[ \t]+)*)section[ \t]*$")


def unnamed_sections(files, sources, idx, root, p, run):
    """479 (B): unnamed sections. A plain `section` is flagged. A `noncomputable section` or
    `public section` (or both) is flagged only when its matching `end` (scopes matched as in
    unclosed_scopes) has more code after it: left open, or closed by the file's last command, it
    is the file-wide idiom, not a section that introduces assumptions. `meta section` and
    `private section` are not flagged. Positions as cov.py's regex program (first non-blank
    character). As in Lean, `namespace A.B` opens one scope per name part (`end B` closes one),
    and `end A.B` closes as many scopes as its name has parts. Scopes opened after an attribute
    (`@[expose] public section`) are matched too, but such a section is not flagged."""
    locs = set()
    for f in files:
        s = sources[f]
        closed_at, stack = {}, []        # stack: the offset of the command that opened each scope
        for m in SCOPE_ATTR.finditer(s.code):
            off = m.start() + len(m.group(0)) - len(m.group(0).lstrip())
            if m.group(1):
                parts = m.group(2).split(".") if m.group(1) != "mutual" and m.group(2) else [""]
                stack += [off] * len(parts)
            else:
                for _ in range(len(m.group(3).split(".")) if m.group(3) else 1):
                    if stack:
                        closed_at[stack.pop()] = m.end()
        for m in UNNAMED_SECTION.finditer(s.code):
            off = m.start() + len(m.group(0)) - len(m.group(0).lstrip())
            mods = set(m.group(1).split())
            if not mods:
                locs.add((f,) + s.pos(off))
            elif mods <= {"noncomputable", "public"} and off in closed_at \
                    and s.code[closed_at[off]:].strip():
                locs.add((f,) + s.pos(off))
    return locs

def _namespace_at(s):
    """Function: code offset -> tuple of namespace segments open there (sections add none).
    Uses SCOPE as unclosed_scopes does: `end A.B` closes `namespace A.B` or `namespace A` + `namespace B`."""
    changes, stack = [(0, ())], []
    for m in SCOPE.finditer(s.code):
        if m.group(1):
            name = m.group(2) if m.group(1) == "namespace" else ""
            stack.append((m.group(1), name))
        elif stack:
            n = len(m.group(3).split(".")) if m.group(3) else 1
            while n > 0 and stack:
                _, name = stack.pop()
                n -= len(name.split(".")) if name else 1
        segs = tuple(x for kind, name in stack if kind == "namespace" and name for x in name.split("."))
        changes.append((m.end(), segs))
    offs = [c[0] for c in changes]
    return lambda off: changes[bisect_right(offs, off) - 1][1]


def _contains_run(segs, sub):
    """True if `sub` is a contiguous run of `segs` (namespace X is open somewhere in the stack)."""
    k = len(sub)
    return any(tuple(segs[i:i + k]) == tuple(sub) for i in range(len(segs) - k + 1))


DOTTED_DECL = re.compile(r"\b(?:theorem|lemma|def|abbrev|instance|structure|class|inductive)\s+"
                         r"(?:_root_\.)?([^\s.:({\[]+(?:\.[^\s.:({\[]+)*)\.[^\s.:({\[]+")
# Revised (C471 bad_2): the last component may be capitalised too (`Set.Icc` inside `namespace Set`);
# before, it had to start with a lower-case letter or `_`. Such a new match is skipped on a line that is a
# scope command (`end A.B`, `open A.B`, ...), where it names a namespace, not a declaration.
QUALIFIED = re.compile(r"\b[A-Z][\w']*(?:\.[A-Z][\w']*)*\.[^\W\d][\w']*")
SCOPE_LINE = re.compile(r"[ \t]*(?:end|open|namespace|section|export|noncomputable\s+section)\b")


def manual_namespace_prefix(files, sources, idx, root, p, run):
    """471 (A): exactly the A program sentence. (1) Every written declaration whose name carries a manual
    `X.` prefix, when two or more declarations in the file share that prefix X and are declared outside
    namespace X; position of the declaration (as the `decl` program). (2) Every capitalised qualified
    identifier `X.foo` written while namespace X is open; position of the identifier (as the `regex`
    program). Uses the same two patterns as the earlier approximation, so it flags a subset of it:
    the approximation flagged every dotted declaration name and every capitalised qualified identifier."""
    locs = set()
    ns = {}
    for f in files:
        s = sources[f]
        ns[f] = _namespace_at(s)
        for m in QUALIFIED.finditer(s.code):
            if m.group(0).rsplit(".", 1)[1][:1].isupper() and SCOPE_LINE.match(
                    s.code, s.code.rfind("\n", 0, m.start()) + 1):
                continue
            x = m.group(0).rsplit(".", 1)[0].split(".")
            if _contains_run(ns[f](m.start()), x):
                locs.add((f,) + s.pos(m.start()))
    groups = defaultdict(list)
    for k in idx.written if idx is not None else ():
        if k[0] not in ns:
            continue
        s = sources[k[0]]
        a, b = s.line_starts[k[1] - 1] + k[2], s.line_starts[k[3] - 1] + k[4]
        m = DOTTED_DECL.search(s.code[a:b])
        if not m:
            continue
        x = tuple(m.group(1).split("."))
        # `_root_.X.foo` is declared at the root whatever namespace is open
        here = () if "_root_." in m.group(0) else ns[k[0]](a + m.start())
        if _contains_run(here, x):
            continue                  # declared inside namespace X: not a manual prefix
        groups[(k[0], here, x)].append(k)
    for ks in groups.values():
        if len(ks) >= 2:
            locs |= {k[:3] for k in ks}
    return locs


# ------------------------------------------------------------------ binders without a type (289)

# A bracketed group of bare identifiers: `(x)`, `{R S}`, `⦃a⦄`. This is the regex the 289 A slot used before
# (then applied to the whole file); kept character for character so the new flags are a subset of the old.
BARE_GROUP = re.compile(r"[({⦃][ \t]*[^\W\d][\w'₀-₉]*(?:[ \t]+[^\W\d][\w'₀-₉]*)*[ \t]*[)}⦄]")
DECL_KEYWORD = re.compile(r"(?<![\w'.])(theorem|lemma|def|abbrev|instance|example|structure|class|inductive|"
                          r"opaque|axiom|variable)(?![\w'])")
BODY_KINDS = {"theorem", "lemma", "def", "abbrev", "instance", "example"}   # `kw ... := body`
SIG_TOKEN = re.compile(r"(?P<open>[(\[{⦃⟨])|(?P<close>[)\]}⦄⟩])|(?P<assign>:=)|(?P<colon>:)|"
                       r"(?P<word>[^\s()\[\]{}⦃⦄⟨⟩:]+)")
LOCAL_ASSIGN = {"let", "have", "letI", "haveI"}      # term-level words that take a `:=` of their own
LOCAL_DECL = re.compile(r"(?<![\w'.])where(?![\w'])|(?<![\w'.])let\s+rec(?![\w'])")
INDENT = re.compile(r"[ \t]*")
DERIVING = re.compile(r"(?<![\w'.])deriving\s+$")


def _signature(code, a, limit, named):
    """Scan a declaration from just after its keyword (offset a) up to `limit` (the next keyword).
    Returns (bare, body):
      bare  offsets of the bracketless binders: top-level words after the name (`named`: the first word is
            the name) and before the first top-level `:`, `:=`, `|`, `extends` or `where`;
      body  offset just after the declaration's own top-level `:=`, or None when there is none before `limit`
            or a top-level `where` comes first. A `:=` after a top-level `let`/`have` inside the statement
            belongs to that `let`/`have`, so it is not the declaration's."""
    depth, binders_done, pending, bare = 0, False, 0, []
    for m in SIG_TOKEN.finditer(code, a, limit):
        kind, w = m.lastgroup, m.group(0)
        if kind == "open":
            depth += 1
        elif kind == "close":
            depth -= 1
            if depth < 0:            # the keyword was inside brackets: `attribute [instance] foo`
                return bare, None
        elif depth != 0:
            continue
        elif kind == "assign":
            if not pending:
                return bare, m.end()
            pending -= 1
        elif kind == "colon":
            binders_done = True
        elif w == "where":
            return bare, None
        elif binders_done:
            pending += w in LOCAL_ASSIGN
        elif w in ("|", "extends"):
            binders_done = True
        elif named:
            named = False
        else:
            bare.append(m.start())
    return bare, None


def _body_end(s, kw, body, limit):
    """End of a declaration body that starts at `body`: the next keyword (`limit`), or earlier the first
    non-blank code line indented no deeper than the line of the declaration's keyword (offset kw)."""
    first_code = lambda ls: INDENT.match(s.code, ls).end()      # offset of a line's first non-blank
    kw_line = s.line_starts[s.pos(kw)[0] - 1]
    own = first_code(kw_line) - kw_line
    for ls in s.line_starts[s.pos(body)[0]:]:                   # the lines after the one holding `:=`
        if ls >= limit:
            break
        c = first_code(ls)
        if s.code[c:c + 1] not in ("", "\n", "\r") and c - ls <= own:
            return ls
    return limit


def untyped_binders(files, sources, idx, root, p, run):
    """289 (A): "Flag every binder in signatures or `variable` lacking a type ascription."
    Flags (1) every bracketed group of bare identifiers (BARE_GROUP) that is not inside a declaration body,
    position of the opening bracket; (2) every bracketless binder of a declaration header (`def f x y := ...`),
    position of the name.
    A body is what follows the top-level `:=` of a theorem / lemma / def / abbrev / instance / example, up to
    the next declaration keyword or the next line indented no deeper than the declaration. A body is not a
    signature, so its groups (`(f x)`, `fun (x) => ...`, `have h (x) : ...`) are not flagged. Nothing is
    removed when the body is not found (`where` instead of `:=`, pattern matching, structures, inductives,
    commands not listed in DECL_KEYWORD) or when it contains `where` / `let rec` (local definitions, which
    have signatures). So (1) is a subset of what the earlier whole-file regex flagged; (2) is new."""
    locs = set()
    for f in files:
        s = sources[f]
        kws = list(DECL_KEYWORD.finditer(s.code))
        bodies = []
        for m, nxt in zip(kws, kws[1:] + [None]):
            if m.group(1) == "variable" or DERIVING.search(s.code, 0, m.start()):
                continue                              # `deriving instance A, B for T` declares no binders
            limit = nxt.start() if nxt else len(s.code)
            bare, body = _signature(s.code, m.end(), limit, named=m.group(1) != "example")
            locs.update((f,) + s.pos(off) for off in bare)
            if body is not None and m.group(1) in BODY_KINDS:
                end = _body_end(s, m.start(), body, limit)
                if not LOCAL_DECL.search(s.code, body, end):
                    bodies.append((body, end))
        starts = [b[0] for b in bodies]
        for m in BARE_GROUP.finditer(s.code):
            i = bisect_right(starts, m.start()) - 1
            if i < 0 or m.start() >= bodies[i][1]:
                locs.add((f,) + s.pos(m.start()))
    return locs


# ------------------------------------------------------------------ proof starting with intro / fun (60)

# The regex the 60 A slot used before (then applied to every `:=` of the file), plus (revised, C60 bad_2)
# a first tactic step that is a `fun` binder: `by refine fun _ ↦ ?_`, `by exact fun …`, `by apply fun …`,
# and `introv`. Every match of the earlier regex still matches.
INTRO_START = re.compile(r":=[ \t\n]*(?:by[ \t\n]+(?:(?:intro|intros|introv|rintro)(?![\w'?])|"
                         r"(?:refine'?|exact|apply)[ \t\n]+(?:fun(?![\w'])|λ))|fun(?![\w'])|λ)")


def proof_starts_with_intro(files, sources, idx, root, p, run):
    """60 (A): "Flag every proof whose first step is `intro`/`rintro` or a `fun` binder."
    Flags a match of INTRO_START (position of the `:=`) unless it lies inside a theorem / lemma / def /
    abbrev / instance / example whose own top-level `:=` was found (`_signature`) and is a different `:=`.
    Such a match is the body of a `have`, a `let` or a field inside the declaration, not the declaration's
    proof; the earlier regex's own `approx` lists these as over-flags. Nothing is removed in a declaration
    whose own `:=` is not found (`where`, pattern matching), in structures, or outside declarations."""
    locs = set()
    for f in files:
        s = sources[f]
        kws = list(DECL_KEYWORD.finditer(s.code))
        spans = []                                    # (start, end, offset of the declaration's own `:=`)
        for m, nxt in zip(kws, kws[1:] + [None]):
            if m.group(1) not in BODY_KINDS or DERIVING.search(s.code, 0, m.start()):
                continue
            limit = nxt.start() if nxt else len(s.code)
            _, body = _signature(s.code, m.end(), limit, named=m.group(1) != "example")
            if body is not None:
                spans.append((m.end(), limit, body - 2))
        starts = [a for a, _, _ in spans]
        for m in INTRO_START.finditer(s.code):
            i = bisect_right(starts, m.start()) - 1
            if i >= 0 and m.start() < spans[i][1] and m.start() != spans[i][2]:
                continue                              # another `:=` inside that declaration
            locs.add((f,) + s.pos(m.start()))
    return locs


UNIV_DECL = re.compile(r"(?m)^[ \t]*universe\b([^\n]*)")
UNIV_USE = [re.compile(r"\b(?:Type|Sort)\s*(\((?:[^()]|\([^()]*\))*\)|[\w']+)"),
            re.compile(r"\.\{([^}]*)\}"),
            re.compile(r"\bmax\s+([\w']+)\s+([\w']+)")]


def unused_universes(files, sources, idx, root, p, run):
    """508 (B): `universe` commands declaring a universe variable that is never used in the file in a universe
    position (after Type/Sort, inside `.{...}`, or in `max u v`). Position of the `universe` keyword."""
    locs = set()
    for f in files:
        s = sources[f]
        decls = list(UNIV_DECL.finditer(s.code))
        if not decls:
            continue
        used = set()
        for rx in UNIV_USE:
            for m in rx.finditer(s.code):
                used.update(re.findall(r"[\w']+", " ".join(g for g in m.groups() if g)))
        for m in decls:
            names = re.findall(r"[\w']+", m.group(1).split("--")[0])
            if any(n not in used for n in names):
                off = m.start() + len(m.group(0)) - len(m.group(0).lstrip())
                locs.add((f,) + s.pos(off))
    return locs


ALIAS = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected)\s+)?alias\b", re.M)


def alias_not_after_target(files, sources, idx, root, p, run):
    """752 (B): `alias` commands (including deprecated aliases) whose target is not the declaration immediately
    before them; a block of consecutive aliases right after it is allowed (since a revision, whatever their
    targets; before, only aliases of the same target). Positions as the coverage regex."""
    locs = set()
    for f in files:
        s = sources[f]
        keys = idx.by_file.get(f, [])
        for off, m in _code_positions(s, ALIAS):
            rest = s.code[m.end():m.end() + 400]
            t = re.search(r":=\s*([\w.'«»]+)", rest)
            if not t:
                continue
            target = t.group(1)
            line, col = s.pos(off)
            prev = [k for k in keys if (k[3], k[4]) <= (line, col) and (k[1], k[2]) < (line, col)]
            ok = False
            nested = getattr(idx.written, "nested", {})
            for k in reversed(prev):
                # with the names Lean gives inside the declaration's range (C752 good_2:
                # the copy `@[to_dual]` makes is nested at the attribute)
                ds = idx.written[k] + [d for j, dd in nested.items() if j[0] == f and (k[1], k[2]) <= (j[1], j[2])
                                       and (j[3], j[4]) <= (k[3], k[4]) for d in dd]
                names = [d["name"].split(".0.", 1)[-1] for d in ds]
                if any(n == target or n.endswith("." + target) for n in names):
                    ok = True
                    break
                # skip over the other aliases of the block right after the original (any target since
                # C752 good_2: `@[to_dual] theorem a` makes `a` and its dual `b`, and
                # `alias a' := a` / `alias b' := b` both follow their originals)
                a, b = s.line_starts[k[1] - 1] + k[2], s.line_starts[k[3] - 1] + k[4]
                seg = s.code[a:b]
                if ALIAS.match(seg):
                    continue
                break
            if not ok:
                locs.add((f, line, col))
    return locs


# ------------------------------------------------------------------ duplicate statements (needs type_key export)

def _header_is(s, k, word):
    a, b = s.line_starts[k[1] - 1] + k[2], s.line_starts[k[3] - 1] + k[4]
    m = re.match(r"\s*(?:@\[(?:[^\[\]]|\[[^\[\]]*\])*\]\s*)*", s.code[a:b])  # attributes may contain `:=`
    head = m.group(0) + s.code[a + m.end():b].split(":=", 1)[0]
    return re.search(r"(?<![\w.])" + word + r"(?![\w'])", head) is not None


def _theorem_groups(sources, idx, files):
    """type_key -> written theorem declarations (keys) with that type, excluding `alias` commands and
    `@[deprecated]` declarations (legitimate duplicates) and instances."""
    fset = set(files)
    groups = defaultdict(set)
    for k, ds in idx.written.items():
        if k[0] not in fset or not any(d["kind"] == "theorem" for d in ds) or any(d["instance"] for d in ds):
            continue  # instances: a lemma plus an instance with the same type is the standard pattern
        s = sources[k[0]]
        if _header_is(s, k, "alias") or _header_is(s, k, "deprecated"):
            continue
        for d in ds:
            if d["kind"] == "theorem" and d.get("type_key"):
                groups[d["type_key"]].add(k)
    return groups


def duplicate_theorems(files, sources, idx, root, p, run):
    """322, 615, 669, 671, 731 (B), 280 (A part): written theorems whose type is identical (up to bound-variable
    and universe names, same binder kinds) to another written Mathlib theorem. In a group of k identical
    statements k-1 are flagged (all but the first by file and line; which copy is "new" is unknown on S).
    `alias` commands and `@[deprecated]` declarations are excluded. With "upstream": true, a theorem is also
    flagged when its type equals a theorem of Lean core / Std / Batteries / other dependencies."""
    locs = set()
    for ks in _theorem_groups(sources, idx, files).values():
        for k in sorted(ks)[1:]:
            locs.add(k[:3])
    if p.get("upstream"):
        ext = set()
        for ln in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), p["ext_types"]), encoding="utf-8"):
            ext.add(ln.split("\t", 1)[0])
        for key, ks in _theorem_groups(sources, idx, files).items():
            if key in ext:
                locs.update(k[:3] for k in ks)
    return locs


BODY_CONST = re.compile(r":=\s*@?([^\s()\[\]{}⟨⟩,:]+)\s*$")
TRIVIAL_PROOFS = {"rfl", "Iff.rfl", "HEq.rfl", "le_rfl", "le_refl", "trivial", "inferInstance", "id", "True.intro"}


def theorem_is_other_constant(files, sources, idx, root, p, run):
    """494 (B), 280 (A part): written declarations, not `alias` commands, whose body in the source is a single
    name (`theorem foo : T := bar`). Read from the source because the compiled module system drops proofs.
    rfl/trivial/inferInstance-style bodies are skipped. With "same_type": true, only when a declaration with
    that name (any namespace the name could resolve to, or Lean core / Std / Batteries) has an identical type.
    Theorems only, or all declaration kinds with "kinds": null (280 A)."""
    key = defaultdict(set)  # last name component -> {(full name, type_key)}
    for ds in idx.written.values():
        for d in ds:
            n = d["name"].split(".0.", 1)[-1]
            key[n.split(".")[-1]].add((n, d.get("type_key")))
    if p.get("same_type"):
        for ln in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), p["ext_types"]), encoding="utf-8"):
            kk, n = ln.rstrip("\n").split("\t", 1)
            key[n.split(".")[-1]].add((n, kk))
    kinds = p.get("kinds", ["theorem"])
    fset = set(files)
    locs = set()
    for k, ds in idx.written.items():
        if k[0] not in fset or (kinds and not any(d["kind"] in kinds and not d["instance"] for d in ds)):
            continue
        s = sources[k[0]]
        if _header_is(s, k, "alias"):
            continue
        a, b = s.line_starts[k[1] - 1] + k[2], s.line_starts[k[3] - 1] + k[4]
        attrs = re.match(r"\s*(?:@\[(?:[^\[\]]|\[[^\[\]]*\])*\]\s*)*", s.code[a:b]).end()
        parts = s.code[a + attrs:b].split(":=", 1)  # the declaration's own `:=` (none for `where` bodies)
        if len(parts) < 2 or re.search(r"\bwhere\b", parts[0]) or ds[0]["kind"] in ("structure", "class",
                                                                                         "inductive"):
            continue  # `where` fields and structure field defaults are not the declaration's body
        m = BODY_CONST.fullmatch(":=" + parts[1].rstrip())
        if not m or m.group(1) in TRIVIAL_PROOFS:
            continue
        c = m.group(1).removeprefix("_root_.")
        own = {d["name"].split(".0.", 1)[-1] for d in ds}
        # the name must resolve to a declaration other than this one (rules out dot notation `h.foo`)
        cands = [(n, t) for n, t in key.get(c.split(".")[-1], ()) if (n == c or n.endswith("." + c)) and n not in own]
        if p.get("same_type"):
            mine = {d.get("type_key") for d in ds}
            cands = [(n, t) for n, t in cands if t in mine]
        if cands:
            locs.add(k[:3])
    return locs


# ------------------------------------------------------------------ a theorem that only calls another (318)

_ID = r"[^\W\d][\w'₀-₉!?]*(?:\.[\w'₀-₉!?]+)*"
_ARG = r"(?:" + _ID + r"|\?_|_|\d+|\(\s*" + _ID + r"\s*\)|\(\s*[\w']+\s*:=\s*(?:" + _ID + r"|_|\d+)\s*\))"
# the whole proof: `foo a b`, `@foo _ h`, `by exact foo h` (or apply / refine / exact_mod_cast), `mod_cast foo h`,
# `fun x y ↦ foo x y`, each possibly after `open [scoped] Foo in`
ONE_CALL = re.compile(r"(?:open\s+(?:scoped\s+)?(?:[\w'.]+\s+)+?in\s+)?"
                      r"(?:by\s+(?:exact|apply|refine'?|exact_mod_cast)\s+|mod_cast\s+|"
                      r"(?:fun|λ)\s+(?:[\w'₀-₉]+\s+)*[\w'₀-₉]+\s*(?:=>|↦)\s*)?"
                      r"@?(?!(?:by|fun|λ|show|from|have|let|calc|match|if|do|nofun|nomatch|open|mod_cast)(?![\w'.]))"
                      r"(" + _ID + r")((?:\s+" + _ARG + r")*)")
BOUND_NAMES = re.compile(r"[({⦃\[]\s*((?:[^\W\d][\w'₀-₉]*\s+)*[^\W\d][\w'₀-₉]*)\s*:(?!=)")
WRITTEN_NAME = re.compile(r"(?<![\w'.])(?:theorem|lemma|def|abbrev|instance|structure|class|inductive|opaque|axiom|"
                          r"alias)\s+(?:_root_\.)?(" + _ID + r")")


def one_call_theorems(files, sources, idx, root, p, run):
    """318 (A part): theorems / lemmas whose whole proof is one application of
    a single declaration (ONE_CALL: `:= foo a b`, `:= @foo _ h`, `:= by exact foo h`, `:= fun x ↦ foo x`,
    `:= mod_cast foo h`, `:= open scoped Classical in foo`;
    arguments are names, `_`, numbers, `(x)` or `(n := x)`), position of the keyword. Such a theorem may
    restate a Lean core / upstream lemma under a new name. Text only: whether `foo` is core / upstream is not
    known (the declaration data gives no constant's module), so any `foo` counts except (1) a name some
    declaration of this file other than this theorem is written with (`theorem foo`, `def Bar.foo`: `foo`
    or `Bar.foo`), (2) a bound
    name of the theorem's own signature or of its `fun` (a hypothesis, not a declaration), (3) rfl-like
    proofs with no argument (TRIVIAL_PROOFS). The body is found as untyped_binders finds it (_signature,
    _body_end); a declaration with no top-level `:=` (pattern matching, `where`) is not looked at."""
    locs = set()
    for f in files:
        s = sources[f]
        own, written_at = Counter(), {}
        for m in WRITTEN_NAME.finditer(s.code):
            names = {m.group(1), m.group(1).rsplit(".", 1)[-1]}
            own.update(names)
            written_at[m.start()] = names
        kws = list(DECL_KEYWORD.finditer(s.code))
        for m, nxt in zip(kws, kws[1:] + [None]):
            if m.group(1) not in ("theorem", "lemma"):
                continue
            limit = nxt.start() if nxt else len(s.code)
            # also stop at the next command DECL_KEYWORD does not know (`alias`, `end`, `open`, ...): the first
            # later line starting no deeper than the keyword's line, other than a `|` alternative
            kw_line = s.line_starts[s.pos(m.start())[0] - 1]
            own_indent = INDENT.match(s.code, kw_line).end() - kw_line
            for ls in s.line_starts[s.pos(m.start())[0]:]:
                if ls >= limit:
                    break
                c0 = INDENT.match(s.code, ls).end()
                if s.code[c0:c0 + 1] not in ("", "\n", "\r", "|") and c0 - ls <= own_indent:
                    limit = ls
                    break
            _, body = _signature(s.code, m.end(), limit, named=True)
            if body is None:
                continue
            end = _body_end(s, m.start(), body, limit)
            c = ONE_CALL.fullmatch(s.code[body:end].strip())
            if not c:
                continue
            head, args = c.group(1).removeprefix("_root_."), c.group(2).strip()
            mine = written_at.get(m.start(), set())     # the theorem's own name does not count
            if own[head] - (head in mine) > 0 or (not args and head in TRIVIAL_PROOFS):
                continue
            bound = {w for g in BOUND_NAMES.finditer(s.code, m.end(), body) for w in g.group(1).split()}
            fun = re.search(r"(?<![\w'])(?:fun|λ)\s+([^=↦]*)(?:=>|↦)", s.code[body:end])
            if fun:
                bound |= set(fun.group(1).split())
            if head in bound:
                continue
            locs.add((f,) + s.pos(m.start()))
    return locs



def lets_in_instances(files, sources, idx, root, p, run):
    """605 (full): every `let` (not `letI`) in the source of a written instance, at the `let`
    (code locations; comments and strings are blank in the code). Replaces the study's decl
    program, which flagged each such instance once, at the instance. Approximation: a `letI` whose
    type is not a class is not flagged (that needs elaboration)."""
    fset, locs = set(files), set()
    for k, ds in idx.written.items():
        if k[0] not in fset or not any(d["instance"] for d in ds):
            continue
        s = sources[k[0]]
        a, b = s.line_starts[k[1] - 1] + k[2], s.line_starts[k[3] - 1] + k[4]
        for m in re.finditer(r"(?<![\w'.])let(?![\w'!?])", s.code[a:b]):
            locs.add((k[0],) + s.pos(a + m.start()))
    return locs


def case_only_names(files, sources, idx, root, p, run):
    """369 (full, with the decl program for a trailing `_`): every public written declaration whose
    full name differs from another public written declaration's only by case (`foo` and `Foo`:
    both), at the declaration. Declarations are compared within the files given (in a review, the
    one file)."""
    fset, by_lower = set(files), defaultdict(set)
    for k, ds in idx.written.items():
        if k[0] in fset and not ds[0]["private"]:
            by_lower[ds[0]["name"].lower()].add((ds[0]["name"], k[:3]))
    return {loc for group in by_lower.values() if len({n for n, _ in group}) > 1 for _, loc in group}


NOT_PROOF_KINDS = {"structure", "class", "inductive", "syntax", "macro", "macro_rules", "elab",
                   "elab_rules", "notation", "infix", "infixl", "infixr", "prefix", "postfix",
                   "declare_syntax_cat"}
TOP_KIND = re.compile(r"(?:@\[[^\]\n]*\][ \t]*)*(?:(?:private|protected|noncomputable|partial|unsafe|"
                      r"public|meta|nonrec|scoped|local)[ \t]+)*([\w_]+)")


def blank_lines_in_proofs(files, sources, idx, root, p, run):
    """68 (full): every empty line (or one holding only spaces or tabs) followed by an indented code
    line, possibly after indented comment lines, at (line, 0); the last empty line of a run is the
    one flagged; never an empty line inside a block comment or docstring. Not inside a declaration whose body is not a proof: the code line at column 0 above
    it starts a structure, class, inductive type or syntax declaration (NOT_PROOF_KINDS).
    Replaces the study's regex (an empty line directly followed by an indented code line), which
    missed an empty line followed by a comment and flagged empty lines between structure fields.
    Approximation: an indented line below any other declaration (a def's term, a `variable`
    continuing on indented lines) counts as inside a proof."""
    locs = set()
    for f in files:
        s = sources[f]
        text, code = s.text.split("\n"), s.code.split("\n")
        blocks, k = [], s.comments.find("/-")            # block comments (incl. docstrings)
        while k >= 0:
            e = _comment_end(s, k)
            blocks.append((k, e))
            k = s.comments.find("/-", e)
        kind = ""
        for i, (t, c) in enumerate(zip(text, code)):
            if c.strip() and not c[0].isspace():
                m = TOP_KIND.match(c)
                kind = m.group(1) if m else ""
            if t.strip() or kind in NOT_PROOF_KINDS \
                    or any(a < s.line_starts[i] < b for a, b in blocks):   # inside a comment
                continue
            j = i + 1
            while j < len(code) and not code[j].strip() and text[j][:1] in (" ", "\t") \
                    and text[j].strip():                 # indented comment lines
                j += 1
            if j < len(code) and code[j].strip() and code[j][0] in " \t":
                locs.add((f, i + 1, 0))
    return locs

CHECKS = {f.__name__: f for f in [
    doc_comment_placement, undocumented_syntax, syntax_doc_without_example, scoped_notation_no_section,
    suppression_without_comment, autogenerated_instance_refs, refs_not_declared_in_file, header_order, missing_from_umbrella,
    umbrella_with_declarations, unsorted_imports, unclosed_scopes, unnamed_sections, unused_universes, alias_not_after_target,
    duplicate_theorems, theorem_is_other_constant, manual_namespace_prefix, untyped_binders,
    proof_starts_with_intro, blank_lines_between_decls, one_call_theorems, lets_in_instances,
    case_only_names, blank_lines_in_proofs]}
