"""Custom violation checks that the generic program types of cov.py cannot express.

Each check is selected in a mapping by {"program": "check", "params": {"name": <check>, ...}} and returns a set of
locations in the same units as the convention's coverage program, so satisfaction can intersect the two:
code locations (file, line, col) at the same positions the coverage program reports, or file locations (file,).
Each check's docstring states the violation it flags and its approximation.
"""
import os
import re
from bisect import bisect_right
from collections import defaultdict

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
    on the declaration's first line) whose docstring has no code example (no ``` block and no word "example"),
    including undocumented ones. Notation and term syntax are not flagged."""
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
                locs.add((f,) + s.pos(off))
    return locs


SCOPED_NOTATION = re.compile(r"(?m)^[ \t]*(@\[[^\]]*\]\s*)*scoped(\[[^\]]*\])?\s+(notation\d*|infixl?|infixr|prefix|"
                             r"postfix)\b")


def scoped_notation_no_section(files, sources, idx, root, p, run):
    """410: files declaring scoped notation whose module docstrings (`/-!`) have no `Notation` heading."""
    locs = set()
    for f in files:
        s = sources[f]
        if not SCOPED_NOTATION.search(s.code):
            continue
        mods = [s.text[m.start():_comment_end(s, m.start())] for m in re.finditer(r"/-!", s.comments)]
        if not any(re.search(r"(?mi)^\s*#+\s*Notations?\b", t) for t in mods):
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
QUALIFIED = re.compile(r"\b[A-Z][\w']*(?:\.[A-Z][\w']*)*\.[a-z_][\w']*")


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

# The regex the 60 A slot used before (then applied to every `:=` of the file); kept character for character
# so the new flags are a subset of the old.
INTRO_START = re.compile(r":=[ \t\n]*(?:by[ \t\n]+(?:intro|intros|rintro)(?![\w'?])|fun(?![\w'])|λ)")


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
    before them; consecutive aliases of the same target after it are allowed. Positions as the coverage regex."""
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
            for k in reversed(prev):
                names = [d["name"].split(".0.", 1)[-1] for d in idx.written[k]]
                if any(n == target or n.endswith("." + target) for n in names):
                    ok = True
                    break
                # skip over other aliases of the same target
                a, b = s.line_starts[k[1] - 1] + k[2], s.line_starts[k[3] - 1] + k[4]
                seg = s.code[a:b]
                tt = re.search(r":=\s*([\w.'«»]+)", seg)
                if ALIAS.match(seg) and tt and tt.group(1) == target:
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


CHECKS = {f.__name__: f for f in [
    doc_comment_placement, undocumented_syntax, syntax_doc_without_example, scoped_notation_no_section,
    suppression_without_comment, autogenerated_instance_refs, header_order, missing_from_umbrella,
    umbrella_with_declarations, unsorted_imports, unclosed_scopes, unused_universes, alias_not_after_target,
    duplicate_theorems, theorem_is_other_constant, manual_namespace_prefix, untyped_binders,
    proof_starts_with_intro]}
