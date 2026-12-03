"""Coverage programs for the Mathlib conventions (snapshot S).

A coverage program returns a set of locations. Two kinds of location:
  - code locations: (file, line, col), reported per position and per (written) declaration;
  - file locations: (file,), counted once per file.

Programs (selected per convention by mapping.json):
  token        every occurrence of given tokens in code (comments/strings removed), e.g. tactics
  regex        every match of a regular expression in code (comments/strings removed)
  attribute    every use of given attributes inside @[...] or `attribute [...]`
  comment      every match of a regex inside comments/docstrings (raw text)
  line         every line (optionally matching a regex) of a .lean file
  decl         every written declaration satisfying a filter on the exported declaration data
  file         every file (optionally whose path or text matches a regex), once per file
  check        a custom check from checks.py (comment + code together, file structure, duplicate statements)
Run: py cov.py <mathlib4 dir> <decls.jsonl> <mapping.json> <out.json>
"""
import json
import os
import pickle
import re
import sys
from bisect import bisect_right
from collections import defaultdict

# ---------------------------------------------------------------- source text


_SPECIAL = re.compile(r'--|/-|"')
_BLOCK = re.compile(r"/-|-/")


def mask_code(text):
    """Return (code, comments): two strings the same length as text.
    code has comments and string literals blanked; comments keeps only comment text."""
    n = len(text)
    code_parts, com_parts = [], []
    blank = lambda s: re.sub(r"[^\n]", " ", s)
    i = 0
    while i < n:
        m = _SPECIAL.search(text, i)
        if not m:
            code_parts.append(text[i:]); com_parts.append(blank(text[i:]))
            break
        j = m.start()
        code_parts.append(text[i:j]); com_parts.append(blank(text[i:j]))
        tok = m.group(0)
        if tok == "--":
            e = text.find("\n", j)
            e = n if e < 0 else e
        elif tok == "/-":
            depth, e = 1, j + 2
            while depth:
                mm = _BLOCK.search(text, e)
                if not mm:
                    e = n
                    break
                depth += 1 if mm.group(0) == "/-" else -1
                e = mm.end()
        else:  # string literal
            e = j + 1
            while e < n and text[e] != '"':
                e += 2 if text[e] == "\\" else 1
            e = min(e + 1, n)
            seg = text[j:e]
            code_parts.append('"' + blank(seg[1:-1]) + seg[-1:] if len(seg) > 1 else seg)
            com_parts.append(blank(seg))
            i = e
            continue
        seg = text[j:e]
        code_parts.append(blank(seg)); com_parts.append(seg)
        i = e
    return "".join(code_parts), "".join(com_parts)


class Source:
    def __init__(self, root, rel):
        self.rel = rel.replace("\\", "/")
        self.text = open(os.path.join(root, rel), encoding="utf-8").read()
        self.code, self.comments = mask_code(self.text)
        self.line_starts = [0] + [m.end() for m in re.finditer("\n", self.text)]

    def pos(self, offset):
        ln = bisect_right(self.line_starts, offset) - 1
        return ln + 1, offset - self.line_starts[ln]  # (1-based line, 0-based column)


def lean_files(root, subdirs=("Mathlib",)):
    for sub in subdirs:
        for d, _, fs in os.walk(os.path.join(root, sub)):
            for f in fs:
                if f.endswith(".lean"):
                    yield os.path.relpath(os.path.join(d, f), root)


# ---------------------------------------------------------------- declarations


class Written(dict):
    """load_decls's result: {range: decls} of the written declarations, plus `nested`: the groups
    nested inside a written declaration's range (structure fields, `@[to_dual]`/`to_additive`
    copies named in the header, auxiliary definitions), which the written dict leaves out.
    Added for the `nested` option of the decl program (C347) and checks.py (C752);
    the dict itself is unchanged."""
    nested = {}


def load_decls(path):
    """Group exported declarations by source range; keep maximal ranges = written declarations."""
    groups = defaultdict(list)
    for line in open(path, encoding="utf-8"):
        d = json.loads(line)
        # private names look internal to Lean (`_private.<module>.0.foo`); keep them, drop other internals
        if (d["internal"] and not d["private"]) or d["kind"] in ("ctor", "rec", "quot"):
            continue
        # generated private helpers: hygienic names, notation syntax definitions, initializers
        if d["private"] and re.search(r"\._@\.|«term|«tactic|initFn", d["name"]):
            continue
        f = d["module"].replace(".", "/") + ".lean"
        groups[(f, d["line"], d["col"], d["end_line"], d["end_col"])].append(d)
    by_file = defaultdict(list)
    for k, ds in groups.items():
        by_file[k[0]].append((k, ds))
    written = Written()
    written.nested = {}
    for f, items in by_file.items():
        items.sort(key=lambda kd: (kd[0][1], kd[0][2], -kd[0][3], -kd[0][4]))
        last_end = (0, -1)
        for k, ds in items:
            start, end = (k[1], k[2]), (k[3], k[4])
            if start < last_end and end <= last_end:
                # nested inside an earlier declaration (projection, auxiliary def, ...)
                written.nested[k] = sorted(ds, key=lambda d: len(d["name"]))
                continue
            # prefer the declaration whose name is shortest (the user-facing one, not a generated copy)
            written[k] = sorted(ds, key=lambda d: (d["kind"] == "def" and d["instance"], len(d["name"])))
            last_end = max(last_end, end)
    return written


class DeclIndex:
    def __init__(self, written):
        self.written = written
        self.by_file = defaultdict(list)
        for k in written:
            self.by_file[k[0]].append(k)
        for f in self.by_file:
            self.by_file[f].sort(key=lambda k: (k[1], k[2]))

    def enclosing(self, f, line, col):
        ks = self.by_file.get(f, [])
        i = bisect_right(ks, (line, col), key=lambda k: (k[1], k[2])) - 1
        if i >= 0:
            k = ks[i]
            if (line, col) <= (k[3], k[4]):
                return k
        return None


# ---------------------------------------------------------------- declaration filters


def statement_part(src):
    """Text between the first top-level `:` of a declaration signature and its top-level `:=` (or `|`/`where`)."""
    depth, i, n, start = 0, 0, len(src), None
    while i < n:
        c = src[i]
        if c in "([{⦃⟨":
            depth += 1
        elif c in ")]}⦄⟩":
            depth -= 1
        elif depth == 0:
            if src.startswith(":=", i):
                return src[start:i] if start is not None else ""
            if c == ":" and start is None:
                start = i + 1
        i += 1
    return src[start:] if start is not None else ""

def untyped_signature(src):
    """True if the declaration's signature has no result type: scanning its text (comments blanked) with
    bracket depth, the first top-level `:=` comes before any top-level `:`, `|` or `where`. Binders may
    hold nested brackets (`(f : (Π i, α i) → β)`). Added for C660."""
    depth, i, n = 0, 0, len(src)
    while i < n:
        c = src[i]
        if c in "([{⦃⟨":
            depth += 1
        elif c in ")]}⦄⟩":
            depth -= 1
        elif depth == 0:
            if src.startswith(":=", i):
                return True
            if c in ":|" or (src.startswith("where", i) and not (src[i - 1:i].isalnum() or src[i + 5:i + 6].isalnum())):
                return False
        i += 1
    return False


THEOREM_KINDS = {"theorem"}
DEF_KINDS = {"def", "abbrev", "opaque"}


def decl_match(ds, flt, src, raw=None, adjacent_comment=None):
    """flt: dict of conditions, all must hold. ds: exported decls sharing one written declaration.
    adjacent_comment: whether a comment is on the line just above the declaration or on its first line
    (computed by run_program, only when the filter asks for it)."""
    d = ds[0]
    for key, val in flt.items():
        if key == "kind":
            kinds = set(val)
            k = "instance" if d["instance"] else d["kind"]
            if k not in kinds:
                return False
        elif key == "not_kind":
            k = "instance" if d["instance"] else d["kind"]
            if k in set(val):
                return False
        elif key == "simp":
            if any(x["simp"] for x in ds) != val:
                return False
        elif key == "instance":
            if d["instance"] != val:
                return False
        elif key == "private":
            if d["private"] != val:
                return False
        elif key == "public":
            if (not d["private"]) != val:
                return False
        elif key == "noncomputable":
            if d["noncomputable"] != val:
                return False
        elif key == "concl_in":
            if d["concl"] not in set(val):
                return False
        elif key == "concl_eq_type_in":
            if d["concl_eq_type"] not in set(val):
                return False
        elif key == "type_consts_any":
            tc = set(d["type_consts"])
            if not any(c in tc or any(t.startswith(c) for t in tc) for c in val):
                return False
        elif key == "value_watched_any":
            vw = d["value_watched"]
            if not any(any(v.startswith(c) for v in vw) for c in val):
                return False
        elif key == "binder":
            # val: {"bi": [...], "class_in": [...], "class_any": true, "head_in": [...], "prop": bool, "min": n}
            cnt = 0
            for b in d["binders"]:
                ok = True
                if "bi" in val and b["bi"] not in val["bi"]:
                    ok = False
                if "class_in" in val and (b["class"] or "") not in val["class_in"]:
                    ok = False
                if "class_any" in val and bool(b["class"]) != val["class_any"]:
                    ok = False
                if "head_in" in val and b["head"] not in val["head_in"]:
                    ok = False
                if "prop" in val and b["prop"] != val["prop"]:
                    ok = False
                cnt += ok
            if cnt < val.get("min", 1):
                return False
        elif key == "docstring":
            if raw is None or bool(re.match(r"\s*/--", raw)) != val:
                return False
        elif key == "statement_regex":
            if src is None or not re.search(val, statement_part(src)):
                return False
        elif key == "name_regex":
            if not re.search(val, d["name"]):
                return False
        elif key in ("is_prop", "prop_valued", "eq_category"):
            # fields added to ExportDecls.lean: the type is a proposition (C432); the
            # statement's conclusion is `Prop` (C329); an equality between objects of a category (C539)
            if d.get(key) != val:
                return False
        elif key == "binder_heads_all_any":
            # (C543) the type of some binder anywhere in the statement has one of these heads
            if not set(val) & set(d.get("binder_heads_all", [])):
                return False
        elif key == "adjacent_comment":
            # (C405) a comment right above the declaration or on its first line
            if adjacent_comment is None or adjacent_comment != val:
                return False
        elif key == "untyped_signature":
            # (C660) no result type written after the binders
            if src is None or untyped_signature(src) != val:
                return False
        elif key == "module_regex":
            if not re.search(val, d["module"]):
                return False
        elif key == "header_regex":
            # regex on the declaration's own source text (attributes, keyword, statement)
            if src is None or not re.search(val, src, re.S):
                return False
        else:
            raise ValueError(f"unknown decl filter {key}")
    return True


# ---------------------------------------------------------------- programs


def tokens_regex(tokens):
    alts = "|".join(re.escape(t) for t in sorted(tokens, key=len, reverse=True))
    # Lean identifiers may contain letters, digits, _, ', ? and !, and dots join namespaces
    return re.compile(r"(?<![\w.'?!])(?:" + alts + r")(?![\w'?!])")


ATTR_BLOCK = re.compile(r"@\[([^\]]*)\]|\battribute\s*\[([^\]]*)\]")


def run_program(spec, files, sources, idx, root):
    """Return a set of locations: (file, line, col) or (file,)."""
    prog, p = spec["program"], spec.get("params", {})
    locs = set()
    if prog in ("token", "regex", "attribute", "comment", "line"):
        if prog == "token":
            rx = tokens_regex(p["tokens"])
        elif prog in ("regex", "comment", "line"):
            rx = re.compile(p["regex"], re.M) if p.get("regex") else None
        elif prog == "attribute":
            names = set(p["names"])
        path_rx = re.compile(p["path_regex"]) if p.get("path_regex") else None
        # `skip_if_file_matches` (C743): skip a file whose code (comments blanked) matches this
        # regex, e.g. a file that begins with `prelude`; the matches in other files keep their own places
        skip_rx = re.compile(p["skip_if_file_matches"], re.M) if p.get("skip_if_file_matches") else None
        for f in files:
            if path_rx and not path_rx.search(f):
                continue
            s = sources[f]
            if skip_rx and skip_rx.search(s.code):
                continue
            if prog == "attribute":
                for m in ATTR_BLOCK.finditer(s.code):
                    body = m.group(1) if m.group(1) is not None else m.group(2)
                    off = m.start(1) if m.group(1) is not None else m.start(2)
                    for am in re.finditer(r"[^,]+", body):
                        words = re.findall(r"[\w.?!']+", am.group(0))
                        # skip leading `local` / `scoped`, ignore `-simp` (attribute removal)
                        words = [w for w in words if w not in ("local", "scoped")]
                        if words and words[0] in names and not am.group(0).strip().startswith("-"):
                            locs.add((f,) + s.pos(off + am.start()))
            elif prog == "line":
                for i, ln in enumerate(s.text.split("\n"), 1):
                    if rx is None:
                        locs.add((f, i, 0))
                        continue
                    for m in rx.finditer(ln):
                        # `skip_comments` (C424): the line program reads the raw text (it needs string
                        # contents), so skip a match that starts inside a comment (blank in the code)
                        if p.get("skip_comments") and m.end() > m.start() and \
                                not s.code[s.line_starts[i - 1] + m.start()].strip():
                            continue
                        locs.add((f, i, 0))
                        break
            else:
                hay = s.comments if prog == "comment" else s.code
                for m in rx.finditer(hay):
                    # `blank_in_text` (C68): keep a match only if the file's own text there is
                    # blank too. Code blanks comments (and string contents) to spaces, so a line that is
                    # blank in code may hold a comment; this tells a truly blank line from a comment line.
                    if p.get("blank_in_text") and s.text[m.start():m.end()].strip():
                        continue
                    # `report_group` (C385, C726): report where this group of the match starts (the
                    # offending part), not where the match starts (context the pattern had to read first)
                    if p.get("report_group"):
                        locs.add((f,) + s.pos(m.start(p["report_group"])))
                        continue
                    # report the first non-blank character, not leading whitespace a pattern like ^\s* consumed
                    g = m.group(0)
                    locs.add((f,) + s.pos(m.start() + (len(g) - len(g.lstrip()) if g.strip() else 0)))
    elif prog == "decl":
        fset = set(files)
        # `nested: true` (C347): also the declarations nested inside a written one
        # (structure fields, ...), each at its own position
        items = list(idx.written.items())
        if p.get("nested"):
            items += list(getattr(idx.written, "nested", {}).items())
        for k, ds in items:
            if k[0] not in fset:
                continue
            src = raw = adj = None
            flt = p.get("filter", {})
            if {"header_regex", "statement_regex", "docstring", "untyped_signature"} & set(flt):
                s = sources[k[0]]
                a, b = s.line_starts[k[1] - 1] + k[2], s.line_starts[k[3] - 1] + k[4]
                src, raw = s.code[a:b], s.text[a:b]
            if "adjacent_comment" in flt:
                s = sources[k[0]]
                ls = s.line_starts + [len(s.comments)]
                adj = any(0 < ln < len(ls) and s.comments[ls[ln - 1]:ls[ln]].strip() for ln in (k[1] - 1, k[1]))
            if decl_match(ds, flt, src, raw, adj):
                locs.add(k[:3])
    elif prog == "file":
        rx = re.compile(p["regex"], re.M) if p.get("regex") else None
        path_rx = re.compile(p["path_regex"]) if p.get("path_regex") else None
        for f in files:
            if path_rx and not path_rx.search(f):
                continue
            if rx and not rx.search(sources[f].code):
                continue
            locs.add((f,))
    elif prog == "file_with_dir":
        for f in files:
            if os.path.isdir(os.path.join(root, f[:-len(".lean")])):
                locs.add((f,))
    elif prog == "repo_text":
        # every regex match in non-.lean repository files (scripts, CI, docs), one location per match
        rx = re.compile(p["regex"], re.M) if p.get("regex") else None
        for g in p["paths"]:
            base = os.path.join(root, g)
            cand = [base] if os.path.isfile(base) else [
                os.path.join(d, fn) for d, _, fns in os.walk(base) for fn in fns] if os.path.isdir(base) else []
            for fp in cand:
                rel = os.path.relpath(fp, root).replace("\\", "/")
                try:
                    txt = open(fp, encoding="utf-8").read()
                except (UnicodeDecodeError, OSError):
                    continue
                if rx is None:
                    locs.add((rel,))
                    continue
                starts = [0] + [m.end() for m in re.finditer("\n", txt)]
                for m in rx.finditer(txt):
                    ln = bisect_right(starts, m.start())
                    locs.add((rel, ln, m.start() - starts[ln - 1]))
    elif prog == "linter_exceptions":
        # declarations listed as exceptions of a Mathlib CI linter (= its current violations in S)
        if p["linter"] == "primeDecls":
            names = {ln.strip() for ln in open(os.path.join(root, "scripts", "nolints_prime_decls.txt"),
                                               encoding="utf-8") if ln.strip() and not ln.startswith("--")}
        else:
            names = {n for lin, n in json.load(open(os.path.join(root, "scripts", "nolints.json"), encoding="utf-8"))
                     if lin == p["linter"]}
        fset = set(files)
        for k, ds in idx.written.items():
            if k[0] in fset and any(d["name"] in names or d["name"].split(".0.", 1)[-1] in names for d in ds):
                locs.add(k[:3])
    elif prog == "check":
        # custom checks for conventions the generic programs cannot express (checks.py)
        from checks import CHECKS
        locs = CHECKS[p["name"]](files, sources, idx, root, p, run_program)
    elif prog == "union":
        for sub in p["parts"]:
            locs |= run_program(sub, files, sources, idx, root)
    else:
        raise ValueError(f"unknown program {prog}")
    return locs


def counts(locs, idx):
    code = [l for l in locs if len(l) == 3]
    filel = {l[0] for l in locs if len(l) == 1}
    decls = {idx.enclosing(*l) for l in code} - {None}
    return {
        "positions": len(code),
        "declarations": len(decls),
        "positions_outside_declarations": sum(1 for l in code if idx.enclosing(*l) is None),
        "files": len({l[0] for l in code} | filel),
        "file_level": len(filel),
    }


def set_relation(a, b):
    """Relation between Set 1 (a) and Set 2 (b) as sets of locations."""
    if {len(x) for x in a} and {len(x) for x in b} and not ({len(x) for x in a} & {len(x) for x in b}):
        rel = "different units"
    elif a == b:
        rel = "equal"
    elif b <= a:
        rel = "Set 2 ⊆ Set 1"
    elif a <= b:
        rel = "Set 1 ⊆ Set 2"
    elif not (a & b):
        rel = "disjoint"
    else:
        rel = "overlapping"
    return {"relation": rel, "intersection": len(a & b), "set1_only": len(a - b), "set2_only": len(b - a)}


_W = {}


def _worker(root, decls_path, inq, outq, decl_dir=None):
    idx = DeclIndex(load_decls(decls_path))
    files = sorted(f.replace("\\", "/") for f in lean_files(root, ("Mathlib",)))
    test_files = sorted(f.replace("\\", "/") for f in lean_files(root, ("MathlibTest",)))
    sources = {f: Source(root, f) for f in files + test_files}
    outq.put(("ready", None, None, (len(idx.written), len(files))))
    while True:
        job = inq.get()
        if job is None:
            return
        cid, which, spec, save = job
        outq.put(("start", cid, which, None))
        try:
            fs = test_files if spec.get("scope") == "MathlibTest" else files
            locs = run_program(spec, fs, sources, idx, root)
            res = counts(locs, idx)
            if save:  # keep the flagged locations so two programs of one convention can be compared
                with open(save, "wb") as fh:
                    pickle.dump(locs, fh)
            if decl_dir:  # declaration-level set (positions -> enclosing declaration; files kept)
                with open(os.path.join(decl_dir, f"{cid}_{which}.pkl"), "wb") as fh:
                    pickle.dump({(("decl",) + idx.enclosing(*l)[:3]) if len(l) == 3 and idx.enclosing(*l) else
                                 (("outside",) + l if len(l) == 3 else l) for l in locs}, fh)
            if "approx" in spec:
                res["approx"] = spec["approx"]
        except Exception as e:  # report and continue
            res = {"unsupported": f"program error: {type(e).__name__}: {e}"}
        outq.put(("done", cid, which, res))


def main(root, decls_path, mapping_path, out_path, workers=4, timeout=180):
    import multiprocessing as mp
    import time
    mapping = json.load(open(mapping_path, encoding="utf-8"))
    results = {cid: {} for cid in mapping}
    tag = os.path.splitext(os.path.basename(out_path))[0]
    locs_dir = os.path.join(os.path.dirname(os.path.abspath(out_path)), "locs_" + tag)
    decl_dir = os.path.join(os.path.dirname(os.path.abspath(out_path)), "declsets_" + tag)
    os.makedirs(decl_dir, exist_ok=True)
    jobs = []
    for cid, sets in mapping.items():
        for which, spec in sets.items():
            if "program" not in spec:
                results[cid][which] = {k: spec[k] for k in ("unsupported", "replay") if k in spec}
            else:
                save = None
                if len([s for s in sets.values() if "program" in s]) == 2:
                    os.makedirs(locs_dir, exist_ok=True)
                    save = os.path.join(locs_dir, f"{cid}_{which}.pkl")
                jobs.append((cid, which, spec, save))
    outq = mp.Queue()
    procs = {}

    def spawn(k):
        q = mp.Queue()
        pr = mp.Process(target=_worker, args=(root, decls_path, q, outq, decl_dir), daemon=True)
        pr.start()
        procs[k] = {"p": pr, "q": q, "job": None, "t": None, "ready": False}

    for k in range(int(workers)):
        spawn(k)
    pending, meta, finished = list(jobs), None, 0
    owner = {}
    while finished < len(jobs):
        # hand out jobs
        for k, w in procs.items():
            if w["ready"] and w["job"] is None and pending:
                job = pending.pop(0)
                w["job"], w["t"] = job, time.time()
                owner[(job[0], job[1])] = k
                w["q"].put(job)
        try:
            kind, cid, which, payload = outq.get(timeout=5)
        except Exception:
            kind = None
        if kind == "ready":
            for k, w in procs.items():
                if not w["ready"] and w["p"].is_alive():
                    w["ready"] = True
                    break
            meta = payload
        elif kind == "done":
            k = owner.pop((cid, which), None)
            if k is not None:
                procs[k]["job"] = None
            results[cid][which] = payload
            finished += 1
            print(cid, which, payload, flush=True)
        for k, w in list(procs.items()):
            if w["job"] is not None and time.time() - w["t"] > float(timeout):
                cid, which, _, _ = w["job"]
                w["p"].kill()
                results[cid][which] = {"unsupported": f"timed out after {timeout} s (program too slow)"}
                owner.pop((cid, which), None)
                finished += 1
                print(cid, which, "TIMEOUT", flush=True)
                spawn(k)
    for w in procs.values():
        w["q"].put(None)
    # Set 1 vs Set 2: the relation between the two flagged-location sets on S, compared as positions and as
    # declarations (positions mapped to their enclosing declaration; file locations kept as files)
    idx = DeclIndex(load_decls(decls_path))

    def as_decls(locs):
        return {(("decl",) + idx.enclosing(*l)[:3]) if len(l) == 3 and idx.enclosing(*l) else l for l in locs}

    for cid, sets in results.items():
        for w1, w2 in (("primary", "second"), ("A", "B")):
            p1, p2 = (os.path.join(locs_dir, f"{cid}_{w}.pkl") for w in (w1, w2))
            if os.path.exists(p1) and os.path.exists(p2) and "positions" in sets.get(w1, {})                     and "positions" in sets.get(w2, {}):
                a, b = (pickle.load(open(x, "rb")) for x in (p1, p2))
                sfx = "" if w1 == "primary" else "_AB"
                sets["relation" + sfx] = set_relation(a, b)
                sets["relation_decl" + sfx] = set_relation(as_decls(a), as_decls(b))
    json.dump({"written_declarations": meta[0], "files": meta[1], "results": results},
              open(out_path, "w", encoding="utf-8"), indent=1)


if __name__ == "__main__":
    main(*sys.argv[1:])
