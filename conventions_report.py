#!/usr/bin/env python3
"""Write conventions.md for one Lean Review report folder, organised by the study's bins, and
results.json with the same results for programs to read. When the report has a correctness
check (logs/correctness.json: reports made from 2026-12-03 until 2026-12-18, when the check
stopped being run), both also show it, in a section of its own at the top; it is not counted in
any convention number.

"Came up" (results.json `came_up`, and three Summary columns): whether the file contains what a
convention is about, from the programs only (no AI): yes if it is violated, any of its programs
flagged a place, or its search matched; no if its search ran and matched nothing; unknown
otherwise. Its search is its trigger (triggers.json; program_checks.py "trigger_lines"), or else
its plain A search ("a_pattern_lines"). See came_up().

Inputs in the report folder:
  program_checks.json  every program result by bin (program_checks.py)
  trial_edits.json     trial edits (trial_edits.py); read here only for the bin-1
                       conventions C300, C173, C204, C568; the other trial-edit results are
                       already inside program_checks.json
  ai_tasks.json        exactly what the AI was asked (ai_tasks.py)
  reviewed.txt         repo, file, commit, seconds per step (review_file.py)
  logs/correctness.json  the correctness call's answer; only reports made from 2026-12-03 until
                       2026-12-18 have it (the check is no longer run)
  logs/conventions.json  the AI's answer (ai_review.py; older reports made with TauCeti's
                       engine have it at logs/0/1/conventions.json); each
                       finding's evidence starts "C<id>; part <n>; lines <l1>, <l2>, ..."
                       (rubrics/conventions.md)

What each bin's table shows (the bin definitions themselves are quoted in the report's header
from the convention study's rubric):
  (1) the program result only (a trial edit for C300/C173/C204/C568).
  (A) A passes: satisfied (the rubric: "satisfied or not applicable"; the programs cannot tell
      the two apart, so "satisfied" is used and the header says so).
      A flags: the lines the AI confirmed among them.
  (B) B's flags, plus the lines the AI reported elsewhere in the file.
  (C) B's flags, plus the lines the AI confirmed among A's flags minus B's. A "location" in the
      rubric is a line: A's other flags on a line B confirmed are
      not sent to the AI, since that line is already violated.
Bin C lines that B flagged but A did not are counted (trusting B) and listed under "programs
disagree", since one of the two programs must be wrong there.
What is not counted (listed at the end of the report): AI findings not in the
required format or naming no line; in part 1, lines the AI named that are not among the lines it
was asked to judge; findings about conventions the AI was not asked about. Conventions marked
"not applicable" by ai_tasks.py are listed under the summary, and so are the "after the renaming"
ones (file paths and names) with their programs' results.
No usable AI answer (the call failed, or no verdict after the marker): every convention sent to
the AI is "AI did not make a judgement", never "satisfied"; a convention whose B program already
confirmed lines stays violated (the program proved those lines). The answer read is the one
ai_review.py already checked and saved (`verdict_obj`), so the two scripts cannot disagree on it.

results.json holds the same results as conventions.md, computed in the same pass, with nothing
new decided: one entry per convention (satisfied ones too, which the md counts but does not
list), every line in full (the md cuts a list at 40), line 0 meaning the file as a whole. Its
"summary" numbers are the md's Summary table. Layout: RESULTS_LAYOUT below.

Usage: python conventions_report.py <report dir>
"""
import json
import pathlib
import re
import sys

# the line list ends at the first thing that is not a number or a range like 49-52, so a number
# in the reason ("lines 120, 245 - 2 unused hypotheses") is not read as a line
RX_EVID = re.compile(r"^\s*(C\d+)\s*;\s*part\s*(\d)\s*;\s*lines?\s*"
                     r"(\d+(?:[\-–]\d+)?(?:\s*,\s*\d+(?:[\-–]\d+)?)*)?", re.I)


def ai_verdict(log):
    """The verdict object after the marker: the last JSON object in Claude's answer."""
    text = json.loads(log.read_text()).get("text", "")
    start = text.rfind('{"verdict"')
    if start < 0:
        return None
    try:
        return json.JSONDecoder().raw_decode(text[start:])[0]
    except ValueError:
        return None


def parse_lines(s):
    out = set()
    for part in re.split(r"[,\s]+", s.strip()):
        m = re.fullmatch(r"(\d+)[\-–](\d+)", part)
        if m:
            out |= set(range(int(m.group(1)), int(m.group(2)) + 1))
        elif part.isdigit():
            out.add(int(part))
    return out


def ai_findings(report):
    """{convention id: {"part": n, "lines": set, "issue": str}} and the unparsed findings."""
    log = report / "logs" / "conventions.json"
    if log.exists():
        saved = json.loads(log.read_text())
        # the verdict ai_review.py already found and checked (any JSON layout); older logs without
        # it are read as before
        v = saved["verdict_obj"] if "verdict_obj" in saved else ai_verdict(log)
    else:                  # older reports, made with TauCeti's engine
        log = report / "logs" / "0" / "1" / "conventions.json"
        v = ai_verdict(log) if log.exists() else None
    found, unparsed = {}, []
    for f in (v or {}).get("findings", []):
        m = RX_EVID.match(f.get("evidence", ""))
        if not m:
            unparsed.append(f)
            continue
        lines = parse_lines(m.group(3) or "")
        if not lines:      # "lines" with no number after it: not counted, but listed (finding 7)
            unparsed.append(f)
            continue
        e = found.setdefault(m.group(1), {"part": int(m.group(2)), "lines": set(), "issue": ""})
        e["lines"] |= lines
        e["issue"] = (e["issue"] + " " + f.get("issue", "")).strip()
    return v, found, unparsed


BIN_NAME = {1: "1", 2: "A", 3: "B", 4: "C"}
RESULTS_LAYOUT = """results.json, version 4 (version 3 had no file and flags; version 2 no came_up;
version 1 no correctness)
  reviewed     the "key: value" lines of reviewed.txt (repo, file, commit: the reviewed repo's,
               lean review commit: the version of Lean Review that ran, model, ...)
  seconds      seconds per step, from reviewed.txt
  file         the reviewed file (file_info.json, written by review_file.py; null in older
               reports): lines, code_lines (lines that are not blank and not only comment;
               docstrings count as comment), declarations (null if Lean's declaration export
               did not run: else total and by_kind, the file's own declarations, not the ones
               Lean generates; an instance is counted as "instance"), sha256 (a fingerprint of
               the file's exact contents), lean_version (the reviewed repo's lean-toolchain),
               mathlib_commit (the Mathlib commit in its lake-manifest.json); null when not found
  summary      per bin "1", "A", "B", "C": conventions, violated, not_checked, no_judgement,
               came_up {yes, no, unknown} (the md's Summary table; no_judgement is null for bin 1),
               flags: the conventions' line counts below added up over the bin (counted ones
               only): flagged, b_confirmed, ai_shown, ai_confirmed, ai_rejected,
               ai_found_outside_flags (bin 1: flagged only, the rest null; the ai_ ones are null
               when there is no usable AI answer). In bins A-C flagged = b_confirmed + ai_shown
               and ai_shown = ai_confirmed + ai_rejected
  ai           verdict and summary (both null with no usable AI answer), part1 and part2 (how
               many conventions the AI was asked to judge at flagged lines / to review), never_shown
  correctness  the correctness check (TauCeti's correctness rubric, its own AI call; null if the
               report has none, as in every report made since 2026-12-18): verdict ("approve", "request_changes" or "block"; null with no
               usable answer), summary, findings (as the AI gave them: file, line, issue, fix,
               evidence; line 0 means the file as a whole), call (as ai_call, from
               logs/correctness.json). Not counted in summary or conventions.
  ai_call      the conventions AI call, from logs/conventions.json (null if there is none): model, attempts,
               cost_usd and secs (all attempts together), tokens (all attempts together: input,
               cache_creation_input, cache_read_input, output, thinking; thinking is part of
               output), tools_used (how many searches the AI ran), attempt_details (each
               attempt as ai_review.py saved it, token counts in full)
  conventions  one entry per convention:
                 id, bin ("1", "A", "B", "C"), title,
                 result: "violated", "satisfied", "not checked", "AI did not make a judgement",
                         "not applicable" or "after the renaming" (the last three not counted),
                 how: the md's "Method" (bin 1) or "How decided" (A, B, C),
                 lines: the violating lines (bin 1: the program's flags; A-C: program_lines
                        and ai_lines together),
                 program_lines: lines a B program confirmed (bins B and C),
                 ai_lines: lines the AI confirmed, or null if the AI was not asked,
                 ai_part: 1 or 2 if the AI was asked, else null,
                 note: the reason given for not checked / not applicable / after the renaming,
                 came_up: "yes", "no" or "unknown" (null when not counted; see came_up()),
                 came_up_lines: the lines its search matched (trigger, else plain A search; else []),
                 flagged_lines: every line a program flagged (bin 1: its program; A-C: the A and
                        B programs together; [] when not counted),
                 ai_shown_lines: the flagged lines the AI was asked to judge (part 1: A's flags,
                        minus B's in bin C), [] otherwise,
                 ai_rejected_lines: ai_shown_lines the AI did not name as violations (null with
                        no usable AI answer); the AI says nothing about a false flag, so these
                        are read from its silence,
                 ai_found_outside_flags: lines the AI named that no program flagged (part 2;
                        null if the AI was not asked or gave no usable answer)
  programs_disagree  bin C lines B flagged and A did not: [{id, lines}]
  ai_outside_lines   part 1 lines the AI named outside its list (not counted): [{id, lines}]
  ai_unparsed        AI findings not in the required format (not counted): the findings as given
  ai_not_asked       conventions the AI reported without being asked (ignored): [id]"""


def reviewed_fields(meta):
    """reviewed.txt as ({key: value}, {step: seconds})."""
    fields, secs = {}, {}
    for ln in meta.splitlines():
        m = re.fullmatch(r"  (.+): ([\d.]+)", ln)
        if m:
            secs[m.group(1)] = float(m.group(2))
            continue
        m = re.fullmatch(r"([^\s:][^:]*): (.*)", ln)
        if m and not ln.startswith("seconds per step"):
            fields[m.group(1)] = m.group(2)
    return fields, secs


def ai_call(report, rubric="conventions"):
    """Model, cost, time and tokens of an AI call (logs/<rubric>.json), or None."""
    log = report / "logs" / f"{rubric}.json"
    if not log.exists():
        return None
    saved = json.loads(log.read_text())
    att = saved.get("attempts") or []
    tok = {"input": 0, "cache_creation_input": 0, "cache_read_input": 0, "output": 0, "thinking": 0}
    for a in att:
        u = a.get("usage") or {}
        for k in ("input", "cache_creation_input", "cache_read_input", "output"):
            tok[k] += u.get(k + "_tokens") or 0
        tok["thinking"] += (u.get("output_tokens_details") or {}).get("thinking_tokens") or 0
    return {"model": saved.get("model"), "attempts": len(att), "cost_usd": saved.get("cost_usd"),
            "secs": round(sum(a.get("secs") or 0 for a in att), 1) if att else saved.get("secs"),
            "tokens": tok if att else None, "tools_used": len(saved.get("tools_used") or []),
            "attempt_details": att}


def correctness(report):
    """The correctness check's verdict, summary, findings and call (logs/correctness.json), or
    None. The verdict is the one ai_review.py already checked and saved (`verdict_obj`)."""
    log = report / "logs" / "correctness.json"
    if not log.exists():
        return None
    v = json.loads(log.read_text()).get("verdict_obj")
    return {"verdict": v.get("verdict") if v else None, "summary": v.get("summary", "") if v else None,
            "findings": (v.get("findings") or []) if v else [], "call": ai_call(report, "correctness")}


def correctness_md(cr):
    """The correctness section of conventions.md."""
    out = ["## Correctness (TauCeti's correctness rubric)", "",
           "One AI call of its own, run before the convention checks, with TauCeti's correctness "
           "rubric edited for one file (rubrics/correctness.md): does each statement and "
           "definition mean what it should. Not counted in any convention number below.", ""]
    if cr["verdict"] is None:
        return out + ["**AI did not make a judgement**: no usable answer (the call failed, or no "
                      "verdict after the marker; see logs/correctness.json).", ""]
    out += [f"Verdict: `{cr['verdict']}`. {cell(cr['summary'])}", ""]
    def line(f):           # the AI may give the line as a number or as text; 0 = the whole file
        try:
            return int(f.get("line") or 0)
        except (TypeError, ValueError):
            return 0
    for f in sorted(cr["findings"], key=line):
        where = "file" if line(f) == 0 else f"line {line(f)}"
        out.append(f"- **{where}**: {cell(f.get('issue', ''))} Fix: {cell(f.get('fix', ''))} "
                   f"Evidence: {cell(f.get('evidence', ''))}")
    return out + ([""] if cr["findings"] else ["No findings.", ""])


def came_up(result, pattern, flagged):
    """Whether the file contains what a convention is about, from the programs only:
    (value, lines). `result` is the convention's result here, `pattern` the lines its search
    matched (its trigger, else its plain A search; None if it has neither or it did not run), `flagged` whether any of its
    programs flagged a place. Yes: violated, flagged, or the search matched. No: the search ran
    and matched nothing. Unknown: anything else (a pass of any other program proves nothing).
    Not counted (not applicable, after the renaming, not checked): (None, [])."""
    if result not in ("violated", "satisfied", "AI did not make a judgement"):
        return None, []
    lines = sorted(pattern or [])
    if result == "violated" or flagged or lines:
        return "yes", lines
    return ("no" if pattern is not None else "unknown"), []


def entry(cid, b, title, result, how="", lines=(), program_lines=(), ai_lines=None, ai_part=None,
          note="", flagged=(), shown=(), rejected=None, outside=None):
    return {"id": cid, "bin": BIN_NAME[b], "title": title, "result": result, "how": how,
            "lines": sorted(lines), "program_lines": sorted(program_lines),
            "ai_lines": None if ai_lines is None else sorted(ai_lines), "ai_part": ai_part,
            "note": note, "flagged_lines": sorted(flagged), "ai_shown_lines": sorted(shown),
            "ai_rejected_lines": None if rejected is None else sorted(rejected),
            "ai_found_outside_flags": None if outside is None else sorted(outside)}


FLAG_KEYS = ("flagged", "b_confirmed", "ai_shown", "ai_confirmed", "ai_rejected",
             "ai_found_outside_flags")


def flag_counts(entries, b, ai_answered):
    """A bin's flags line counts (results.json summary "flags"), from its counted entries."""
    es = [e for e in entries if e["bin"] == b and e["result"] in (
        "violated", "satisfied", "AI did not make a judgement")]
    out = {"flagged": sum(len(e["flagged_lines"]) for e in es)}
    if b == "1":
        return {**out, **{k: None for k in FLAG_KEYS[1:]}}
    out["b_confirmed"] = sum(len(e["program_lines"]) for e in es)
    out["ai_shown"] = sum(len(e["ai_shown_lines"]) for e in es)
    if not ai_answered:
        return {**out, "ai_confirmed": None, "ai_rejected": None, "ai_found_outside_flags": None}
    out["ai_rejected"] = sum(len(e["ai_rejected_lines"] or ()) for e in es)
    out["ai_confirmed"] = out["ai_shown"] - out["ai_rejected"]
    out["ai_found_outside_flags"] = sum(len(e["ai_found_outside_flags"] or ()) for e in es)
    return {k: out[k] for k in FLAG_KEYS}


def cell(s):
    return str(s).replace("|", "\\|").replace("\n", " ")


def fmt(lines):
    ls = sorted(lines)
    if not ls:
        return "—"
    s = ", ".join("file" if l == 0 else str(l) for l in ls[:40])
    return s + (f", … ({len(ls)} total)" if len(ls) > 40 else "")


def main(report):
    report = pathlib.Path(report)
    pc = json.loads((report / "program_checks.json").read_text())["conventions"]
    tr = json.loads((report / "trial_edits.json").read_text()) if (report / "trial_edits.json").exists() else {}
    tasks = json.loads((report / "ai_tasks.json").read_text()) if (report / "ai_tasks.json").exists() else {}
    asked1 = {t["id"]: t for t in tasks.get("part1", [])}
    asked2 = {t["id"]: t for t in tasks.get("part2", [])}
    v, ai, unparsed = ai_findings(report)
    meta = (report / "reviewed.txt").read_text() if (report / "reviewed.txt").exists() else ""

    rows = {1: [], 2: [], 3: [], 4: []}
    violated = {1: 0, 2: 0, 3: 0, 4: 0}
    not_checked = []
    not_applicable = []      # ai_tasks.py: needs the previous version; neither satisfied nor violated
    after_renaming = []      # ai_tasks.AFTER_RENAMING: file paths and names, listed, not counted
    no_result = {2: [], 3: [], 4: []}   # bins A-C: a program that crashed / was not run / timed out
    NO_AI = "AI did not make a judgement"
    no_judgement = {2: 0, 3: 0, 4: 0}   # sent to the AI, but no usable AI answer
    off_list = []      # part 1: lines the AI named outside the listed candidates (finding 7)
    clash = []         # bin C: lines B flagged that A did not (a bug in A or B; still counted)
    entries = []       # results.json: one per convention, the same results as the md
    for cid, c in pc.items():
        b, s = c["bin"], c["sides"]
        t = cell(c["title"])
        why = tasks.get("no_ai", {}).get(cid, "")
        if why.startswith("not applicable"):
            not_applicable.append((cid, b, c["title"], why))
            entries.append(entry(cid, b, c["title"], "not applicable", note=why))
            continue
        if why.startswith("after the renaming"):
            # file paths and names: program results listed, not counted
            res = [f"{k} " + (f"flags {fmt({f['line'] for f in x['flagged']})}"
                              if x["status"] == "flags" else "passes" if x["status"] == "pass"
                              else f"{x['status']}" + (f": {x.get('reason', '')}" if x.get("reason") else ""))
                   for k, x in s.items()]
            after_renaming.append((cid, b, c["title"], "; ".join(res)))
            entries.append(entry(cid, b, c["title"], "after the renaming", note="; ".join(res)))
            continue
        if b == 1:
            full = s["full"]
            # reports from before program_checks.py filled bin 1's trial slots read trial_edits.json
            if full["status"] == "unsupported" and cid in tr.get("conventions", {}) \
                    and tr.get("baseline_ok"):
                fl = tr["conventions"][cid]["flagged"]
                method, res, where = "trial edit", ("**violated**" if fl else "satisfied"), fmt({f["line"] for f in fl})
                flagged = {f["line"] for f in fl}
            elif full["status"] in ("pass", "flags"):
                method = full["method"]
                res = "**violated**" if full["status"] == "flags" else "satisfied"
                where = fmt({f["line"] for f in full["flagged"]})
                flagged = {f["line"] for f in full["flagged"]}
            else:
                # no program (unsupported), or the program crashed / was not run / timed out here
                why = full.get("reason", "")
                not_checked.append((cid, c["title"], why if full["status"] == "unsupported"
                                    else f"{full['status']}: {why}".rstrip(": ")))
                entries.append(entry(cid, b, c["title"], "not checked", note=not_checked[-1][2]))
                continue
            violated[1] += res == "**violated**"
            rows[1].append(f"| {cid} | {t} | {method} | {res} | {where} |")
            entries.append(entry(cid, b, c["title"], res.strip("*"), how=method, lines=flagged,
                                 flagged=flagged))
            continue
        conf = {f["line"] for f in s["B"]["flagged"]} if "B" in s and s["B"]["status"] == "flags" else set()
        A = s.get("A")
        if b == 4 and conf and A and A["status"] in ("pass", "flags"):
            # B's flags are sure violations and A flags every violation, so A should flag them
            # too; if not, one of the two programs is wrong
            missed = conf - {f["line"] for f in A["flagged"]}
            if missed:
                clash.append((cid, c["title"], missed))
        got = ai.get(cid, {"lines": set()})
        # every line the A and B programs flagged, and the ones the AI was asked to judge
        flagged = conf | ({f["line"] for f in A["flagged"]}
                          if A and A["status"] == "flags" else set())
        cand = set()
        if cid in asked1:
            cand = set(asked1[cid]["candidates"])
            yes = got["lines"] & cand
            # a whole-file candidate (line 0): lines the AI names outside the listed ones can only
            # be about the file as a whole, so they confirm it
            if 0 in cand and got["lines"] - cand:
                yes |= {0}
            elif got["lines"] - cand:      # not counted (the AI judges only listed lines): listed
                off_list.append((cid, c["title"], got["lines"] - cand))
            path = f"A flagged {len(cand)} lines → " + (f"AI confirmed {len(yes)}" if v is not None
                                                          else "sent to the AI")
            final = conf | yes
        elif cid in asked2:
            yes = got["lines"] - conf
            src = ("B confirmed + AI reviewed the rest" if b == 3 else "no A program → AI reviewed whole file") \
                if v is not None else ("B confirmed + rest sent to the AI" if b == 3
                                       else "no A program → whole file sent to the AI")
            path = src
            final = conf | yes
        else:  # A passed (after removing B's locations): satisfied, no AI
            path = "A passes → satisfied" if not conf else "B confirmed; A passes on the rest"
            final = conf
        new = [k for k, x in s.items() if x.get("new")]
        if new:  # slot the study marked [elaboration], filled by a Lean linter (not from the study)
            how = {x.get("method", "") for k, x in s.items() if x.get("new")}
            path += f" [{'/'.join(new)} by {' / '.join(sorted(how))}: new, not from the study]"
        # a program that crashed, was not run or timed out on this file: named, treated as no program
        broken = [f"{k} {x['status']}" for k, x in s.items()
                  if x.get("status") in ("error", "not run", "timed out")]
        if broken:
            path += f" [{', '.join(broken)}: treated as no program]"
            no_result[b] += [(cid, c["title"], k, x["status"], x.get("reason", ""))
                             for k, x in s.items() if x.get("status") in ("error", "not run", "timed out")]
        res = "**violated**" if final else "satisfied"
        if (cid in asked1 or cid in asked2) and v is None:
            path += f" [{NO_AI}]"
            if not final:      # nothing proved by a program: no verdict, never "satisfied"
                res = NO_AI
                no_judgement[b] += 1
        violated[b] += bool(final)
        b_txt = fmt(conf) if b in (3, 4) else "—"
        rows[b].append(f"| {cid} | {t} | {path} | {b_txt} | {fmt(yes) if (cid in asked1 or cid in asked2) else '—'} | {res} |")
        part = 1 if cid in asked1 else 2 if cid in asked2 else None
        answered = part is not None and v is not None
        entries.append(entry(cid, b, c["title"], res.strip("*"), how=path, lines=final,
                             program_lines=conf, ai_lines=yes if part else None, ai_part=part,
                             flagged=flagged, shown=cand,
                             rejected=(cand - yes if part == 1 else set()) if answered
                             else set() if part is None else None,
                             outside=yes - flagged if answered else None))

    n = {b: len(rows[b]) for b in rows}
    cu = {b: {"yes": 0, "no": 0, "unknown": 0} for b in BIN_NAME.values()}
    for e in entries:
        c = pc[e["id"]]
        e["came_up"], e["came_up_lines"] = came_up(
            e["result"], c["trigger_lines"] if "trigger_lines" in c else c.get("a_pattern_lines"),
            any(x.get("status") == "flags" for x in c["sides"].values()))
        if e["came_up"]:
            cu[e["bin"]][e["came_up"]] += 1
    cr = correctness(report)
    out = ["# Conventions report", "", "```", meta.strip(), "```", ""]
    if cr is not None:
        out += correctness_md(cr)
    out += [
           "Every convention is checked the way its bin says. The bins, quoted from the convention "
           "study's rubric:",
           "- \"**Fully mechanical:** a program exists that returns pass if and only if the "
           "convention is satisfied.\"",
           "- \"**(A):** a program flags every violation (pass ⇒ satisfied); flags may be false and "
           "an agent judges only the flagged locations.\"",
           "- \"**(B):** a program checks a specific sub-rule; every flag is a confirmed violation; "
           "an agent always reviews the rest.\"",
           "- \"**(C):** programs meeting both (A) and (B) exist; pipeline (B) → (A) → remove (B)'s "
           "locations → agent → output.\"",
           "",
           "The agent is the AI. A or C with no A program: the AI reviews the whole file.", "",
           "\"Satisfied\" after an A program passes means, in the rubric's words, \"the convention "
           "is satisfied or not applicable\" (for example C187, \"use `erw` only as a last resort\", "
           "in a file with no `erw`); a pass does not say which of the two, and neither is a "
           "violation. This is not the \"Not applicable\" list under the summary.", "",
           "## Summary", "",
           f"| Bin | Conventions | Violated | Not checked | {NO_AI} | Came up | Did not come up "
           "| Came up: unknown |", "|---|---|---|---|---|---|---|---|",
           f"| (1) fully mechanical | {n[1] + len(not_checked)} | {violated[1]} | {len(not_checked)} | — "
           f"| {cu['1']['yes']} | {cu['1']['no']} | {cu['1']['unknown']} |",
           f"| (A) | {n[2]} | {violated[2]} | 0 | {no_judgement[2]} "
           f"| {cu['A']['yes']} | {cu['A']['no']} | {cu['A']['unknown']} |",
           f"| (B) | {n[3]} | {violated[3]} | 0 | {no_judgement[3]} "
           f"| {cu['B']['yes']} | {cu['B']['no']} | {cu['B']['unknown']} |",
           f"| (C) | {n[4]} | {violated[4]} | 0 | {no_judgement[4]} "
           f"| {cu['C']['yes']} | {cu['C']['no']} | {cu['C']['unknown']} |", "",
           "Came up: the file contains what the convention is about, from the programs only (no "
           "AI). Yes: violated, a program flagged it, or its search found it (its trigger, a "
           "search for the situation it governs, or else its plain A search). Did not come up: "
           "that search found nothing. Unknown: no such search, and nothing flagged (a pass of any "
           "other program does not say). Not-checked conventions are in none of the three.", "",
           f"AI: {len(asked1)} conventions to judge at flagged lines, {len(asked2)} to review; "
           f"{len(tasks.get('no_ai', {}))} never shown to the AI.", ""]
    fc = {x: flag_counts(entries, x, v is not None) for x in BIN_NAME.values()}
    dash = lambda x: "—" if x is None else x
    out += ["Program flags and the AI, in lines (counted conventions only):", "",
            "| Bin | Flagged by a program | B confirmed | Shown to the AI | AI confirmed "
            "| AI rejected | AI found where no program flagged |", "|---|---|---|---|---|---|---|"]
    for x, name in (("1", "(1) fully mechanical"), ("A", "(A)"), ("B", "(B)"), ("C", "(C)")):
        out.append(f"| {name} | " + " | ".join(str(dash(fc[x][k])) for k in FLAG_KEYS) + " |")
    out += ["", "Flagged = B confirmed + shown to the AI. The AI names only the lines it finds "
            "violated, so \"AI rejected\" is the shown lines it did not name.", ""]
    if not_applicable:
        out += [f"Not applicable ({len(not_applicable)}, not counted above): they need the previous "
                "version of the code or a PR, and a single-file review has neither.", ""]
        out += [f"- {cid} (bin {b}) {cell(t)}: {cell(w)}" for cid, b, t, w in not_applicable] + [""]
    if after_renaming:
        out += [f"After the renaming ({len(after_renaming)}, not counted above, not given to the AI): "
                "they judge a file's path or name, which a project follows only once its files are "
                "named and placed as in Mathlib. The programs' results:", ""]
        out += [f"- {cid} (bin {b}) {cell(t)}: {cell(r)}" for cid, b, t, r in after_renaming] + [""]
    if v is not None:
        out += [f"AI verdict: `{v.get('verdict')}`. {cell(v.get('summary', ''))}", ""]
    else:
        out += [f"**{NO_AI}**: no usable AI answer (the call failed, or no verdict after the "
                "marker; see logs/conventions.json). Every convention sent to the AI is marked "
                f"\"{NO_AI}\" unless a program already confirmed it violated.", ""]

    out += ["## (1) Fully mechanical: program only", "",
            "| ID | Convention | Method | Result | Lines |", "|---|---|---|---|---|"]
    out += sorted(rows[1], key=lambda r: int(r.split("|")[1].strip()[1:])) + [""]
    out += ["Not checked (no program, or its program crashed, was not run or timed out on this "
            "file; never given to the AI):", ""]
    out += [f"- {cid} {cell(t)}: {cell(r)}" for cid, t, r in not_checked] + [""]
    heads = {2: "(A): AI judges only the A program's flagged lines",
             3: "(B): B flags confirmed; AI reviews the rest",
             4: "(C): B confirmed; AI judges A's remaining lines"}
    for b in (2, 3, 4):
        viol = [r for r in rows[b] if "**violated**" in r or r.endswith(f"| {NO_AI} |")]
        out += [f"## {heads[b]}", "",
                f"{n[b]} conventions, {violated[b]} violated"
                + (f", {no_judgement[b]} {NO_AI}" if no_judgement[b] else "")
                + ". Satisfied ones are counted above, not listed.", "",
                "| ID | Convention | How decided | Program-confirmed lines | AI-confirmed lines | Result |",
                "|---|---|---|---|---|---|"]
        out += sorted(viol, key=lambda r: int(r.split("|")[1].strip()[1:])) + [""]
        if no_result[b]:
            out += ["Programs that gave no result on this file (treated as no program, see "
                    "\"How decided\"):", ""]
            out += [f"- {cid} {cell(t)}: {k} {st}" + (f": {cell(r)}" if r else "")
                    for cid, t, k, st, r in sorted(no_result[b], key=lambda x: int(x[0][1:]))] + [""]
    if clash:
        out += ["## (C) programs disagree (counted as violated)", "",
                "B flagged these lines as sure violations, but A, which should flag every "
                "violation, did not. One of the two programs is wrong here. The lines are counted "
                "as violated, trusting B.", ""]
        out += [f"- {cid} {cell(t)}: B flagged line{'s' if len(m) > 1 else ''} {fmt(m)}, A did not"
                for cid, t, m in sorted(clash, key=lambda x: int(x[0][1:]))] + [""]
    if off_list:
        out += ["## AI lines outside the lines it was asked to judge (not counted)", "",
                "In part 1 the AI judges only the lines a program flagged. A real violation here "
                "would mean the program missed it.", ""]
        out += [f"- {cid} {cell(t)}: AI also named lines {fmt(extra)}"
                for cid, t, extra in sorted(off_list, key=lambda x: int(x[0][1:]))] + [""]
    if unparsed:
        out += ["## AI findings not in the required format or naming no line (not counted)", ""]
        out += [f"- line {f.get('line')}: {cell(f.get('issue', ''))} (evidence: {cell(f.get('evidence', '')[:120])})"
                for f in unparsed] + [""]
    stray = sorted(set(ai) - set(asked1) - set(asked2), key=lambda c: int(c[1:]))
    if stray:
        out += ["## AI reported conventions it was not asked about (ignored)", "",
                ", ".join(stray), ""]

    (report / "conventions.md").write_text("\n".join(out))

    fields, secs = reviewed_fields(meta)
    results = {
        "version": 4, "layout": RESULTS_LAYOUT.splitlines(), "reviewed": fields, "seconds": secs,
        "file": (json.loads((report / "file_info.json").read_text())
                 if (report / "file_info.json").exists() else None),
        "summary": {BIN_NAME[b]: {"conventions": n[b] + (len(not_checked) if b == 1 else 0),
                                  "violated": violated[b],
                                  "not_checked": len(not_checked) if b == 1 else 0,
                                  "no_judgement": None if b == 1 else no_judgement[b],
                                  "came_up": cu[BIN_NAME[b]],
                                  "flags": fc[BIN_NAME[b]]}
                    for b in (1, 2, 3, 4)},
        "ai": {"verdict": v.get("verdict") if v is not None else None,
               "summary": v.get("summary", "") if v is not None else None,
               "part1": len(asked1), "part2": len(asked2),
               "never_shown": len(tasks.get("no_ai", {}))},
        "correctness": cr,
        "ai_call": ai_call(report),
        "conventions": sorted(entries, key=lambda e: int(e["id"][1:])),
        "programs_disagree": [{"id": cid, "lines": sorted(m)} for cid, _, m in clash],
        "ai_outside_lines": [{"id": cid, "lines": sorted(x)} for cid, _, x in off_list],
        "ai_unparsed": unparsed,
        "ai_not_asked": stray,
    }
    (report / "results.json").write_text(json.dumps(results, indent=1, ensure_ascii=False))
    return report / "conventions.md"


if __name__ == "__main__":
    print(main(sys.argv[1]))
