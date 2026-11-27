/-
Check many edited copies of ONE Lean file in a single Lean process (Lean Review, trial edits).
Speed only: each copy gets the answer `lake env lean <copy>` gives to "is there an error?".

Run from the project root (the file's imports must be built):
  lake env lean --run TrialRunner.lean <manifest.json>
Manifest: {"file": name used in messages, "base": path of the original file, "threads": n,
           "trials": [{"i": index, "path": the copy, "start": byte offset of its first change}]}

How it works:
  1. The imports are loaded once. The original file is checked command by command, and the state
     before every command is kept (a "snapshot").
  2. A copy is identical to the original up to `start`. Lean checks a file from top to bottom, so
     everything before the edit gives the same state as in the original: the copy's check starts
     from a snapshot (two commands before the edit) instead of from the top.
  3. It stops at the first command that reports an error (the copy does not compile), or at the
     end of the file (it compiles).
An edit before the first command (the imports) is not handled here: `"fallback"` is printed and
trial_edits.py compiles that copy with `lake env lean`.

Prints one JSON object per line: {"baseline": true, "ok", "error", "ms", "commands"} first, then
for each trial {"i", "ok", "error", "ms"} or {"i", "fallback"}. `error` is the first line of the
first error message, in file order.
-/
import Lean
open Lean Elab

structure Snap where
  pos : Nat                  -- byte offset where the next command starts
  st : Frontend.State        -- parser and elaborator state before that command

structure Trial where
  i : Nat
  path : String
  start : Nat
  deriving Inhabited

/-- First line of the first error message, as `lean` prints it (`file:line:col: error: ...`). -/
def firstError? (msgs : MessageLog) : IO (Option String) := do
  for m in msgs.toList do
    if m.severity == .error then
      return some (((← m.toString).splitOn "\n").head!)
  return none

/-- Parse and check one command. Returns (stop here?, the new state, this command's first error).
The two halves of Lean's `Frontend.processCommand`, kept apart: that function hands the parser's
messages to the elaborator, which empties the message list when it starts (messages are per
command), so a parse error would be lost. Here the parser's messages are read first; on a parse
error the command is not elaborated (the copy already fails). -/
def step (ctx : Frontend.Context) (st : Frontend.State) :
    IO (Bool × Frontend.State × Option String) := do
  let scope := st.commandState.scopes.head!
  let pmctx : Parser.ParserModuleContext :=
    { env := st.commandState.env, options := scope.opts, currNamespace := scope.currNamespace,
      openDecls := scope.openDecls }
  let (cmd, ps, parseMsgs) := Parser.parseCommand ctx.inputCtx pmctx st.parserState {}
  let st := { st with cmdPos := st.parserState.pos, parserState := ps }
  if let some e ← firstError? parseMsgs then return (true, st, some e)
  let (_, st) ← ((Frontend.elabCommandAtFrontend cmd).run ctx).run st
  return (Parser.isTerminalCommand cmd, st, ← firstError? st.commandState.messages)

/-- Check the original file, keeping the state before every command.
Returns the snapshots and the first error, if any. -/
partial def baseline (ctx : Frontend.Context) (st : Frontend.State) (snaps : Array Snap) :
    IO (Array Snap × Option String) := do
  let snaps := snaps.push { pos := st.parserState.pos.byteIdx, st }
  let (done, st', err) ← step ctx st
  if done || err.isSome then return (snaps, err)
  baseline ctx st' snaps

partial def runTrial (file : String) (snaps : Array Snap) (t : Trial) : IO Json := do
  let t0 ← IO.monoMsNow
  let fallback (why : String) : Json := Json.mkObj [("i", t.i), ("fallback", why)]
  -- the edit must lie after the start of the first command (the header is not re-read here)
  let some first := snaps[0]? | return fallback "no snapshot"
  if t.start ≤ first.pos then return fallback "edit in or right after the imports"
  let ctx : Frontend.Context := { inputCtx := Parser.mkInputContext (← IO.FS.readFile t.path) file }
  -- k: the last command starting at or before the edit. Start two commands earlier: where a
  -- command ends can depend on the first token after it, which the edit may have changed.
  let mut k := 0
  for j in [0:snaps.size] do
    if let some s := snaps[j]? then
      if s.pos ≤ t.start then k := j
  let some startSnap := snaps[k - 2]? | return fallback "no snapshot"
  let rec loop (st : Frontend.State) : IO Json := do
    let (done, st', err) ← step ctx st
    if done || err.isSome then
      return Json.mkObj [("i", t.i), ("ok", err.isNone), ("error", err.getD ""),
                         ("ms", (← IO.monoMsNow) - t0)]
    loop st'
  loop startSnap.st

unsafe def main (args : List String) : IO Unit := do
  let .ok manifest := Json.parse (← IO.FS.readFile args[0]!) | throw (IO.userError "bad manifest")
  let str (j : Json) (k : String) : String := (j.getObjValAs? String k).toOption.getD ""
  let nat (j : Json) (k : String) : Nat := (j.getObjValAs? Nat k).toOption.getD 0
  let file := str manifest "file"
  let trials : Array Trial := ((manifest.getObjValAs? (Array Json) "trials").toOption.getD #[]).map
    fun j => { i := nat j "i", path := str j "path", start := nat j "start" }
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let t0 ← IO.monoMsNow
  let inputCtx := Parser.mkInputContext (← IO.FS.readFile (str manifest "base")) file
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  -- Elab.async false: each command is fully checked (and its messages known) before the next.
  -- linter.all false: linters run after a command is checked and only add warnings; a trial
  -- only asks whether there is an error.
  let opts := (Options.empty.setBool `Elab.async false).setBool `linter.all false
  let (env, messages) ← processHeader header opts messages inputCtx
  let st0 : Frontend.State :=
    { commandState := Command.mkState env messages opts, parserState, cmdPos := parserState.pos }
  -- an error in the imports, else the first error of the commands
  let mut err ← firstError? messages
  let mut snaps := #[]
  if err.isNone then
    (snaps, err) ← baseline { inputCtx } st0 #[]
  IO.println (Json.mkObj [("baseline", true), ("ok", err.isNone), ("error", err.getD ""),
                          ("ms", (← IO.monoMsNow) - t0), ("commands", snaps.size)]).compress
  if err.isSome then return
  -- workers take the next trial from a shared counter; the results are printed at the end
  let next ← IO.mkRef 0
  let out ← IO.mkRef (#[] : Array Json)
  let worker : IO Unit := do
    repeat
      let n ← next.modifyGet fun n => (n, n + 1)
      if n ≥ trials.size then break
      let t := trials[n]!
      let r ← try runTrial file snaps t
        catch e => pure (Json.mkObj [("i", t.i), ("fallback", toString e)])
      out.modify (·.push r)
  let tasks ← (List.range (max 1 (nat manifest "threads"))).mapM fun _ =>
    IO.asTask (prio := .dedicated) worker
  for task in tasks do
    let _ ← IO.wait task
  for r in ← out.get do
    IO.println r.compress
