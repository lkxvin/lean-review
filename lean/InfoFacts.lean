/-
Re-elaborate ONE Lean file with the info tree on, and print facts that only exist while Lean
checks the code (Lean Review, `[elaboration]` conventions; new, not from the convention study).

Run from the project root (the file's imports must be built):
  lake env lean --run InfoFacts.lean <file.lean> [<spans.jsonl>]
(the second file holds the backticked spans of the comments, for C399; info_checks.py writes it)
Prints one JSON object per line:
  {"kind":"local", ...}     a name introduced by a tactic `have`/`let`/`haveI`/`letI`: is its type a
                            proposition? a class?                               (C18, C26, C559)
  {"kind":"shadow", ...}    a tactic step introducing a name already in the local context, or a
                            name bound in a term while another of that name is in scope (C272)
  {"kind":"noop", ...}      a `simp`/`dsimp`/`rw` step after which the goals are unchanged (C133)
  {"kind":"numeral", ...}   a numeral elaborated with no expected type whose type is `ℕ` (C283)
  {"kind":"rewrite", ...}   a `rw`/`simp`-family step: for each term of its rewrite list, is it a
                            proof, an Iff, a hypothesis `x = t`?                (C166, C98, C38)
  {"kind":"arith", ...}     an arithmetic tactic (`linarith`, `ring`, ...): does its goal compare
                            numbers of type `ℕ` or `ℤ`?                               (C201)
  {"kind":"qualified", ...} an identifier written with a qualifier (`Real.sqrt`): does the name
                            without it resolve to the same constant here?             (C261)
  {"kind":"by", ...}        a `by` block: is it written inside a tactic block?         (C36)
  {"kind":"field", ...}     a field of a structure declared in this file: proof or data? (C354)
  {"kind":"binding", ...}   a `have`/`let`/`haveI`/`letI`, term or tactic form, and the name it
                            introduces: is its type a proposition? a class?           (C263)
  {"kind":"pi", ...}        a `∀`/`Π` type (Mathlib turns `Π` into `∀` syntax): is it a
                            proposition, a type (`Type u`), or unknown (`Sort u`)?    (C770)
  {"kind":"parent", ...}    a direct parent (`extends`) of a structure declared in this file, with
                            every field it brings                                     (C609)
  {"kind":"split", ...}     a term split by `match`/`cases`/`rcases`/`obtain` (also `let ⟨x⟩ :=`,
                            `fun ⟨x⟩ =>`): was its type found? a class? a proposition? (C598)
  {"kind":"numgoal", ...}   the last tactic step on a concrete numeral goal (`4 ^ 4 < 4 * f 4`):
                            is it `norm_num`, or inside one?                         (C205)
  {"kind":"indirect", ...}  a name, notation, tactic, command, attribute or instance the file uses
                            whose module the file does not import itself              (C722)
  {"kind":"decl", ...}      a declaration of this file: what it is, whether a lemma mentions it, and,
                            for a `@[simp]` lemma, how its two sides compare; see declFacts
                            (C106, C108, C131, C142, C134, C129, C140, C400, C527, C514, C583, C588, C91)
  {"kind":"simp_attribute", ...} the same for a lemma tagged by `attribute [simp] foo`
  {"kind":"ref", ...}       a place that names a declaration of this file            (C14, C486)
  {"kind":"used_once", ...} a local name used at exactly one place                         (C14)
  {"kind":"class_eq", ...}  an equality between terms of a class, written in a proof       (C91)
  {"kind":"redeclared", ...} a binder repeating a `variable` in scope                     (C246)
  {"kind":"loop_synth", ...} `synthInstance` in a loop, on nothing the loop changes       (C783)
  {"kind":"unreadable", ...} a backticked span that Lean cannot read                      (C399)
-/
import Lean
open Lean Elab Meta

def lineCol (fm : FileMap) (s : Syntax) : Option (Nat × Nat) :=
  s.getPos?.map fun p => let q := fm.toPosition p; (q.line, q.column)

def emit (fields : List (String × Json)) : IO Unit :=
  IO.println (Json.mkObj fields).compress

def userDecls (lctx : LocalContext) : Array LocalDecl :=
  lctx.foldl (init := #[]) fun acc d =>
    if d.isImplementationDetail then acc else acc.push d

/-- `have` / `let` / `haveI` / `letI` tactic syntax, matched by name (the generated kind names
differ between Lean versions). -/
def isHaveKind (k : Name) : Bool :=
  match k.components.getLast? with
  | some last =>
    let s := last.toString
    ["tacticHave", "tacticLet", "tacticHaveI", "tacticLetI"].any (s.startsWith ·)
      || s == "have" || s == "let" || s == "haveI" || s == "letI"
  | none => false

def noopKinds : List Name :=
  [``Lean.Parser.Tactic.simp, ``Lean.Parser.Tactic.dsimp, ``Lean.Parser.Tactic.rwSeq]

def mainGoalDecl? (mctx : MetavarContext) (gs : List MVarId) : Option MetavarDecl :=
  gs.head? >>= mctx.decls.find?

/-! ### Rewrite lists (C166, C98, C38) -/

/-- Tactics whose rewrite list is read: the syntax must start with one of these words, so a
tactic with a list written in some other syntax is never reported (its flags then stay). -/
def rewriteWords : List String :=
  ["rw", "rewrite", "rwa", "erw", "nth_rw", "nth_rewrite", "simp", "simp_rw", "simpa", "simp_all",
   "dsimp"]

def rewriteWord? (stx : Syntax) : Option String :=
  match stx[0] with
  | .atom _ w => if rewriteWords.contains w then some w else none
  | _ => none

/-- The terms of a tactic's rewrite list (`rw [a, ← b]`, `simp [a, b]`) and whether it has `*`.
Entries are found by syntax kind; the inside of an entry is not searched. -/
partial def ruleTerms (stx : Syntax) (acc : Array Syntax × Bool := (#[], false)) :
    Array Syntax × Bool :=
  let k := stx.getKind
  if k == ``Lean.Parser.Tactic.rwRule || k == ``Lean.Parser.Tactic.simpLemma then
    (acc.1.push stx[stx.getNumArgs - 1], acc.2)
  else if k == ``Lean.Parser.Tactic.simpStar then
    (acc.1, true)
  else
    stx.getArgs.foldl (fun a c => ruleTerms c a) acc

/-- Every term Lean elaborated below this node, with the context to read it in. -/
partial def termInfos (ci? : Option ContextInfo) (acc : Array (ContextInfo × TermInfo)) :
    InfoTree → Array (ContextInfo × TermInfo)
  | .context pci t => termInfos (pci.mergeIntoOuter? ci?) acc t
  | .hole _ => acc
  | .node info children =>
    let acc := match ci?, info with
      | some ci, .ofTermInfo ti => acc.push (ci, ti)
      | _, _ => acc
    children.foldl (termInfos ci?) acc

/-- `x = t` or `t = x` with `x` a local variable. -/
def eqWithVar (t : Expr) : Bool :=
  match t.consumeMData.eq? with
  | some (_, a, b) => a.consumeMData.isFVar || b.consumeMData.isFVar
  | none => false

/-- One elaborated rewrite term -> (known, proof, iff, eqVar):
  known  its type could be read (not an unassigned metavariable);
  proof  its type is a proposition, so it is used as a lemma (a definition name is not a proof);
  iff    its type mentions `Iff`, or is an `Iff` after its binders;
  eqVar  its type is `x = t` / `t = x`, or it mentions a hypothesis of that form. -/
def ruleFacts (ci : ContextInfo) (mctx : MetavarContext) (ti : TermInfo) :
    IO (Bool × Bool × Bool × Bool) := do
  try
    ({ ci with mctx := mctx } : ContextInfo).runMetaM ti.lctx do
      let e ← instantiateMVars ti.expr
      let t ← instantiateMVars (← inferType e)
      let (bodyIff, bodyKnown) ← forallTelescopeReducing t fun _ b => do
        let b ← whnfR b
        return (b.isAppOf ``Iff, !b.getAppFn.isMVar)
      let mut hypEq := false
      for id in (collectFVars {} e).fvarIds do
        if let some d := (← getLCtx).find? id then
          if eqWithVar (← instantiateMVars d.type) then hypEq := true
      return (bodyKnown, ← isProp t, bodyIff || (t.find? (·.isConstOf ``Iff)).isSome,
              eqWithVar t || hypEq)
  catch _ => return (false, false, false, false)

/-! ### Arithmetic tactics (C201) -/

/-- The tactics the study's C201 program flags (its token list). -/
def arithWords : List String :=
  ["omega", "linarith", "nlinarith", "polyrith", "norm_num", "simp_arith", "decide",
   "linear_combination", "ring", "ring_nf"]

def arithWord? (stx : Syntax) : Option String :=
  match stx[0] with
  | .atom _ w => if arithWords.contains w then some w else none
  | _ => none

/-- Is the tactic given a location (`norm_num at h`)? Then it does not work on the goal. -/
def hasLocation (stx : Syntax) : Bool :=
  (stx.find? (·.getKind == ``Lean.Parser.Tactic.location)).isSome

/-- For a goal written `a = b`, `a ≠ b`, `a ≤ b`, `a < b`, `a ≥ b` or `a > b` (also under `¬`):
(true, is the type of `a` and `b` `ℕ` or `ℤ`?). Any other goal: (false, false), so nothing is
concluded about it. -/
def goalNumberType (ci : ContextInfo) (mctx : MetavarContext) (g : MetavarDecl) :
    IO (Bool × Bool) := do
  try
    ({ ci with mctx := mctx } : ContextInfo).runMetaM g.lctx do
      let mut t := (← instantiateMVars g.type).consumeMData
      if let some p := t.not? then t := p.consumeMData
      let rels := [``Eq, ``Ne, ``LE.le, ``LT.lt, ``GE.ge, ``GT.gt]
      unless rels.any (t.isAppOf ·) && t.getAppNumArgs ≥ 1 do return (false, false)
      let α ← whnfR (← instantiateMVars (t.getArg! 0))
      if α.getAppFn.isMVar then return (false, false)
      return (true, α.isConstOf ``Nat || α.isConstOf ``Int)
  catch _ => return (false, false)

/-! ### Qualified names (C261) -/

/-- For an identifier written with a qualifier (`Real.sqrt`) that Lean read as the constant `c`:
does the name without its first component (`sqrt`) resolve, at this place (open namespaces,
current namespace), to `c` and to nothing else? `false` whenever that cannot be shown: the
identifier is not a constant, a local variable of the short name exists (it would be read
first), the short name has several meanings, or it means something else. -/
def sameWithoutQualifier (ci : ContextInfo) (ti : TermInfo) (written : Name) : IO Bool := do
  let comps := written.components
  let some first := comps.tail.head? | return false
  let short := comps.tail.foldl (init := Name.anonymous) fun n c => n ++ c
  let some c := ti.expr.consumeMData.getAppFn.constName? | return false
  if (ti.lctx.findFromUserName? first).isSome then return false
  try
    ci.runMetaM ti.lctx do
      let found ← resolveGlobalName short
      return found == [(c, [])]
  catch _ => return false

/-! ### `have` / `let` / `haveI` / `letI` (C263) -/

/-- The term syntax every `have`-family binding elaborates through: written as a term, or made
by the tactic of the same name (the tactic `have h : T := v` becomes the term `have h : T := v; ?_`,
keeping the source positions). -/
def bindingWord? (k : Name) : Option String :=
  if k == ``Lean.Parser.Term.have then some "have"
  else if k == ``Lean.Parser.Term.let then some "let"
  else if k == ``Lean.Parser.Term.haveI then some "haveI"
  else if k == ``Lean.Parser.Term.letI then some "letI"
  else none

/-- The names a binding introduces: the binder nodes from its keyword to its `:=` (so not
the binders of its value or of the code after it). For `have h (x : α) : P x := …` only the
first, `h` (`x` is a parameter of `h`); for a pattern (`have ⟨x, hx⟩ := …`) all of them. -/
def bindingNames (stx : Syntax) (below : Array (ContextInfo × TermInfo)) :
    Array (ContextInfo × TermInfo) := Id.run do
  -- the `letDecl`/`haveDecl` part (after the keyword and, in recent Lean, a `letConfig`)
  let decl := (stx.getArgs.find? fun s => (toString s.getKind).endsWith "Decl").getD stx
  let start := (stx.getPos?.map (·.byteIdx)).getD 0
  let stop := (decl.find? fun s => s.isAtom && s.getAtomVal == ":=").bind (·.getPos?)
  let pattern := (decl.find? fun s => (toString s.getKind).endsWith "PatDecl").isSome
  let mut out : Array (ContextInfo × TermInfo) := #[]
  let mut seenPos : Array Nat := #[]
  let inside := below.filter fun (_, b) => b.isBinder && match b.stx.getPos? with
    -- `≤`: the name Lean makes for `have := v` (`this`) is placed at the `:=`
    | some p => start ≤ p.byteIdx && (stop.map fun s => decide (p.byteIdx ≤ s.byteIdx)).getD true
    | none => false
  for x in inside.qsort (fun a b => (a.2.stx.getPos?.map (·.byteIdx)).getD 0 <
                                    (b.2.stx.getPos?.map (·.byteIdx)).getD 0) do
    let p := (x.2.stx.getPos?.map (·.byteIdx)).getD 0
    unless seenPos.contains p do
      seenPos := seenPos.push p
      out := out.push x
  return if pattern then out else out.extract 0 1

/-! ### `∀` / `Π` (C770) -/

/-- A `∀ x, b` / `Π x, b` type (`ti.expr`): "prop" if it is a proposition, "type" if it lives in
`Type u` (a universe that is never `Prop`), else "unknown" (e.g. `Sort u`, which may be `Prop`). -/
def piSort (ci : ContextInfo) (ti : TermInfo) : IO String := do
  try
    ci.runMetaM ti.lctx do
      let e ← instantiateMVars ti.expr
      if ← isProp e then return "prop"
      match ← whnf (← inferType e) with
      | .sort u => return if (← instantiateLevelMVars u).isNeverZero then "type" else "unknown"
      | _ => return "unknown"
  catch _ => return "unknown"

/-! ### Pattern matching on instances (C598) -/

/-- `match` (term or tactic; also the hidden `match` Lean makes for `let ⟨x⟩ := v` and
`fun ⟨x⟩ => …`), `cases`, `rcases`, `obtain`: the word for the form, or none. -/
def splitWord? (k : Name) : Option String :=
  if k == ``Lean.Parser.Term.match then some "match"
  else if k == ``Lean.Parser.Tactic.cases then some "cases"
  else if k == ``Lean.Parser.Tactic.rcases then some "rcases"
  else if k == ``Lean.Parser.Tactic.obtain then some "obtain"
  else none

/-- The terms being split: the last part of each `matchDiscr` (`match h : a, b with`) or
`elimTarget` (`cases h : a`, `rcases a, b with`), and for `obtain` the terms after `:=`. Searched
two levels down only, so the alternatives after `with` are not entered. -/
def scrutinees (stx : Syntax) : Array Syntax := Id.run do
  let mut out := #[]
  for a in stx.getArgs do
    for b in #[a] ++ a.getArgs do
      let k := b.getKind
      if k == ``Lean.Parser.Term.matchDiscr || k == ``Lean.Parser.Tactic.elimTarget then
        out := out.push b[b.getNumArgs - 1]
      if b.getNumArgs == 2 && b[0].isAtom && b[0].getAtomVal == ":=" then
        out := out ++ b[1].getArgs.filter (!·.isAtom)
  return out

/-- The type of a split term `d`, read from the elaborated term with the same source range (or, for
a name Lean made, the same syntax): (found, is a class, is a proposition). `rcases`/`obtain` do not
record some terms (e.g. `‹Foo α›`); then the outermost pattern (`⟨x⟩`, whose recorded type is the
type of what it splits) is used, when the node splits one term (`onlyOne`). -/
def scrutineeType (d : Syntax) (below : Array (ContextInfo × TermInfo)) (onlyOne : Bool) :
    IO (Bool × Bool × Bool) := do
  let same := fun (t : TermInfo) =>
    match d.getRange?, t.stx.getRange? with
    | some r, some s => r == s
    | _, _ => t.stx == d
  let start := fun (t : TermInfo) => (t.stx.getPos?.map (·.byteIdx)).getD 0
  let pats := below.filter fun (_, t) =>
    (toString t.stx.getKind).startsWith "Lean.Parser.Tactic.rcasesPat" && t.stx.getPos?.isSome
  let outer := pats.foldl (init := none) fun best x =>
    match best with
    | some b => if start x.2 < start b.2 then some x else best
    | none => some x
  let some (ci, ti) := (below.find? (same ·.2)).orElse fun _ => if onlyOne then outer else none
    | return (false, false, false)
  try
    ci.runMetaM ti.lctx do
      let t ← instantiateMVars (← inferType ti.expr)
      return (true, (← isClass? t).isSome, ← isProp t)
  catch _ => return (false, false, false)

/-! ### `by` blocks (C36): read from the parsed syntax, not from elaboration -/

/-- The syntax of the command an info tree belongs to. -/
def commandStx? : InfoTree → Option Syntax
  | .context _ t => commandStx? t
  | .node (.ofCommandInfo ci) _ => some ci.stx
  | _ => none

/-- Every `by` block below `stx`, and whether it is nested: written inside a tactic block
(`inTactic`: some enclosing syntax node is a tactic sequence). -/
partial def byBlocks (fm : FileMap) (inTactic : Bool) (stx : Syntax) : IO Unit := do
  let k := stx.getKind
  if k == ``Lean.Parser.Term.byTactic || k == ``Lean.Parser.Term.byTactic' then
    if let some (line, col) := lineCol fm stx then
      emit [("kind", "by"), ("line", line), ("col", col), ("nested", inTactic)]
  for c in stx.getArgs do
    byBlocks fm (inTactic || k == ``Lean.Parser.Tactic.tacticSeq) c

/-- For an elaborated `match` term: (is a class, is a proposition) for the type of each term it
splits, in the order written, read from the match itself (Lean's matcher application). -/
def matchDiscrTypes (ci : ContextInfo) (ti : TermInfo) : IO (Array (Bool × Bool)) := do
  try
    ci.runMetaM ti.lctx do
      let some app ← matchMatcherApp? (← instantiateMVars ti.expr).consumeMData | return #[]
      app.discrs.mapM fun d => do
        let t ← instantiateMVars (← inferType d)
        return ((← isClass? t).isSome, ← isProp t)
  catch _ => return #[]

/-- A `match`/`cases`/`rcases`/`obtain` node: one "split" fact per term it splits (C598). `term?`
is the node's own elaborated term (for a `match`). -/
def splitFacts (fm : FileMap) (seen : IO.Ref (Std.HashSet String)) (ci : ContextInfo)
    (stx : Syntax) (term? : Option TermInfo) (children : PersistentArray InfoTree) : IO Unit := do
  let (some word, some (line, col)) := (splitWord? stx.getKind, lineCol fm stx) | pure ()
  let key := s!"{line}:{col}:split"
  if (← seen.get).contains key then return
  seen.modify (·.insert key)
  let below := children.foldl (termInfos (some ci)) #[]
  let ds := scrutinees stx
  let fromMatch ← match term? with
    | some ti => matchDiscrTypes ci ti
    | none => pure #[]
  for h : i in [:ds.size] do
    let mut (found, cls, isP) ← scrutineeType ds[i] below (ds.size == 1 && word != "match")
    -- a term the elaborator did not record (e.g. `‹Foo α›`): read it from the match itself
    if !found && ds.size == fromMatch.size then
      (found, cls, isP) := (true, fromMatch[i]!.1, fromMatch[i]!.2)
    emit [("kind", "split"), ("line", line), ("col", col), ("form", word),
          ("found", found), ("class", cls), ("prop", isP)]

/-! ### Concrete numeral goals (C205) -/

/-- Is goal `g` (read in `mctx`) a concrete numeral goal: `a = b`, `a ≠ b`, `a ≤ b`, `a < b`,
`a ≥ b`, `a > b` or `a ∣ b` (also under `¬`) with no metavariable, no local variable other than
types and instances (so no `n`, `x` or hypothesis), and a numeral of the type compared (`4` in
`4 ^ 4 < 4 * f 4`; not the `0` of `derivedSeries G 0 = ⊤`)? A goal whose two sides are written
the same (`0 = 0`, what `rw` leaves for its closing `rfl`) has nothing to compute: not counted.
Otherwise wide on purpose (the A program may over-flag): `nth Prime 0 = 2` or `(2 : K) ≠ 0` in a
field `K` count. -/
def concreteNumGoal (ci : ContextInfo) (mctx : MetavarContext) (g : MVarId) : IO Bool := do
  let some d := mctx.decls.find? g | return false
  try
    ({ ci with mctx := mctx } : ContextInfo).runMetaM d.lctx do
      let mut t := (← instantiateMVars d.type).consumeMData
      if let some p := t.not? then t := p.consumeMData
      let rels := [``Eq, ``Ne, ``LE.le, ``LT.lt, ``GE.ge, ``GT.gt, ``Dvd.dvd]
      unless rels.any (t.isAppOf ·) && t.getAppNumArgs ≥ 2 do return false
      if t.hasExprMVar then return false
      for fv in (collectFVars {} t).fvarIds do
        let ty ← instantiateMVars (← fv.getType)
        unless (← isClass? ty).isSome || (← whnf ty).isSort do return false
      let args := t.getAppArgs
      let (a, b) := (args[args.size - 2]!.consumeMData, args[args.size - 1]!.consumeMData)
      -- written the same: equal, or printed the same (`0 = 0` whose two `0`s Lean reached by
      -- different instances)
      if a == b || toString (← ppExpr a) == toString (← ppExpr b) then return false
      let α := args[0]!
      return (t.find? fun e => (e.isAppOfArity ``OfNat.ofNat 3 && e.appFn!.appFn!.appArg! == α)
                || (e.isAppOfArity ``OfScientific.ofScientific 5 && e.getArg! 0 == α)).isSome
  catch _ => return false

/-- The goals every tactic step below this node (at any depth) started from. -/
partial def goalsBelow (acc : Array MVarId) : InfoTree → Array MVarId
  | .context _ t => goalsBelow acc t
  | .hole _ => acc
  | .node info children =>
    let acc := match info with
      | .ofTacticInfo ti => acc ++ ti.goalsBefore.toArray
      | _ => acc
    children.foldl goalsBelow acc

def isOriginal (stx : Syntax) : Bool :=
  match stx.getHeadInfo with
  | .original .. => true
  | _ => false

/-- `norm_num` / `norm_num1` written in the source (Mathlib's syntax starts with the word); not
one another tactic runs inside (`linarith` does). -/
def isNormNum (stx : Syntax) : Bool :=
  isOriginal stx && match stx[0] with
    | .atom _ w => w == "norm_num" || w == "norm_num1"
    | _ => false

/-- The goals of the proof as written: those a tactic step written in the source starts from (not
the goals a tactic makes for its own work, like `linarith`'s). -/
partial def writtenGoals (acc : Std.HashSet MVarId) : InfoTree → Std.HashSet MVarId
  | .context _ t => writtenGoals acc t
  | .hole _ => acc
  | .node info children =>
    let acc := match info with
      | .ofTacticInfo ti => if isOriginal ti.stx then acc.insertMany ti.goalsBefore else acc
      | _ => acc
    children.foldl writtenGoals acc

/-- C205: every tactic step that is the LAST step on a concrete numeral goal (concreteNumGoal):
a step that changes the goal (it is assigned and not among the goals after) while no step below it works on
that goal (so a `·`, a tactic sequence or `all_goals` is not the step; the tactic inside is),
unless every new goal it leaves is again a concrete numeral goal (`rw` before `norm_num`: the new
goal is checked on its own). One fact per such step and goal, with `norm_num` true when the step
is a written `norm_num` or runs inside one that started from this goal. Only goals of the proof
as written count (writtenGoals). A step a macro made has no
position of its own: it gets the position of the nearest step above it that has one (the macro's
word, `rfl`, `trivial`, ...). -/
partial def numGoals (fm : FileMap) (written : Std.HashSet MVarId) (ci? : Option ContextInfo)
    (pos? : Option (Nat × Nat)) (inNormNum : Array MVarId) : InfoTree → IO Unit
  | .context pci t => numGoals fm written (pci.mergeIntoOuter? ci?) pos? inNormNum t
  | .hole _ => pure ()
  | .node info children => do
    let mut pos? := pos?
    let mut inNormNum := inNormNum
    if let (some ci, .ofTacticInfo ti) := (ci?, info) then
      pos? := (lineCol fm ti.stx).orElse fun _ => pos?
      let nn := isNormNum ti.stx
      if nn then inNormNum := inNormNum ++ ti.goalsBefore.toArray
      -- worked on: gone from the goals AND assigned (a focusing step such as `·` only hides
      -- the other goals; they are not assigned)
      let changed := ti.goalsBefore.filter fun g => !ti.goalsAfter.contains g &&
        (ti.mctxAfter.eAssignment.contains g || ti.mctxAfter.dAssignment.contains g)
      if !changed.isEmpty then
        let below := children.foldl goalsBelow #[]
        let fresh := ti.goalsAfter.filter (!ti.goalsBefore.contains ·)
        for g in changed do
          if below.contains g || !written.contains g then continue
          unless ← concreteNumGoal ci ti.mctxBefore g do continue
          let mut allConcrete := !fresh.isEmpty
          for h in fresh do
            unless ← concreteNumGoal ci ti.mctxAfter h do allConcrete := false
          if allConcrete then continue
          if let some (line, col) := pos? then
            emit [("kind", "numgoal"), ("line", line), ("col", col),
                  ("norm_num", nn || inNormNum.contains g), ("tactic", toString ti.stx.getKind)]
    for c in children do
      numGoals fm written ci? pos? inNormNum c

partial def walk (fm : FileMap) (seen : IO.Ref (Std.HashSet String))
    (ci? : Option ContextInfo) : InfoTree → IO Unit
  | .context pci t => walk fm seen (pci.mergeIntoOuter? ci?) t
  | .hole _ => pure ()
  | .node info children => do
    if let some ci := ci? then
      match info with
      | .ofTacticInfo ti => splitFacts fm seen ci ti.stx none children
      | .ofTermInfo ti => splitFacts fm seen ci ti.stx (some ti) children
      | _ => pure ()
      match info with
      | .ofTacticInfo ti =>
        let some (line, col) := lineCol fm ti.stx | pure ()
        let kind := ti.stx.getKind
        let key := s!"{line}:{col}:{kind}"
        -- rewrite list of a rw/simp step written in the source. Not de-duplicated: a step
        -- that runs on several goals (`<;>`) is reported once per run, each with its own
        -- hypotheses.
        if let (.original .., some word) := (ti.stx.getHeadInfo, rewriteWord? ti.stx) then
          let (rules, star) := ruleTerms ti.stx
          let infos := children.foldl (termInfos (some ci)) #[]
          let mut out : Array Json := #[]
          for r in rules do
            let here := infos.filter fun (_, t) =>
              r.getRange?.isSome && t.stx.getRange? == r.getRange?
            let mut known := !here.isEmpty
            let mut proof := true
            let mut iff := false
            let mut eqVar := false
            for (tci, tti) in here do
              let (k, p, i, v) ← ruleFacts tci ti.mctxAfter tti
              known := known && k
              proof := proof && p
              iff := iff || i
              eqVar := eqVar || v
            out := out.push (Json.mkObj [("known", known), ("proof", proof), ("iff", iff),
                                         ("eq_var", eqVar)])
          emit [("kind", "rewrite"), ("line", line), ("col", col), ("tactic", word),
                ("star", star), ("rules", Json.arr out)]
        -- the goal an arithmetic tactic written in the source runs on (C201). One fact per
        -- run, as for rewrite steps. With a location (`at h`) nothing is concluded.
        if let (.original .., some word) := (ti.stx.getHeadInfo, arithWord? ti.stx) then
          let (known, natInt) ← match mainGoalDecl? ti.mctxBefore ti.goalsBefore with
            | some g => if hasLocation ti.stx then pure (false, false)
                        else goalNumberType ci ti.mctxBefore g
            | none => pure (false, false)
          emit [("kind", "arith"), ("line", line), ("col", col), ("tactic", word),
                ("known", known), ("nat_int", natInt)]
        unless (← seen.get).contains key do
          seen.modify (·.insert key)
          -- new local declarations introduced by this step
          if let (some before, some after) :=
              (mainGoalDecl? ti.mctxBefore ti.goalsBefore, mainGoalDecl? ti.mctxAfter ti.goalsAfter) then
            let old := userDecls before.lctx
            let oldIds := old.map (·.fvarId)
            for d in userDecls after.lctx do
              unless oldIds.contains d.fvarId do
                let nm := d.userName.eraseMacroScopes
                -- shadowing: an older declaration with the same name is STILL in the context
                -- (`rw … at h` replaces `h`; that is not shadowing)
                let newIds := (userDecls after.lctx).map (·.fvarId)
                if !d.userName.hasMacroScopes && nm != `this &&
                    old.any (fun o => o.userName.eraseMacroScopes == nm && newIds.contains o.fvarId) then
                  emit [("kind", "shadow"), ("line", line), ("col", col), ("name", toString nm)]
                if isHaveKind kind then
                  let (isP, cls) ← (({ ci with mctx := ti.mctxAfter } : ContextInfo).runMetaM after.lctx do
                    let t ← instantiateMVars d.type
                    return (← isProp t, (← isClass? t).isSome))
                  emit [("kind", "local"), ("line", line), ("col", col), ("tactic", toString kind),
                        ("name", toString nm), ("prop", isP), ("class", cls), ("is_let", d.isLet)]
          -- simp / dsimp / rw that leaves every goal unchanged
          -- only steps written in the source (not inner steps of a macro such as `simp_rw`)
          let original := match ti.stx.getHeadInfo with
            | .original .. => true
            | _ => false
          if original && noopKinds.contains kind && ti.goalsBefore.length == ti.goalsAfter.length
              && !ti.goalsBefore.isEmpty then
            -- the whole proof state: each goal's type AND its hypotheses (name, type)
            let tys (mctx : MetavarContext) (gs : List MVarId) : List (Expr × List (Name × Expr)) :=
              gs.filterMap fun g => (mctx.decls.find? g).map fun d =>
                ((instantiateMVarsCore mctx d.type).1,
                 (userDecls d.lctx).toList.map fun l =>
                   (l.userName, (instantiateMVarsCore mctx l.type).1))
            if tys ti.mctxBefore ti.goalsBefore == tys ti.mctxAfter ti.goalsAfter then
              emit [("kind", "noop"), ("line", line), ("col", col), ("tactic", toString kind)]
      | .ofTermInfo ti =>
        -- a name bound in a term (`fun n =>`, `∀ n,`, `∃ n,`, `let n :=`, a match pattern,
        -- also inside `exact …`), written in the source, while an older local of the same name
        -- is in the context: shadowing (C272; tactic steps are handled above). Lean records
        -- each binder as a term with `isBinder`; its context already holds the new local.
        if ti.isBinder && ti.expr.isFVar then
          if let (.original .., some (line, col)) := (ti.stx.getHeadInfo, lineCol fm ti.stx) then
            let fv := ti.expr.fvarId!
            if let some d := ti.lctx.find? fv then
              let nm := d.userName
              if !nm.hasMacroScopes && nm != `this && !d.isImplementationDetail &&
                  (userDecls ti.lctx).any (fun o => o.fvarId != fv && o.userName == nm) then
                let key := s!"{line}:{col}:shadow"
                unless (← seen.get).contains key do
                  seen.modify (·.insert key)
                  emit [("kind", "shadow"), ("line", line), ("col", col), ("name", toString nm),
                        ("term", true)]
        if ti.stx.getKind == `num && ti.expectedType?.isNone then
          if let some (line, col) := lineCol fm ti.stx then
            let isNat ← ci.runMetaM ti.lctx do
              let t ← instantiateMVars (← inferType ti.expr)
              return t.isConstOf ``Nat
            if isNat then
              emit [("kind", "numeral"), ("line", line), ("col", col)]
        -- an identifier written in the source with a qualifier (C261)
        if ti.stx.isIdent && ti.stx.getId.components.length ≥ 2 then
          if let (.original .., some (line, col)) := (ti.stx.getHeadInfo, lineCol fm ti.stx) then
            let same ← sameWithoutQualifier ci ti ti.stx.getId
            emit [("kind", "qualified"), ("line", line), ("col", col),
                  ("name", toString ti.stx.getId), ("same", same)]
        -- a `∀`/`Π` type and whether it is a proposition (C770); the Python side reads which
        -- symbol is written at the position
        if ti.stx.getKind == ``Lean.Parser.Term.forall then
          if let some (line, col) := lineCol fm ti.stx then
            let key := s!"{line}:{col}:pi"
            unless (← seen.get).contains key do
              seen.modify (·.insert key)
              emit [("kind", "pi"), ("line", line), ("col", col), ("sort", ← piSort ci ti)]
        -- a have-family binding and the type of each name it introduces (C263)
        if let (some word, some (line, col)) := (bindingWord? ti.stx.getKind, lineCol fm ti.stx) then
          let key := s!"{line}:{col}:binding"
          unless (← seen.get).contains key do
            seen.modify (·.insert key)
            for (bci, b) in bindingNames ti.stx (children.foldl (termInfos (some ci)) #[]) do
              let (isP, cls) ← bci.runMetaM b.lctx do
                let t ← instantiateMVars (← inferType b.expr)
                return (← isProp t, (← isClass? t).isSome)
              emit [("kind", "binding"), ("line", line), ("col", col), ("word", word),
                    ("name", toString b.stx.getId), ("prop", isP), ("class", cls)]
      | _ => pure ()
    for c in children do
      walk fm seen ci? c

/-! ### Modules used but not imported directly (C722) -/

/-- One use: line, name of the declaration (or syntax) used, and what it is. -/
abbrev Use := Nat × Name × String

/-- The line of `stx` when it is written in the source (not made by a macro). -/
def writtenLine (fm : FileMap) (stx : Syntax) : Option Nat :=
  match stx.getHeadInfo with
  | .original _ p _ _ => some (fm.toPosition p).line
  | _ => none

/-- Every kind of syntax written in a command (notation, tactics, commands, attributes), with its
line; an attribute written as a plain word (`@[gcongr]`) by the declaration that defines it. Where
the text has several readings (`choice`), the one Lean took is read from the info tree instead. -/
partial def syntaxUses (env : Environment) (fm : FileMap) (acc : Std.HashSet Use) (stx : Syntax) :
    Std.HashSet Use :=
  match stx with
  | .node _ kind args =>
    if kind == choiceKind then acc else
      let acc := match writtenLine fm stx with
        | some l =>
          let acc := acc.insert (l, kind, "syntax")
          if kind == ``Lean.Parser.Attr.simple then
            match getAttributeImpl env stx[0].getId with
            | .ok impl => acc.insert (l, impl.ref, "attribute")
            | .error _ => acc
          else acc
        | none => acc
      args.foldl (syntaxUses env fm) acc
  | _ => acc

/-- The constants written by name, and the syntax Lean elaborated, in an info tree. -/
partial def treeUses (fm : FileMap) (acc : Std.HashSet Use) : InfoTree → Std.HashSet Use
  | .context _ t => treeUses fm acc t
  | .hole _ => acc
  | .node i children =>
    let ofStx (acc : Std.HashSet Use) (stx : Syntax) := match writtenLine fm stx with
      | some l => if stx.isIdent then acc else acc.insert (l, stx.getKind, "syntax")
      | none => acc
    let acc := match i with
      | .ofTermInfo ti =>
        match ti.stx.isIdent, writtenLine fm ti.stx, ti.expr.getAppFn with
        | true, some l, .const n _ => acc.insert (l, n, "name")
        | _, _, _ => ofStx acc ti.stx
      | .ofTacticInfo ti => ofStx acc ti.stx
      | _ => acc
    children.foldl (treeUses fm) acc

/-- The line where `n`, or the declaration it is an auxiliary part of, is declared in this file
(its name); 0 if Lean recorded none. -/
partial def declLine (path : String) (fm : FileMap) (env : Environment) (n : Name) : IO Nat := do
  let (ranges, _) ← (Meta.MetaM.run' (findDeclarationRanges? n)).toIO
    { fileName := path, fileMap := fm } { env := env }
  match ranges with
  | some r => return r.selectionRange.pos.line
  | none => if n.isAtomic || n.isAnonymous then return 0 else declLine path fm env n.getPrefix

/-- Print one "indirect" fact per use whose module is not among the file's own imports. Left out:
this file's own declarations; `Init`, which Lean imports by itself; Lean's built-in syntax (module
`Lean.…`), which needs no import. An instance is placed at the declaration that uses it; line 0 (the
whole file) only if every declaration using it was made by Lean, with no place in the source. -/
def indirectUses (path : String) (fm : FileMap) (env : Environment) (uses : Std.HashSet Use) :
    IO Unit := do
  let direct : Std.HashSet Name := env.header.imports.foldl (fun s i => s.insert i.module) {}
  let mods := env.header.moduleNames
  let mut uses := uses
  for (n, ci) in env.constants.map₂.toList do
    let value := ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
    let insts := (ci.type.getUsedConstants ++ value).filter fun c =>
      (env.getModuleIdxFor? c).isSome && Meta.isInstanceCore env c
    unless insts.isEmpty do
      let l ← declLine path fm env n
      for c in insts do uses := uses.insert (l, c, "instance")
  let placed : Std.HashSet Name := uses.fold (fun s (l, n, _) => if l == 0 then s else s.insert n) {}
  for (l, n, what) in uses.toList do
    if l == 0 && placed.contains n then continue
    let some idx := env.getModuleIdxFor? n | continue
    let m := mods[idx.toNat]!
    if direct.contains m || m.getRoot == `Init then continue
    if what == "syntax" && m.getRoot == `Lean then continue
    emit [("kind", "indirect"), ("line", l), ("col", 0), ("name", toString n),
          ("module", toString m), ("what", what)]

/-! ### Facts about the declarations of this file, read after the whole file is checked
(C91, C106, C108, C131, C134, C140, C142, C400, C514, C527, C583, C588, C129, C14, C486) -/

/-- The two sides a simp or norm_cast lemma rewrites between, for each part of its conclusion:
`a = b` and `a ↔ b` give (a, b), `¬ p` gives (p, False), `a ≠ b` gives (a = b, False), a conjunction
gives the sides of both parts, any other proposition `p` gives (p, True). As Lean's `simp` reads it. -/
partial def ruleSides (p : Expr) : Array (Expr × Expr) :=
  let p := p.consumeMData
  if p.isAppOfArity ``Eq 3 then #[(p.getArg! 1, p.getArg! 2)]
  else if p.isAppOfArity ``Iff 2 then #[(p.getArg! 0, p.getArg! 1)]
  else if p.isAppOfArity ``And 2 then ruleSides (p.getArg! 0) ++ ruleSides (p.getArg! 1)
  else if p.isAppOfArity ``Not 1 then #[(p.getArg! 0, .const ``False [])]
  else if p.isAppOfArity ``Ne 3 then
    #[(mkApp3 (.const ``Eq p.getAppFn.constLevels!) (p.getArg! 0) (p.getArg! 1) (p.getArg! 2),
       .const ``False [])]
  else #[(p, .const ``True [])]

/-- For each argument of `f`: (is it written, i.e. explicit?, is it an instance argument?). -/
def argKinds (f : Expr) (n : Nat) : MetaM (Array (Bool × Bool)) := do
  let info ← getFunInfoNArgs f n
  return (Array.range n).map fun i => match info.paramInfo[i]? with
    | some p => (p.binderInfo == .default, p.isInstImplicit)
    | none => (true, false)

/-- How often `x` occurs in `e`, instance arguments left out; with `written`, only in explicit
arguments (what the reader sees). -/
partial def countIn (written : Bool) (x : FVarId) (e : Expr) : MetaM Nat := do
  match e.consumeMData with
  | .fvar y => return if x == y then 1 else 0
  | .lam n d b bi =>
    let inType ← if written then pure 0 else countIn written x d
    withLocalDecl n bi d fun y => return inType + (← countIn written x (b.instantiate1 y))
  | .forallE n d b bi =>
    let inType ← countIn written x d
    withLocalDecl n bi d fun y => return inType + (← countIn written x (b.instantiate1 y))
  | .letE n t v b _ =>
    withLetDecl n t v fun y => return (← countIn written x v) + (← countIn written x (b.instantiate1 y))
  | .proj _ _ b => countIn written x b
  | e@(.app ..) =>
    let args := e.getAppArgs
    let kinds ← argKinds e.getAppFn args.size
    let mut n ← countIn written x e.getAppFn
    for a in args, (explicit, inst) in kinds do
      if !inst && (explicit || !written) then n := n + (← countIn written x a)
    return n
  | _ => return 0

/-- The variables among `xs` that matching the pattern `e` gives a value: a variable occurring
outside instance arguments, except as the head of an application (`f (g x)`) whose arguments are
not distinct bound variables, which `simp` may be unable to solve. -/
partial def matchedVars (xs : Array Expr) (bound : Array Expr) (acc : FVarIdSet) (e : Expr) :
    MetaM FVarIdSet := do
  match e.consumeMData with
  | .fvar y => return if xs.contains (.fvar y) then acc.insert y else acc
  | .lam n d b bi | .forallE n d b bi =>
    let acc ← matchedVars xs bound acc d
    withLocalDecl n bi d fun y => matchedVars xs (bound.push y) acc (b.instantiate1 y)
  | .letE n t v b _ =>
    withLetDecl n t v fun y => do
      matchedVars xs (bound.push y) (← matchedVars xs bound acc v) (b.instantiate1 y)
  | .proj _ _ b => matchedVars xs bound acc b
  | e@(.app ..) =>
    let f := e.getAppFn
    let args := e.getAppArgs
    let mut acc := acc
    if xs.contains f then
      if args.all bound.contains && args.toList.eraseDups.length == args.size then
        acc := acc.insert f.fvarId!
    else
      acc ← matchedVars xs bound acc f
    for a in args, (_, inst) in (← argKinds f args.size) do
      unless inst do acc ← matchedVars xs bound acc a
    return acc
  | _ => return acc

/-- `vs` and every variable occurring in their types (a value for `v : Fin n` fixes `n`). -/
def withTypeVars (vs : FVarIdSet) : MetaM FVarIdSet := do
  let mut done := vs
  let mut todo := vs.toArray
  while h : todo.size > 0 do
    let v := todo[todo.size - 1]
    todo := todo.pop
    for w in (collectFVars {} (← instantiateMVars (← v.getType))).fvarIds do
      unless done.contains w do
        done := done.insert w
        todo := todo.push w
  return done

/-- Lean's own test for commutativity-style lemmas (`isPerm`, private in Lean's SimpTheorems.lean):
the sides are the same up to which variable stands where. The variables are metavariables here. -/
partial def permuted : Expr → Expr → MetaM Bool
  | .mdata _ s, t => permuted s t
  | s, .mdata _ t => permuted s t
  | .app f₁ a₁, .app f₂ a₂ => permuted f₁ f₂ <&&> permuted a₁ a₂
  | s@(.mvar ..), t@(.mvar ..) => isDefEq s t
  | .forallE n d₁ b₁ _, .forallE _ d₂ b₂ _ | .lam n d₁ b₁ _, .lam _ d₂ b₂ _ =>
    permuted d₁ d₂ <&&> withLocalDeclD n d₁ fun x => permuted (b₁.instantiate1 x) (b₂.instantiate1 x)
  | s, t => return s == t

/-- `op (op a b) c` and `op a (op b c)`, for variables a, b, c, in either order. -/
def reassociated (l r : Expr) : Bool :=
  let split (e : Expr) : Option (Expr × Expr × Expr) := match e.consumeMData with
    | .app (.app f a) b => some (f, a, b)
    | _ => none
  let leftToRight (l r : Expr) : Bool := match split l, split r with
    | some (f, ab, c), some (g, a, bc) => match split ab, split bc with
      | some (f', a', b), some (g', b', c') =>
        f == g && f == f' && f == g' && a == a' && b == b' && c == c' && a.isFVar && b.isFVar && c.isFVar
      | _, _ => false
    | _, _ => false
  leftToRight l r || leftToRight r l

/-- Does `e` have a part, not under a binder of `e` itself, that is an instance of `pattern`?
`pattern`'s variables are metavariables; the match is up to reducible unfolding, as in `simp`. -/
partial def hasInstance (pattern e : Expr) : MetaM Bool := do
  let e := e.consumeMData
  let here ← if e.isFVar || e.isMVar || e.isSort then pure false else do
      let saved ← saveState
      let ok ← (try withReducible (isDefEq pattern e) catch _ => pure false)
      saved.restore
      pure ok
  if here then return true
  match e with
  | .lam n d b bi | .forallE n d b bi =>
    withLocalDecl n bi d fun y => hasInstance pattern (b.instantiate1 y)
  | .letE n t v b _ =>
    if ← hasInstance pattern v then return true
    withLetDecl n t v fun y => hasInstance pattern (b.instantiate1 y)
  | .proj _ _ b => hasInstance pattern b
  | .app .. =>
    for a in e.getAppArgs do
      if ← hasInstance pattern a then return true
    return false
  | _ => return false

/-- Does `e` mention a coercion: a function registered with `@[coe]`, or, to be safe, one whose name
ends like one (`…coe`, `…cast`, `…val`)? -/
def mentionsCoe (e : Expr) : MetaM Bool := do
  for c in e.getUsedConstants do
    if (← getCoeFnInfo? c).isSome then return true
    if let .str _ s := c then
      if ["coe", "Coe", "cast", "Cast", "val"].any (s.endsWith ·) then return true
  return false

/-- What a simp lemma looks like, for C106 (A and B), C108, C131, C142:
  free       a parameter other than a proof or an instance that matching the left-hand side does
             not give a value, or a left-hand side whose head is a variable
  absent     an explicit data parameter that is nowhere in the left-hand side, nor in the types of
             the variables there
  grows      a data variable occurring more often on the right than on the left, both as written
             and counting implicit arguments; or the right-hand side contains the left-hand side
  perm       the two sides are permutations of each other (commutativity, associativity)
  coe_again  the left-hand side has a coercion, and the right-hand side an instance of its pattern -/
def simpFacts (type : Expr) (inv : Bool := false) : MetaM (List (String × Json)) := do
  let ruleSides (e : Expr) := if inv then (ruleSides e).map Prod.swap else ruleSides e
  let (free, absent, grows, perm) ← forallTelescope type fun xs body => do
    let mut (free, absent, grows, perm) := (false, false, false, false)
    for (l, r) in ruleSides body do
      let given ← withTypeVars (← matchedVars xs #[] {} l)
      let near ← withTypeVars ((collectFVars {} l).fvarIds.foldl (·.insert ·) {})
      if xs.contains l.getAppFn then free := true
      if !l.isFVar && (r.find? (· == l)).isSome then grows := true
      if l != r && reassociated l r then perm := true
      for x in xs do
        let d ← x.fvarId!.getDecl
        if (← isProp d.type) || d.binderInfo.isInstImplicit then continue
        let cls := (← isClass? d.type).isSome
        unless given.contains d.fvarId do free := true
        if d.binderInfo.isExplicit && !cls && !near.contains d.fvarId then absent := true
        if cls || (d.type.isSort && !d.type.isProp) then continue
        if (← countIn true d.fvarId r) > (← countIn true d.fvarId l)
            && (← countIn false d.fvarId r) > (← countIn false d.fvarId l) then grows := true
    return (free, absent, grows, perm)
  let isPerm ← withNewMCtxDepth do
    let (_, _, body) ← forallMetaTelescope type
    (ruleSides body).anyM fun (l, r) => if l == r then pure false else permuted l r
  let coeAgain ← forallTelescope type fun _ body => do
    let (_, _, pat) ← forallMetaTelescope type
    let ps := ruleSides pat
    let rs := ruleSides body
    if ps.size != rs.size then return false
    for (pl, _) in ps, (_, r) in rs do
      if (← NormCast.countCoes pl) > 0 && !pl.isMVar && (← hasInstance pl r) then return true
    return false
  return [("free", free || absent), ("absent", absent), ("grows", grows), ("perm", perm || isPerm),
          ("coe_again", coeAgain)]

/-- Does `e` contain an equality (`=`, `≠` or `HEq`) between terms whose type is a class? -/
def classEquality (e : Expr) : MetaM Bool := do
  let found ← IO.mkRef false
  discard <| Meta.transform e (pre := fun t => do
    if t.isAppOfArity ``Eq 3 || t.isAppOfArity ``Ne 3 || t.isAppOfArity ``HEq 4 then
      if (← isClass? (t.getArg! 0)).isSome then found.set true
    return .continue)
  found.get

/-- Does a syntax tree contain an attribute `@[simp]` that is `local`/`scoped` (those are not in
Lean's simp set at the end of the file), or `@[norm_cast]`? Returns (local or scoped simp, norm_cast). -/
partial def attributesIn (stx : Syntax) (acc : Bool × Bool := (false, false)) : Bool × Bool :=
  let acc := if stx.getKind == ``Lean.Parser.Term.attrInstance then
      let kind := stx[1].getKind.toString
      let restricted := stx[0].getNumArgs > 0 && stx[0][0].getNumArgs > 0
      (acc.1 || (restricted && kind == "Lean.Parser.Attr.simp"),
       acc.2 || (kind.splitOn "norm_cast").length > 1)
    else if (stx.getKind.toString.splitOn "norm_cast").length > 1 then (acc.1, true)
    else acc
  stx.getArgs.foldl (fun a c => attributesIn c a) acc

/-- Names Lean makes for a structure or inductive type that are not lemmas anyone wrote. -/
def generatedLemma (n : Name) : Bool :=
  n.isInternalDetail || match n with
    | .str _ s => ["injEq", "inj", "sizeOf_spec", "noConfusion", "ctorIdx", "eq_def", "eq_unfold",
                   "induct", "induct_unfolding", "fun_cases", "fun_cases_unfolding", "mutual_induct",
                   "congr_simp"].contains s
    | _ => true

/-- The modifiers (docstring, `@[...]`, `private`, ...) of the declarations in a command. -/
partial def modifiersIn (stx : Syntax) : Array Syntax :=
  if stx.getKind == ``Lean.Parser.Command.declModifiers then #[stx] else stx.getArgs.flatMap modifiersIn

/-- Does a syntax tree contain the attribute `simp`, plain or `local`/`scoped`? -/
partial def hasSimpAttr (stx : Syntax) : Bool :=
  stx.getKind == `Lean.Parser.Attr.simp || stx.getArgs.any hasSimpAttr

/-- The lemmas named in every `attribute [simp] a b` command: (line, lemma, `local` or `scoped`?). -/
partial def simpAttributeLemmas (fm : FileMap) (t : InfoTree) : Array (Nat × Name × Bool) := Id.run do
  let some stx := commandStx? t | return #[]
  let mut out := #[]
  -- the `attribute` command may stand before or after `… in`
  let rec cmds (s : Syntax) : Array Syntax :=
    if s.getKind == ``Lean.Parser.Command.attribute then #[s]
    else if s.getKind == ``Lean.Parser.Command.in then cmds s[0] ++ cmds s[2] else #[]
  for c in cmds stx do
    unless hasSimpAttr c[2] do continue
    let ids := c[4].getArgs.filterMap (·.getPos?)
    for (_, ti) in namedConstants t do
      if let (some p, some n) := (ti.stx.getPos?, ti.expr.getAppFn.constName?) then
        if ids.contains p then
          let e := ((fm.toPosition p).line, n, (attributesIn c[2]).1)
          unless out.contains e do out := out.push e
  return out
where
  /-- Every identifier Lean read as a term in the tree, whatever its context. -/
  namedConstants : InfoTree → Array (Unit × TermInfo)
    | .context _ t => namedConstants t
    | .hole _ => #[]
    | .node i cs =>
      let here := match i with | .ofTermInfo ti => #[((), ti)] | _ => #[]
      cs.foldl (fun a c => a ++ namedConstants c) here

/-- One "decl" fact per declaration written in the file. -/
def declFacts (path : String) (fm : FileMap) (env : Environment) (cmds : Array Syntax)
    (tagged : Array (Nat × Name × Bool)) : IO Unit := do
  let ctx : Core.Context := { fileName := path, fileMap := fm, maxHeartbeats := 0 }
  let run {α} (x : MetaM α) : IO α := do return (← (Meta.MetaM.run' x).toIO ctx { env := env }).1
  -- commands: first and last line, their attributes
  let cmdAttrs := cmds.filterMap fun c => match c.getPos?, c.getTailPos? with
    | some p, some q => some (p, q, (modifiersIn c).foldl (fun a m => attributesIn m a) (false, false))
    | _, _ => none
  let simps ← run getSimpTheorems
  -- the written declarations
  let mut decls : Array (Name × ConstantInfo × DeclarationRange) := #[]
  for (n, ci) in env.constants.map₂.toList do
    if ((privateToUserName? n).getD n).isInternalDetail then continue
    if isAuxRecursor env n || isNoConfusion env n || ci matches .recInfo _ | .ctorInfo _ | .quotInfo _ then continue
    -- a `notation`, `macro` or `elab` command also makes definitions
    if [``ParserDescr, ``TrailingParserDescr, ``Macro, `Lean.PrettyPrinter.Unexpander,
        `Lean.PrettyPrinter.Delaborator.Delab].any (ci.type.getAppFn.constName? == some ·) then continue
    if let some r ← run (findDeclarationRanges? n) then decls := decls.push (n, ci, r.selectionRange)
  -- `attribute [simp] foo`, where `foo` is imported, or the attribute is `local` or `scoped`: the
  -- fact is placed at the command (`@[simp]` on a declaration is read below)
  for (line, n, restricted) in tagged do
    if let some ci := env.find? n then
      if ci matches .thmInfo _ then
        if restricted || (env.getModuleIdxFor? n).isSome then
          let fs : List (String × Json) := [("kind", "simp_attribute"), ("line", line), ("col", 0),
            ("name", toString n), ("simp", true), ("simp_global", !restricted)]
          emit (fs ++ (← run (simpFacts ci.type)))
  let isLemma (n : Name) (ci : ConstantInfo) : Bool :=
    ci matches .thmInfo _ && !generatedLemma ((privateToUserName? n).getD n) && !env.isProjectionFn n
  -- every constant a lemma of the file mentions, in its statement or proof
  let mut mentioned : NameSet := {}
  let mut characterized : NameSet := {}
  for (n, ci) in env.constants.map₂.toList do
    unless isLemma n ci do continue
    for c in ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[] do
      if c != n then mentioned := mentioned.insert c
    -- `… ↔ …` or `… = …`: what either side mentions
    let sides ← run <| forallTelescope ci.type fun _ b => do
      if b.isAppOfArity ``Iff 2 then return b.getAppArgs
      if b.isAppOfArity ``Eq 3 then return #[b.getArg! 1, b.getArg! 2]
      return #[]
    for s in sides do
      for c in s.getUsedConstants do characterized := characterized.insert c
  for (n, ci, r) in decls do
    let pos := fm.ofPosition r.pos
    let attrs := cmdAttrs.foldl (init := (false, false)) fun a (p, q, b) =>
      if p ≤ pos && pos < q then b else a
    let lemma? := isLemma n ci
    let kind := match ci with
      | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .inductInfo _ => "inductive"
      | .opaqueInfo _ => "opaque" | .axiomInfo _ => "axiom" | _ => "other"
    let isInst ← run (isInstance n)
    -- does its name stand there? (`@[simps]` and `@[to_additive]` make declarations of their own)
    let written := match (privateToUserName? n).getD n with
      | .str _ last =>
        let ident := String.ofList <| ((String.Pos.Raw.extract fm.source pos ⟨pos.byteIdx + 400⟩).toList).takeWhile
          fun c => !c.isWhitespace && !"({[:⦃".toList.contains c
        ident == last || ident.endsWith ("." ++ last) || (ident.replace "«" "").replace "»" "" == last
      | _ => false
    let add (fs new : List (String × Json)) := fs ++ new
    let mut fs : List (String × Json) :=
      [("kind", "decl"), ("line", r.pos.line), ("col", r.pos.column), ("name", toString ((privateToUserName? n).getD n)),
       ("written", written), ("decl", kind), ("private", isPrivateName n), ("instance", isInst),
       ("projection", env.isProjectionFn n), ("lemma", lemma?), ("mentioned", mentioned.contains n)]
    -- part of a Lean tool (`Expr`, `MetaM`, syntax): no lemma can be expected about it
    let types := #[ci.type] ++ match ci with
      | .inductInfo i => i.ctors.toArray.filterMap fun c => (env.find? c).map (·.type)
      | _ => #[]
    fs := add fs [("tool", Json.bool (types.any fun t => t.getUsedConstants.any (·.getRoot == `Lean)))]
    fs := add fs [("class_eq", Json.bool (← run (classEquality ci.type)))]
    if lemma? then
      let isSimp := simps.isLemma (.decl n) || simps.isLemma (.decl n (inv := true)) ||
        simps.isLemma (.decl n (post := false)) || attrs.1
      if isSimp then
        fs := add fs [("simp", true), ("simp_global", !attrs.1)]
        let inv := simps.isLemma (.decl n (inv := true)) && !simps.isLemma (.decl n)
        fs := add fs (← run (simpFacts ci.type inv))
      if attrs.2 then
        let noCoe ← run <| forallTelescope ci.type fun _ b =>
          (ruleSides b).allM fun (l, _) => return !(← mentionsCoe l)
        fs := add fs [("norm_cast_no_coe", noCoe)]
    -- C583 B: a decidability assumption of a lemma that its statement does not mention
    if ci matches .thmInfo _ then
      let unused ← run <| forallTelescope ci.type fun xs b => do
        let mut out := false
        for h : i in [:xs.size] do
          let d ← xs[i].fvarId!.getDecl
          unless d.binderInfo.isInstImplicit && (← isClass? d.type) == some ``Decidable do continue
          let later ← (xs.extract (i + 1) xs.size).anyM fun y => return (← inferType y).containsFVar d.fvarId
          unless later || b.containsFVar d.fvarId do out := true
        return out
      fs := add fs [("decidable_unused", unused)]
    -- C514 B: an instance assumption of a definition that neither its body nor its type uses
    if let .defnInfo v := ci then
      let (result, unused) ← run <| lambdaTelescope v.value fun xs b => do
        let result ← forallTelescope ci.type fun _ t =>
          return if t.isProp then "prop" else if t.isAppOf `Set then "set" else ""
        let mut out := false
        for h : i in [:xs.size] do
          let d ← xs[i].fvarId!.getDecl
          unless d.binderInfo.isInstImplicit do continue
          let some c ← isClass? d.type | continue
          unless [``Decidable, `Finite, `Fintype, ``Nonempty, ``Inhabited].contains c do continue
          let later ← (xs.extract (i + 1) xs.size).anyM fun y => return (← inferType y).containsFVar d.fvarId
          let inType := (← inferType b).containsFVar d.fvarId
          unless later || inType || b.containsFVar d.fvarId do out := true
        return (result, out)
      let reducible := (← run (getReducibilityStatus n)) matches .reducible
      fs := add fs [("result", result), ("abbrev", reducible), ("characterized", characterized.contains n),
                   ("instance_unused", unused && v.safety == .safe)]
    if ci matches .inductInfo _ then
      fs := add fs [("structure", Json.bool (isStructure env n))]
      -- C588 B: a class with fields, all of them proofs, that is not itself a proposition
      if isClass env n && isStructure env n then
        let fields := getStructureFieldsFlattened env n (includeSubobjectFields := false)
        let propValued ← run <| forallTelescope ci.type fun _ t => return t.isProp
        let allProofs ← run <| forallTelescope ci.type fun xs _ => do
          let us := ci.levelParams.map mkLevelParam
          withLocalDeclD `self (mkAppN (.const n us) xs) fun self =>
            fields.allM fun f => do
              try isProof (← mkProjection self f) catch _ => return false
        fs := add fs [("prop_class", !propValued && !fields.isEmpty && allProofs)]
    -- C129: the instance that makes a structure of this file usable as a function
    if isInst then
      let target ← run <| forallTelescope ci.type fun _ t => do
        let t ← instantiateMVars t
        unless [`FunLike, `DFunLike, ``CoeFun].any (t.isAppOf ·) && t.getAppNumArgs > 0 do return ""
        return match (t.getArg! 0).getAppFn.constName? with | some s => toString s | none => ""
      if target != "" then fs := add fs [("function_instance_of", target)]
    emit fs

/-- C14, C486: the places in the file where a declaration of the file is written by name (not where
it is declared). -/
partial def writtenRefs (env : Environment) (fm : FileMap) (acc : Std.HashSet (Name × Nat × Nat)) :
    InfoTree → Std.HashSet (Name × Nat × Nat)
  | .context _ t => writtenRefs env fm acc t
  | .hole _ => acc
  | .node i children =>
    let acc := match i with
      | .ofTermInfo ti => match ti.isBinder, ti.stx.getHeadInfo, ti.expr.getAppFn.constName? with
        | false, .original _ p _ _, some n =>
          if ti.stx.isIdent && (env.getModuleIdxFor? n).isNone then
            let q := fm.toPosition p; acc.insert (n, q.line, q.column)
          else acc
        | _, _, _ => acc
      | _ => acc
    children.foldl (writtenRefs env fm) acc

/-- C14: the places where local names are bound and used: (variable, line, column, bound here?). -/
partial def localPlaces (fm : FileMap) (acc : Array (FVarId × Nat × Nat × Bool)) :
    InfoTree → Array (FVarId × Nat × Nat × Bool)
  | .context _ t => localPlaces fm acc t
  | .hole _ => acc
  | .node i children =>
    let acc := match i with
      | .ofTermInfo ti => match ti.expr, lineCol fm ti.stx with
        | .fvar x, some (l, c) => acc.push (x, l, c, ti.isBinder)
        | _, _ => acc
      | _ => acc
    children.foldl (localPlaces fm) acc

/-- C14: one "used_once" fact per place that binds a local name used at exactly one other place. One
place can bind several variables (a tactic that changes `h` makes a new one): their uses are joined. -/
def usedOnce (places : Array (FVarId × Nat × Nat × Bool)) : IO Unit := do
  let mut uses : Std.HashMap FVarId (Array (Nat × Nat)) := {}
  let mut binds : Std.HashMap (Nat × Nat) (Array FVarId) := {}
  for (x, l, c, bound) in places do
    if bound then binds := binds.insert (l, c) ((binds.getD (l, c) #[]).push x)
    else uses := uses.insert x ((uses.getD x #[]).push (l, c))
  for ((l, c), xs) in binds.toList do
    let at_ := xs.toList.eraseDups.foldl (fun (s : Std.HashSet (Nat × Nat)) x => s.insertMany (uses.getD x #[])) {}
    if (at_.erase (l, c)).size == 1 then emit [("kind", "used_once"), ("line", l), ("col", c)]

/-! ### Equalities of instances written inside proofs (C91) -/

/-- Every `have`-family binding or written equality whose type is, or whose term is, an equality
between terms of a class. -/
partial def classEqualities (fm : FileMap) (ci? : Option ContextInfo) (seen : IO.Ref (Std.HashSet Nat)) :
    InfoTree → IO Unit
  | .context pci t => classEqualities fm (pci.mergeIntoOuter? ci?) seen t
  | .hole _ => pure ()
  | .node info children => do
    if let (some ci, .ofTermInfo ti) := (ci?, info) then
      if let some (line, col) := lineCol fm ti.stx then
        unless (← seen.get).contains line do
          let bad ← (try ci.runMetaM ti.lctx do
              let e ← instantiateMVars ti.expr
              let isEq (t : Expr) : MetaM Bool := do
                unless t.isAppOfArity ``Eq 3 || t.isAppOfArity ``Ne 3 || t.isAppOfArity ``HEq 4 do return false
                return (← isClass? (← instantiateMVars (t.getArg! 0))).isSome
              if ← isEq e then return true
              if ti.isBinder && e.isFVar then return ← classEquality (← instantiateMVars (← inferType e))
              return false
            catch _ => pure false)
          if bad then
            seen.modify (·.insert line)
            emit [("kind", "class_eq"), ("line", line), ("col", col)]
    for c in children do classEqualities fm ci? seen c

/-! ### Binders already in scope (C246): read from the parsed syntax -/

/-- One binder as written: its name (none for an anonymous instance `[Group α]`), its bracket, its
type's text (spaces made single) and its line. -/
structure WrittenBinder where
  name : Option Name
  bracket : String
  type : String
  words : Array Name
  line : Nat
  deriving Inhabited

partial def identsOf (stx : Syntax) (acc : Array Name := #[]) : Array Name :=
  match stx with
  | .ident _ _ n _ => acc.push n
  | .node _ _ args => args.foldl (fun a s => identsOf s a) acc
  | _ => acc

def textOf (stx : Syntax) : String :=
  " ".intercalate (((stx.reprint.getD "").split (·.isWhitespace)).toList.map (·.toString) |>.filter (· != ""))

def writtenBinders (fm : FileMap) (b : Syntax) : Array WrittenBinder :=
  let line := ((lineCol fm b).map (·.1)).getD 0
  let k := b.getKind
  if k == ``Lean.Parser.Term.instBinder then
    let named := b[1].getNumArgs > 0
    #[{ name := if named then some b[1][0].getId else none, bracket := "[", type := textOf b[2],
        words := identsOf b[2], line }]
  else if [``Lean.Parser.Term.explicitBinder, ``Lean.Parser.Term.implicitBinder,
           ``Lean.Parser.Term.strictImplicitBinder].contains k then
    if b[2].getNumArgs < 2 then #[] else       -- no type written: `variable (x)` only changes brackets
      b[1].getArgs.map fun x =>
        { name := some x.getId, bracket := b[0].getAtomVal, type := textOf b[2][1],
          words := identsOf b[2][1], line := ((lineCol fm x).map (·.1)).getD line }
  else #[]

partial def findSig? (stx : Syntax) : Option Syntax :=
  if [``Lean.Parser.Command.declSig, ``Lean.Parser.Command.optDeclSig].contains stx.getKind then some stx
  else stx.getArgs.findSome? findSig?

/-- One "redeclared" fact per binder of a declaration that repeats, letter for letter, a `variable`
in scope there: same name, same bracket, same type (an anonymous instance: same class). Not counted:
a binder whose type mentions a name the declaration has bound anew, differently (then it is about
another object), and a `variable` left out with `omit`. -/
partial def redeclared (fm : FileMap) (cmds : Array Syntax) : IO Unit := do
  let scopes ← IO.mkRef (#[#[]] : Array (Array WrittenBinder))
  let rec go (c : Syntax) : IO Unit := do
    let k := c.getKind
    if k == ``Lean.Parser.Command.in then
      let old ← scopes.get
      go c[0]; go c[2]
      scopes.set old
    else if k == ``Lean.Parser.Command.namespace || k == ``Lean.Parser.Command.section then
      -- `namespace A.B` is closed by one `end A.B`
      scopes.modify (·.push #[])
    else if k == ``Lean.Parser.Command.end then
      scopes.modify fun s => if s.size > 1 then s.pop else s
    else if k == ``Lean.Parser.Command.variable then
      let bs := c[1].getArgs.flatMap (writtenBinders fm)
      scopes.modify fun s => s.modify (s.size - 1) (· ++ bs)
      -- `variable (x)`: the bracket of `x` changes
      for b in c[1].getArgs do
        if b[2].getNumArgs < 2 && b.getKind != ``Lean.Parser.Term.instBinder then
          let names := identsOf b
          scopes.modify (·.map (·.map fun w =>
            if w.name.any names.contains then { w with bracket := b[0].getAtomVal } else w))
    else if k == ``Lean.Parser.Command.omit then
      let gone := c[1].getArgs.map textOf
      scopes.modify (·.map (·.filter fun w => !gone.contains s!"[{w.type}]"))
    else if let some sig := findSig? c then
      let inScope := (← scopes.get).flatten
      let mut anew : Array Name := #[]
      for w in sig[0].getArgs.flatMap (writtenBinders fm) do
        let last := inScope.filter (fun v => v.name == w.name && (w.name.isSome || v.type == w.type)) |>.back?
        let same := match last with
          | some v => v.type == w.type && v.bracket == w.bracket && !w.words.any anew.contains
          | none => false
        if same then
          emit [("kind", "redeclared"), ("line", w.line), ("col", 0),
                ("name", (w.name.map toString).getD s!"[{w.type}]")]
        else if let some n := w.name then anew := anew.push n
  for c in cmds do go c

/-! ### `synthInstance` in a loop (C783): read from the parsed syntax -/

/-- Names a piece of `do` code binds or changes: what is written before `:=`, `←`, `=>` in every
`let`, reassignment, `for`, `fun` or `match` alternative. -/
partial def boundNames (stx : Syntax) (acc : Std.HashSet Name := {}) : Std.HashSet Name := Id.run do
  let k := stx.getKind.toString
  let mut acc := acc
  if ["letIdDecl", "letIdDeclNoBinders", "letPatDecl", "letEqnsDecl", "haveIdDecl", "doIdDecl",
      "doPatDecl", "doForDecl", "matchAlt", "basicFun"].any (k.endsWith ·) then
    for a in stx.getArgs do
      if a.isAtom && [":=", "←", "<-", "=>", "↦", "in"].contains a.getAtomVal then break
      acc := acc.insertMany (identsOf a)
  for a in stx.getArgs do acc := boundNames a acc
  return acc

/-- One "loop_synth" fact per `synthInstance`/`synthInstanceQ` call written in the body of a `for`
loop whose arguments mention no name the loop binds or changes. -/
partial def loopSynth (fm : FileMap) (inLoop : Option (Std.HashSet Name)) (stx : Syntax) : IO Unit := do
  let mut inLoop := inLoop
  if stx.getKind == ``Lean.Parser.Term.doFor then
    -- every enclosing loop's names count: only the innermost loop must not matter, so take its own
    inLoop := some (boundNames stx)
  if let some names := inLoop then
    if stx.getKind == ``Lean.Parser.Term.app then
      if let .str _ f := stx[0].getId then
        if ["synthInstance", "synthInstanceQ"].contains f
            && !(identsOf stx[1]).any (fun n => names.contains n || names.contains n.getRoot) then
          if let some (line, col) := lineCol fm stx then
            emit [("kind", "loop_synth"), ("line", line), ("col", col)]
  for c in stx.getArgs do loopSynth fm inLoop c

/-! ### Backticked spans that are not Lean (C399) -/

/-- Can `s` be read as Lean in this environment? As a term; or, to be safe, as something that is
Lean but not a term by itself: a tactic, a command, binders, a typing `x : α`, a rewrite list, a
goal, function arguments, a `match` alternative, or anything starting with a tactic or command word. -/
def readsAsLean (env : Environment) (s : String) : Bool :=
  let ok (cat : Name) (t : String) := (Parser.runParserCategory env cat t).toBool
  let first := String.ofList (s.toList.takeWhile fun c => !c.isWhitespace && !"[(⟨{".toList.contains c)
  let starts (cat : Name) := match Parser.getCategory (Parser.parserExtension.getState env).categories cat with
    | some c => c.tables.leadingTable.contains (.mkSimple first)
    | none => false
  ok `term s || ok `term s!"({s})" || ok `tactic s || ok `command s || ok `term s!"∀ {s}, True"
    || ok `term s!"fun {s}" || ok `term s!"f {s}" || ok `tactic s!"rw [{s}]" || ok `tactic s!"simp {s}"
    || ok `term s!"x {s}" || ok `term s!"{s} x" || ok `command s!"@{s} example : True := trivial"
    || ok `command s!"example {s} := x" || starts `tactic || starts `command
    || s.startsWith "⊢" || s.startsWith "|" || s.startsWith "@["

/-- Does `s` use a symbol that no notation of this environment has (`∑` without the import)? Then
Lean cannot tell whether `s` is valid, and nothing is reported. -/
def unknownSymbol (env : Environment) (s : String) : Bool :=
  let tokens := Parser.getTokenTable env
  s.toList.any fun c => c.toNat > 127 && !isLetterLike c && !isSubScriptAlnum c &&
    (tokens.matchPrefix c.toString 0).isNone && !(tokens.findPrefix c.toString).size > 0

/-- The spans to check, one JSON list `[line, col, text]` per line of the file `args[1]`
(info_checks.py finds them). A span is reported only if it cannot be read in any of these
environments: at the end of the file, with every scoped notation of the imports switched on, or at
the command that follows its comment (local notation). -/
def unreadableSpans (fm : FileMap) (env : Environment) (envs : Array (Nat × Environment))
    (spans : String) : IO Unit := do
  let all := (Parser.parserExtension.ext.toEnvExtension.getState env).state.scopedEntries.map.toList.foldl
    (fun e (ns, _) => Parser.parserExtension.activateScoped e ns) env
  for l in spans.splitOn "\n" do
    if l.isEmpty then continue
    let j ← IO.ofExcept (Json.parse l)
    let line ← IO.ofExcept ((← IO.ofExcept (j.getArrVal? 0)).getNat?)
    let col ← IO.ofExcept ((← IO.ofExcept (j.getArrVal? 1)).getNat?)
    let s ← IO.ofExcept ((← IO.ofExcept (j.getArrVal? 2)).getStr?)
    let next := (envs.find? (·.1 ≥ line)).map (·.2)
    let before := (envs.filter (·.1 < line)).back?.map (·.2)
    unless unknownSymbol all s || readsAsLean all s || readsAsLean env s || (next.any (readsAsLean · s)) ||
        (before.any (readsAsLean · s)) do
      emit [("kind", "unreadable"), ("line", line), ("col", col), ("text", s)]
  let _ := fm

unsafe def main (args : List String) : IO Unit := do
  let path := args[0]!
  let input ← IO.FS.readFile path
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let inputCtx := Parser.mkInputContext input path
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let opts := Options.empty |>.setBool `Elab.async false
  let (env, messages) ← processHeader header opts messages inputCtx
  let cmdState := Command.mkState env messages opts
  let cmdState := { cmdState with infoState := { cmdState.infoState with enabled := true } }
  let s ← IO.processCommands inputCtx parserState cmdState
  let fm := inputCtx.fileMap
  let seen ← IO.mkRef ({} : Std.HashSet String)
  for t in s.commandState.infoState.trees do
    walk fm seen none t
    numGoals fm (writtenGoals {} t) none none #[] t
    if let some stx := commandStx? t then
      byBlocks fm false stx
  let mut uses : Std.HashSet Use := {}
  for t in s.commandState.infoState.trees do
    uses := treeUses fm uses t
    if let some stx := commandStx? t then
      uses := syntaxUses s.commandState.env fm uses stx
  indirectUses path fm s.commandState.env uses
  let env := s.commandState.env
  let trees := s.commandState.infoState.trees.toArray
  let cmds := trees.filterMap commandStx?
  declFacts path fm env cmds (trees.flatMap (simpAttributeLemmas fm))
  let refs := trees.foldl (writtenRefs env fm) {}
  for (n, line, col) in refs.toList do
    emit [("kind", "ref"), ("line", line), ("col", col), ("name", toString ((privateToUserName? n).getD n))]
  usedOnce (trees.foldl (localPlaces fm) #[])
  let seenEq ← IO.mkRef ({} : Std.HashSet Nat)
  for t in trees do classEqualities fm none seenEq t
  redeclared fm cmds
  for c in cmds do loopSynth fm none c
  if let some spanFile := (args[1]? : Option String) then
    let envs := trees.filterMap fun t => match t with
      | .context (.commandCtx c) t' => (commandStx? t').bind (lineCol fm ·) |>.map fun (l, _) => (l, c.env)
      | _ => none
    unreadableSpans fm env envs (← IO.FS.readFile spanFile)
  -- structures declared in this file: their fields, and whether each is a proof
  for (n, _) in env.constants.map₂.toList do
    if isStructure env n then
      -- line: where Lean recorded the structure's name (not its doc comment); 0 if unknown
      let (ranges, _) ← (Meta.MetaM.run' (findDeclarationRanges? n)).toIO
        { fileName := path, fileMap := fm } { env := env }
      let declLine := (ranges.map (·.selectionRange.pos.line)).getD 0
      for f in getStructureFields env n do
        let some proj := getProjFnForField? env n f | continue
        let some pinfo := env.find? proj | continue
        let (isP, _) ← (Meta.MetaM.run' (forallTelescope pinfo.type fun _ b => isProp b)).toIO
          { fileName := path, fileMap := fm } { env := env }
        -- line: the structure's (or class's) name; the Python side looks for the field's own
        -- line below it
        emit [("kind", "field"), ("line", declLine), ("col", 0),
              ("structure", toString n), ("name", toString f), ("prop", isP)]
      -- its direct parents (`extends A, B`) and the fields each brings, all levels down (C609)
      for par in getStructureParentInfo env n do
        let fs := getStructureFieldsFlattened env par.structName (includeSubobjectFields := false)
        emit [("kind", "parent"), ("line", declLine), ("col", 0), ("structure", toString n),
              ("parent", toString par.structName),
              ("fields", Json.arr (fs.map fun f => Json.str (toString f)))]
  let errs := s.commandState.messages.toList.filter (·.severity == .error)
  IO.eprintln s!"infofacts: {s.commandState.infoState.trees.size} trees, {errs.length} errors"
