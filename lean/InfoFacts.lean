/-
Re-elaborate ONE Lean file with the info tree on, and print facts that only exist while Lean
checks the code (Lean Review, `[elaboration]` conventions; new, not from the convention study).

Run from the project root (the file's imports must be built):
  lake env lean --run InfoFacts.lean <file.lean>
Prints one JSON object per line:
  {"kind":"local", ...}     a name introduced by a tactic `have`/`let`/`haveI`/`letI`: is its type a
                            proposition? a class?                               (C18, C26, C559)
  {"kind":"shadow", ...}    a tactic step introducing a name already in the local context (C272)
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
    if let some stx := commandStx? t then
      byBlocks fm false stx
  -- structures declared in this file: their fields, and whether each is a proof
  let env := s.commandState.env
  for (n, _) in env.constants.map₂.toList do
    if isStructure env n then
      for f in getStructureFields env n do
        let some proj := getProjFnForField? env n f | continue
        let some pinfo := env.find? proj | continue
        let (isP, _) ← (Meta.MetaM.run' (forallTelescope pinfo.type fun _ b => isProp b)).toIO
          { fileName := path, fileMap := fm } { env := env }
        -- line 0: the Python side finds the structure's line in the source
        emit [("kind", "field"), ("line", 0), ("col", 0),
              ("structure", toString n), ("name", toString f), ("prop", isP)]
      -- its direct parents (`extends A, B`) and the fields each brings, all levels down (C609);
      -- line: where Lean recorded the structure's name (not its doc comment)
      let (ranges, _) ← (Meta.MetaM.run' (findDeclarationRanges? n)).toIO
        { fileName := path, fileMap := fm } { env := env }
      let declLine := (ranges.map (·.selectionRange.pos.line)).getD 0
      for par in getStructureParentInfo env n do
        let fs := getStructureFieldsFlattened env par.structName (includeSubobjectFields := false)
        emit [("kind", "parent"), ("line", declLine), ("col", 0), ("structure", toString n),
              ("parent", toString par.structName),
              ("fields", Json.arr (fs.map fun f => Json.str (toString f)))]
  let errs := s.commandState.messages.toList.filter (·.severity == .error)
  IO.eprintln s!"infofacts: {s.commandState.infoState.trees.size} trees, {errs.length} errors"
