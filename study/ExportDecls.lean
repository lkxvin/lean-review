/-
Export every declaration of compiled Mathlib (snapshot S) as one JSON line, for the coverage programs.
Run from the mathlib4 checkout:
  lake env lean <path>/ExportDecls.lean
Writes the path given by the environment variable EXPORT_OUT (default: decls.jsonl in the working directory).
Generated declarations (structure projections, `to_additive` copies, ...) are kept; the Python side
groups them by source range to count written declarations.
-/
import Mathlib

open Lean Meta

set_option maxHeartbeats 0

/-- Head constant of an expression, as a string ("" if none). -/
def headName (e : Expr) : String :=
  match e.getAppFn.constName? with
  | some n => n.toString
  | none => if e.isForall then "→" else if e.isSort then "Sort" else ""

def kindOf (env : Environment) (n : Name) : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"
  | .inductInfo _ => if isClass env n then "class" else if isStructure env n then "structure" else "inductive"
  | .defnInfo d =>
    match d.hints with
    | .abbrev => "abbrev"
    | _ => "def"

/-- Constants in a proof/definition value that some coverage specs ask about. -/
def watched (n : Name) : Bool :=
  let s := n.toString
  s.startsWith "Classical." || (s.splitOn "Nontrivial").length > 1 || s.startsWith "Decidable"
    || (s.splitOn "Fintype").length > 1 || (s.splitOn "Finite").length > 1

/-- Fingerprint of a declaration's type for duplicate detection: structural hash (bound-variable names
are ignored by `Expr.hash`), with universe parameters renamed positionally and the binder kinds
(explicit/implicit/instance) appended, so `foo {a}` and `foo' (a)` are not counted as duplicates. -/
def typeKey (ci : ConstantInfo) : String :=
  let ls := (List.range ci.levelParams.length).map fun i => Level.param (Name.mkSimple s!"u{i}")
  let ty := ci.type.instantiateLevelParams ci.levelParams ls
  let rec bis : Expr → String
    | .forallE _ _ b bi => (match bi with
        | .default => "e" | .implicit => "i" | .strictImplicit => "s" | .instImplicit => "c") ++ bis b
    | _ => ""
  s!"{ty.hash}-{bis ty}"

/-- The constant a value is (up to eta), e.g. `theorem foo : T := bar` gives `bar`. -/
def valueConst (ci : ConstantInfo) : String :=
  match ci.value? (allowOpaque := true) with
  | some v => match v.eta.getAppFn with
    | .const c _ => if v.eta.isConst then c.toString else ""
    | _ => ""
  | none => ""

/-- `modNames` is `env.header.moduleNames`, read once by the caller: Lean rebuilds that array (one
entry per imported module) on every use, which made the export slow when read per declaration. -/
def declJson (simps : SimpTheorems) (modNames : Array Name) (n : Name) (ci : ConstantInfo) :
    MetaM (Option Json) := do
  let env ← getEnv
  let some idx := env.getModuleIdxFor? n | return none
  let mod := modNames[idx.toNat]!
  unless (`Mathlib).isPrefixOf mod do return none
  let some rng ← findDeclarationRanges? n | return none
  let kind := kindOf env n ci
  let isInst ← isInstance n
  -- binders and conclusion of the statement
  let (binders, concl, conclEqType) ← forallTelescope ci.type fun xs body => do
    let bs ← xs.mapM fun x => do
      let d ← x.fvarId!.getDecl
      let ty := d.type
      let cls ← (do return (← isClass? ty).map (fun (c : Name) => c.toString)) <|> pure none
      return Json.mkObj [
        ("bi", toJson (match d.binderInfo with
          | .default => "explicit" | .implicit => "implicit"
          | .strictImplicit => "strict" | .instImplicit => "inst")),
        ("head", toJson (headName ty)),
        ("class", toJson cls),
        ("prop", toJson (← (isProp ty <|> pure false)))]
    let eqTy := if body.isAppOfArity ``Eq 3 then headName body.appFn!.appFn!.appArg! else ""
    return (bs, headName body, eqTy)
  let typeConsts := ci.type.getUsedConstants.map (fun (c : Name) => c.toString)
  let valConsts := match ci.value? (allowOpaque := true) with
    | some v => (v.getUsedConstants.filter watched).map (fun (c : Name) => c.toString)
    | none => #[]
  return some <| Json.mkObj [
    ("name", toJson n.toString),
    ("kind", toJson kind),
    ("module", toJson mod.toString),
    ("line", toJson rng.range.pos.line), ("col", toJson rng.range.pos.column),
    ("end_line", toJson rng.range.endPos.line), ("end_col", toJson rng.range.endPos.column),
    ("instance", toJson isInst),
    ("simp", toJson (simps.isLemma (.decl n) || simps.isDeclToUnfold n || simps.toUnfoldThms.contains n)),
    ("private", toJson (isPrivateName n)),
    ("protected", toJson (isProtected env n)),
    ("noncomputable", toJson (isNoncomputable env n)),
    ("internal", toJson n.isInternalDetail),
    ("binders", Json.arr binders),
    ("concl", toJson concl),
    ("concl_eq_type", toJson conclEqType),
    ("type_consts", toJson typeConsts),
    ("value_watched", toJson valConsts),
    ("type_key", toJson (typeKey ci)),
    ("value_const", toJson (valueConst ci))]

#eval show MetaM Unit from do
  let out := (← IO.getEnv "EXPORT_OUT").getD "decls.jsonl"
  let h ← IO.FS.Handle.mk out .write
  let simps ← getSimpTheorems
  let env ← getEnv
  let modNames := env.header.moduleNames
  let mut n := 0
  let mut errs := 0
  for (name, ci) in env.constants.toList do
    try
      if let some j ← declJson simps modNames name ci then
        h.putStrLn j.compress
        n := n + 1
    catch _ =>
      errs := errs + 1
  h.flush
  -- theorems outside Mathlib (Lean core, Std, Batteries, ...), for "already exists upstream" checks
  let ext ← IO.FS.Handle.mk ((← IO.getEnv "EXPORT_EXT").getD "ext_types.tsv") .write
  for (name, ci) in env.constants.toList do
    if let .thmInfo _ := ci then
      if name.isInternalDetail then continue
      let some idx := env.getModuleIdxFor? name | continue
      unless (`Mathlib).isPrefixOf modNames[idx.toNat]! do
        ext.putStrLn s!"{typeKey ci}	{name}"
  ext.flush
  IO.println s!"exported {n} declarations, {errs} errors, to {out}"
