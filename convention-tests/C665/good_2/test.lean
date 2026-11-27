/-
Copyright (c) 2017 Mario Carneiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro, Yury Kudryashov, Floris van Doorn, Jon Eugster, Bryan Gin-ge Chen,
Jovan Gerbscheid
-/
module

public meta import Lean.Compiler.NoncomputableAttr
public meta import Lean.Elab.App
public meta import Lean.Meta.Tactic.Ext
public meta import Lean.Meta.Tactic.Rfl
public meta import Lean.Meta.Tactic.Symm
public meta import Lean.Meta.CoeAttr
public meta import Mathlib.Lean.Meta.Simp
public import Batteries.Lean.NameMapAttribute
public import Batteries.Tactic.Alias
public import Batteries.Tactic.Trans
public import Mathlib.Tactic.Eqns
public import Mathlib.Tactic.Translate.Attributes
public import Mathlib.Tactic.Translate.GuessName
public import Mathlib.Tactic.Translate.Reorder
public import Mathlib.Tactic.Translate.UnfoldBoundary

/-!
# The translation attribute.

Implementation of the translation attribute. This is used for `@[to_additive]` and `@[to_dual]`.
See the docstring of `to_additive` for more information
-/

public meta section

open Lean Meta Elab Command Std

namespace Mathlib.Tactic.Translate
open Translate -- currently needed to enable projection notation

/-- `(attr := ...)` applies the given attributes to the original and the translated declaration.
In the case of `to_additive`, we may want to apply it multiple times,
(such as in `a ^ n` -> `n • a` -> `n +ᵥ a`). In this case, you should use the syntax
`to_additive (attr := some_other_attr, to_additive)`, which will apply `some_other_attr` to all
three generated declarations.
-/
syntax attrOption := &"attr" " := " Parser.Term.attrInstance,*

syntax reorderOption := &"reorder" " := " translateReorder
attribute [inherit_doc reorder] reorderOption

/--
the `(relevant_arg := ...)` option tells which argument to look at to determine whether to
translate this constant. This is inferred automatically,
but it can also be overwritten using this syntax.

If there are multiple possible arguments, we typically tag the first one.
If this argument contains a fixed type, this declaration will not be translated.
See the Heuristics section of the `to_additive` doc-string for more details.

When it cannot be inferred automatically, it is presumed that the first argument is relevant.

Use `(relevant_arg := _)` to indicate that there is no relevant argument.

Implementation note: we only allow exactly 1 relevant argument, even though some declarations
(like `Prod.instGroup`) have multiple relevant arguments.
The reason is that whether we translate a declaration is an all-or-nothing decision, and
we will not be able to translate declarations that (e.g.) talk about multiplication on `ℕ × α`
anyway.
-/

syntax relevantArgOption := &"relevant_arg" " := " hole <|> ident <|> num
/--
`(dont_translate := ...)` takes a list of type variables (separated by spaces) that should not be
considered for translation. For example in
```
lemma foo {α β : Type} [Group α] [Group β] (a : α) (b : β) : a * a⁻¹ = 1 ↔ b * b⁻¹ = 1
```
we can choose to only translate `α` by writing `to_additive (dont_translate := β)`.
-/

syntax dontTranslateOption := &"dont_translate" " := " (ident <|> num)+

syntax renameRule := ident (" → " <|> " ↔ ") ident

attribute [nolint docBlame] renameRule

/--
The `(rename := ...)` option takes a comma-separated list of rename rules of the form
`oldName → newName` specifying the argument names of the translated constant. The syntax
`firstName ↔ secondName` can also be used for swapping two argument names.
-/
syntax renameOption := &"rename" " := " renameRule,+

syntax bracketedOption := "(" attrOption <|> reorderOption <|>
  relevantArgOption <|> dontTranslateOption <|> renameOption ")"

/-- A hint about the translated declaration

- `existing` indicates that the translated form of the declaration is a pre-existing declaration.
  This is useful when the value cannot be translated, either because of a limitation in the
  translation heuristics, or because the value/proof is genuinely different.

- `self` indicates that the declaration translates to itself, up to some reordering of arguments.
  If no arguments are reordered then the attribute is redundant, which the `translateRedundant`
  linter will warn about.

- `none` indicates that the translated declaration should not get a user-facing name,
  instead being named like an auxiliary declaration. This is particularly useful for `to_dual` when
  using the `reassoc` attribute, because the dual of a right associated term is left associated,
  but we only want user-facing lemmas with right associated terms.
-/
syntax translationHint := (ppSpace (&"existing" <|> &"self" <|> &"none"))?

syntax attrArgs :=
  translationHint (ppSpace bracketedOption)* (ppSpace ident)? (ppSpace (str <|> docComment))?

-- We omit a doc-string on these syntaxes to instead show the `to_additive` or `to_dual` doc-string
attribute [nolint docBlame] attrArgs bracketedOption

initialize registerTraceClass `translate
initialize registerTraceClass `translate_detail

/-- Linter, mostly used by translate attributes, that checks that the source declaration doesn't
have certain attributes -/
register_option linter.existingAttributeWarning : Bool := {
  defValue := true
  descr := "Linter, mostly used by translate attributes, that checks that the source declaration \
    doesn't have certain attributes" }

/-- Linter used by translate attributes that checks if the given declaration name is
    equal to the automatically generated name -/
register_option linter.translateGenerateName : Bool := {
  defValue := true
  descr := "Linter used by translate attributes that checks if the given declaration name is \
    equal to the automatically generated name" }

/-- Linter to check whether the user correctly specified that the translated declaration already
exists -/
register_option linter.translateExisting : Bool := {
  defValue := true
  descr := "Linter used by translate attributes that checks whether the user correctly specified
    that the translated declaration already exists" }

/-- Linter used by translate attributes that checks if the given reorder is
    equal to the automatically generated name -/
register_option linter.translateReorder : Bool := {
  defValue := true
  descr := "Linter used by translate attributes that checks if the given reorder is \
    equal to the automatically generated one" }

/-- Linter used by translate attributes that checks if the `relevant_arg` is
automatically generated. -/
register_option linter.translateRelevantArg : Bool := {
  defValue := true
  descr := "Linter used by translate attributes that checks if the relevant_arg is \
    automatically generated" }

/-- Linter used by translate attributes that checks if the attribute was already applied -/
register_option linter.translateOverwrite : Bool := {
  defValue := true
  descr := "Linter used by translate attributes that checks if the attribute was already applied" }

/-- Linter used by translate attributes that checks if the attribute is redundant -/
register_option linter.translateRedundant : Bool := {
  defValue := true
  descr := "Linter used by translate attributes that checks if the attribute is redundant" }

/-- Linter used by translate attributes that warns when a translation was not added
because of being invalid. -/
register_option linter.translate.warnInvalid : Bool := {
  defValue := true
  descr := "Linter used by translate attributes that warns when a translation was not added
    because of being invalid." }

/-- `RelevantArg` represents an optional argument that should be checked to determine
whether or not to translate the given constant. -/
inductive RelevantArg where
  /-- No argument needs to be checked. This is specified with `(relevant_arg := _)`. -/
  | noArg
  /-- Argument `n` needs to be checked. This is specified with `(relevant_arg := n)`. -/
  | arg (n : Nat)
  deriving BEq, Inhabited

/-- Combine two known `RelevantArg`s by taking the smallest value of the two.
Recall that if there are multiple relevant arguments, `relevant_arg` is set to the smallest one. -/
private def RelevantArg.min : RelevantArg → RelevantArg → RelevantArg
  | .arg x, .arg y => .arg (x.min y)
  | x, .noArg => x
  | .noArg, y => y

instance : ToMessageData RelevantArg where
  toMessageData
    | .arg n => m!"{n + 1}"
    | .noArg => "_"

/-- `TranslationInfo` stores the information of how to translate a constant. -/
structure TranslationInfo where
  /-- The name that we are translating to. -/
  translation : Name
  /-- The arguments that should be reordered when translating, using disjoint cycle notation. -/
  reorder : Reorder := {}
  /-- The argument used to determine whether this constant should be translated. -/
  relevantArg : RelevantArg := .arg 0

/-- `TranslateData` is a structure that holds all data required for a translation attribute. -/
structure TranslateData : Type where
  /-- An attribute that tells that certain arguments of this definition are not
  involved when translating.
  This helps the translation heuristic by also transforming definitions if `ℕ` or another
  fixed type occurs as one of these arguments. -/
  ignoreArgsAttr : NameMapExtension (List Nat)
  /-- The global `do_translate`/`dont_translate` attributes specify whether operations on
  a given type should be translated. `dont_translate` can be used for types that are translated,
  such as `MonoidAlgebra` -> `AddMonoidAlgebra`, or for fixed types, such as `Fin n`/`ZMod n`.
  `do_translate` is for types without arguments, like `Unit` and `Empty`, where the structure on it
  can be translated.

  Note: The name generation is not aware of `dont_translate`, so if some part of a lemma is not
    translated thanks to this, you generally have to specify the translated name manually.
  -/
  doTranslateAttr : NameMapExtension Bool
  /-- The `insert_cast`/`insert_cast_fun` attributes create an abstraction boundary for the tagged
  constant when translating it. For example, `Set.Icc`, `Monotone`, `DecidableLT`, `WCovBy` are all
  morally self-dual, but their definition is not self-dual. So, in order to allow these constants
  to be self-dual, we need to not unfold their definition in the proof term that we translate. -/
  unfoldBoundaries? : Option UnfoldBoundary.UnfoldBoundaryExt := none
  /-- `translations` stores all of the constants that have been tagged with this attribute,
  and maps them to their translation. -/
  translations : NameMapExtension TranslationInfo
  /-- The name of the attribute, for example `to_additive` or `to_dual`. -/
  attrName : Name
  /-- If `changeNumeral := true`, then try to translate the number `1` to `0`. -/
  changeNumeral : Bool
  /-- When `isDual := true`, every translation `A → B` will also give a translation `B → A`. -/
  isDual : Bool
  guessNameExt : GuessName.GuessNameExt

attribute [inherit_doc GuessName.GuessNameExt] TranslateData.guessNameExt

/-- Get the translation for the given name. -/
def findTranslation? (env : Environment) (t : TranslateData) : Name → Option TranslationInfo :=
  t.translations.find? env

/-- Get the translation name for the given name. -/
def findTranslationName? (env : Environment) (t : TranslateData) (n : Name) : Option Name :=
  (findTranslation? env t n).map (·.translation)

/-- Check if the given constant exists in the environment, also checking for reserved names.
This function is based on `Lean.realizeGlobalName`. -/
private def realizeGlobalConst (c : Name) : CoreM Bool := do
  let env ← getEnv
  if env.contains c then
    return true
  unless isReservedName env c do
    return false
  try
    executeReservedNameAction c
    return (← getEnv).containsOnBranch c
  catch ex =>
    logError m!"Failed to realize constant {c}:{indentD ex.toMessageData}"
    return false

/-- Get the translation for the given name,
falling back to translating a prefix of the name if the full name can't be translated.
This allows translating automatically generated declarations such as `IsRegular.casesOn`.
We make sure that the new constant is realized. -/
def findPrefixTranslation? (n : Name) (t : TranslateData) : CoreM (Option TranslationInfo) := do
  let env ← getEnv
  if let some info := findTranslation? env t n then
    return info
  let .str n postFix := n | return none
  let some info := go env n [postFix] | return none
  unless ← realizeGlobalConst info.translation do return none
  return info
where
  /-- Loop through the prefixes of `n` to try to find a translation.
  In such a case, we inherit the `relevantArg` option from the translation. -/
  go (env : Environment) (n : Name) (postFixes : List String) : Option TranslationInfo := Id.run do
  if let some info := findTranslation? env t n then
    return some {
      translation := postFixes.foldl .str info.translation
      relevantArg := info.relevantArg }
  if isPrivateName n then
    if let some info := findTranslation? env t (privateToUserName n) then
      return some {
        translation := postFixes.foldl .str (mkPrivateName env info.translation)
        relevantArg := info.relevantArg }
  let .str n postFix := n | return none
  return go env n (postFix :: postFixes)

/-- Add a translation to the translations map. If the translation attribute is dual,
also add the reverse translation. -/
def insertTranslation (t : TranslateData) (src tgt : Name) (reorder : Reorder)
    (relevantArg : RelevantArg) (ref : Syntax) :
    CoreM Unit := do
  insertTranslationAux src t { translation := tgt, reorder, relevantArg }
  if t.isDual && src != tgt then
    /- In practice, `relevantArg` does not overlap with `reorder` for dual translations,
    so we don't bother applying the permutation to `relevantArg`. -/
    insertTranslationAux tgt t {
      translation := src, reorder := reorder.reverse, relevantArg }
where
  /-- Insert only one direction of a translation. -/
  insertTranslationAux (src : Name) (t : TranslateData) (info : TranslationInfo) : CoreM Unit := do
    if let some info' := findTranslation? (← getEnv) t src then
      Linter.logLintIf linter.translateOverwrite ref m!"`{src}` was already translated to \
        `{info'.translation}` instead of `{info.translation}`.\n\
        Unless the original translation was wrong, please remove this `{t.attrName}` attribute."
    modifyEnv (t.translations.addEntry · (src, info))
    trace[translate] "Added translation {src} ↦ {tgt}\
      {if info.reorder.reorder.isEmpty then "" else s!" (reorder := {info.reorder.reorder})"} \
      (relevant_arg := {info.relevantArg})"

/-- `Config` is the type of the arguments that can be provided to `to_additive`. -/
structure Config : Type where
  /-- View the trace of the translation procedure.
  Equivalent to `set_option trace.translate true`. -/
  trace : Bool := false
  /-- The given name of the target: an anonymous name means no explicit name was provided,
  and the translate tactic auto-generates a name instead -/
  target : Name := Name.anonymous
  /-- An optional doc string. -/
  doc : Option String := .none
  /-- If `allowAutoName` is `false` (default) then
  we check whether the given name can be auto-generated. -/
  allowAutoName : Bool := false
  /-- The arguments that should be reordered when translating, using cycle notation. -/
  reorder? : Option ArgReorder := .none
  /-- The argument used to determine whether this constant should be translated. -/
  relevantArg? : Option RelevantArg := .none
  /-- The attributes which we want to give to the original and translated declaration.
  For `simps` this will also add generated lemmas to the translation dictionary. -/
  attrs : Array Syntax := #[]
  /-- A list of positions of type variables that should not be translated. -/
  dontTranslate : List Nat := []
  /-- The `Syntax` element corresponding to the translation attribute,
  which we need for adding definition ranges, and for logging messages. -/
  ref : Syntax
  /-- An optional flag stating that the translated declaration already exists.
  If this flag is wrong about whether the translated declaration exists, we raise a linter error.
  Note: the linter will never raise an error for inductive types and structures. -/
  existing : Bool := false
  /-- An optional flag stating that the target of the translation is the target itself.
  This can be used to reorder arguments, such as in
  `attribute [to_dual self (reorder := 3 4)] LE.le`.
  If `self := true`, we should also have `existing := true`. -/
  self : Bool := false
  /-- An optional flag for not giving the new declaration a user-facing name.
  This is achieved by appending e.g. `_to_dual_1` to the name of the original declaration. -/
  none : Bool := false
  /-- A map specifying the binder names of the translated declaration. -/
  rename : NameMap Name := {}

/-- Eta expands `e` exactly `n` times. -/
def etaExpandN (n : Nat) (e : Expr) : MetaM Expr := do
  forallBoundedTelescope (← inferType e) (some n) fun xs _ ↦ do
    if xs.size ≠ n then
      throwError "{e} is not a function of arity at least {n}"
    mkLambdaFVars xs (mkAppN e xs)

/-- Monad used by `applyReplacementFun`.
- The reader stores the free variables on which nothing should be translated.
- The state stores the free variables on which something has been translated.
- The cache caches the results on subexpressions. -/
abbrev ReplacementM :=
  ReaderT (Array FVarId) <| MonadCacheT ExprStructEq Expr StateRefT (Std.HashSet FVarId) MetaM

/-- Run a `ReplacementM` computation, returning the result and the value of `relevant_arg` that
corresponds to this translation. -/
def ReplacementM.run {α} (dontTranslate allFVars : Array FVarId) (x : ReplacementM α) :
    MetaM (α × Option Nat) := do
  let (a, relevantFVars) ← x dontTranslate |>.run |>.run {}
  return (a, allFVars.findIdx? relevantFVars.contains)

/-- Implementation function for `shouldTranslate`.
Returning `none` means that `e` contains no constant that blocks translation.
We cache previous applications of the function, using an expression cache using ptr equality
to avoid visiting the same subexpression many times.

Note that this function is still called many times by `applyReplacementFun`
and we're not remembering the cache between these calls. -/
private unsafe def shouldTranslateUnsafe (env : Environment) (t : TranslateData) (e : Expr) :
    ReplacementM (Option Expr) := do
  let visitedFVars : IO.Ref (Array FVarId) ← IO.mkRef #[]
  let dontTranslate ← read
  let lctx ← getLCtx
  let rec visit (e : Expr) : ExceptT Expr (StateT (PtrSet Expr) BaseIO) Unit := do
    if (← get).contains e then
      return
    modify fun s => s.insert e
    match e with
    | .app .. => e.withApp fun f args ↦ do
      match f with
      | .const n _ =>
        -- A constant in an application, e.g. `Prod` in `α × β`, is translated by default.
        let doTranslate := (t.doTranslateAttr.find? env n).getD true
        unless doTranslate do throw e
        let l := (t.ignoreArgsAttr.find? env n).getD []
        args.size.forM fun i _ ↦ do
          if !l.contains i then visit args[i]
      | .fvar .. => visit f -- We don't look in the arguments of free variables.
      | _ => visit f; args.forM visit
    | .const n _ =>
      -- A constant not in an application, e.g. `ℕ`, is not translated by default.
      let doTranslate := (t.doTranslateAttr.find? env n).getD (findTranslation? env t n).isSome
      unless doTranslate do throw e
    | .lam _ _ t _       => visit t
    | .forallE _ _ t _   => visit t
    | .letE _ _ e body _ => visit e; visit body
    | .mdata _ b         => visit b
    | .proj _ _ b        => visit b
    | .fvar fvarId       =>
      if dontTranslate.contains fvarId then
        throw e
      if let some value := (lctx.get! fvarId).value? (allowNondep := true) then
        visit value
      else
        visitedFVars.modify (·.push fvarId)
    /- We do not translate the order on `Prop`.
    TODO: We also don't want to translate the category on `Type u`. Unfortunately, replacing
    `.sort 0` with `.sort _` here breaks some uses of `to_additive` on `MonCat`. -/
    | .sort 0            => throw e
    | _                  => pure ()
  match ← (visit e).run' mkPtrSet with
  | .error e => return some e
  | .ok () =>
    /- In the case that we do translate, we mark the visited free variables as relevant for
    the translation by inserting them into the state. -/
    modify (·.insertMany (← visitedFVars.get))
    return none

/-- `shouldTranslate e` tests whether the expression `e` contains a constant
that is not applied to any arguments and that doesn't have a translation itself.
This is used for deciding which subexpressions to translate: we only translate
constants if `shouldTranslate` applied to their relevant argument returns `true`.
This means we will replace expression applied to e.g. `α` or `α × β`, but not when applied to
e.g. `ℕ` or `ℝ × α`.
We ignore all arguments specified by the `ignore` `NameMap`. -/
@[implemented_by shouldTranslateUnsafe]
opaque shouldTranslate (env : Environment) (t : TranslateData) (e : Expr) :
  ReplacementM (Option Expr)
