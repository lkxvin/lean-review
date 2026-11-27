/-
Copyright (c) 2021 Gabriel Ebner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Ebner
-/
module

public meta import Lean.Elab.Tactic.ElabTerm
public import Mathlib.Init

/-!
# The `rename'` tactic

The `rename'` tactic renames one or several hypotheses.
-/

public meta section

namespace Mathlib.Tactic

open Lean Elab.Tactic Meta

/-- A parser for a single rename to perform in the `rename` tactic:
these should have the form `h => hnew` (describing a rename of a hypothesis `h` to `hnew`). -/
syntax renameArg := term " => " ident
