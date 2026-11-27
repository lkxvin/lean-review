/-
Copyright (c) 2022 Evan Lohn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evan Lohn, Mario Carneiro
-/
module

public import Mathlib.Init

/-!
# The `substs` macro

The `substs` macro is a deprecated version of the `subst` tactic that allowed for more than one
hypothesis. Since `subst` now also supports multiple hypotheses, `substs` is deprecated.
-/

public meta section

namespace Mathlib.Tactic.Substs

/-- Deprecated: this functionality exists in `subst` now. -/
syntax (name := substs) "substs" (colGt ppSpace ident)* : tactic
