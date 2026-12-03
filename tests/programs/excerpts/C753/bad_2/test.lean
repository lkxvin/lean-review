/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anne Baanen
-/
module

public meta import Mathlib.Lean.Elab.Tactic.Meta
-- Import this linter explicitly to ensure that
-- this file has a valid copyright header and module docstring.
public import Mathlib.Tactic.Linter.Header  -- shake: keep
set_option autoImplicit false

/-! # Executing actions using the infotree

This file contains helper functions for running `CoreM`, `MetaM` and tactic actions
in the context of an infotree node.
-/

@[expose] public meta section

open Lean Elab Term Command Linter

namespace Lean.Elab.ContextInfo

variable {α}
