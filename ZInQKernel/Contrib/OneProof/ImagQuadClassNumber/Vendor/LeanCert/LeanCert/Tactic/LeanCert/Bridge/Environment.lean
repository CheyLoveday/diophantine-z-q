/-
Vendored from alerad/leancert (https://github.com/alerad/leancert), tag v4.35.0,
commit d3e7f686eb6bfdcbb987eeb931c0bab953e8f43e, file LeanCert/Tactic/LeanCert/Bridge/Environment.lean, Apache-2.0.
Upstream module: LeanCert.Tactic.LeanCert.Bridge.Environment
Change: import paths are relocated below `ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.Vendor`;
nothing else is changed unless a "Modified for the Z-in-Q kernel" line follows.
License: ZInQKernel/Contrib/OneProof/ImagQuadClassNumber/Vendor/LeanCert/LICENSE.
-/
/-
Copyright (c) 2026 LeanCert Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanCert Contributors
-/
import ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.Vendor.LeanCert.LeanCert.Core.IntervalRat.Basic

/-! # Environments shared by proof-carrying reification -/

namespace LeanCert.Tactic.Bridge

/-- Real environment used by proof-carrying reification. The unary case keeps
the historical constant-environment convention; higher arities use zero beyond
the supplied arguments. -/
def realEnvironment (values : List ℝ) (index : Nat) : ℝ :=
  match values with
  | [value] => value
  | _ => values.getD index 0

end LeanCert.Tactic.Bridge
