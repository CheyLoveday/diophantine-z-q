/-
Vendored from alerad/leancert (https://github.com/alerad/leancert), tag v4.35.0,
commit d3e7f686eb6bfdcbb987eeb931c0bab953e8f43e, file LeanCert/Validity/Krawczyk.lean, Apache-2.0.
Upstream module: LeanCert.Validity.Krawczyk
Change: import paths are relocated below `ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.Vendor`;
nothing else is changed unless a "Modified for the Z-in-Q kernel" line follows.
License: ZInQKernel/Contrib/OneProof/ImagQuadClassNumber/Vendor/LeanCert/LICENSE.
-/
/-
Copyright (c) 2026 LeanCert Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanCert Contributors
-/
import ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.Vendor.LeanCert.LeanCert.Engine.RootFinding.Krawczyk

/-!
# Golden theorems for system root certificates

The checker and certificate live in the Engine.  This module provides the
stable Validity-layer theorem name intended for downstream proofs.
-/

namespace LeanCert.Validity

open LeanCert.Core
open LeanCert.Engine

/-- A successful Krawczyk check certifies exactly one real system root in the box. -/
theorem verify_unique_system_root {n : Nat} (F : Fin n → Expr)
    (X : Fin n → IntervalRat) (cert : KrawczykCert n) (cfg : EvalConfig)
    (h : krawczykCheck F X cert cfg = true) :
    ∃! x, FinBoxMem x X ∧ SystemZero F x :=
  krawczykCheck_sound F X cert cfg h

/-- A successful Krawczyk check supplies a real system root in the box. -/
theorem verify_system_root_exists {n : Nat} (F : Fin n → Expr)
    (X : Fin n → IntervalRat) (cert : KrawczykCert n) (cfg : EvalConfig)
    (h : krawczykCheck F X cert cfg = true) :
    ∃ x, FinBoxMem x X ∧ SystemZero F x :=
  (verify_unique_system_root F X cert cfg h).exists

/-- A successful Krawczyk check makes any two roots in the box equal. -/
theorem verify_system_root_unique {n : Nat} (F : Fin n → Expr)
    (X : Fin n → IntervalRat) (cert : KrawczykCert n) (cfg : EvalConfig)
    (h : krawczykCheck F X cert cfg = true)
    {x y : Fin n → ℝ} (hx : FinBoxMem x X ∧ SystemZero F x)
    (hy : FinBoxMem y X ∧ SystemZero F y) : x = y :=
  (verify_unique_system_root F X cert cfg h).unique hx hy

end LeanCert.Validity
