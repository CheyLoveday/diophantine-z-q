/-
Vendored from alerad/leancert (https://github.com/alerad/leancert), tag v4.35.0,
commit d3e7f686eb6bfdcbb987eeb931c0bab953e8f43e, file LeanCert/Engine/RootFinding/Main.lean, Apache-2.0.
Upstream module: LeanCert.Engine.RootFinding.Main
Change: import paths are relocated below `ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.Vendor`;
nothing else is changed unless a "Modified for the Z-in-Q kernel" line follows.
License: ZInQKernel/Contrib/OneProof/ImagQuadClassNumber/Vendor/LeanCert/LICENSE.
-/
/-
Copyright (c) 2024 LeanCert Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanCert Contributors
-/
import ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.Vendor.LeanCert.LeanCert.Engine.RootFinding.Basic
import ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.Vendor.LeanCert.LeanCert.Engine.RootFinding.Bisection
import ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.Vendor.LeanCert.LeanCert.Engine.RootFinding.Newton
import ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.Vendor.LeanCert.LeanCert.Engine.RootFinding.MVTBounds
import ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.Vendor.LeanCert.LeanCert.Engine.RootFinding.Contraction
import ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.Vendor.LeanCert.LeanCert.Engine.RootFinding.Krawczyk

/-!
# Root Finding: Main Module

This module re-exports all components of the root finding library.

## Module Structure

* `Basic.lean` - Core definitions (`RootStatus`, `excludesZero`, `signChange`, `checkRootStatus`)
  and basic correctness lemmas (`excludesZero_correct`, `signChange_correct`)

* `Bisection.lean` - Bisection algorithm (`bisectRootGo`, `bisectRoot`) and
  correctness theorems (`bisectRoot_hasRoot_correct`, `bisectRoot_noRoot_correct`)

* `Newton.lean` - Interval Newton method (`newtonStepTM`, `newtonStepSimple`,
  `newtonStep`, `newtonIntervalGo`, `newtonIntervalTM`) and core preservation
  theorems (`newton_preserves_root`, `newton_step_at_most_one_root`)

* `MVTBounds.lean` - Mean Value Theorem wrappers and quotient bound lemmas
  used for proving Newton contraction correctness

* `Contraction.lean` - Main contraction theorems (`newton_contraction_has_root`,
  `newton_contraction_unique_root`, `newtonIntervalGo_preserves_root`)

* `Krawczyk.lean` - Dimension-safe nonlinear-system certificates with a
  computable norm-form Krawczyk checker for the differentiable AD fragment

## Usage

For most applications, import this module to get access to all root finding
functionality:

```lean
import LeanCert.Engine.RootFinding.Main
```

Or import specific submodules as needed.

## Verification Status

**Fully Verified (no `sorry`):**
- All root finding theorems are now fully proved with no `sorry` statements
- Bisection: `bisectRoot_hasRoot_correct`, `bisectRoot_noRoot_correct`
- Newton: `newton_preserves_root`, `newton_step_at_most_one_root`,
  `newton_contraction_has_root`, `newton_contraction_unique_root`,
  `newtonIntervalGo_preserves_root`
- MVT wrapper lemmas and all contraction contradiction lemmas
- Polynomial systems: `krawczykCheck_sound`
-/

namespace LeanCert.Engine

-- Re-export key types and definitions
open LeanCert.Core

-- Everything is already exported via the imports

end LeanCert.Engine
