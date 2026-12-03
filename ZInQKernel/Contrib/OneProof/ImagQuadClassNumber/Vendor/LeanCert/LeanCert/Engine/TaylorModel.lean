/-
Vendored from alerad/leancert (https://github.com/alerad/leancert), tag v4.35.0,
commit d3e7f686eb6bfdcbb987eeb931c0bab953e8f43e, file LeanCert/Engine/TaylorModel.lean, Apache-2.0.
Upstream module: LeanCert.Engine.TaylorModel
Change: import paths are relocated below `ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.Vendor`;
nothing else is changed unless a "Modified for the Z-in-Q kernel" line follows.
License: ZInQKernel/Contrib/OneProof/ImagQuadClassNumber/Vendor/LeanCert/LICENSE.
-/
/-
Copyright (c) 2024 LeanCert Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanCert Contributors
-/
import ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.Vendor.LeanCert.LeanCert.Engine.TaylorModel.Core
import ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.Vendor.LeanCert.LeanCert.Engine.TaylorModel.Functions
import ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.Vendor.LeanCert.LeanCert.Engine.TaylorModel.Expr
import ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.Vendor.LeanCert.LeanCert.Engine.TaylorModel.Integral

/-!
# Taylor Models

This file re-exports all Taylor model functionality. The implementation is split into:

* `TaylorModel.Core` - Core data structure, polynomial helpers, basic operations
* `TaylorModel.Functions` - Function-specific Taylor series (sin, cos, exp, etc.)
* `TaylorModel.Expr` - Composition operations and expression integration
* `TaylorModel.Integral` - Definite-integral enclosures from Taylor-model bounds
-/
