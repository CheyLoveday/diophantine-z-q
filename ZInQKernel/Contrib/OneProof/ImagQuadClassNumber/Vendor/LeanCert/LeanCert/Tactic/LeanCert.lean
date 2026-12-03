/-
Vendored from alerad/leancert (https://github.com/alerad/leancert), tag v4.35.0,
commit d3e7f686eb6bfdcbb987eeb931c0bab953e8f43e, file LeanCert/Tactic/LeanCert.lean, Apache-2.0.
Upstream module: LeanCert.Tactic.LeanCert
Change: import paths are relocated below `ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.Vendor`;
nothing else is changed unless a "Modified for the Z-in-Q kernel" line follows.
License: ZInQKernel/Contrib/OneProof/ImagQuadClassNumber/Vendor/LeanCert/LICENSE.
-/
/-
Copyright (c) 2026 LeanCert Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanCert Contributors
-/
import ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.Vendor.LeanCert.LeanCert.Tactic.LeanCert.Semantic.Domain
import ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.Vendor.LeanCert.LeanCert.Tactic.LeanCert.Semantic.Goal
import ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.Vendor.LeanCert.LeanCert.Tactic.LeanCert.Semantic.Parse
import ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.Vendor.LeanCert.LeanCert.Tactic.LeanCert.Semantic.Prepare
import ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.Vendor.LeanCert.LeanCert.Tactic.LeanCert.Diagnostic.Evidence
import ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.Vendor.LeanCert.LeanCert.Tactic.LeanCert.Solver.Protocol
import ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.Vendor.LeanCert.LeanCert.Tactic.LeanCert.Normalize
import ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.Vendor.LeanCert.LeanCert.Tactic.LeanCert.Config
import ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.Vendor.LeanCert.LeanCert.Tactic.LeanCert.Bridge.ReifiedFunction
import ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.Vendor.LeanCert.LeanCert.Tactic.LeanCert.Diagnostic.Render
import ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.Vendor.LeanCert.LeanCert.Tactic.LeanCert.Integral
import ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.Vendor.LeanCert.LeanCert.Tactic.LeanCert.Router

/-!
# LeanCert Semantic Tactic Infrastructure

This module exports the hardening substrate and the semantic `leancert` router.
-/
