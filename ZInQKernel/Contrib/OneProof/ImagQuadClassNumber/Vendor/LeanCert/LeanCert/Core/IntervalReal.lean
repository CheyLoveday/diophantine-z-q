/-
Vendored from alerad/leancert (https://github.com/alerad/leancert), tag v4.35.0,
commit d3e7f686eb6bfdcbb987eeb931c0bab953e8f43e, file LeanCert/Core/IntervalReal.lean, Apache-2.0.
Upstream module: LeanCert.Core.IntervalReal
Change: import paths are relocated below `ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.Vendor`;
nothing else is changed unless a "Modified for the Z-in-Q kernel" line follows.
License: ZInQKernel/Contrib/OneProof/ImagQuadClassNumber/Vendor/LeanCert/LICENSE.
-/
/-
Copyright (c) 2024 LeanCert Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanCert Contributors
-/
import ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.Vendor.LeanCert.LeanCert.Core.IntervalRat.Basic
import ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.Vendor.LeanCert.LeanCert.Core.IntervalRat.Transcendental
import ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.Vendor.LeanCert.LeanCert.Core.IntervalRat.Taylor

/-!
# Rational Endpoint Intervals

This file defines `IntervalRat`, a concrete interval type with rational endpoints
suitable for computation. We prove the Fundamental Theorem of Interval Arithmetic
(FTIA) for each operation.

## Module Structure

* `IntervalRat.Basic` - Core types: `IntervalRat`, membership, basic operations
* `IntervalRat.Transcendental` - Noncomputable transcendental bounds (exp, log, sqrt, atanh)
* `IntervalRat.Taylor` - Computable Taylor series evaluators

## Main definitions

* `LeanCert.Core.IntervalRat` - Intervals with rational endpoints
* `LeanCert.Core.IntervalRat.toSet` - Semantic interpretation as a subset of ℝ
* Operations: `add`, `neg`, `sub`, `mul`, `inv`, `div`
* Computable: `expComputable`, `sinComputable`, `cosComputable`

## Main theorems

* `mem_add` - FTIA for addition
* `mem_neg` - FTIA for negation
* `mem_sub` - FTIA for subtraction
* `mem_mul` - FTIA for multiplication
* `mem_expComputable`, `mem_sinComputable`, `mem_cosComputable` - FTIA for computable functions

## Design notes

All operations maintain the invariant `lo ≤ hi`. Domain restrictions for partial
operations (like `inv`) are encoded via separate types or explicit hypotheses.
-/
