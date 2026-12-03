/-
Vendored from alerad/leancert (https://github.com/alerad/leancert), tag v4.35.0,
commit d3e7f686eb6bfdcbb987eeb931c0bab953e8f43e, file LeanCert/Engine/Eval/Result.lean, Apache-2.0.
Upstream module: LeanCert.Engine.Eval.Result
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

/-!
# Checked evaluation results

Certified evaluators return a finite enclosure only after all partial-domain
conditions have been checked.  Failures are data: callers must propagate them
instead of substituting a finite sentinel that could be mistaken for an
enclosure.
-/

namespace LeanCert.Engine

open LeanCert.Core

/-- Why a checked evaluator could not produce a finite certified enclosure. -/
inductive EvalError where
  | reciprocalContainsZero (interval : IntervalRat)
  | logNonpositive (interval : IntervalRat)
  | atanhOutsideUnitBall (interval : IntervalRat)
  | unsupportedBackend (operation : String)
  | unsupportedFeature (feature : String)
  | invalidConfiguration (message : String)
  | nestedFailure (operation : String) (cause : EvalError)
  deriving Repr, DecidableEq

/-- Result type used by checked evaluators and public computation APIs. -/
abbrev EvalResult (α : Type) := Except EvalError α

end LeanCert.Engine
