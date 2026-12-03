/-
Vendored from alerad/leancert (https://github.com/alerad/leancert), tag v4.35.0,
commit d3e7f686eb6bfdcbb987eeb931c0bab953e8f43e, file LeanCert/Tactic/LeanCert/Config.lean, Apache-2.0.
Upstream module: LeanCert.Tactic.LeanCert.Config
Change: import paths are relocated below `ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.Vendor`;
nothing else is changed unless a "Modified for the Z-in-Q kernel" line follows.
License: ZInQKernel/Contrib/OneProof/ImagQuadClassNumber/Vendor/LeanCert/LICENSE.
-/
/-
Copyright (c) 2026 LeanCert Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanCert Contributors
-/
import Lean.Elab.Tactic.Config
import ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.Vendor.LeanCert.LeanCert.Tactic.Verification

/-!
# LeanCert Router Configuration

Configuration for the semantic `leancert` front door.  `budget` is a
cumulative strategy-cost limit; it never changes Lean's heartbeat limit.
-/

namespace LeanCert.Tactic

/-- Configuration shared by `leancert` and `leancert?`. -/
structure LeanCertConfig where
  /-- Maximum cumulative cost spent by the intent-specific portfolio.
  Exact normalization and semantic reductions have cost zero. -/
  budget : Nat := 6
  /-- Initial Taylor-model depth used by numerical tactics. -/
  taylorDepth : Nat := 10
  /-- Maximum bisection depth for the subdivision strategy. -/
  subdivisions : Nat := 4
  /-- Iteration limit passed to global optimization strategies. -/
  maxIterations : Nat := 1000
  /-- Enable monotonicity pruning in global optimization strategies. -/
  useMonotonicity : Bool := true
  /-- Per-invocation certificate verification route; `none` defers to the
  `leancert.trust` option. -/
  trust : Option VerificationMode := none
  deriving Inhabited, Repr

/-- Elaborate standard tactic configuration syntax for `LeanCertConfig`. -/
declare_config_elab elabLeanCertConfig LeanCertConfig

end LeanCert.Tactic
