/-
Vendored from anthropics/fermats-last-theorem, commit 6e837e75355538c7f80bab5b956861e86c4eacc2, Apache-2.0.
Upstream module: Theorems.Thm_AlgebraicGeometry_isIntegral_of_smooth_of_preconnectedSpace
Modified for the Z-in-Q kernel (2026-12-04): import paths of upstream modules are relocated under
`ZInQKernel.Contrib.TorsionDensity.Vendor.AnthropicFLT` and the upstream lakefile options are set as
`set_option` lines after the imports; any other change is marked `-- [port]`.
Original copyright/attribution notices: Vendor/AnthropicFLT/NOTICE.upstream and
Vendor/AnthropicFLT/ATTRIBUTION.upstream.md; license: Vendor/AnthropicFLT/LICENSE.
-/
import Mathlib
import ZInQKernel.Contrib.TorsionDensity.Vendor.AnthropicFLT.P2M.Util
import ZInQKernel.Contrib.TorsionDensity.Vendor.AnthropicFLT.P2M.Sol.S_AlgebraicGeometry_isIntegral_of_smooth_of_preconnectedSpace

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

theorem AlgebraicGeometry.isIntegral_of_smooth_of_preconnectedSpace
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    [Smooth f] [PreconnectedSpace X] [Nonempty X] : IsIntegral X := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_isIntegral_of_smooth_of_preconnectedSpace.solution
