/-
Vendored from anthropics/fermats-last-theorem, commit 6e837e75355538c7f80bab5b956861e86c4eacc2, Apache-2.0.
Upstream module: Theorems.Thm_MvPowerSeries_isNoetherianRing_of_finite
Modified for the Z-in-Q kernel (2026-12-04): import paths of upstream modules are relocated under
`ZInQKernel.Contrib.ProperPushforward.Vendor.AnthropicFLT` and the upstream lakefile options are set as
`set_option` lines after the imports; any other change is marked `-- [port]`.
Original copyright/attribution notices: Vendor/AnthropicFLT/NOTICE.upstream and
Vendor/AnthropicFLT/ATTRIBUTION.upstream.md; license: Vendor/AnthropicFLT/LICENSE.
-/
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.AdicCompletion.Noetherian
import ZInQKernel.Contrib.ProperPushforward.Vendor.AnthropicFLT.P2M.Util
import ZInQKernel.Contrib.ProperPushforward.Vendor.AnthropicFLT.P2M.Sol.S_MvPowerSeries_isNoetherianRing_of_finite

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false

universe u v w
theorem MvPowerSeries.isNoetherianRing_of_finite {σ : Type u} {R : Type v} [Finite σ] [CommRing R] [IsNoetherianRing R] : IsNoetherianRing (MvPowerSeries σ R) := by p2m_exact_reverting @_root_.P2MW.S_MvPowerSeries_isNoetherianRing_of_finite.solution
