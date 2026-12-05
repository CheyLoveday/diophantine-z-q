/-
Vendored from anthropics/fermats-last-theorem, commit 6e837e75355538c7f80bab5b956861e86c4eacc2, Apache-2.0.
Upstream module: Theorems.Thm_IsAlgClosed_exists_algEquiv_apply_ne_of_notMem_range
Modified for the Z-in-Q kernel (2026-12-03): import paths of upstream modules are relocated under
`ZInQKernel.Contrib.CuspFormIntegralBasis.Vendor.AnthropicFLT` and the upstream lakefile options are set as
`set_option` lines after the imports; any other change is marked `-- [port]`.
Original copyright/attribution notices: Vendor/AnthropicFLT/NOTICE.upstream and
Vendor/AnthropicFLT/ATTRIBUTION.upstream.md; license: Vendor/AnthropicFLT/LICENSE.
-/
import Mathlib.FieldTheory.IsAlgClosed.Basic
import ZInQKernel.Contrib.CuspFormIntegralBasis.Vendor.AnthropicFLT.P2M.Util
import ZInQKernel.Contrib.CuspFormIntegralBasis.Vendor.AnthropicFLT.P2M.Sol.S_IsAlgClosed_exists_algEquiv_apply_ne_of_notMem_range

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false

theorem IsAlgClosed.exists_algEquiv_apply_ne_of_notMem_range {F E : Type*} [Field F] [Field E]
    [Algebra F E] [IsAlgClosed E] [CharZero F] {c : E} (hc : c ∉ Set.range (algebraMap F E)) :
    ∃ σ : E ≃ₐ[F] E, σ c ≠ c := by p2m_exact_reverting @_root_.P2MW.S_IsAlgClosed_exists_algEquiv_apply_ne_of_notMem_range.solution
