/-
Vendored from anthropics/fermats-last-theorem, commit 6e837e75355538c7f80bab5b956861e86c4eacc2, Apache-2.0.
Upstream module: Theorems.Thm_ModularForm_levelOne_eq_zero_of_lt_order_qExpansion
Modified for the Z-in-Q kernel (2026-12-03): import paths of upstream modules are relocated under
`ZInQKernel.Contrib.CuspFormIntegralBasis.Vendor.AnthropicFLT` and the upstream lakefile options are set as
`set_option` lines after the imports; any other change is marked `-- [port]`.
Original copyright/attribution notices: Vendor/AnthropicFLT/NOTICE.upstream and
Vendor/AnthropicFLT/ATTRIBUTION.upstream.md; license: Vendor/AnthropicFLT/LICENSE.
-/
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import ZInQKernel.Contrib.CuspFormIntegralBasis.Vendor.AnthropicFLT.P2M.Util
import ZInQKernel.Contrib.CuspFormIntegralBasis.Vendor.AnthropicFLT.P2M.Sol.S_ModularForm_levelOne_eq_zero_of_lt_order_qExpansion

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false

open UpperHalfPlane
open scoped MatrixGroups Manifold
theorem ModularForm.levelOne_eq_zero_of_lt_order_qExpansion (M : ℕ) (hM : 0 < M) {k : ℤ} (F : ModularForm 𝒮ℒ k) (h : ((M * (k.toNat / 12) : ℕ) : ℕ∞) < (qExpansion (M : ℝ) F).order) : F = 0 := by p2m_exact_reverting @_root_.P2MW.S_ModularForm_levelOne_eq_zero_of_lt_order_qExpansion.solution
