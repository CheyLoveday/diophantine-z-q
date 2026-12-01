import ZInQKernel.Contrib.OneProof.MsAppFLocal.Component
import ZInQKernel.Contrib.OneProof.MsAppFLocal.Characters
import ZInQKernel.Contrib.OneProof.RC.O12Local.Cosets
import Mathlib.Analysis.Normed.Ring.Ultra

/-!
# The newvector operator, the Whittaker normalization and the interchange

On the principal series with `ν₁` unramified and `ν₂` of conductor one:

* the manuscript's operator `H_p = ∑_b Π(!![p, b; 0, 1])` (tex 9829–9835) acts on the
  newvector by `p ν₁(p)` (tex 9836–9840, unnormalized form of `√p μ₁(p)`);
* **Whittaker normalization** (tex 9841–9856): for every functional `ev` that is
  invariant under the integral upper unipotents and takes the value one on the newvector
  — in particular the Whittaker functional of an additive character of conductor `ℤ_p` —
  the diagonal value `ev(Π(diag(p, 1)) v)` is `ν₁(p)`, by the manuscript's identity
  `a(n) !![p, b; 0, 1] = n(nb) a(np)`, read at `n = 1`: `ev(H_p v) = p · ev(Π(a(p)) v)`.
  Such a functional exists (evaluation at the identity);
* **interchange** (tex 9825–9827): any normalized model with the ramified character first
  is, for a unitary half-modulus, the model with the two characters interchanged. The
  proof reads the newvector in the given model: it is supported on the Weyl cell, its
  `H_p`-eigenvalue there is the unramified character at `p`, and the centre fixes the
  product.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.MsAppFLocal

open Matrix ZInQ.Manuscript.RC.O12Local

variable {p : ℕ} [Fact p.Prime] {E : Type} [Field E]

/-- The manuscript's finite operator `H_p` (same sum as `localHecke`). -/
def heckeOp {V : Type*} [AddCommGroup V] [Module E V] (π : LocalAction p E V) : V →ₗ[E] V :=
  ∑ b : Fin p, π (representative p b)

theorem heckeOp_preserves {V : Type*} [AddCommGroup V] [Module E V] {π : LocalAction p E V}
    {v : V} (hv : v ∈ levelSpace p π 1) : heckeOp π v ∈ levelSpace p π 1 := by
  intro g hg
  obtain ⟨s, hs⟩ := level_one_permutes hg
  have ht (b : Fin p) : π g (π (representative p b) v) = π (representative p (s b)) v := by
    obtain ⟨k, hk, e⟩ := hs b
    change (π g * π (representative p b)) v = _
    rw [← map_mul, e, map_mul]
    change π (representative p (s b)) (π k v) = _
    rw [hv k hk]
  simp only [heckeOp, LinearMap.sum_apply, map_sum, ht]
  exact Equiv.sum_comp s (fun b => π (representative p b) v)

theorem representative_eq (b : Fin p) :
    representative p b = upper 1 1 (b.val : ℚ_[p]) * upper (uniformizer p) 1 0 := by
  apply GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [representative, upper, Matrix.mul_apply, Fin.sum_univ_two]

theorem upper_unit_atK1 {u : ℚ_[p]ˣ} (hu : ‖(u : ℚ_[p])‖ = 1) {x : ℚ_[p]} (hx : ‖x‖ ≤ 1) :
    atK1 p 1 (upper u 1 x) := by
  refine ⟨?_, ?_, Or.inr ⟨?_, ?_⟩⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [upper, hu, hx]
  · simp [upper, det_fin_two, hu]
  · simp [upper]
  · simp [upper]

private theorem weylU_mul_upper (u : ℚ_[p]ˣ) :
    weylU p * upper u u 0 = upper u u 0 * weylU p := by
  apply GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [weylU, upper, Matrix.mul_apply, Fin.sum_univ_two]

private theorem weylU_rep_zero :
    weylU p * upper (uniformizer p) 1 ((0 : ℕ) : ℚ_[p]) = upper 1 (uniformizer p) 0 * weylU p := by
  apply GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [weylU, upper, Matrix.mul_apply, Fin.sum_univ_two]

variable [CharZero E] {ν₁ ν₂ : LocalCharacter p E}
variable (hν₁ : charTrivialAt p ν₁ 0) (hν₂ : charConductor p ν₂ 1)
include hν₁ hν₂


/-- **`H_p` on the newvector** (tex 9836–9840): the eigenvalue is `p ν₁(p)`. -/
theorem heckeOp_newvec :
    heckeOp (indAction ν₁ ν₂) (newvec hν₁ hν₂) = ((p : E) * (ν₁ (uniformizer p) : E)) • newvec hν₁ hν₂ := by
  have h := fixed_eq_smul_newvec hν₁ hν₂ (heckeOp_preserves (newvec_fixed hν₁ hν₂))
  have hcov : ∀ a d x g, (newvec hν₁ hν₂ : (indSpace p E ν₁ ν₂)).1 (upper a d x * g) =
      (ν₁ a : E) * (ν₂ d : E) * ((1 : LocalCharacter p E) (a / d) : E) * (newvec hν₁ hν₂ : (indSpace p E ν₁ ν₂)).1 g := by
    intro a d x g
    rw [indSpace_covariant (newvec hν₁ hν₂) a d x g]
    simp
  have hs := heckeSum_at_one p ν₁ ν₂ 1 (newvec hν₁ hν₂ : (indSpace p E ν₁ ν₂)).1 hcov
  rw [newvec_one] at hs
  simp only [MonoidHom.one_apply, Units.val_one, mul_one] at hs
  have hval : (heckeOp (indAction ν₁ ν₂) (newvec hν₁ hν₂) : (indSpace p E ν₁ ν₂)).1 1 = (p : E) * (ν₁ (uniformizer p) : E) := by
    rw [← hs]
    show ((∑ b : Fin p, (indAction ν₁ ν₂) (representative p b)) (newvec hν₁ hν₂) : (indSpace p E ν₁ ν₂)).1 1 = _
    rw [LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply]
    simp only [indAction_apply, heckeSum]
  rw [hval] at h
  exact h

/-- **Whittaker normalization** (tex 9841–9856): every functional invariant under the
integral upper unipotents and normalized on the newvector reads `ν₁(p)` at the diagonal
translate. -/
theorem whittaker_diagonal (κ : E →+* ℂ) (ev : (indSpace p E ν₁ ν₂) →ₛₗ[κ] ℂ) (h1 : ev (newvec hν₁ hν₂) = 1)
    (hinv : ∀ (x : ℚ_[p]) (w : (indSpace p E ν₁ ν₂)), ‖x‖ ≤ 1 → ev ((indAction ν₁ ν₂) (upper 1 1 x) w) = ev w) :
    ev ((indAction ν₁ ν₂) (upper (uniformizer p) 1 0) (newvec hν₁ hν₂)) = κ (ν₁ (uniformizer p) : E) := by
  have hH := congrArg ev (heckeOp_newvec hν₁ hν₂)
  rw [map_smulₛₗ, h1, smul_eq_mul, mul_one, map_mul, map_natCast] at hH
  have hsum : ev (heckeOp (indAction ν₁ ν₂) (newvec hν₁ hν₂)) =
      (p : ℂ) * ev ((indAction ν₁ ν₂) (upper (uniformizer p) 1 0) (newvec hν₁ hν₂)) := by
    simp only [heckeOp, LinearMap.sum_apply, map_sum]
    have ht (b : Fin p) : ev ((indAction ν₁ ν₂) (representative p b) (newvec hν₁ hν₂)) =
        ev ((indAction ν₁ ν₂) (upper (uniformizer p) 1 0) (newvec hν₁ hν₂)) := by
      rw [representative_eq, map_mul, Module.End.mul_apply]
      exact hinv _ _ (IsUltrametricDist.norm_natCast_le_one ℚ_[p] _)
    simp only [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum] at hH
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  exact mul_left_cancel₀ hp hH

/-- A functional of the required shape exists: evaluation at the identity. -/
theorem exists_whittaker_functional (κ : E →+* ℂ) :
    ∃ ev : (indSpace p E ν₁ ν₂) →ₛₗ[κ] ℂ, ev (newvec hν₁ hν₂) = 1 ∧
      ∀ (x : ℚ_[p]) (w : (indSpace p E ν₁ ν₂)), ‖x‖ ≤ 1 → ev ((indAction ν₁ ν₂) (upper 1 1 x) w) = ev w := by
  refine ⟨{ toFun := fun f => κ (f.1 1)
            map_add' := fun f g => by simp
            map_smul' := fun c f => by simp }, ?_, ?_⟩
  · change κ ((newvec hν₁ hν₂ : (indSpace p E ν₁ ν₂)).1 1) = 1
    rw [newvec_one, map_one]
  · intro x w _
    change κ (w.1 (1 * upper 1 1 x)) = κ (w.1 1)
    rw [one_mul, ← mul_one (upper 1 1 x), indSpace_covariant w 1 1 x 1]
    simp

/-- **Interchange of the inducing characters** (tex 9825–9827) for a unitary
half-modulus. -/
theorem interchange (half : LocalCharacter p E) (hh0 : charTrivialAt p half 0)
    (hh : (p : E) * (half (uniformizer p) : E) ^ 2 = 1) :
    PrincipalInterchange p (indAction ν₁ ν₂) half := by
  classical
  intro μ₁ μ₂ h₁ h₂ ⟨M⟩
  set v := newvec hν₁ hν₂
  have hv := newvec_fixed hν₁ hν₂
  set F := M.realize v with hF
  have hright : ∀ x k, atK1 p 1 k → F (x * k) = F x := by
    intro x k hk
    rw [hF, ← M.right_translate, hv k hk]
  -- the value at the identity vanishes: the first character is ramified
  have hF1 : F 1 = 0 := by
    obtain ⟨u, hu, hne⟩ : ∃ u, unitAtLevel p 0 u ∧ μ₁ u ≠ 1 := by
      by_contra! h
      exact h₁.2 0 Nat.zero_lt_one h
    have e := hright 1 (upper u 1 0) (upper_unit_atK1 hu.1 (by simp))
    rw [one_mul, ← mul_one (upper u 1 0), hF, M.covariance] at e
    simp only [map_one, Units.val_one, mul_one, div_one, hh0 u hu] at e
    by_contra h
    exact hne (Units.ext (mul_right_cancel₀ h (e.trans (one_mul _).symm)))
  -- the open cell contributes nothing
  have hcell : ∀ g : GL (Fin 2) ℚ_[p],
      ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0‖ < ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1‖ →
        F g = 0 := by
    intro g hg
    obtain ⟨a, d, x, k, hk, e⟩ := factor_in_open_cell g hg
    rw [e, hF, M.covariance, ← hF, ← one_mul k, hright 1 k hk, hF1, mul_zero]
  -- hence the value at the Weyl element does not vanish
  have hFw : F (weylU p) ≠ 0 := by
    intro hw
    apply newvec_ne_zero hν₁ hν₂
    apply M.injective
    rw [map_zero]
    funext g
    by_cases hg : ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0‖ <
      ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1‖
    · exact hcell g hg
    · obtain ⟨a, d, x, z, hz, e⟩ := factor_off_cell g (Or.inr (le_of_not_gt hg))
      change F g = 0
      rw [e, hF, M.covariance, ← hF, hright _ _ (upper_unit_atK1 (by simp) hz), hw, mul_zero]
  -- the operator at the Weyl element
  have hH : F (weylU p) * ((p : E) * (ν₁ (uniformizer p) : E)) =
      (μ₂ (uniformizer p) : E) * ((half (uniformizer p))⁻¹ : Eˣ) * F (weylU p) := by
    have e1 := congrArg (fun w => M.realize w (weylU p)) (heckeOp_newvec hν₁ hν₂)
    simp only [map_smul, Pi.smul_apply, smul_eq_mul] at e1
    rw [mul_comm] at e1
    rw [← e1]
    simp only [heckeOp, LinearMap.sum_apply, map_sum, Finset.sum_apply, M.right_translate]
    rw [Finset.sum_eq_single ⟨0, (Fact.out : p.Prime).pos⟩]
    · change F (weylU p * upper (uniformizer p) 1 ((0 : ℕ) : ℚ_[p])) = _
      rw [weylU_rep_zero, hF, M.covariance, ← hF, map_one, Units.val_one, one_mul, one_div,
        map_inv]
    · intro b _ hb
      apply hcell
      have hb0 : b.val ≠ 0 := fun h => hb (Fin.ext h)
      have hnb : ‖(b.val : ℚ_[p])‖ = 1 := by
        rw [Padic.norm_natCast_eq_one_iff]
        exact Nat.coprime_of_lt_prime hb0 b.isLt (Fact.out : p.Prime)
      have e10 : ((weylU p * representative p b : GL (Fin 2) ℚ_[p]) :
          Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0 = (p : ℚ_[p]) := by
        simp [weylU, representative, upper, uniformizer, Matrix.mul_apply, Fin.sum_univ_two]
      have e11 : ((weylU p * representative p b : GL (Fin 2) ℚ_[p]) :
          Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1 = (b.val : ℚ_[p]) := by
        simp [weylU, representative, upper, Matrix.mul_apply, Fin.sum_univ_two]
      rw [e10, e11, hnb, Padic.norm_p]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hFw' := hFw
  -- the unramified character at the uniformizer
  have hμ₂ϖ : (μ₂ (uniformizer p) : E) = (p : E) * (ν₁ (uniformizer p) : E) *
      (half (uniformizer p) : E) := by
    have h' : (p : E) * (ν₁ (uniformizer p) : E) =
        (μ₂ (uniformizer p) : E) * ((half (uniformizer p))⁻¹ : Eˣ) := by
      apply mul_left_cancel₀ hFw
      rw [hH]
      ring
    rw [h', Units.val_inv_eq_inv_val, mul_assoc, inv_mul_cancel₀ (half (uniformizer p)).ne_zero,
      mul_one]
  -- the centre
  have hcent : ∀ u, (μ₁ u : E) * (μ₂ u : E) = (ν₁ u : E) * (ν₂ u : E) := by
    intro u
    have e := congrArg (fun w => M.realize w (weylU p)) (indAction_central ν₁ ν₂ u v)
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, M.right_translate] at e
    rw [weylU_mul_upper, M.covariance, ← hF, div_self', map_one, Units.val_one, mul_one] at e
    have := mul_right_cancel₀ hFw' e
    simpa using this
  have htriv : charTrivialAt p (μ₂ * half) 0 := fun u hu => by
    simp [h₂.1 u hu, hh0 u hu]
  have hunr : μ₂ * half = ν₁ := by
    rw [unramChar_eq_of_unram _ htriv, unramChar_eq_of_unram _ hν₁]
    congr 1
    apply Units.ext
    simp only [MonoidHom.mul_apply, Units.val_mul]
    rw [hμ₂ϖ]
    linear_combination (ν₁ (uniformizer p) : E) * hh
  have h₁' : ∀ a, (μ₂ a : E) * (half a : E) = ν₁ a := fun a => by
    simpa using congrArg (fun χ : LocalCharacter p E => (χ a : E)) hunr
  have h₂' : ∀ d, (μ₁ d : E) * (half d : E)⁻¹ = ν₂ d := by
    intro d
    have hc := hcent d
    rw [← h₁' d] at hc
    have hμ : (μ₂ d : E) ≠ 0 := (μ₂ d).ne_zero
    have hh' : (half d : E) ≠ 0 := (half d).ne_zero
    field_simp
    apply mul_left_cancel₀ hμ
    linear_combination hc
  exact ⟨modelOfEq half μ₂ μ₁ h₁' h₂'⟩

end ZInQ.Manuscript.RC.MsAppFLocal
