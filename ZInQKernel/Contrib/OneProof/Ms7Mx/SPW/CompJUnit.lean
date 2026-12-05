import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.CompJLimit
import ZInQKernel.Contrib.OneProof.Ms7Mx.LimFun.Uprim

/-!
# R3: the ultralimit of the stage scalars is a unit of `𝒪`

Manuscript `diophantine_zq.tex`, tex 3729–3735, 3756–3779 (the local factors are units of `𝒪`,
so `a₀ = 0` and `L₀ = 1`). A stage scalar congruent modulo `2` to `X^e` times a unit, with `e`
below a fixed bound `n ≤ s`, does not lie in `(2, X^n)`; the ultralimit of such scalars is not in
`(2, X^n)` (an open ideal), hence not in `(2)`, hence a unit of `Λ_{(2)}`, and its image in `KHat`
has inverse in `𝒪 = OAt2`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW

open Filter ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Limits
open ZInQ.Contrib.OneProof.Ms7Mx.SPF ZInQ.Contrib.OneProof.Ms7Mx.LimFun
open ZInQ.Manuscript.RC.Rings (LambdaTwo v2_nonneg_iff_mem_range)
open scoped PowerSeries.WithPiTopology Classical

/-- The open ideal `(2, X^n)` of `Λ`. -/
def twoX (n : ℕ) : Ideal Lambda := Ideal.span {2, PowerSeries.X ^ n}

/-- `(2^s, X^s) ≤ (2, X^n)` for `0 < s`, `n ≤ s`. PROVED. -/
theorem stageIdeal_le_twoX {n s : ℕ} (hn : n ≤ s) (hs : 0 < s) : stageIdeal s ≤ twoX n := by
  rw [stageIdeal, twoX, Ideal.span_le]
  intro a ha
  rcases ha with rfl | rfl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
    rw [pow_succ]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
  · rw [← Nat.sub_add_cancel hn, pow_add]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))

/-- `(2, X^n)` is open. PROVED. -/
theorem twoX_isOpen (n : ℕ) : IsOpen (twoX n : Set Lambda) :=
  Submodule.isOpen_mono (stageIdeal_le_twoX (Nat.le_succ n) n.succ_pos) (stageIdeal_isOpen (n + 1))

/-- `X^e ∉ (2, X^n)` for `e < n`. PROVED. -/
theorem X_pow_not_mem_twoX {e n : ℕ} (h : e < n) : (PowerSeries.X ^ e : Lambda) ∉ twoX n := by
  intro hm
  rw [twoX, Ideal.mem_span_pair] at hm
  obtain ⟨a, b, hab⟩ := hm
  have h2 : (2 : Lambda) = PowerSeries.C (2 : ℤ_[2]) := by rw [map_ofNat]
  have hc := congrArg (PowerSeries.coeff e) hab
  rw [map_add, h2, PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_X_pow'] at hc
  simp only [show ¬ n ≤ e by omega, ↓reduceIte, add_zero, PowerSeries.coeff_X_pow_self] at hc
  have hu : IsUnit (2 : ℤ_[2]) := ⟨⟨2, _, by rw [mul_comm]; exact hc, hc⟩, rfl⟩
  have hn2 : ‖(2 : ℤ_[2])‖ = 2⁻¹ := by simpa using PadicInt.norm_p (p := 2)
  rw [PadicInt.isUnit_iff, hn2] at hu
  norm_num at hu

/-- **The ultralimit stays outside `(2, X^n)`.** PROVED. -/
theorem ulimS_not_mem (U : Ultrafilter ℕ) (G : Set ℕ) (δ : ∀ s ∈ G, StageRing s) (n : ℕ)
    (hG : ∀ᶠ s in (U : Filter ℕ), s ∈ G)
    (h : ∀ᶠ s in (U : Filter ℕ), ∀ hs : s ∈ G, liftS s (δ s hs) ∉ twoX n) :
    ulimS U G δ ∉ twoX n := by
  intro hm
  unfold ulimS at hm
  rw [ZInQ.Contrib.RC53Assist.InnerLimit.ulim_mem_iff _ (twoX_isOpen n)] at hm
  obtain ⟨s, h1, h2, h3⟩ := (hm.and (hG.and h)).exists
  simp only [h2, dite_true] at h1
  exact h3 h2 h1

/-- **A stage scalar `≡ X^e · unit (mod 2)` with `e < n ≤ s` lifts outside `(2, X^n)`.**
PROVED. -/
theorem liftS_not_mem {s n e : ℕ} (hn : n ≤ s) (hs : 0 < s) (he : e < n) (a u : StageRing s)
    (hu : IsUnit u)
    (ha : a - (Ideal.Quotient.mk (stageIdeal s) PowerSeries.X) ^ e * u ∈
      Ideal.span {(2 : StageRing s)}) :
    liftS s a ∉ twoX n := by
  intro hm
  have h1 : a ∈ (twoX n).map (Ideal.Quotient.mk (stageIdeal s)) := by
    have := Ideal.mem_map_of_mem (Ideal.Quotient.mk (stageIdeal s)) hm
    rwa [liftS, Ideal.Quotient.mk_out] at this
  have h2 : Ideal.span {(2 : StageRing s)} ≤ (twoX n).map (Ideal.Quotient.mk (stageIdeal s)) := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    have e2 : Ideal.Quotient.mk (stageIdeal s) (2 : Lambda) = 2 := map_ofNat _ 2
    rw [← e2]
    exact Ideal.mem_map_of_mem (Ideal.Quotient.mk (stageIdeal s))
      (Ideal.subset_span (Set.mem_insert (2 : Lambda) _) : (2 : Lambda) ∈ twoX n)
  have h3 : (Ideal.Quotient.mk (stageIdeal s) PowerSeries.X) ^ e * u ∈
      (twoX n).map (Ideal.Quotient.mk (stageIdeal s)) := by
    have := sub_mem h1 (h2 ha)
    rwa [sub_sub_cancel] at this
  have h4 : (Ideal.Quotient.mk (stageIdeal s) PowerSeries.X) ^ e ∈
      (twoX n).map (Ideal.Quotient.mk (stageIdeal s)) := by
    obtain ⟨v, rfl⟩ := hu
    have := Ideal.mul_mem_right (↑v⁻¹ : StageRing s) _ h3
    rwa [mul_assoc, Units.mul_inv, mul_one] at this
  rw [← map_pow, Ideal.mem_quotient_iff_mem (stageIdeal_le_twoX hn hs)] at h4
  exact X_pow_not_mem_twoX he h4

/-- **An element of `Λ` outside `(2, X^n)` is a unit of `𝒪` in `KHat`.** PROVED. -/
theorem inv_mem_OAt2 (x : Lambda) (n : ℕ) (hx : x ∉ twoX n) :
    ∃ y ∈ OAt2, y * algebraMap Lambda KHat x = 1 := by
  have h2 : x ∉ Ideal.span {(2 : Lambda)} := fun h =>
    hx (Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) h)
  have hu : IsUnit (algebraMap Lambda LambdaTwo x) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff LambdaTwo (Ideal.span {(2 : Lambda)}) x).mpr h2
  obtain ⟨w, hw⟩ := hu
  refine ⟨algebraMap (FractionRing Lambda) KHat (algebraMap LambdaTwo (FractionRing Lambda) ↑w⁻¹),
    ?_, ?_⟩
  · rw [algebraMap_mem_OAt2_iff, v2_nonneg_iff_mem_range]
    exact ⟨_, rfl⟩
  · change _ * algebraMap (FractionRing Lambda) KHat (algebraMap Lambda (FractionRing Lambda) x) = 1
    rw [IsScalarTower.algebraMap_apply Lambda LambdaTwo (FractionRing Lambda) x, ← hw, ← map_mul,
      ← map_mul, Units.inv_mul, map_one, map_one]

end ZInQ.Contrib.OneProof.Ms7Mx.SPW
