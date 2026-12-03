import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_EvenUpper_Cubes
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_RC_Wiring_Even

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_EvenUpper_Cubes` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stageEllipticNC
attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stagePrimeNC

attribute [local instance] ZInQ.Manuscript.RC.EvenAuxFaithful.ScopedSourceNC.nf
attribute [local instance] ZInQ.Manuscript.RC.EvenBudget.SourceAtPlaceNC.instField
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.algO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.czK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.instK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.instO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.smulO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.t2K
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.topK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.topO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.trK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.trO
attribute [local instance] ZInQ.Manuscript.RC.Ms2Constituents.KSplit.HalfIntegralBlocksNC.neN
attribute [local instance] ZInQ.Manuscript.RC.Ms2Constituents.KSplit.HalfIntegralBlocksNC.neN₁
attribute [local instance] ZInQ.Manuscript.RC.ThetaBound.ThetaSideFaithfulNC.alg
attribute [local instance] ZInQ.Manuscript.RC.ThetaBound.ThetaSideFaithfulNC.ring
attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

namespace ZInQ.Contrib.CloudB3RC53.EvenUpper

open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
attribute [local instance] Nat.fact_prime_two
variable {ℓ : ℕ} (W : WData ℓ)
/-- **The single-precision inputs from (3.3a), RC11's (3.2), the realized cubes (any parameters)
and the Boolean comparison** (tex 2302–2341), `PROVED`. -/
theorem evenUpperInputsAt_of'NBNC (unitSym : ℤ → Prop) (C₀ : ℤ)
    (h33a : ∀ p, unitSym p → p ≠ 0 ∧ W.Lstar p ≠ 0 ∧ padicValRat 2 (W.Lstar p) ≤ 2 * omega p + C₀)
    {N₀ : ℕ} (L : Even.CentralNormalizationNC (Ecurve ℓ)) (hLW : L.Lstar = W.Lstar)
    (h32 : Even.EvenScalar32NC (Ecurve ℓ) N₀ L)
    (hcubes : ∀ d : ℤ, d ≠ 0 → W.Partitionable d → Z2Corank (selmerTwoPower (Etw ℓ d)) 0 →
      ∀ b : ℕ, ∃ fam : Even.BinaryFamily N₀, b ≤ fam.b ∧ fam.h 0 = d ∧
        ∀ x, x ≠ 0 → unitSym (fam.h x)) :
    ZInQ.Contrib.OneProof.Ms7Mx.BCNB.EvenUpperInputsAtOdd W := by
  classical
  obtain ⟨Cev, C, h32⟩ := h32
  refine ⟨C₀, C, fun d hd0 hpart hcz => ?_⟩
  set M : ℕ := (C₀ + C + 1).toNat + Cev with hM
  obtain ⟨fam, hb, hh0, hunit⟩ := hcubes d hd0 hpart hcz (2 ^ (M - 1))
  obtain ⟨uf, hint, hzero, hbd⟩ := h32 fam
  obtain ⟨x, hx0, hcong⟩ := boolean_comparison uf Cev hint M (by
    have : 2 ^ (M - 1) - 1 < 2 ^ (M - 1) := Nat.sub_lt (Nat.two_pow_pos _) one_pos
    omega)
  -- representative addresses, chosen after the comparison
  let rep : ℤ → (Fin fam.b → ZMod 2) := fun p =>
    if p = fam.h 0 then 0 else if p = fam.h x then x else
      if hp : ∃ y, fam.h y = p then hp.choose else 0
  have hrep : ∀ y, fam.h (rep (fam.h y)) = fam.h y := by
    intro y
    simp only [rep]
    split_ifs with h1 h2 h3
    · exact h1.symm
    · exact h2.symm
    · exact h3.choose_spec
    · exact absurd ⟨y, rfl⟩ h3
  let art : ℤ → ℚ_[2] := fun p => if W.Lstar p = 0 then 0 else
    (2 : ℚ_[2]) ^ (padicValRat 2 (W.Lstar p) - 2 * (omega p : ℤ) - (shaLength (Etw ℓ p) : ℤ))
  let u : ℤ → ℚ_[2] := fun p =>
    if ∃ y, fam.h y = p then Even.central (Even.charEval uf (rep p)) else art p
  have hu_fam : ∀ y, u (fam.h y) = Even.central (Even.charEval uf (rep (fam.h y))) := by
    intro y; simp only [u, ite_eq_left (⟨y, rfl⟩ : ∃ z, fam.h z = fam.h y)]
  refine ⟨fun p => unitSym p ∧ Odd p, u, fun p hp => hp.2, fun p hp => h33a p hp.1,
    fun p hp0 hcp => ?_, ?_⟩
  · by_cases hp : ∃ y, fam.h y = p
    · obtain ⟨y, rfl⟩ := hp
      rw [hu_fam]
      set z := rep (fam.h y)
      have hz : fam.h z = fam.h y := hrep y
      have hcz' : Even.CorankZero (Ecurve ℓ) (fam.h z) := by rw [hz]; exact hcp
      refine ⟨by rw [hzero z hcz', hLW, hz], fun hL => ?_⟩
      have := hbd z hcz' (by rw [hLW, hz]; exact hL)
      rw [hLW, even_omega_eq, hz] at this
      exact_mod_cast this
    · have hart : u p = art p := by simp only [u, ite_eq_right hp]
      rw [hart]
      by_cases hL : W.Lstar p = 0
      · simp [art, hL]
      · simp only [art, ite_eq_right hL]
        refine ⟨⟨fun h0 => absurd h0 (zpow_ne_zero _ two_ne_zero), fun h0 => absurd h0 hL⟩,
          fun _ => ?_⟩
        rw [Padic.valuation_zpow]
        have h2 : (2 : ℚ_[2]).valuation = 1 := by simp
        rw [h2, mul_one, sub_self, abs_zero]
        exact_mod_cast Nat.zero_le C
  · refine ⟨fam.h x, ⟨hunit x hx0, fam.odd x⟩, ?_⟩
    have hd : u d = Even.central (Even.charEval uf 0) := by
      rw [← hh0, hu_fam]; simp [rep]
    by_cases hx : fam.h x = fam.h 0
    · left; rw [hx, hh0]
    · have hux : u (fam.h x) = Even.central (Even.charEval uf x) := by
        rw [hu_fam]; simp [rep, hx]
      rw [hux, hd]
      rcases hcong with heq | hge
      · exact Or.inl heq
      · right
        have : (C₀ + C + 1 : ℤ) ≤ (M : ℤ) - Cev := by
          rw [hM]; push_cast; have := Int.self_le_toNat (C₀ + C + 1); omega
        exact le_trans (by exact_mod_cast this) hge

end ZInQ.Contrib.CloudB3RC53.EvenUpper
