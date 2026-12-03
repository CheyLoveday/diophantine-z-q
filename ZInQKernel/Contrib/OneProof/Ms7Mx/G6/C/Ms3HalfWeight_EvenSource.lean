import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.EvenSource
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms2Constituents_KSplit_Gaps

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms3HalfWeight.EvenSource` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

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
attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

noncomputable section
namespace ZInQ.Contrib.OneProof.Ms3HalfWeight

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups Manifold
open ZInQ.Manuscript.RC.EvenReading (GenuineEvenSourceNC)
open ZInQ.Manuscript.RC.PrintsAnalytic (IsHalfIntegralWeightCuspForm hiwCoeff)
open ZInQ.Manuscript.RC.KSplitSeed (evenCoeffNC evenUnitSieve)
section Bundle

variable {ℓ : ℕ}
  {C : ZInQ.Manuscript.RC.Even.CentralNormalizationNC (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)}
  {k : ℤ} {hk : k < 0} {S : Finset ℕ}
/-- **The even source as a form of `Wt32`**: the series `∑ evenCoeffNC G n qⁿ` is a form of weight
`3/2` on `Γ₀(4N)`, the primes of `4N` lie in `S`, and its character is `G.P.ψ` on the units. -/
structure EvenSourceWt32NC (G : GenuineEvenSourceNC C hk S) where
  N : ℕ
  ne : NeZero N
  ψ : DirichletCharacter ℂ (4 * N)
  f : Wt32 N ψ
  hq : HasQSeries f.toFun (evenCoeffNC G)
  hPN : G.P.N ∣ 4 * N
  levelS : ∀ q, q.Prime → q ∣ 4 * N → q ∈ S
  char : ∀ u : (ZMod (4 * N))ˣ, ψ u = G.P.ψ ((u : ZMod (4 * N)).cast)

theorem two_mem_SNC (G : GenuineEvenSourceNC C hk S) : 2 ∈ S :=
  G.P.hNS 2 Nat.prime_two (dvd_trans (by norm_num) G.P.hN)

theorem source_ne_zeroNC (G : GenuineEvenSourceNC C hk S) : ∃ z, G.P.g z ≠ 0 := by
  by_contra h
  push Not at h
  have hg : G.P.g = fun _ => 0 := funext h
  have := G.P.ha₀
  rw [hg, hiwCoeff_zero] at this
  exact this rfl

/-- **The even source is a form of `Wt32`** (PROVED from the printed theta law). -/
theorem nonempty_evenSourceWt32NC (hθ : ThetaMultiplierLaw) (G : GenuineEvenSourceNC C hk S) :
    Nonempty (EvenSourceWt32NC G) := by
  have hS : ∀ q ∈ S, q.Prime := G.P.hS₀
  have h4 := G.P.hN
  set N' := G.P.N / 4 with hN'
  have hNeq : G.P.N = 4 * N' := (Nat.mul_div_cancel' h4).symm
  have hN0 : G.P.N ≠ 0 := by
    intro h0
    have hfac := G.P.hNS 5 (by norm_num) (by rw [h0]; exact dvd_zero 5)
    have hfac' := G.P.hNS 7 (by norm_num) (by rw [h0]; exact dvd_zero 7)
    -- the level is a positive multiple of four whose primes lie in `S`; `S` is finite, and
    -- every prime divides `0`, so `S` would contain every prime
    obtain ⟨q, hqS, hq⟩ := Nat.exists_infinite_primes (S.sup id + 1)
    have hqmem := G.P.hNS q hq (by rw [h0]; exact dvd_zero q)
    have hle : q ≤ S.sup id := Finset.le_sup (f := id) hqmem
    omega
  have : NeZero N' := ⟨by omega⟩
  obtain ⟨g₀, hg₀⟩ := exists_wt32_of_hiw hθ G.P.hg.1 (source_ne_zeroNC G) N' hNeq
  have hmd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G.P.g := hg₀ ▸ g₀.holo
  have hper : ∀ z : ℍ, G.P.g ((1 : ℝ) +ᵥ z) = G.P.g z := by
    intro z
    rw [← hg₀]
    exact g₀.periodic z _ 1 (by simp [add_comm])
  have hbd : IsBoundedAtImInfty G.P.g := by
    obtain ⟨c, A, hcA⟩ := g₀.cusp 1
    rw [UpperHalfPlane.isBoundedAtImInfty_iff]
    refine ⟨c, A, fun z hz => ?_⟩
    have := hcA z hz
    simp only [one_smul, autDen] at this
    rw [← hg₀]
    simpa using this
  have hq₀ : HasQSeries g₀.toFun (hiwCoeff G.P.g) := by
    rw [hg₀]; exact hasQSeries_qExpansion hmd hper hbd
  have : NeZero (sieveMod S) := ⟨sieveMod_ne_zero hS⟩
  let f₁ := g₀.sieve (sieveMod S) (sieveFn S) (sieveFn_sq hS)
  let f := f₁.smul (hiwCoeff G.P.g 1)⁻¹
  have : NeZero (N' * sieveMod S ^ 2) := ⟨Nat.mul_ne_zero (NeZero.ne N') (by simp [NeZero.ne])⟩
  refine ⟨⟨N' * sieveMod S ^ 2, inferInstance, _, f, ?_, ?_, ?_, ?_⟩⟩
  · have h1 := (hq₀.sieveOp (sieveMod S) (sieveFn S)).smul (hiwCoeff G.P.g 1)⁻¹
    have e2 : evenCoeffNC G =
        (hiwCoeff G.P.g 1)⁻¹ • fun n : ℕ =>
          sieveFn S (n : ZMod (sieveMod S)) * hiwCoeff G.P.g n := by
      funext n
      simp only [Pi.smul_apply, smul_eq_mul]
      unfold evenCoeffNC
      rw [sieveFn_natCast hS]
      split_ifs <;> simp [div_eq_inv_mul]
    rw [e2]
    exact h1
  · rw [hNeq]; exact Nat.mul_dvd_mul_left 4 (dvd_mul_right _ _)
  · intro q hq hqd
    rcases (Nat.Prime.dvd_mul hq).1 hqd with h | h
    · have : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1
        (hq.dvd_of_dvd_pow (show q ∣ 2 ^ 2 by norm_num; exact h))
      rw [this]; exact two_mem_SNC G
    · rcases (Nat.Prime.dvd_mul hq).1 h with h' | h'
      · exact G.P.hNS q hq (by rw [hNeq]; exact Dvd.dvd.mul_left h' 4)
      · have h'' := hq.dvd_of_dvd_pow h'
        unfold sieveMod at h''
        rcases (Nat.Prime.dvd_mul hq).1 h'' with h3 | h3
        · have : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1
            (hq.dvd_of_dvd_pow (show q ∣ 2 ^ 3 by norm_num; exact h3))
          rw [this]; exact two_mem_SNC G
        · obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 h3
          rw [(Nat.prime_dvd_prime_iff_eq hq (hS r hr)).1 hqr]; exact hr
  · intro u
    have hu : IsUnit ((u : ZMod (4 * (N' * sieveMod S ^ 2))).cast : ZMod (4 * N')) :=
      (Units.map (ZMod.castHom (lvl_sq N' (sieveMod S)) (ZMod (4 * N'))).toMonoidHom u).isUnit
    rw [DirichletCharacter.changeLevel_eq_cast_of_dvd, ← hu.unit_spec,
      DirichletCharacter.changeLevel_eq_cast_of_dvd, hu.unit_spec]
    exact congrArg G.P.ψ (cast_cast_of_dvd (hNeq ▸ dvd_refl _) _)

end Bundle

end ZInQ.Contrib.OneProof.Ms3HalfWeight
