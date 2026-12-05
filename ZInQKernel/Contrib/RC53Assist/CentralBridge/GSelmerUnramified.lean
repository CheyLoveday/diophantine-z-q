import ZInQKernel.Contrib.RC53Assist.CentralBridge.SelmerUnramified
import ZInQKernel.Contrib.RC53Assist.CentralBridge.GLocalPoint

/-!
# Selmer classes are unramified at good places, for a general curve `E/ℚ`

The curve-specific part of `CentralBridge/SelmerUnramified.lean` (G-C's Kummer producer
chain; P35-Q1), with `Ecurve ℓ` replaced by an arbitrary elliptic `E : WeierstrassCurve ℚ`
and the hypothesis `6ℓ ∉ q` (through `ecurve_good_at`) replaced by `GoodAt E q`: integral
coefficients, unit discriminant and `2 ∉ q` for `E_K` at `q`, exactly the conclusion of G-C's
`ecurve_good_at`. Namespace `…CentralBridge.Gen`; statements and proofs verbatim up to that
substitution. The generic lemmas (`map_eq_of_nsmul_map_eq_of_mem_inertia`, `exists_prime_mem`,
`exists_galKEquiv_symm_decompMap_eq`, the valuation lemmas) are G-C's, used as they are.
-/

noncomputable section

open IsDedekindDomain NumberField TauCeti TauCeti.ContCohomology
open ZInQ.Manuscript.RC53Assist.QuadraticDescent ZInQ.Manuscript.RC53Assist.CentralUniversal
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.KummerMaps ZInQ.Manuscript.RC.CoefModules

namespace ZInQ.Manuscript.RC53Assist.CentralBridge.Gen

attribute [local instance] factPrime

/-- Equality in `ℚ̄` is decided classically. -/
local instance (priority := high) gselDecEqAlgQ : DecidableEq (AlgebraicClosure ℚ) :=
  fun a b => Classical.propDecidable (a = b)

/-- **Good reduction of `E_K` at `w`**, in the form of G-C's `ecurve_good_at`: integral
coefficients, unit discriminant, and `w ∤ 2`. Kind: definition. -/
def GoodAt (E : WeierstrassCurve ℚ) {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) : Prop :=
  (∀ a ∈ ({(E.baseChange K).a₁, (E.baseChange K).a₂, (E.baseChange K).a₃, (E.baseChange K).a₄,
      (E.baseChange K).a₆} : Set K), w.valuation K a ≤ 1) ∧
    w.valuation K (E.baseChange K).Δ = 1 ∧ (2 : 𝓞 K) ∉ w.asIdeal

section Selmer

variable {k : ℤ} {E : WeierstrassCurve ℚ}

/-- `E(ℚˢ) → E(ℚ_[p]ˢ)` along `τ` is injective. -/
theorem pointCoeffBaseChange_injective {p : Nat.Primes} (τ : SepEmb ℚ (QpCompletion p)) :
    Function.Injective (E.pointCoeffBaseChange τ) := by
  intro P Q hPQ
  obtain ⟨P, rfl⟩ := E.pointCoeffEquiv.surjective P
  obtain ⟨Q, rfl⟩ := E.pointCoeffEquiv.surjective Q
  congr 1
  rcases P with _ | ⟨x, y, h⟩ <;> rcases Q with _ | ⟨x', y', h'⟩
  · rfl
  · rw [← WeierstrassCurve.Affine.Point.zero_def, map_zero, map_zero,
      WeierstrassCurve.pointCoeffBaseChange_pointCoeffEquiv_some] at hPQ
    exact absurd ((AddEquiv.map_eq_zero_iff _).1 hPQ.symm) (by simp)
  · rw [← WeierstrassCurve.Affine.Point.zero_def, map_zero, map_zero,
      WeierstrassCurve.pointCoeffBaseChange_pointCoeffEquiv_some] at hPQ
    exact absurd ((AddEquiv.map_eq_zero_iff _).1 hPQ) (by simp)
  · rw [WeierstrassCurve.pointCoeffBaseChange_pointCoeffEquiv_some,
      WeierstrassCurve.pointCoeffBaseChange_pointCoeffEquiv_some] at hPQ
    obtain ⟨hx, hy⟩ := WeierstrassCurve.Affine.Point.some.inj ((AddEquiv.injective _) hPQ)
    exact some_eq_some (τ.injective hx) (τ.injective hy) _ _

/-- Local triviality of a Selmer class along the decomposition group of `τ`, as a cocycle
identity. -/
theorem exists_decomp_trivializer (z : Z1 (galK (sqrtK k)) (TwoPowerCoeff E))
    (hz : (z : H1 (galK (sqrtK k)) (TwoPowerCoeff E)) ∈ selmerK (sqrtK k) E)
    (p : Nat.Primes) (τ : SepEmb ℚ (QpCompletion p)) :
    ∃ x : (E.baseChange (QpCompletion p)).PointCoeff, ∀ h : decomp (sqrtK k) τ,
      h • x - x = E.pointCoeffBaseChange τ
        ((z.1 (decompHom (sqrtK k) τ h) : TwoPowerCoeff E) : E.PointCoeff) := by
  have hloc := ((mem_shaK (sqrtK k)).1 ((mem_selmerK (sqrtK k)).1 hz)).1 p τ
  rw [locK, inclK, explicitMap1_mk, explicitMap1_mk, H1pi_eq_zero_iff, mem_B1_iff] at hloc
  obtain ⟨x, hx⟩ := hloc
  refine ⟨x, fun h => ?_⟩
  rw [hx h, cocyclesMap1_apply, cocyclesMap1_apply]
  rfl

/-- At a place at which `E` has good reduction (`GoodAt`), the element of the decomposition group attached to an element of
inertia fixes every point of `E(ℚ_[p]ˢ)` a two-power multiple of which it fixes. -/
theorem decomp_fix_of_two_pow {p : Nat.Primes} {τ : SepEmb ℚ (QpCompletion p)}
    [E.IsElliptic]
    (hgood : GoodAt E (placeOf k p τ))
    {g : Gloc (QuadraticField k) (placeOf k p τ)}
    (hg : urRes (QuadraticField k) (placeOf k p τ) g = 1)
    (P : (E.baseChange (QpCompletion p)).PointCoeff) (N : ℕ)
    (hP : (2 ^ N : ℕ) • ((decompGlocEquiv k p τ).symm g • P) = (2 ^ N : ℕ) • P) :
    (decompGlocEquiv k p τ).symm g • P = P := by
  obtain ⟨hgood_int, hgood_Δ, hgood_2⟩ := hgood
  have hgI : g ∈ TauCeti.inertiaSubgroup (Kw k p τ) :=
    TauCeti.mem_inertiaSubgroup_iff.2 fun y hy => fix_of_urRes_eq_one _ _ g hg y hy
  have hv : ∀ a : QuadraticField k, (placeOf k p τ).valuation (QuadraticField k) a ≤ 1 →
      ValuativeRel.valuation (Kw k p τ) (algebraMap (QuadraticField k) (Kw k p τ) a) ≤ 1 :=
    fun a ha => valuation_le_one_of_valued _ (by rw [valued_algebraMap]; exact ha)
  have hv1 : ∀ a : QuadraticField k, (placeOf k p τ).valuation (QuadraticField k) a = 1 →
      ValuativeRel.valuation (Kw k p τ) (algebraMap (QuadraticField k) (Kw k p τ) a) ≤ 1 ∧
        ValuativeRel.valuation (Kw k p τ) (algebraMap (QuadraticField k) (Kw k p τ) a)⁻¹ ≤ 1 :=
    fun a ha => ⟨hv a ha.le, by rw [← map_inv₀]; exact hv _ (by rw [map_inv₀, ha, inv_one])⟩
  have h2v : (placeOf k p τ).valuation (QuadraticField k) 2 = 1 := by
    have := (HeightOneSpectrum.valuation_eq_one_iff_notMem (K := QuadraticField k)
      (placeOf k p τ)).2 hgood_2
    rwa [map_ofNat] at this
  have hint : ∀ a ∈ ({((E.baseChange (QuadraticField k)).baseChange (Kw k p τ)).a₁,
      ((E.baseChange (QuadraticField k)).baseChange (Kw k p τ)).a₂,
      ((E.baseChange (QuadraticField k)).baseChange (Kw k p τ)).a₃,
      ((E.baseChange (QuadraticField k)).baseChange (Kw k p τ)).a₄,
      ((E.baseChange (QuadraticField k)).baseChange (Kw k p τ)).a₆} : Set (Kw k p τ)),
      ValuativeRel.valuation (Kw k p τ) a ≤ 1 := by
    rintro a (rfl | rfl | rfl | rfl | rfl) <;> exact hv _ (hgood_int _ (by simp))
  have hΔq := hv1 _ hgood_Δ
  rw [← WeierstrassCurve.map_Δ] at hΔq
  have h2N : (placeOf k p τ).valuation (QuadraticField k) ((2 ^ N : ℕ) : QuadraticField k) = 1 := by
    rw [Nat.cast_pow, map_pow, Nat.cast_ofNat, h2v, one_pow]
  have hn := hv1 _ h2N
  rw [map_natCast] at hn
  have hn0 : ((2 ^ N : ℕ) : Kw k p τ) ≠ 0 := fun h0 => by
    have e := valued_algebraMap (placeOf k p τ) ((2 ^ N : ℕ) : QuadraticField k)
    rw [map_natCast, h0, map_zero, h2N] at e
    exact zero_ne_one e
  obtain ⟨Q, rfl⟩ := psiPt_surjective (k := k) (p := p) (τ := τ) (E := E) P
  obtain ⟨Q, rfl⟩ := (ptEquiv _ _).surjective Q
  rw [← psiPt_smul, ContinuousMulEquiv.apply_symm_apply, smul_ptEquiv] at hP ⊢
  have hQ := map_eq_of_nsmul_map_eq_of_mem_inertia _ hint hΔq.1 hΔq.2 (2 ^ N) hn0 hn.1 hn.2
    hgI Q (by
      simp only [← map_nsmul] at hP
      have e := (ptEquiv _ _).injective (psiPt_injective hP)
      rwa [map_nsmul] at e)
  rw [hQ]

/-- **Selmer cocycles vanish on inertia at good places.** Let `z` be a cocycle of `G_K`,
`K = ℚ(√k)`, with values in `E(ℚˢ)[2^∞]`, whose class lies in the two-primary Selmer group, and
let `q` be a finite place of `K` at which `E` has good reduction (`GoodAt`). Then `z` vanishes on the image in `G_K` of every
element of `G_{K_q}` acting trivially on `K_q^{ur}`. -/
theorem selmer_unramified [E.IsElliptic] (z : Z1 (galK (sqrtK k)) (TwoPowerCoeff E))
    (hz : (z : H1 (galK (sqrtK k)) (TwoPowerCoeff E)) ∈ selmerK (sqrtK k) E)
    (q : HeightOneSpectrum (𝓞 (QuadraticField k)))
    (hgood : GoodAt E q)
    (g : Gloc (QuadraticField k) q) (hg : urRes (QuadraticField k) q g = 1) :
    (z : galK (sqrtK k) → TwoPowerCoeff E)
      ((galKEquiv k).symm (decompMap (QuadraticField k) q g)) = 0 := by
  -- an embedding `τ : ℚˢ → ℚ_[p]ˢ` cutting out `q`; local triviality along its decomposition
  -- group; conjugation relating it to the decomposition map at `q`
  obtain ⟨p, hpq⟩ := exists_prime_mem q
  obtain ⟨τ, rfl⟩ := exists_placeOf_eq k p q hpq
  obtain ⟨x, hx'⟩ := exists_decomp_trivializer z hz p τ
  obtain ⟨ρ, hrel⟩ := exists_galKEquiv_symm_decompMap_eq p τ g
  set h := (decompGlocEquiv k p τ).symm g with hh
  have hfix : ∀ (P : (E.baseChange (QpCompletion p)).PointCoeff) (N : ℕ),
      (2 ^ N : ℕ) • (h • P) = (2 ^ N : ℕ) • P → h • P = P :=
    fun P N hP => decomp_fix_of_two_pow hgood hg P N hP
  -- the cocycle identity, read along `τ`
  have hzc : ∀ a b : galK (sqrtK k), z.1 (a * b) = a • z.1 b + z.1 a := (mem_Z1_iff.1 z.2).2
  have hconj := ZInQ.Manuscript.RC53Assist.CentralBridge.smul_cocycle_conj hzc ρ (decompHom (sqrtK k) τ h)
  obtain ⟨N₁, hN₁⟩ := AddCommGroup.mem_primaryComponent.mp (z.1 ρ).2
  obtain ⟨N₂, hN₂⟩ := AddCommGroup.mem_primaryComponent.mp (z.1 (decompHom (sqrtK k) τ h)).2
  have hT : h • E.pointCoeffBaseChange τ ((z.1 ρ : TwoPowerCoeff E) :
      E.PointCoeff) = E.pointCoeffBaseChange τ
        ((z.1 ρ : TwoPowerCoeff E) : E.PointCoeff) := by
    apply hfix _ N₁
    have h0 : (2 ^ N₁ : ℕ) • E.pointCoeffBaseChange τ
        ((z.1 ρ : TwoPowerCoeff E) : E.PointCoeff) = 0 := by
      rw [← map_nsmul, hN₁, map_zero]
    rw [h0, smul_comm, h0, smul_zero]
  have hxfix : h • x = x := by
    apply hfix x N₂
    have e : (2 ^ N₂ : ℕ) • (h • x - x) = (2 ^ N₂ : ℕ) • E.pointCoeffBaseChange τ
        ((z.1 (decompHom (sqrtK k) τ h) : TwoPowerCoeff E) : E.PointCoeff) := by
      rw [hx' h]
    rw [nsmul_sub, ← map_nsmul, hN₂, map_zero, sub_eq_zero] at e
    exact e
  have heq : E.pointCoeffBaseChange τ ((decompHom (sqrtK k) τ h • z.1 ρ :
      TwoPowerCoeff E) : E.PointCoeff) =
      h • E.pointCoeffBaseChange τ ((z.1 ρ : TwoPowerCoeff E) :
        E.PointCoeff) := by
    rw [Subgroup.smul_def, coe_smul_twoPowerCoeff]
    exact E.pointCoeffBaseChange_smul τ (h : AbsoluteGaloisGroup (QpCompletion p)) _
  have hR : decompHom (sqrtK k) τ h • z.1 ρ + (z.1 (decompHom (sqrtK k) τ h) + -z.1 ρ) = 0 := by
    apply Subtype.ext
    apply pointCoeffBaseChange_injective τ
    rw [AddSubgroup.coe_add, AddSubgroup.coe_add, AddSubgroup.coe_neg, AddSubgroup.coe_zero,
      map_add, map_add, map_neg, map_zero, heq, hT, ← hx' h, hxfix, sub_self, zero_add,
      add_neg_cancel]
  change z.1 ((galKEquiv k).symm (decompMap (QuadraticField k) (placeOf k p τ) g)) = 0
  rw [hrel]
  rw [hR] at hconj
  exact (smul_eq_zero_iff_eq ρ).1 hconj

end Selmer

end ZInQ.Manuscript.RC53Assist.CentralBridge.Gen
