import ZInQKernel.Contrib.OneProof.RC.AddressGenuine.Frobenius
import ZInQKernel.HDecomp.Conductor.LadicCond

/-!
# Bridge B: the places of `ℚ̄` above the maximal ideals of `ℤ̄`

For a maximal ideal `Q` of `ℤ̄ = integralClosure ℤ ℚ̄` containing a prime `p`, a valuation subring
`v` of `ℚ̄` dominating the localization `ℤ̄_Q` (Chevalley's extension theorem, Mathlib's
`LocalSubring.exists_le_valuationSubring`) lies over `p`, and:

* every element of `v` is a fraction `a / s` with `a, s ∈ ℤ̄`, `s ∉ Q` (`exists_mul_eq_of_mem`):
  at the finite level `E = ℚ(x)` the localization of `𝓞_E` at `Q ∩ 𝓞_E` is a discrete valuation
  ring, so `x` or `x⁻¹` is such a fraction, and the second case with numerator in `Q` contradicts
  `x ∈ v`;
* hence the inertia group of `Q` lies in the decomposition and inertia groups of `v`, and every
  arithmetic Frobenius at `Q` is an arithmetic Frobenius at `v` (`placeOfIdeal`).

All results PROVED.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.EvenDensity.BridgeB

open ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.RC.AddressGenuine
open scoped NumberField Pointwise

/-- `ℤ̄` as a subring of `ℚ̄`. -/
abbrev zbarSub : Subring Qbar := (integralClosure ℤ Qbar).toSubring

/-- The identification of the subring `ℤ̄` with `Zbar`. -/
def zbarSubHom : zbarSub →+* Zbar where
  toFun x := ⟨x.1, x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

section Place

variable {Q : Ideal Zbar} (hQ : Q.IsMaximal)

include hQ in
/-- A valuation subring of `ℚ̄` dominating `ℤ̄_Q`. -/
theorem exists_dominating :
    ∃ v : ValuationSubring Qbar, (∀ z : Zbar, (z : Qbar) ∈ v) ∧
      ∀ z ∈ Q, v.valuation (z : Qbar) < 1 := by
  have : (Q.comap zbarSubHom).IsPrime := hQ.isPrime.comap _
  obtain ⟨B, hB⟩ := LocalSubring.exists_le_valuationSubring
    (LocalSubring.ofPrime zbarSub (Q.comap zbarSubHom))
  obtain ⟨hle, hloc⟩ := (LocalSubring.le_def).1 hB
  have h1 := LocalSubring.le_ofPrime zbarSub (Q.comap zbarSubHom)
  refine ⟨B, fun z => hle (h1 z.2), fun z hz => ?_⟩
  have hz' : (⟨(z : Qbar), z.2⟩ : zbarSub) ∈ Q.comap zbarSubHom := hz
  have ha := (IsLocalization.AtPrime.to_map_mem_maximal_iff
    (LocalSubring.ofPrime zbarSub (Q.comap zbarSubHom)).toSubring (Q.comap zbarSubHom) _).2 hz'
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at ha
  have hzB : (z : Qbar) ∈ B := hle (h1 z.2)
  by_contra hge
  have h1' : B.valuation (z : Qbar) = 1 :=
    le_antisymm ((B.valuation_le_one_iff _).2 hzB) (not_lt.1 hge)
  have hu : IsUnit (⟨(z : Qbar), hzB⟩ : B) := (B.valuation_eq_one_iff _).2 h1'
  exact ha (hloc.map_nonunit _ hu)

variable {v : ValuationSubring Qbar} (hv1 : ∀ z : Zbar, (z : Qbar) ∈ v)
  (hv2 : ∀ z ∈ Q, v.valuation (z : Qbar) < 1)

include hQ hv1 hv2 in
/-- The elements of `ℤ̄` outside `Q` are units of `v`. -/
theorem valuation_eq_one_of_notMem {z : Zbar} (hz : z ∉ Q) : v.valuation (z : Qbar) = 1 := by
  let ψ : Zbar →+* v :=
    { toFun := fun z => ⟨z, hv1 z⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let J : Ideal Zbar := (IsLocalRing.maximalIdeal v).comap ψ
  have hJ : ∀ y : Zbar, y ∈ J ↔ v.valuation (y : Qbar) < 1 := fun y =>
    (v.valuation_lt_one_iff (ψ y))
  have hle : Q ≤ J := fun y hy => (hJ y).2 (hv2 y hy)
  have hJt : J ≠ ⊤ := Ideal.comap_ne_top _ (IsLocalRing.maximalIdeal.isMaximal v).ne_top
  have hQJ : Q = J := hQ.eq_of_le hJt hle
  refine le_antisymm ((v.valuation_le_one_iff _).2 (hv1 z)) (not_lt.1 fun h => hz ?_)
  rw [hQJ]
  exact (hJ z).2 h

include hQ hv1 hv2 in
/-- **Every element of `v` is a fraction with denominator outside `Q`.** -/
theorem exists_mul_eq_of_mem {p : ℕ} (hp : p.Prime) (hpQ : ((p : ℤ) : Zbar) ∈ Q) {x : Qbar}
    (hx : x ∈ v) : ∃ a s : Zbar, s ∉ Q ∧ x * (s : Qbar) = a := by
  by_cases hx0 : x = 0
  · exact ⟨0, 1, fun h => hQ.ne_top ((Ideal.eq_top_iff_one Q).2 h), by simp [hx0]⟩
  let E := IntermediateField.adjoin ℚ {x}
  have : FiniteDimensional ℚ E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have : NumberField E := ⟨⟩
  let ιE : 𝓞 E →+* Zbar := NumberField.RingOfIntegers.mapRingHom E.val.toRingHom
  have hιE : ∀ r : 𝓞 E, ((ιE r : Zbar) : Qbar) = algebraMap E Qbar (algebraMap (𝓞 E) E r) :=
    fun r => rfl
  let P : Ideal (𝓞 E) := Q.comap ιE
  have : P.IsPrime := hQ.isPrime.comap _
  have hP0 : P ≠ ⊥ := by
    intro h
    have hmem : ((p : ℤ) : 𝓞 E) ∈ P := by
      change ιE ((p : ℤ) : 𝓞 E) ∈ Q
      rw [map_intCast]
      exact hpQ
    rw [h, Ideal.mem_bot] at hmem
    exact hp.ne_zero (by exact_mod_cast hmem)
  let T := Localization.AtPrime P
  have : IsDiscreteValuationRing T :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 E) hP0 T
  have hg : ∀ y : P.primeCompl, IsUnit (algebraMap (𝓞 E) E y) := by
    intro y
    refine isUnit_iff_ne_zero.2 fun h0 => y.2 ?_
    rw [map_eq_zero_iff _ (IsFractionRing.injective (𝓞 E) E)] at h0
    rw [h0]
    exact P.zero_mem
  let φT : T →+* E := IsLocalization.lift hg
  have hφT : ∀ r : 𝓞 E, φT (algebraMap (𝓞 E) T r) = algebraMap (𝓞 E) E r := fun r =>
    IsLocalization.lift_eq hg r
  let xE : E := ⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩
  have hxE : algebraMap E Qbar xE = x := rfl
  have hxE0 : xE ≠ 0 := fun h => hx0 (by rw [← hxE, h, map_zero])
  obtain ⟨r, s', hs', hrs⟩ := IsFractionRing.div_surjective (A := 𝓞 E) xE
  have hs'0 : algebraMap (𝓞 E) E s' ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 E) E)).2 (nonZeroDivisors.ne_zero hs')
  obtain ⟨c, hc⟩ := ValuationRing.cond (algebraMap (𝓞 E) T r) (algebraMap (𝓞 E) T s')
  obtain ⟨⟨a, t⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl c
  set m := φT (IsLocalization.mk' T a t) with hm_def
  have hm : m * algebraMap (𝓞 E) E t = algebraMap (𝓞 E) E a := by
    rw [hm_def, ← hφT, ← map_mul, IsLocalization.mk'_spec, hφT]
  have ht0 : algebraMap (𝓞 E) E t ≠ 0 := (hg t).ne_zero
  have htQ : ιE t ∉ Q := t.2
  rcases hc with hc | hc
  · -- `x⁻¹ = a / t`
    have h1 : algebraMap (𝓞 E) E r * m = algebraMap (𝓞 E) E s' := by
      rw [hm_def, ← hφT, ← hφT, ← map_mul, hc]
    have hr0 : algebraMap (𝓞 E) E r ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at h1
      exact hs'0 h1.symm
    have hxinv : xE⁻¹ * algebraMap (𝓞 E) E t = algebraMap (𝓞 E) E a := by
      rw [← hrs, inv_div, ← hm, ← h1]
      field_simp
    by_cases haQ : ιE a ∈ Q
    · exfalso
      have e : x⁻¹ * ((ιE t : Zbar) : Qbar) = ((ιE a : Zbar) : Qbar) := by
        rw [hιE, hιE, ← hxE, ← map_inv₀, ← map_mul, hxinv]
      have hv := congrArg v.valuation e
      rw [map_mul, valuation_eq_one_of_notMem hQ hv1 hv2 htQ, mul_one] at hv
      have hlt : v.valuation x⁻¹ < 1 := hv ▸ hv2 _ haQ
      have hxle : v.valuation x ≤ 1 := (v.valuation_le_one_iff _).2 hx
      have h11 : v.valuation x * v.valuation x⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
      have : v.valuation x * v.valuation x⁻¹ < 1 :=
        lt_of_le_of_lt (mul_le_of_le_one_left' hxle) hlt
      exact absurd h11 this.ne
    · refine ⟨ιE t, ιE a, haQ, ?_⟩
      have ha0 : algebraMap (𝓞 E) E a ≠ 0 := by
        intro h0
        rw [h0] at hxinv
        exact (mul_ne_zero (inv_ne_zero fun h => hx0 (by rw [← hxE, h, map_zero])) ht0) hxinv
      have e : xE * algebraMap (𝓞 E) E a = algebraMap (𝓞 E) E t := by
        rw [← hxinv]
        field_simp
      rw [hιE, hιE, ← hxE, ← map_mul, e]
  · -- `x = a / t`
    have h1 : algebraMap (𝓞 E) E s' * m = algebraMap (𝓞 E) E r := by
      rw [hm_def, ← hφT, ← hφT, ← map_mul, hc]
    have e : xE * algebraMap (𝓞 E) E t = algebraMap (𝓞 E) E a := by
      rw [← hrs, ← hm, ← h1]
      field_simp
    refine ⟨ιE a, ιE t, htQ, ?_⟩
    rw [hιE, hιE, ← hxE, ← map_mul, e]

include hQ hv1 hv2 in
/-- An automorphism preserving `Q` preserves `v`. -/
theorem map_mem_of_preserves {p : ℕ} (hp : p.Prime) (hpQ : ((p : ℤ) : Zbar) ∈ Q) {σ : GalQ}
    (hσ : ∀ z : Zbar, σ • z ∈ Q ↔ z ∈ Q) {x : Qbar} (hx : x ∈ v) : σ x ∈ v := by
  obtain ⟨a, s, hs, e⟩ := exists_mul_eq_of_mem hQ hv1 hv2 hp hpQ hx
  have e' : σ x * ((σ • s : Zbar) : Qbar) = ((σ • a : Zbar) : Qbar) := by
    rw [coe_smul_Zbar, coe_smul_Zbar, ← map_mul, e]
  have hs' : σ • s ∉ Q := fun h => hs ((hσ s).1 h)
  have hv := congrArg v.valuation e'
  rw [map_mul, valuation_eq_one_of_notMem hQ hv1 hv2 hs', mul_one] at hv
  rw [← v.valuation_le_one_iff, hv]
  exact (v.valuation_le_one_iff _).2 (hv1 _)

include hQ hv1 hv2 in
/-- An automorphism preserving `Q` lies in the decomposition group of `v`. -/
theorem mem_decomposition_of_preserves {p : ℕ} (hp : p.Prime) (hpQ : ((p : ℤ) : Zbar) ∈ Q)
    {σ : GalQ} (hσ : ∀ z : Zbar, σ • z ∈ Q ↔ z ∈ Q) : σ ∈ v.decompositionSubgroup ℚ := by
  have hσ' : ∀ z : Zbar, σ⁻¹ • z ∈ Q ↔ z ∈ Q := fun z => by
    rw [← hσ (σ⁻¹ • z), smul_inv_smul]
  change σ • v = v
  ext x
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
  constructor
  · intro h
    have := map_mem_of_preserves hQ hv1 hv2 hp hpQ hσ h
    rwa [AlgEquiv.smul_def, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at this
  · intro h
    exact map_mem_of_preserves hQ hv1 hv2 hp hpQ hσ' h

include hQ hv1 hv2 in
/-- The inertia group of `Q` lies in the inertia group of `v`. -/
theorem mem_inertia_of_mem {p : ℕ} (hp : p.Prime) (hpQ : ((p : ℤ) : Zbar) ∈ Q) {τ : GalQ}
    (hτ : τ ∈ Q.inertia GalQ) :
    ∃ h : τ ∈ v.decompositionSubgroup ℚ,
      (⟨τ, h⟩ : v.decompositionSubgroup ℚ) ∈ v.inertiaSubgroup ℚ := by
  have hτz : ∀ z : Zbar, τ • z - z ∈ Q := Ideal.mem_inertia.1 hτ
  have hσ : ∀ z : Zbar, τ • z ∈ Q ↔ z ∈ Q := fun z => by
    constructor
    · intro h
      have := Q.sub_mem h (hτz z)
      rwa [sub_sub_cancel] at this
    · intro h
      have := Q.add_mem (hτz z) h
      rwa [sub_add_cancel] at this
  have hD := mem_decomposition_of_preserves hQ hv1 hv2 hp hpQ hσ (v := v)
  refine ⟨hD, ?_⟩
  -- on `v`, `τ x - x` has positive valuation
  have key : ∀ x ∈ v, v.valuation (τ x - x) < 1 := by
    intro x hx
    obtain ⟨a, s, hs, e⟩ := exists_mul_eq_of_mem hQ hv1 hv2 hp hpQ hx
    have eτ : τ x * ((τ • s : Zbar) : Qbar) = ((τ • a : Zbar) : Qbar) := by
      rw [coe_smul_Zbar, coe_smul_Zbar, ← map_mul, e]
    have hs' : τ • s ∉ Q := fun h => hs ((hσ s).1 h)
    have hN : (τ • a - a) * s - a * (τ • s - s) ∈ Q :=
      Q.sub_mem (Q.mul_mem_right _ (hτz a)) (Q.mul_mem_left _ (hτz s))
    have eN : (τ x - x) * ((s : Qbar) * ((τ • s : Zbar) : Qbar)) =
        (((τ • a - a) * s - a * (τ • s - s) : Zbar) : Qbar) := by
      push_cast
      linear_combination (s : Qbar) * eτ - ((τ • s : Zbar) : Qbar) * e
    have hv := congrArg v.valuation eN
    rw [map_mul, map_mul, valuation_eq_one_of_notMem hQ hv1 hv2 hs,
      valuation_eq_one_of_notMem hQ hv1 hv2 hs', mul_one, mul_one] at hv
    rw [hv]
    exact hv2 _ hN
  rw [ValuationSubring.inertiaSubgroup, MonoidHom.mem_ker]
  refine RingEquiv.ext fun y => ?_
  obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective y
  show (⟨τ, hD⟩ : v.decompositionSubgroup ℚ) • IsLocalRing.residue v b = IsLocalRing.residue v b
  rw [← IsLocalRing.ResidueField.residue_smul, ← sub_eq_zero, ← map_sub,
    IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  exact key _ b.2

include hQ hv1 hv2 in
/-- An arithmetic Frobenius at `Q` is an arithmetic Frobenius at `v`. -/
theorem isArithFrob_of {p : ℕ} (hp : p.Prime) (hpQ : ((p : ℤ) : Zbar) ∈ Q) {φ : GalQ}
    (hφ : IsArithFrobAt ℤ φ Q) : PkgI4.IsArithFrob φ v p := by
  have hφz : ∀ z : Zbar, φ • z - z ^ p ∈ Q := fun z => by
    have := hφ z
    rwa [card_quot_under_of_isMaximal hQ hp hpQ] at this
  have hσ : ∀ z : Zbar, φ • z ∈ Q ↔ z ∈ Q := fun z => by
    constructor
    · intro h
      have := Q.sub_mem h (hφz z)
      rw [sub_sub_cancel] at this
      exact hQ.isPrime.mem_of_pow_mem p this
    · intro h
      have := Q.add_mem (hφz z) (Q.pow_mem_of_mem h p hp.pos)
      rwa [sub_add_cancel] at this
  refine ⟨mem_decomposition_of_preserves hQ hv1 hv2 hp hpQ hσ, fun x hx => ?_⟩
  obtain ⟨a, s, hs, e⟩ := exists_mul_eq_of_mem hQ hv1 hv2 hp hpQ hx
  have eφ : φ x * ((φ • s : Zbar) : Qbar) = ((φ • a : Zbar) : Qbar) := by
    rw [coe_smul_Zbar, coe_smul_Zbar, ← map_mul, e]
  have ep : x ^ p * (s : Qbar) ^ p = (a : Qbar) ^ p := by rw [← mul_pow, e]
  have hs' : φ • s ∉ Q := fun h => hs ((hσ s).1 h)
  have hsp : s ^ p ∉ Q := fun h => hs (hQ.isPrime.mem_of_pow_mem p h)
  have hN : (φ • a - a ^ p) * s ^ p - a ^ p * (φ • s - s ^ p) ∈ Q :=
    Q.sub_mem (Q.mul_mem_right _ (hφz a)) (Q.mul_mem_left _ (hφz s))
  have eN : (φ x - x ^ p) * (((s ^ p : Zbar) : Qbar) * ((φ • s : Zbar) : Qbar)) =
      (((φ • a - a ^ p) * s ^ p - a ^ p * (φ • s - s ^ p) : Zbar) : Qbar) := by
    push_cast
    linear_combination ((s : Qbar) ^ p) * eφ - ((φ • s : Zbar) : Qbar) * ep
  have hv := congrArg v.valuation eN
  rw [map_mul, map_mul, valuation_eq_one_of_notMem hQ hv1 hv2 hsp,
    valuation_eq_one_of_notMem hQ hv1 hv2 hs', mul_one, mul_one] at hv
  rw [ValuationSubring.mem_nonunits_iff, hv]
  exact hv2 _ hN

end Place

/-- **The place above a maximal ideal of `ℤ̄`** (PROVED): above a maximal ideal `Q ∋ p` there is
a place `v` of `ℚ̄` above `p` whose decomposition and inertia groups contain the inertia group of
`Q`, at which every arithmetic Frobenius at `Q` is an arithmetic Frobenius. -/
theorem exists_place {Q : Ideal Zbar} (hQ : Q.IsMaximal) {p : ℕ} (hp : p.Prime)
    (hpQ : ((p : ℤ) : Zbar) ∈ Q) :
    ∃ v : ValuationSubring PkgI4.Qbar, PkgI4.LiesOver v p ∧
      (∀ τ ∈ Q.inertia GalQ, ∃ h : τ ∈ v.decompositionSubgroup ℚ,
        (⟨τ, h⟩ : v.decompositionSubgroup ℚ) ∈ v.inertiaSubgroup ℚ) ∧
      ∀ φ : GalQ, IsArithFrobAt ℤ φ Q → PkgI4.IsArithFrob φ v p := by
  obtain ⟨v, hv1, hv2⟩ := exists_dominating hQ
  refine ⟨v, ?_, fun τ hτ => mem_inertia_of_mem hQ hv1 hv2 hp hpQ hτ,
    fun φ hφ => isArithFrob_of hQ hv1 hv2 hp hpQ hφ⟩
  have h := hv2 _ hpQ
  have e : ((((p : ℤ) : Zbar)) : Qbar) = (p : Qbar) := by simp
  rw [e] at h
  exact (ValuationSubring.mem_nonunits_iff v).2 h

end ZInQ.Manuscript.RC.EvenDensity.BridgeB
