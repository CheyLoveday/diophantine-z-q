import ZInQKernel.Contrib.OneProof.RC.Even.AppEConeBadDet
import ZInQKernel.Contrib.OneProof.RC.Even.AppELocalQuadType

/-!
# Appendix E: local quadratic classes and the twisted local representation

At an odd place `v` over `p`, two quadratic characters `χ_h`, `χ_{h'}` with `h h'` a square in
`ℚ_p` agree on the decomposition group of the cone, so the twisted local representations of the
elliptic cone at `v` agree.

PROVED:
* `exists_unit_part_sq` — `n = p^(2k) m'` with `m' ≡ w²` modulo `p` and `p ∤ 2w`, for a nonzero
  integer `n` that is a square in `ℚ_p` (odd `p`);
* `decomp_fix_sqrt` — the residue-field argument: every element of the decomposition group fixes a
  square root of such an `n`;
* `quadChar_genEmb_eq`, `genρT_eq_of_isSquare` — two quadratic characters whose product is a
  `p`-adic square agree on the decomposition group, so the twisted local representations agree;
* `ellρT_eq_of_isSquare` — the same for the elliptic cone attached to two members of a family.

The argument works in the valuation subring `A` of the separable closure that defines the
decomposition group: `p` is a non-unit of `A`, a square root `r` of the unit part `m'` lies in `A`,
and an element of the decomposition group sending `r` to `-r` would make `2w` a non-unit of `A`.
-/

namespace ZInQ.Manuscript.RC.Even.ConeBad

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.Even ZInQ.Contrib.K16LocalCone
  ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.Even.Assembled

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra
  katoGapAResidueTowerAlgebra katoGapAResidueAlgebra
  katoGapAΩAlgebra katoGapAΩ_isScalarTower katoGapAΩ'FracAlgebra katoGapAΩ'StrictAlgebra
  katoGapAΩ'_isScalarTowerFrac katoGapAΩ'_isScalarTowerStrict katoGapAΩ_isSeparableHensel
  katoK16ConcΩField katoK16ConcΩ'Field katoK16ConcΩResAlgebra katoK16ConcΩ'FracStrictAlgebra
  katoK16ConcΩ_isSepClosure katoK16ConcΩ'_isSepClosure katoK16ConcΩ_isSepClosed
  katoK16ConcΩ'_isSepClosed katoOddPlaceLocalRing_isDVR

attribute [local instance] katoK16Ell_isElliptic Nat.fact_prime_two katoK16EllM_neZero

/-! ## Arithmetic of the unit part -/

/-- Unit part of a nonzero `p`-adic square integer: `n = p^(2k) m'` with `m' ≡ w²` modulo `p` and
`p ∤ 2w` (PROVED). -/
theorem exists_unit_part_sq (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) {n : ℤ} (hn : n ≠ 0)
    (hsq : IsSquare (n : ℚ_[p])) :
    ∃ (k : ℕ) (m' w t : ℤ), n = (p : ℤ) ^ (2 * k) * m' ∧ m' - w * w = p * t ∧
      IsCoprime (2 * w) (p : ℤ) := by
  obtain ⟨⟨k, hk⟩, hleg⟩ := (LocQuad.isSquare_padic_int_iff_odd p hp2 hn).mp hsq
  set e := padicValInt p n with he
  have hdvd : (p : ℤ) ^ e ∣ n := padicValInt_dvd n
  set m' := n / (p : ℤ) ^ e with hm'
  have hn' : n = (p : ℤ) ^ e * m' := (Int.mul_ediv_cancel' hdvd).symm
  have hm0 : ((m' : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have : legendreSym p m' = 0 := (legendreSym.eq_zero_iff p m').mpr h0
    rw [this] at hleg
    exact zero_ne_one hleg
  obtain ⟨c, hc⟩ := (legendreSym.eq_one_iff p hm0).mp hleg
  refine ⟨k, m', (c.val : ℤ), (m' - (c.val : ℤ) * c.val) / p, ?_, ?_, ?_⟩
  · rw [hn', show e = 2 * k by omega]
  · have hd : (p : ℤ) ∣ m' - (c.val : ℤ) * c.val := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, hc, sub_self]
    exact (Int.mul_ediv_cancel' hd).symm
  · have hpprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
    rw [isCoprime_comm]
    refine (Irreducible.coprime_iff_not_dvd hpprime.irreducible).mpr ?_
    intro hdvd2
    rcases hpprime.dvd_or_dvd hdvd2 with h2 | hw
    · have : p ∣ 2 := by exact_mod_cast h2
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp this)
    · apply hm0
      rw [hc]
      have : ((c.val : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hw
      push_cast at this
      rw [ZMod.natCast_zmod_val] at this
      rw [this, mul_zero]

/-! ## Valuation facts -/

/-- In a valuation subring, a product of two integral elements with valuation `< 1` has a factor of
valuation `< 1` (PROVED). -/
theorem valuation_lt_one_of_mul {L : Type*} [Field L] (A : ValuationSubring L) {a b : L}
    (ha : A.valuation a ≤ 1) (hb : A.valuation b ≤ 1) (hab : A.valuation (a * b) < 1) :
    A.valuation a < 1 ∨ A.valuation b < 1 := by
  by_contra hcon
  rw [not_or, not_lt, not_lt] at hcon
  have h1 : A.valuation a = 1 := le_antisymm ha hcon.1
  have h2 : A.valuation b = 1 := le_antisymm hb hcon.2
  rw [map_mul, h1, h2, one_mul] at hab
  exact lt_irrefl _ hab

/-- A field automorphism preserving a valuation subring preserves `valuation < 1` (PROVED). -/
theorem valuation_lt_one_iff_of_mem_iff {L : Type*} [Field L] (A : ValuationSubring L)
    (g : L ≃+* L) (hg : ∀ x, g x ∈ A ↔ x ∈ A) (x : L) :
    A.valuation (g x) < 1 ↔ A.valuation x < 1 := by
  by_cases hx : x = 0
  · simp [hx]
  have hgx : g x ≠ 0 := (map_ne_zero g).mpr hx
  have key : ∀ y : L, y ≠ 0 → (A.valuation y < 1 ↔ ¬ y⁻¹ ∈ A) := by
    intro y hy
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, not_le]
    constructor
    · intro h
      exact one_lt_inv_iff₀.mpr ⟨(Valuation.pos_iff _).mpr hy, h⟩
    · intro h
      exact (one_lt_inv_iff₀.mp h).2
  rw [key _ hgx, key _ hx, ← map_inv₀, hg]

/-! ## The residue-field argument -/

section Gen

variable {M : ℕ} [NeZero M] {Ω : ↑(oddClosedSupport ℚ M) → Type}
    {i1 : ∀ v, Field (Ω v)} {i2 : ∀ v, Algebra (katoOddPlaceLocalRing ℚ v) (Ω v)}
    {i3 : ∀ v, Algebra (IsLocalRing.ResidueField (katoOddPlaceLocalRing ℚ v)) (Ω v)}
    [i4 : ∀ v, IsScalarTower (katoOddPlaceLocalRing ℚ v)
      (IsLocalRing.ResidueField (katoOddPlaceLocalRing ℚ v)) (Ω v)]
    {Ω' : ↑(oddClosedSupport ℚ M) → Type} {i5 : ∀ v, Field (Ω' v)}
    {i6 : ∀ v, Algebra (FractionRing (katoOddPlaceStrict ℚ v (Ω v))) (Ω' v)}
    {i7 : ∀ v, Algebra (FractionRing (katoOddPlaceLocalRing ℚ v)) (Ω' v)}
    [i8 : ∀ v, IsScalarTower (FractionRing (katoOddPlaceLocalRing ℚ v))
      (FractionRing (katoOddPlaceStrict ℚ v (Ω v))) (Ω' v)]
    {i9 : ∀ v, Algebra (katoOddPlaceStrict ℚ v (Ω v)) (Ω' v)}
    [i10 : ∀ v, IsScalarTower (katoOddPlaceStrict ℚ v (Ω v))
      (FractionRing (katoOddPlaceStrict ℚ v (Ω v))) (Ω' v)]
    [i11 : ∀ v, IsSepClosure (IsLocalRing.ResidueField (katoOddPlaceLocalRing ℚ v)) (Ω v)]
    [i12 : ∀ v, IsSepClosure (FractionRing (katoOddPlaceStrict ℚ v (Ω v))) (Ω' v)]
    [i13 : ∀ v, IsSepClosed (Ω v)]
    [i14 : ∀ v, Algebra.IsSeparable (IsLocalRing.ResidueField (katoOddPlaceHensel ℚ v)) (Ω v)]
    [i15 : ∀ v, IsSepClosed (Ω' v)]

omit i8 i11 i13 i14 i15 in
/-- **Residue-field argument** (PROVED). Let `v` lie over the odd prime `p` and let `n ≠ 0` be a
square in `ℚ_p`. Every element of the decomposition group at `v` fixes a square root of `n`. -/
theorem decomp_fix_sqrt (v : ↑(oddClosedSupport ℚ M)) (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hpv : ((p : ℕ) : NumberField.RingOfIntegers ℚ) ∈
      (v : PrimeSpectrum (NumberField.RingOfIntegers ℚ)).asIdeal)
    [CharZero (Ω' v)] (δ : ↥(katoOddPlaceD ℚ v (Ω v) (Ω' v))) {n : ℤ} (hn : n ≠ 0)
    (hsq : IsSquare (n : ℚ_[p])) {r₀ : Ω' v} (hr₀ : r₀ ^ 2 = (n : Ω' v)) :
    (δ : Gal(Ω' v/FractionRing (katoOddPlaceLocalRing ℚ v))) r₀ = r₀ := by
  obtain ⟨k, m', w, t, hn', ht, hcop⟩ := exists_unit_part_sq p hp2 hn hsq
  set g : Gal(Ω' v/FractionRing (katoOddPlaceLocalRing ℚ v)) := δ.1 with hg
  set A : ValuationSubring (Ω' v) :=
    StrictHenselizationGalois.integralClosureValuationSubring (katoOddPlaceLocalRing ℚ v) (Ω v)
      (FractionRing (katoOddPlaceStrict ℚ v (Ω v))) (Ω' v) with hA
  have hgA : ∀ x, g x ∈ A ↔ x ∈ A := fun x =>
    ValuationSubring.decompositionSubgroup_apply_mem_iff A δ (x := x)
  have hp0 : (p : Ω' v) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  -- `p` is a non-unit of `A`
  have hpA : (p : Ω' v) ∈ A := natCast_mem A p
  have hpval : A.valuation (p : Ω' v) < 1 := by
    have hval := (ValuationSubring.valuation_lt_one_iff A ⟨(p : Ω' v), hpA⟩).mp
    refine hval ?_
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hunit
    have h1 : StrictHenselizationGalois.toO (katoOddPlaceLocalRing ℚ v) (Ω v)
        (FractionRing (katoOddPlaceStrict ℚ v (Ω v))) (Ω' v)
        (p : StrictHenselization (katoOddPlaceLocalRing ℚ v) (Ω v)) = ⟨(p : Ω' v), hpA⟩ :=
      Subtype.ext (map_natCast _ p)
    rw [← h1] at hunit
    have h2 := isUnit_of_map_unit (StrictHenselizationGalois.toO (katoOddPlaceLocalRing ℚ v) (Ω v)
        (FractionRing (katoOddPlaceStrict ℚ v (Ω v))) (Ω' v)) _ hunit
    have h3 : IsUnit ((p : ℕ) : katoOddPlaceLocalRing ℚ v) := by
      refine isUnit_of_map_unit
        (algebraMap (katoOddPlaceLocalRing ℚ v)
          (StrictHenselization (katoOddPlaceLocalRing ℚ v) (Ω v))) _ ?_
      rw [map_natCast]
      exact h2
    have hmax : (algebraMap (NumberField.RingOfIntegers ℚ) (katoOddPlaceLocalRing ℚ v))
        ((p : ℕ) : NumberField.RingOfIntegers ℚ) ∈
          IsLocalRing.maximalIdeal (katoOddPlaceLocalRing ℚ v) :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff (katoOddPlaceLocalRing ℚ v)
        (v : PrimeSpectrum (NumberField.RingOfIntegers ℚ)).asIdeal _).mpr hpv
    rw [map_natCast] at hmax
    exact (IsLocalRing.mem_maximalIdeal _).mp hmax h3
  -- the square root of the unit part
  set r : Ω' v := r₀ / (p : Ω' v) ^ k with hr
  have hr2 : r ^ 2 = (m' : Ω' v) := by
    have hpk : ((p : Ω' v) ^ k) ^ 2 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hp0)
    rw [hr, div_pow, hr₀, hn']
    push_cast
    rw [div_eq_iff hpk]
    ring
  have hgr : g r = r ∨ g r = -r := by
    have h1 : (g r) ^ 2 = r ^ 2 := by rw [← map_pow, hr2, map_intCast]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp h1
  rcases hgr with hfix | hneg
  · have hr₀' : r₀ = (p : Ω' v) ^ k * r := by
      rw [hr, mul_div_cancel₀ _ (pow_ne_zero _ hp0)]
    rw [hr₀', map_mul, map_pow, map_natCast, hfix]
  · exfalso
    have hrA : r ∈ A := by
      rw [hA, StrictHenselizationGalois.mem_integralClosureValuationSubring_iff]
      refine IsIntegral.of_pow two_pos ?_
      rw [hr2, ← map_intCast (algebraMap (StrictHenselization (katoOddPlaceLocalRing ℚ v) (Ω v))
        (Ω' v)) m']
      exact isIntegral_algebraMap
    have hle : ∀ x, x ∈ A → A.valuation x ≤ 1 := fun x hx =>
      (ValuationSubring.valuation_le_one_iff A x).mpr hx
    have hwA : (w : Ω' v) ∈ A := intCast_mem A w
    have ha : A.valuation (r - w) ≤ 1 := hle _ (sub_mem hrA hwA)
    have hb : A.valuation (r + w) ≤ 1 := hle _ (add_mem hrA hwA)
    have hab : A.valuation ((r - w) * (r + w)) < 1 := by
      have hprod : (r - w) * (r + w) = (p : Ω' v) * t := by
        have := congrArg (fun z : ℤ => (z : Ω' v)) ht
        push_cast at this
        rw [← this]
        linear_combination hr2
      rw [hprod, map_mul]
      calc A.valuation (p : Ω' v) * A.valuation (t : Ω' v)
          ≤ A.valuation (p : Ω' v) * 1 := by
            gcongr
            exact hle _ (intCast_mem A t)
        _ = A.valuation (p : Ω' v) := mul_one _
        _ < 1 := hpval
    have hga : g (r - w) = -(r + w) := by rw [map_sub, hneg, map_intCast]; ring
    have hgb : g (r + w) = -(r - w) := by rw [map_add, hneg, map_intCast]; ring
    have htrans := valuation_lt_one_iff_of_mem_iff A (g : Ω' v ≃+* Ω' v) hgA
    have hboth : A.valuation (r - w) < 1 ∧ A.valuation (r + w) < 1 := by
      rcases valuation_lt_one_of_mul A ha hb hab with h | h
      · refine ⟨h, ?_⟩
        have := (htrans (r - w)).mpr h
        rwa [show (g : Ω' v ≃+* Ω' v) (r - w) = g (r - w) from rfl, hga,
          Valuation.map_neg] at this
      · refine ⟨?_, h⟩
        have := (htrans (r + w)).mpr h
        rwa [show (g : Ω' v ≃+* Ω' v) (r + w) = g (r + w) from rfl, hgb,
          Valuation.map_neg] at this
    have h2w : A.valuation ((2 * w : ℤ) : Ω' v) < 1 := by
      have : ((2 * w : ℤ) : Ω' v) = (r + w) - (r - w) := by push_cast; ring
      rw [this]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hboth.2 hboth.1)
    obtain ⟨α, β, hαβ⟩ := hcop
    have h1 : ((α * (2 * w) + β * p : ℤ) : Ω' v) = 1 := by rw [hαβ]; simp
    have hlt : A.valuation (((α * (2 * w) + β * p : ℤ) : Ω' v)) < 1 := by
      push_cast
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        calc A.valuation (α : Ω' v) * A.valuation (2 * (w : Ω' v))
            ≤ 1 * A.valuation (2 * (w : Ω' v)) := by
              gcongr
              exact hle _ (intCast_mem A α)
          _ < 1 := by
              rw [one_mul]
              have := h2w
              push_cast at this
              exact this
      · rw [map_mul]
        calc A.valuation (β : Ω' v) * A.valuation (p : Ω' v)
            ≤ 1 * A.valuation (p : Ω' v) := by
              gcongr
              exact hle _ (intCast_mem A β)
          _ < 1 := by rw [one_mul]; exact hpval
    rw [h1, map_one] at hlt
    exact lt_irrefl _ hlt

omit i13 i14 in
/-- Two quadratic characters whose product is a `p`-adic square agree on the decomposition group
at a place over `p` (PROVED). -/
theorem quadChar_genEmb_eq (v : ↑(oddClosedSupport ℚ M)) (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (hpv : ((p : ℕ) : NumberField.RingOfIntegers ℚ) ∈
      (v : PrimeSpectrum (NumberField.RingOfIntegers ℚ)).asIdeal)
    {s₁ s₂ : Qb} {h₁ h₂ : ℚ} (hs₁ : s₁ ^ 2 = ↑h₁) (hs₂ : s₂ ^ 2 = ↑h₂) (hs0₁ : s₁ ≠ 0)
    (hs0₂ : s₂ ≠ 0) {n₁ n₂ : ℤ} (hn₁ : h₁ = n₁) (hn₂ : h₂ = n₂)
    (hsq : IsSquare ((n₁ : ℚ_[p]) * n₂)) (δ : ↥(katoOddPlaceD ℚ v (Ω v) (Ω' v))) :
    quadChar s₁ hs₁ hs0₁ ((katoK16GenEmb Ω Ω' v).ρ δ) =
      quadChar s₂ hs₂ hs0₂ ((katoK16GenEmb Ω Ω' v).ρ δ) := by
  set Em := katoK16GenEmb Ω Ω' v with hEm
  set τ := Em.ρ δ with hτ
  have hCZ : CharZero (Ω' v) := by
    refine ⟨fun a b hab => ?_⟩
    have h1 : Em.ε (a : Qb) = Em.ε (b : Qb) := by rw [map_natCast, map_natCast]; exact hab
    exact_mod_cast Em.ε.injective h1
  have hh0 : ∀ {s : Qb} {h : ℚ}, s ^ 2 = ↑h → s ≠ 0 → h ≠ 0 := by
    intro s h hs hs0 h0
    apply hs0
    have : s ^ 2 = 0 := by rw [hs, h0, Rat.cast_zero]
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  have hn₁0 : n₁ ≠ 0 := by
    intro h0; apply hh0 hs₁ hs0₁; rw [hn₁, h0, Int.cast_zero]
  have hn₂0 : n₂ ≠ 0 := by
    intro h0; apply hh0 hs₂ hs0₂; rw [hn₂, h0, Int.cast_zero]
  have hfix : τ (s₁ * s₂) = s₁ * s₂ := by
    apply Em.ε.injective
    rw [hτ, hEm, katoK16GenEmb_hρε]
    refine decomp_fix_sqrt v p hp2 hpv δ (mul_ne_zero hn₁0 hn₂0) (by push_cast; exact hsq) ?_
    rw [← map_pow, mul_pow, hs₁, hs₂, hn₁, hn₂, Rat.cast_intCast, Rat.cast_intCast, ← Int.cast_mul,
      map_intCast]
  have hsign : ∀ {s : Qb} {h : ℚ}, s ^ 2 = ↑h → τ s = s ∨ τ s = -s := by
    intro s h hs
    have : (τ s) ^ 2 = s ^ 2 := by
      rw [← map_pow, hs, map_ratCast]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp this
  have hneg : ∀ {s : Qb}, s ≠ 0 → -s ≠ s := by
    intro s hs h
    apply hs
    have : (2 : Qb) * s = 0 := by rw [two_mul]; nth_rewrite 1 [← h]; ring
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  simp only [quadChar, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [map_mul] at hfix
  rcases hsign hs₁ with h1 | h1
  · have h2 : τ s₂ = s₂ := by
      rw [h1] at hfix
      exact mul_left_cancel₀ hs0₁ hfix
    simp [h1, h2]
  · have h2 : τ s₂ = -s₂ := by
      rw [h1] at hfix
      have h3 : s₁ * (-τ s₂) = s₁ * s₂ := by rw [← hfix]; ring
      exact neg_eq_iff_eq_neg.mp (mul_left_cancel₀ hs0₁ h3)
    have ha : ¬ τ s₁ = s₁ := by rw [h1]; exact hneg hs0₁
    have hb : ¬ τ s₂ = s₂ := by rw [h2]; exact hneg hs0₂
    simp [ha, hb]

omit i13 i14 in
/-- Two quadratic characters whose product is a `p`-adic square give the same twisted local
representation at a place over `p` (PROVED). -/
theorem genρT_eq_of_isSquare (E : WeierstrassCurve ℚ) (v : ↑(oddClosedSupport ℚ M)) (p : ℕ)
    [Fact p.Prime] (hp2 : p ≠ 2)
    (hpv : ((p : ℕ) : NumberField.RingOfIntegers ℚ) ∈
      (v : PrimeSpectrum (NumberField.RingOfIntegers ℚ)).asIdeal)
    {s₁ s₂ : Qb} {h₁ h₂ : ℚ} (hs₁ : s₁ ^ 2 = ↑h₁) (hs₂ : s₂ ^ 2 = ↑h₂) (hs0₁ : s₁ ≠ 0)
    (hs0₂ : s₂ ≠ 0) {n₁ n₂ : ℤ} (hn₁ : h₁ = n₁) (hn₂ : h₂ = n₂)
    (hsq : IsSquare ((n₁ : ℚ_[p]) * n₂)) :
    katoK16GenρT Ω Ω' E (quadChar s₁ hs₁ hs0₁) v = katoK16GenρT Ω Ω' E (quadChar s₂ hs₂ hs0₂) v := by
  unfold katoK16GenρT
  congr 1
  exact MonoidHom.ext fun δ =>
    quadChar_genEmb_eq v p hp2 hpv hs₁ hs₂ hs0₁ hs0₂ hn₁ hn₂ hsq δ

end Gen

/-! ## The elliptic cone -/

/-- The square root attached to a family member is nonzero (PROVED). -/
theorem familySqrt_ne_zero {N : ℕ} (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) :
    familySqrt Qb fam x ≠ 0 := by
  intro h0
  have hsq := familySqrt_sq Qb fam x
  rw [h0, zero_pow two_ne_zero] at hsq
  have hodd := fam.odd x
  have : (fam.h x : Qb) = 0 := by exact_mod_cast hsq.symm
  have hz : fam.h x = 0 := by exact_mod_cast this
  rw [hz] at hodd
  simp at hodd

/-- Two members of a family whose twist parameters differ by a `p`-adic square give the same
twisted local representation of the elliptic cone at a place over `p` (PROVED). -/
theorem ellρT_eq_of_isSquare (ℓ : ℕ) [NeZero ℓ] {N : ℕ} (fam fam' : BinaryFamily N)
    (x : Fin fam.b → ZMod 2) (x' : Fin fam'.b → ZMod 2)
    (q : ↑(oddClosedSupport ℚ (ellFamilyM ℓ fam))) (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (hpq : ((p : ℕ) : NumberField.RingOfIntegers ℚ) ∈
      (q : PrimeSpectrum (NumberField.RingOfIntegers ℚ)).asIdeal)
    (hsq : IsSquare ((fam.h x : ℚ_[p]) * fam'.h x')) :
    katoK16ConcρT (M := ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x) q =
      katoK16ConcρT (M := ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam' x') q :=
  genρT_eq_of_isSquare (Ω := katoGapAΩ ℚ) (Ω' := katoGapAΩ' ℚ)
    (i1 := fun v => katoK16ConcΩField v) (i2 := fun v => katoGapAΩAlgebra ℚ v)
    (i3 := fun v => katoK16ConcΩResAlgebra v) (i5 := fun v => katoK16ConcΩ'Field v)
    (i6 := fun v => katoK16ConcΩ'FracStrictAlgebra v) (i7 := fun v => katoGapAΩ'FracAlgebra ℚ v)
    (i9 := fun v => katoGapAΩ'StrictAlgebra ℚ v)
    (Ecurve ℓ) q p hp2 hpq (familySqrt_sq Qb fam x) (familySqrt_sq Qb fam' x')
    (familySqrt_ne_zero fam x) (familySqrt_ne_zero fam' x') rfl rfl hsq

end ZInQ.Manuscript.RC.Even.ConeBad
