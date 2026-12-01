import ZInQKernel.Contrib.OneProof.RC.Even.EllMilneDetPoints
import ZInQKernel.Contrib.TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TorsionReduction

/-!
# Milne, proof of Proposition 8.3: the reduction step `T₂E ≃ T₂E_p`, PROVED

`MilneEC2Red83 W S` is the reduction step in the proof of Proposition 8.3 of Milne's *Elliptic
Curves*: for `p ∉ S ∋ 2` with `v_p(Δ) = 0` and an arithmetic Frobenius `σ` at `p`, there is a
`ℤ₂`-linear isomorphism `T₂E ≃ T₂E_p` carrying `ρ(σ)` to the Frobenius element of `Gal(𝔽̄_p/𝔽_p)`.
Milne asserts the reduction isomorphism it rests on for complete fields other than `ℚ_p` without
proof (Chapter II, Remark 4.3). Here the step is PROVED (`milneEC2Red83_proved`), without
unramified extensions:

* `σ` is an arithmetic Frobenius at a prime `𝔓` of `𝒪_ℚ̄`. A valuation subring of `ℚ̄` dominating
  the localization of `𝒪_ℚ̄` at `𝔓` exists (Chevalley's extension theorem,
  `LocalSubring.exists_le_valuationSubring`). Its residue field has characteristic `p` and is
  algebraic over `𝔽_p` (`redK_isAlgebraic`), so it embeds into `𝔽̄_p` (`redι`).
* `W` has good reduction there (`p ∤ Δ`), so reduction of points is a homomorphism
  `E(ℚ̄) → E_p(𝔽̄_p)` (`redMap`, from `WeierstrassCurve.Affine.Point.reductionHom`).
* A point `(x, y)` of order dividing `2ⁿ` has `m x` and `m y` integral over `ℤ` for an integer `m`
  prime to `p` (`exists_int_mul_isIntegral`). In the number field `ℚ(x, y)` the coordinates are
  integral at every prime above `p`
  (`WeierstrassCurve.Affine.Point.valuation_xCoord_le_one_and_valuation_yCoord_le_one_of_nsmul_eq_zero`,
  for orders prime to the place), and the global integrality criterion
  (`IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one`) clears the rest of a
  denominator.
* So the residue of `σ x` is the `p`-th power of the residue of `x` (`residue_frob`), reduction is
  injective on `E[2ⁿ]`, and both `E[2ⁿ]` and `E_p(𝔽̄_p)[2ⁿ]` have `4ⁿ` points, so reduction is a
  bijection on every level (`redLevel_bijective`). The induced map of Tate modules is a bijection
  (`tate_bijective`) and intertwines `ρ(σ)` with the Frobenius element (`tate_equivariant`).

`milneEC2Prop83C_of_points_red` is `milneEC2Prop83C_of_points` without its `MilneEC2Red83` input.
Instances are local only.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.Red83

open WeierstrassCurve IsLocalRing

/-! ### A valuation of `ℚ̄` at a prime `𝔓` of `𝒪_ℚ̄` -/

/-- `𝒪_ℚ̄` as a subring of `ℚ̄`. -/
abbrev ok : Subring (AlgebraicClosure ℚ) := (integralClosure ℤ (AlgebraicClosure ℚ)).toSubring

/-- The subring `𝒪_ℚ̄` is the integral closure. -/
def okEquiv : ok ≃+* integralClosure ℤ (AlgebraicClosure ℚ) where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

variable (𝔓 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ))) [𝔓.IsPrime]

/-- `𝔓` as an ideal of the subring `𝒪_ℚ̄`. -/
abbrev okP : Ideal ok := 𝔓.comap okEquiv.toRingHom

/-- A valuation subring of `ℚ̄` dominating the localization of `𝒪_ℚ̄` at `𝔓`. -/
def redO : ValuationSubring (AlgebraicClosure ℚ) :=
  Classical.choose (LocalSubring.exists_le_valuationSubring (LocalSubring.ofPrime ok (okP 𝔓)))

theorem redO_spec : LocalSubring.ofPrime ok (okP 𝔓) ≤ (redO 𝔓).toLocalSubring :=
  Classical.choose_spec (LocalSubring.exists_le_valuationSubring (LocalSubring.ofPrime ok (okP 𝔓)))

/-- The valuation of `redO 𝔓`. -/
abbrev redV : Valuation (AlgebraicClosure ℚ) (redO 𝔓).ValueGroup := (redO 𝔓).valuation

/-- The localization of `𝒪_ℚ̄` at `𝔓`, inside `ℚ̄`. -/
abbrev locP : Subring (AlgebraicClosure ℚ) := (LocalSubring.ofPrime ok (okP 𝔓)).toSubring

theorem locP_le : locP 𝔓 ≤ (redO 𝔓).toSubring :=
  (LocalSubring.le_def.mp (redO_spec 𝔓)).1

/-- The inclusion of the localization into `redO 𝔓` is local. -/
theorem isLocalHom_incl : IsLocalHom (Subring.inclusion (locP_le 𝔓)) :=
  (LocalSubring.le_def.mp (redO_spec 𝔓)).2

/-- **Integral elements have valuation `≤ 1`.** -/
theorem redV_le_one {a : AlgebraicClosure ℚ} (ha : _root_.IsIntegral ℤ a) : redV 𝔓 a ≤ 1 :=
  (ValuationSubring.valuation_le_one_iff _ _).mpr
    (locP_le 𝔓 (LocalSubring.le_ofPrime ok (okP 𝔓) (show a ∈ ok from ha)))

/-- **Integral elements outside `𝔓` have valuation `1`.** -/
theorem redV_eq_one {a : AlgebraicClosure ℚ} (ha : _root_.IsIntegral ℤ a)
    (hP : (⟨a, ha⟩ : integralClosure ℤ (AlgebraicClosure ℚ)) ∉ 𝔓) : redV 𝔓 a = 1 := by
  have hx : (⟨a, ha⟩ : ok) ∈ (okP 𝔓).primeCompl := hP
  have hu := IsLocalization.map_units (locP 𝔓) (⟨⟨a, ha⟩, hx⟩ : (okP 𝔓).primeCompl)
  have hu' := hu.map (Subring.inclusion (locP_le 𝔓))
  exact (ValuationSubring.valuation_eq_one_iff (redO 𝔓) ⟨a, _⟩).mp hu'

/-- **Integral elements of `𝔓` have valuation `< 1`.** -/
theorem redV_lt_one {a : AlgebraicClosure ℚ} (ha : _root_.IsIntegral ℤ a)
    (hP : (⟨a, ha⟩ : integralClosure ℤ (AlgebraicClosure ℚ)) ∈ 𝔓) : redV 𝔓 a < 1 := by
  have hx : (⟨a, ha⟩ : ok) ∈ okP 𝔓 := hP
  have hm := (IsLocalization.AtPrime.to_map_mem_maximal_iff (locP 𝔓) (okP 𝔓) ⟨a, ha⟩).mpr hx
  have hnu : ¬ IsUnit (Subring.inclusion (locP_le 𝔓) (algebraMap ok (locP 𝔓) ⟨a, ha⟩)) := by
    intro h
    have := isLocalHom_incl 𝔓
    exact (mem_maximalIdeal _).mp hm (isUnit_of_map_unit _ _ h)
  exact (ValuationSubring.valuation_lt_one_iff (redO 𝔓) ⟨a, _⟩).mp ((mem_maximalIdeal _).mpr hnu)

/-- An integer is in `𝔓` only if `p` divides it, when `p ∈ 𝔓`. -/
theorem int_mem_P {p : ℕ} (hp : p.Prime) (hpP : ((p : ℤ) : integralClosure ℤ (AlgebraicClosure ℚ)) ∈ 𝔓)
    {m : ℤ} (hm : ¬ (p : ℤ) ∣ m) : ((m : integralClosure ℤ (AlgebraicClosure ℚ))) ∉ 𝔓 := by
  intro hmP
  have hcop : IsCoprime (p : ℤ) m := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact (Nat.Prime.coprime_iff_not_dvd hp).mpr (fun h => hm (Int.natCast_dvd.mpr h))
  obtain ⟨u, w, huw⟩ := hcop
  have h1 : ((u * p + w * m : ℤ) : integralClosure ℤ (AlgebraicClosure ℚ)) ∈ 𝔓 := by
    push_cast
    exact 𝔓.add_mem (𝔓.mul_mem_left _ hpP) (𝔓.mul_mem_left _ hmP)
  rw [huw, Int.cast_one] at h1
  exact (Ideal.IsPrime.ne_top ‹_›) ((Ideal.eq_top_iff_one _).mpr h1)

/-! ### The residue field -/

/-- The valuation ring of `redV 𝔓`. -/
abbrev redOv : ValuationSubring (AlgebraicClosure ℚ) := (redV 𝔓).valuationSubring

/-- Its residue field. -/
abbrev redK : Type := ResidueField ↥(redOv 𝔓)

theorem redOv_integers : (redV 𝔓).Integers ↥(redOv 𝔓) := Valuation.valuationSubring.integers _

/-- An element of the valuation ring of valuation `< 1` has residue `0`. -/
theorem residue_eq_zero_of_lt {x : redOv 𝔓} (hx : redV 𝔓 (x : AlgebraicClosure ℚ) < 1) :
    residue _ x = 0 := by
  rw [residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff,
    (redOv_integers 𝔓).isUnit_iff_valuation_eq_one]
  exact hx.ne

/-- An element of the valuation ring of valuation `1` is a unit. -/
theorem isUnit_of_eq_one {x : redOv 𝔓} (hx : redV 𝔓 (x : AlgebraicClosure ℚ) = 1) : IsUnit x :=
  (redOv_integers 𝔓).isUnit_iff_valuation_eq_one.mpr hx

variable (p : ℕ) [hpF : Fact p.Prime]

/-- **The residue field has characteristic `p`** when `p ∈ 𝔓`. -/
theorem redK_charP (hpP : ((p : ℤ) : integralClosure ℤ (AlgebraicClosure ℚ)) ∈ 𝔓) :
    CharP (redK 𝔓) p := by
  rw [CharP.charP_iff_prime_eq_zero hpF.out]
  have hint : _root_.IsIntegral ℤ ((p : ℕ) : AlgebraicClosure ℚ) := isIntegral_algebraMap
  have hmem : (⟨((p : ℕ) : AlgebraicClosure ℚ), hint⟩ : integralClosure ℤ (AlgebraicClosure ℚ)) ∈ 𝔓 := by
    convert hpP using 1
    ext
    simp
  have hlt := redV_lt_one 𝔓 hint hmem
  rw [← map_natCast (residue ↥(redOv 𝔓))]
  exact residue_eq_zero_of_lt 𝔓 (by simpa using hlt)

/-- The `𝔽_p`-algebra structure on the residue field. -/
abbrev redAlg (hpP : ((p : ℤ) : integralClosure ℤ (AlgebraicClosure ℚ)) ∈ 𝔓) :
    Algebra (ZMod p) (redK 𝔓) :=
  @ZMod.algebra (redK 𝔓) _ p (redK_charP 𝔓 p hpP)

/-- **The residue field is algebraic over `𝔽_p`.** -/
theorem redK_isAlgebraic (hpP : ((p : ℤ) : integralClosure ℤ (AlgebraicClosure ℚ)) ∈ 𝔓) :
    @Algebra.IsAlgebraic (ZMod p) (redK 𝔓) _ _ (redAlg 𝔓 p hpP) := by
  refine @Algebra.IsAlgebraic.mk (ZMod p) (redK 𝔓) _ _ (redAlg 𝔓 p hpP) (fun z => ?_)
  obtain ⟨w, rfl⟩ := residue_surjective z
  have halg : IsAlgebraic ℤ (w : AlgebraicClosure ℚ) :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ (AlgebraicClosure ℚ)).mpr
      (Algebra.IsAlgebraic.isAlgebraic _)
  obtain ⟨f, hf0, hf⟩ := halg
  have hg := Polynomial.aeval_primPart_eq_zero hf0 hf
  have hgw : Polynomial.aeval w f.primPart = 0 := by
    apply Subtype.ext
    have := Polynomial.aeval_algHom_apply (algebraMap ↥(redOv 𝔓) (AlgebraicClosure ℚ)).toIntAlgHom w
      f.primPart
    simp only [RingHom.toIntAlgHom_coe] at this
    rw [ZeroMemClass.coe_zero]
    exact this.symm.trans hg
  have hres : Polynomial.aeval (residue _ w) f.primPart = 0 := by
    have := Polynomial.aeval_algHom_apply (residue ↥(redOv 𝔓)).toIntAlgHom w f.primPart
    simp only [RingHom.toIntAlgHom_coe] at this
    exact this.trans (by rw [hgw, map_zero])
  have hne : f.primPart.map (algebraMap ℤ (ZMod p)) ≠ 0 := by
    intro h0
    have hdvd : Polynomial.C (p : ℤ) ∣ f.primPart := by
      rw [Polynomial.C_dvd_iff_dvd_coeff]
      intro i
      have := congrArg (fun q => Polynomial.coeff q i) h0
      simp only [Polynomial.coeff_map, Polynomial.coeff_zero, algebraMap_int_eq, eq_intCast] at this
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp this
    have hu := Polynomial.isPrimitive_primPart f _ hdvd
    have h2 := hpF.out.two_le
    rcases Int.isUnit_iff.mp hu with h | h <;> omega
  refine ⟨_, hne, ?_⟩
  rw [@Polynomial.aeval_def (ZMod p) (redK 𝔓) _ _ (redAlg 𝔓 p hpP), Polynomial.eval₂_map,
    RingHom.ext_int
    ((@algebraMap (ZMod p) (redK 𝔓) _ _ (redAlg 𝔓 p hpP)).comp (algebraMap ℤ (ZMod p)))
    (algebraMap ℤ (redK 𝔓)), ← Polynomial.aeval_def]
  exact hres

/-- **An embedding of the residue field into `𝔽̄_p`.** -/
def redι (hpP : ((p : ℤ) : integralClosure ℤ (AlgebraicClosure ℚ)) ∈ 𝔓) :
    @AlgHom (ZMod p) (redK 𝔓) (AlgebraicClosure (ZMod p)) _ _ _ (redAlg 𝔓 p hpP) _ :=
  letI := redAlg 𝔓 p hpP
  have := redK_isAlgebraic 𝔓 p hpP
  IsAlgClosed.lift (M := AlgebraicClosure (ZMod p)) (R := ZMod p) (S := redK 𝔓)

/-- Integers are fixed by `z ↦ z ^ p` in the residue field. -/
theorem intCast_pow_p (hpP : ((p : ℤ) : integralClosure ℤ (AlgebraicClosure ℚ)) ∈ 𝔓) (m : ℤ) :
    ((m : redK 𝔓)) ^ p = (m : redK 𝔓) := by
  have := redK_charP 𝔓 p hpP
  have h := congrArg (ZMod.castHom (dvd_refl p) (redK 𝔓)) (ZMod.pow_card (m : ZMod p))
  rw [map_pow, map_intCast] at h
  exact h

/-! ### The curve and its reduction at `𝔓` -/

/-- Points of equal curves. -/
def pointCongr {K : Type*} [Field K] [DecidableEq K] {C₁ C₂ : WeierstrassCurve K} (h : C₁ = C₂) :
    C₁.toAffine.Point ≃+ C₂.toAffine.Point := by
  subst h
  exact AddEquiv.refl _

theorem pointCongr_some {K : Type*} [Field K] [DecidableEq K] {C₁ C₂ : WeierstrassCurve K}
    (h : C₁ = C₂) {x y : K} (hxy : C₁.toAffine.Nonsingular x y) :
    ∃ h' : C₂.toAffine.Nonsingular x y, pointCongr h (.some x y hxy) = .some x y h' := by
  subst h
  exact ⟨hxy, rfl⟩

section Curve

variable (W : WeierstrassCurve ℤ)

/-- `E = W ⊗ ℚ` has integral coefficients in every subring of a field over `ℚ`. -/
theorem isIntegral_E (K : Type*) [Field K] [Algebra ℚ K] (S : Type*) [CommRing S] [Algebra S K] :
    WeierstrassCurve.IsIntegral S ((W.map (Int.castRingHom ℚ))⁄K) :=
  ⟨⟨W.map (algebraMap ℤ S), by
    simp only [baseChange, map_map]
    congr 1
    exact RingHom.ext_int _ _⟩⟩

attribute [local instance] isIntegral_E

theorem integralModel_E :
    integralModel ↥(redOv 𝔓) ((W.map (Int.castRingHom ℚ))⁄(AlgebraicClosure ℚ)) =
      W.map (algebraMap ℤ ↥(redOv 𝔓)) :=
  integralModel_eq_of_baseChange_eq (by
    simp only [baseChange, map_map]
    congr 1)

variable (p : ℕ) [hpF : Fact p.Prime]

/-- **Good reduction at `𝔓`** when `p ∤ Δ`. -/
theorem redIsElliptic (hpP : ((p : ℤ) : integralClosure ℤ (AlgebraicClosure ℚ)) ∈ 𝔓)
    (hΔ : ¬ (p : ℤ) ∣ W.Δ) :
    (integralModel ↥(redOv 𝔓) ((W.map (Int.castRingHom ℚ))⁄(AlgebraicClosure ℚ))).IsElliptic := by
  rw [integralModel_E, isElliptic_iff, map_Δ]
  apply isUnit_of_eq_one 𝔓
  have hint : _root_.IsIntegral ℤ ((W.Δ : ℤ) : AlgebraicClosure ℚ) := isIntegral_algebraMap
  have hn := int_mem_P 𝔓 hpF.out hpP hΔ
  have heq : (⟨((W.Δ : ℤ) : AlgebraicClosure ℚ), hint⟩ : integralClosure ℤ (AlgebraicClosure ℚ)) =
      ((W.Δ : ℤ) : integralClosure ℤ (AlgebraicClosure ℚ)) := Subtype.ext (by simp)
  have h1 := redV_eq_one 𝔓 hint (by rw [heq]; exact hn)
  simpa using h1

/-- The reduced curve over the residue field is `E_p ⊗ k`. -/
theorem redCurve₁ (hpP : ((p : ℤ) : integralClosure ℤ (AlgebraicClosure ℚ)) ∈ 𝔓) :
    (integralModel ↥(redOv 𝔓) ((W.map (Int.castRingHom ℚ))⁄(AlgebraicClosure ℚ))).map
      (residue ↥(redOv 𝔓)) =
      @WeierstrassCurve.baseChange (ZMod p) _ (ellRedCurve W p) (redK 𝔓) _ (redAlg 𝔓 p hpP) := by
  rw [integralModel_E, map_map]
  simp only [ellRedCurve, baseChange, map_map]
  congr 1
  exact RingHom.ext_int _ _

attribute [local instance] ellRedFbarDecEq
attribute [local instance 10] Classical.propDecidable

/-- **Reduction modulo `𝔓`**, `E(ℚ̄) → E_p(𝔽̄_p)`. -/
def redMap (hpP : ((p : ℤ) : integralClosure ℤ (AlgebraicClosure ℚ)) ∈ 𝔓)
    (hΔ : ¬ (p : ℤ) ∣ W.Δ) :
    ellPoints (W.map (Int.castRingHom ℚ)) (AlgebraicClosure ℚ) →+ ellRedPoints W p :=
  have := redIsElliptic 𝔓 W p hpP hΔ
  letI := redAlg 𝔓 p hpP
  (Affine.Point.map (W' := ellRedCurve W p) (redι 𝔓 p hpP)).comp
    ((pointCongr (redCurve₁ 𝔓 W p hpP)).toAddMonoidHom.comp (Affine.Point.reductionHom (redV 𝔓)))

end Curve

/-! ### `2`-power torsion is integral at the primes above `p` -/

section Integral

open NumberField

attribute [local instance] isIntegral_E
attribute [local instance 10] Classical.propDecidable

theorem isIntegral_natAbs_mul {F : Type*} [Field F] {d : ℤ} {z : F}
    (h : _root_.IsIntegral ℤ (d • z)) : _root_.IsIntegral ℤ ((d.natAbs : F) * z) := by
  rcases Int.natAbs_eq d with hd | hd
  · rw [hd, zsmul_eq_mul] at h
    simpa using h
  · rw [hd, zsmul_eq_mul] at h
    simpa using h.neg

/-- **Clearing the part of a denominator prime to `p`.** In a number field, if `N z` is integral
and `z` is integral at every prime above `p`, then `m z` is integral for the part `m` of `N` prime
to `p`. -/
theorem isIntegral_mul_of_val {F : Type*} [Field F] [NumberField F] {p : ℕ} {z : F} {N f m : ℕ}
    (hN : _root_.IsIntegral ℤ ((N : F) * z)) (hNm : N = p ^ f * m)
    (hz : ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 F), ((p : ℕ) : 𝓞 F) ∈ w.asIdeal →
      w.valuation F z ≤ 1) :
    _root_.IsIntegral ℤ ((m : F) * z) := by
  have hall : ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 F), w.valuation F ((m : F) * z) ≤ 1 := by
    intro w
    have hvle : ∀ n : ℕ, w.valuation F (n : F) ≤ 1 := fun n => by
      simpa using w.valuation_le_one (K := F) (n : 𝓞 F)
    by_cases hw : ((p : ℕ) : 𝓞 F) ∈ w.asIdeal
    · rw [map_mul]
      exact mul_le_one' (hvle m) (hz w hw)
    · have hp1 : w.valuation F (p : F) = 1 := by
        have h2 : ¬ w.valuation F (algebraMap (𝓞 F) F (p : 𝓞 F)) < 1 :=
          fun h => hw ((w.valuation_lt_one_iff_mem _).mp h)
        rw [map_natCast] at h2
        exact le_antisymm (hvle p) (not_lt.mp h2)
      have hNz : w.valuation F ((N : F) * z) ≤ 1 := by
        exact w.valuation_le_one (K := F) (⟨(N : F) * z, hN⟩ : 𝓞 F)
      have heq : w.valuation F ((N : F) * z) = w.valuation F ((m : F) * z) := by
        rw [hNm, Nat.cast_mul, Nat.cast_pow, mul_assoc, map_mul, map_pow, hp1, one_pow, one_mul]
      rw [← heq]
      exact hNz
  obtain ⟨r, hr⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    (R := 𝓞 F) F ((m : F) * z) hall
  rw [← hr]
  exact RingOfIntegers.isIntegral_coe r

variable (W : WeierstrassCurve ℤ) [(W.map (Int.castRingHom ℚ)).IsElliptic]

/-- **`2`-power torsion is `p`-integral.** If `(x, y) ∈ E(ℚ̄)` is killed by `2 ^ n` and `p` is an
odd prime, then `m x` and `m y` are integral over `ℤ` for an integer `m` prime to `p`. -/
theorem exists_int_mul_isIntegral {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {n : ℕ}
    {x y : AlgebraicClosure ℚ}
    (h : (Affine.baseChange (W.map (Int.castRingHom ℚ)) (AlgebraicClosure ℚ)).Nonsingular x y)
    (hP : (2 ^ n : ℕ) • (Affine.Point.some x y h :
      ellPoints (W.map (Int.castRingHom ℚ)) (AlgebraicClosure ℚ)) = 0) :
    ∃ m : ℤ, ¬ (p : ℤ) ∣ m ∧ _root_.IsIntegral ℤ ((m : AlgebraicClosure ℚ) * x) ∧
      _root_.IsIntegral ℤ ((m : AlgebraicClosure ℚ) * y) := by
  let F : IntermediateField ℚ (AlgebraicClosure ℚ) :=
    IntermediateField.adjoin ℚ ({x, y} : Set (AlgebraicClosure ℚ))
  have : FiniteDimensional ℚ F :=
    IntermediateField.finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
  have : NumberField F := ⟨⟩
  let x' : F := ⟨x, IntermediateField.subset_adjoin ℚ _ (Set.mem_insert x {y})⟩
  let y' : F := ⟨y, IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem x rfl)⟩
  have h' : (Affine.baseChange (W.map (Int.castRingHom ℚ)) F).Nonsingular x' y' :=
    (Affine.baseChange_nonsingular (W.map (Int.castRingHom ℚ)) (f := F.val)
      Subtype.val_injective x' y').mp h
  have hmap : Affine.Point.map (W' := W.map (Int.castRingHom ℚ)) F.val (Affine.Point.some x' y' h') =
      Affine.Point.some x y h := by
    rw [Affine.Point.map_some]
    rfl
  have hP' : (2 ^ n : ℕ) • (Affine.Point.some x' y' h' :
      (Affine.baseChange (W.map (Int.castRingHom ℚ)) F).Point) = 0 := by
    apply Affine.Point.map_injective (W' := W.map (Int.castRingHom ℚ)) F.val
    rw [map_nsmul, hmap, hP, map_zero]
  have hval : ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 F), ((p : ℕ) : 𝓞 F) ∈ w.asIdeal →
      w.valuation F x' ≤ 1 ∧ w.valuation F y' ≤ 1 := by
    intro w hw
    have h2n : (((2 ^ n : ℕ)) : 𝓞 F) ∉ w.asIdeal := by
      intro h2
      have hcop : IsCoprime ((2 ^ n : ℕ) : ℤ) (p : ℤ) := by
        rw [Int.isCoprime_iff_gcd_eq_one]
        exact Nat.Coprime.pow_left n ((Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2))
      obtain ⟨a, b, hab⟩ := hcop
      have hmem : ((a * ((2 ^ n : ℕ) : ℤ) + b * (p : ℤ) : ℤ) : 𝓞 F) ∈ w.asIdeal := by
        push_cast
        push_cast at h2
        exact w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ h2) (w.asIdeal.mul_mem_left _ hw)
      rw [hab, Int.cast_one] at hmem
      exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr hmem)
    have := Affine.Point.valuation_xCoord_le_one_and_valuation_yCoord_le_one_of_nsmul_eq_zero w h2n
      (Affine.Point.some_ne_zero h') hP'
    simpa only [Affine.Point.xCoord_some, Affine.Point.yCoord_some] using this
  obtain ⟨d, hd0, hd⟩ := exists_integral_multiples ℤ ℚ ({x', y'} : Finset F)
  have hN0 : d.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hd0
  obtain ⟨f, m, hpm, hNm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN0 p hp.ne_one
  have hx := isIntegral_mul_of_val (isIntegral_natAbs_mul (hd x' (by simp))) hNm
    (fun w hw => (hval w hw).1)
  have hy := isIntegral_mul_of_val (isIntegral_natAbs_mul (hd y' (by simp))) hNm
    (fun w hw => (hval w hw).2)
  refine ⟨m, fun hdvd => hpm (Int.natCast_dvd_natCast.mp hdvd), ?_, ?_⟩
  · have := hx.map F.val
    simpa using this
  · have := hy.map F.val
    simpa using this

end Integral

/-! ### Frobenius on residues, and the reduction of points -/

section Frob

attribute [local instance] isIntegral_E ellRedFbarDecEq
attribute [local instance 10] Classical.propDecidable

variable (W : WeierstrassCurve ℤ) [(W.map (Int.castRingHom ℚ)).IsElliptic] (p : ℕ) [hpF : Fact p.Prime]

/-- `p`-integral elements are integral for `redV 𝔓`. -/
theorem redV_le_one_of_mul {a : AlgebraicClosure ℚ} {m : ℤ}
    (hpP : ((p : ℤ) : integralClosure ℤ (AlgebraicClosure ℚ)) ∈ 𝔓) (hm : ¬ (p : ℤ) ∣ m)
    (ha : _root_.IsIntegral ℤ ((m : AlgebraicClosure ℚ) * a)) : redV 𝔓 a ≤ 1 := by
  have hmint : _root_.IsIntegral ℤ ((m : ℤ) : AlgebraicClosure ℚ) := isIntegral_algebraMap
  have heq : (⟨((m : ℤ) : AlgebraicClosure ℚ), hmint⟩ : integralClosure ℤ (AlgebraicClosure ℚ)) =
      ((m : ℤ) : integralClosure ℤ (AlgebraicClosure ℚ)) := Subtype.ext (by simp)
  have hm1 := redV_eq_one 𝔓 hmint (by rw [heq]; exact int_mem_P 𝔓 hpF.out hpP hm)
  have hb := redV_le_one 𝔓 ha
  rwa [map_mul, hm1, one_mul] at hb

/-- **Frobenius on residues.** If `σ` is an arithmetic Frobenius at `𝔓` and `m a` is integral with
`p ∤ m`, then the residue of `σ a` is the `p`-th power of the residue of `a`. -/
theorem residue_frob (hpP : ((p : ℤ) : integralClosure ℤ (AlgebraicClosure ℚ)) ∈ 𝔓)
    (σ : Gal(AlgebraicClosure ℚ/ℚ))
    (hfrob : ∀ x : integralClosure ℤ (AlgebraicClosure ℚ), ∃ y : integralClosure ℤ (AlgebraicClosure ℚ),
      (y : AlgebraicClosure ℚ) = σ (x : AlgebraicClosure ℚ) ∧ y - x ^ p ∈ 𝔓)
    {a : AlgebraicClosure ℚ} {m : ℤ} (hm : ¬ (p : ℤ) ∣ m)
    (ha : _root_.IsIntegral ℤ ((m : AlgebraicClosure ℚ) * a))
    (h1 : redV 𝔓 a ≤ 1) (h2 : redV 𝔓 (σ a) ≤ 1) :
    residue ↥(redOv 𝔓) ⟨σ a, (Valuation.mem_valuationSubring_iff _ _).mpr h2⟩ =
      residue ↥(redOv 𝔓) ⟨a, (Valuation.mem_valuationSubring_iff _ _).mpr h1⟩ ^ p := by
  have hmint : _root_.IsIntegral ℤ ((m : ℤ) : AlgebraicClosure ℚ) := isIntegral_algebraMap
  have heq : (⟨((m : ℤ) : AlgebraicClosure ℚ), hmint⟩ : integralClosure ℤ (AlgebraicClosure ℚ)) =
      ((m : ℤ) : integralClosure ℤ (AlgebraicClosure ℚ)) := Subtype.ext (by simp)
  have hm1 := redV_eq_one 𝔓 hmint (by rw [heq]; exact int_mem_P 𝔓 hpF.out hpP hm)
  set A : redOv 𝔓 := ⟨a, (Valuation.mem_valuationSubring_iff _ _).mpr h1⟩
  set A' : redOv 𝔓 := ⟨σ a, (Valuation.mem_valuationSubring_iff _ _).mpr h2⟩
  set M : redOv 𝔓 := ⟨(m : AlgebraicClosure ℚ), (Valuation.mem_valuationSubring_iff _ _).mpr hm1.le⟩
  have hMu : IsUnit M := isUnit_of_eq_one 𝔓 hm1
  have hM : residue ↥(redOv 𝔓) M = (m : redK 𝔓) := by
    rw [← map_intCast (residue ↥(redOv 𝔓))]
    congr 1
  obtain ⟨y, hy, hyP⟩ := hfrob ⟨_, ha⟩
  have hcint := (y - (⟨_, ha⟩ : integralClosure ℤ (AlgebraicClosure ℚ)) ^ p).2
  have hlt := redV_lt_one 𝔓 hcint hyP
  have hres : residue ↥(redOv 𝔓) (M * A' - (M * A) ^ p) = 0 := by
    apply residue_eq_zero_of_lt 𝔓
    convert hlt using 2
    simp only [A, A', M, MulMemClass.coe_mul, SubmonoidClass.coe_pow, AddSubgroupClass.coe_sub, hy,
      map_mul, map_intCast]
  rw [map_sub, map_pow, sub_eq_zero, map_mul, map_mul, mul_pow, hM, intCast_pow_p 𝔓 p hpP] at hres
  exact mul_left_cancel₀ (by rw [← hM]; exact (hMu.map _).ne_zero) hres

end Frob


/-! ### The reduction of `2`-power torsion and the Tate modules -/

section Points

attribute [local instance] isIntegral_E ellRedFbarDecEq
attribute [local instance 10] Classical.propDecidable

variable (W : WeierstrassCurve ℤ) [(W.map (Int.castRingHom ℚ)).IsElliptic] (p : ℕ) [hpF : Fact p.Prime]

omit [(W.map (Int.castRingHom ℚ)).IsElliptic] in
/-- `Point.map` on an affine point, with the `𝔽_p`-algebra structure as an argument. -/
theorem map_some_alg {K : Type*} [Field K] [DecidableEq K] [inst : Algebra (ZMod p) K]
    (f : K →ₐ[ZMod p] AlgebraicClosure (ZMod p)) {x y : K}
    (h : (Affine.baseChange (ellRedCurve W p) K).Nonsingular x y) :
    ∃ h', Affine.Point.map (W' := ellRedCurve W p) f (Affine.Point.some x y h) =
      Affine.Point.some (f x) (f y) h' :=
  ⟨_, Affine.Point.map_some f h⟩

omit [(W.map (Int.castRingHom ℚ)).IsElliptic] in
/-- **The reduction of an integral point** is the point of residues. -/
theorem redMap_some (hpP : ((p : ℤ) : integralClosure ℤ (AlgebraicClosure ℚ)) ∈ 𝔓)
    (hΔ : ¬ (p : ℤ) ∣ W.Δ) {x y : AlgebraicClosure ℚ}
    (h : (Affine.baseChange (W.map (Int.castRingHom ℚ)) (AlgebraicClosure ℚ)).Nonsingular x y)
    (hx : redV 𝔓 x ≤ 1) (hy : redV 𝔓 y ≤ 1) :
    ∃ hr, redMap 𝔓 W p hpP hΔ (Affine.Point.some x y h) =
      Affine.Point.some
        (redι 𝔓 p hpP (residue ↥(redOv 𝔓) ⟨x, (Valuation.mem_valuationSubring_iff _ _).mpr hx⟩))
        (redι 𝔓 p hpP (residue ↥(redOv 𝔓) ⟨y, (Valuation.mem_valuationSubring_iff _ _).mpr hy⟩))
        hr := by
  have := redIsElliptic 𝔓 W p hpP hΔ
  have hl := Affine.Point.nonsingularLift_reduction (redV 𝔓) (Affine.Point.some x y h)
  rw [Affine.Point.reduction_some_of_valuation_le_one (redV 𝔓) h hx] at hl
  have hN1 := (Projective.nonsingularLift_some _ _).mp hl
  obtain ⟨hN2, hc⟩ := pointCongr_some (redCurve₁ 𝔓 W p hpP) hN1
  obtain ⟨hN3, hm⟩ := map_some_alg W p (inst := redAlg 𝔓 p hpP) (redι 𝔓 p hpP) hN2
  refine ⟨hN3, ?_⟩
  simp only [redMap, AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom]
  rw [Affine.Point.reductionHom_some_of_valuation_le_one (redV 𝔓) h hx hN1, hc, hm]

/-- **Reduction commutes with Frobenius on `2`-power torsion.** -/
theorem redMap_frob (hpP : ((p : ℤ) : integralClosure ℤ (AlgebraicClosure ℚ)) ∈ 𝔓)
    (hΔ : ¬ (p : ℤ) ∣ W.Δ) (hp2 : p ≠ 2) (σ : Gal(AlgebraicClosure ℚ/ℚ))
    (hfrob : ∀ x : integralClosure ℤ (AlgebraicClosure ℚ), ∃ y : integralClosure ℤ (AlgebraicClosure ℚ),
      (y : AlgebraicClosure ℚ) = σ (x : AlgebraicClosure ℚ) ∧ y - x ^ p ∈ 𝔓)
    {n : ℕ} (P : ellPoints (W.map (Int.castRingHom ℚ)) (AlgebraicClosure ℚ))
    (hP : (2 ^ n : ℕ) • P = 0) :
    redMap 𝔓 W p hpP hΔ (σ • P) = ellRedFrobAutPt W p (redMap 𝔓 W p hpP hΔ P) := by
  rcases P with _ | ⟨x, y, h⟩
  · have h0 : (Affine.Point.zero : ellPoints (W.map (Int.castRingHom ℚ)) (AlgebraicClosure ℚ)) = 0 :=
      rfl
    rw [ell_smul_zero_point, h0, map_zero, map_zero]
  obtain ⟨m, hm, hmx, hmy⟩ := exists_int_mul_isIntegral W hpF.out hp2 h hP
  have hmx' : _root_.IsIntegral ℤ ((m : AlgebraicClosure ℚ) * σ x) := by
    simpa [map_mul, map_intCast] using hmx.map σ
  have hmy' : _root_.IsIntegral ℤ ((m : AlgebraicClosure ℚ) * σ y) := by
    simpa [map_mul, map_intCast] using hmy.map σ
  have hx := redV_le_one_of_mul 𝔓 p hpP hm hmx
  have hy := redV_le_one_of_mul 𝔓 p hpP hm hmy
  have hx' := redV_le_one_of_mul 𝔓 p hpP hm hmx'
  have hy' := redV_le_one_of_mul 𝔓 p hpP hm hmy'
  obtain ⟨hσ', hσP⟩ := ell_smul_some (W.map (Int.castRingHom ℚ)) (AlgebraicClosure ℚ) σ h
  obtain ⟨hr1, e1⟩ := redMap_some 𝔓 W p hpP hΔ hσ' hx' hy'
  obtain ⟨hr2, e2⟩ := redMap_some 𝔓 W p hpP hΔ h hx hy
  rw [hσP, e1, e2, ellRedFrobAutPt, Affine.Point.map_some, Affine.Point.some.injEq,
    residue_frob 𝔓 p hpP σ hfrob hm hmx hx hx', residue_frob 𝔓 p hpP σ hfrob hm hmy hy hy',
    map_pow, map_pow]
  exact ⟨(ellRedFrobAut_apply p _).symm, (ellRedFrobAut_apply p _).symm⟩

/-- The reduction map on `2 ^ n`-torsion. -/
abbrev redLevel (hpP : ((p : ℤ) : integralClosure ℤ (AlgebraicClosure ℚ)) ∈ 𝔓)
    (hΔ : ¬ (p : ℤ) ∣ W.Δ) (n : ℕ) :=
  TauCeti.TateModule.levelMap (p := 2) (redMap 𝔓 W p hpP hΔ) n

theorem redLevel_injective (hpP : ((p : ℤ) : integralClosure ℤ (AlgebraicClosure ℚ)) ∈ 𝔓)
    (hΔ : ¬ (p : ℤ) ∣ W.Δ) (hp2 : p ≠ 2) (n : ℕ) :
    Function.Injective (redLevel 𝔓 W p hpP hΔ n) := by
  rw [injective_iff_map_eq_zero]
  intro P hP0
  apply Subtype.ext
  have htors : (2 ^ n : ℕ) • (P : ellPoints (W.map (Int.castRingHom ℚ)) (AlgebraicClosure ℚ)) = 0 :=
    AddSubgroup.torsionBy.nsmul_iff.mp P.2
  have hred : redMap 𝔓 W p hpP hΔ (P : ellPoints (W.map (Int.castRingHom ℚ)) (AlgebraicClosure ℚ)) = 0 :=
    congrArg Subtype.val hP0
  rcases hPv : (P : ellPoints (W.map (Int.castRingHom ℚ)) (AlgebraicClosure ℚ)) with _ | ⟨x, y, h⟩
  · rfl
  · exfalso
    rw [hPv] at htors hred
    obtain ⟨m, hm, hmx, hmy⟩ := exists_int_mul_isIntegral W hpF.out hp2 h htors
    obtain ⟨hr, e⟩ := redMap_some 𝔓 W p hpP hΔ h (redV_le_one_of_mul 𝔓 p hpP hm hmx)
      (redV_le_one_of_mul 𝔓 p hpP hm hmy)
    rw [e] at hred
    exact Affine.Point.some_ne_zero hr hred

/-- `#E_p(𝔽̄_p)[2^n] = 4^n`. -/
theorem natCard_redLevel (hΔp : padicValRat p (W.map (Int.castRingHom ℚ)).Δ = 0) (hp2 : p ≠ 2)
    (n : ℕ) : Nat.card (TauCeti.TateModuleLevel 2 (ellRedPoints W p) n) = (2 ^ n) ^ 2 := by
  have := ellRedCurve_isElliptic W p hΔp
  have h2 : ((2 : ℕ) : AlgebraicClosure (ZMod p)) ≠ 0 := by
    intro h0
    have h0a : algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ((2 : ℕ) : ZMod p) = 0 := by
      rw [map_natCast]
      exact h0
    have h0' := (map_eq_zero_iff _ (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective).mp h0a
    rw [ZMod.natCast_eq_zero_iff] at h0'
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hpF.out Nat.prime_two).mp h0')
  have h2n : ((2 ^ n : ℕ) : AlgebraicClosure (ZMod p)) ≠ 0 := by
    rw [Nat.cast_pow]
    exact pow_ne_zero n h2
  obtain ⟨e⟩ := WeierstrassCurve.nonempty_torsionBy_addEquiv_zmod_prod_of_isAlgClosed
    (K := AlgebraicClosure (ZMod p)) (ellRedCurve W p) h2n
  let e' : TauCeti.TateModuleLevel 2 (ellRedPoints W p) n ≃+
      Submodule.torsionBy ℤ (Affine.baseChange (ellRedCurve W p) (AlgebraicClosure (ZMod p))).Point
        ((2 ^ n : ℕ) : ℤ) :=
    { toFun P := ⟨P.1, P.2⟩
      invFun P := ⟨P.1, P.2⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  rw [Nat.card_congr e'.toEquiv, ← Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_zmod, sq]

theorem redLevel_bijective (hpP : ((p : ℤ) : integralClosure ℤ (AlgebraicClosure ℚ)) ∈ 𝔓)
    (hΔ : ¬ (p : ℤ) ∣ W.Δ) (hΔp : padicValRat p (W.map (Int.castRingHom ℚ)).Δ = 0) (hp2 : p ≠ 2)
    (n : ℕ) : Function.Bijective (redLevel 𝔓 W p hpP hΔ n) := by
  have hc := natCard_redLevel W p hΔp hp2 n
  have : Finite (TauCeti.TateModuleLevel 2 (ellRedPoints W p) n) :=
    Nat.finite_of_card_ne_zero (by rw [hc]; positivity)
  exact (redLevel_injective 𝔓 W p hpP hΔ hp2 n).bijective_of_nat_card_le
    (by rw [hc, natCard_ellTateModuleLevel])

theorem levelMap_transition {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) (n : ℕ)
    (x : TauCeti.TateModuleLevel 2 A (n + 1)) :
    TauCeti.TateModule.levelMap (p := 2) f n (TauCeti.tateModuleTransition 2 A n x) =
      TauCeti.tateModuleTransition 2 B n (TauCeti.TateModule.levelMap (p := 2) f (n + 1) x) :=
  Subtype.ext (map_nsmul f 2 (x : A))

/-- **The reduction map induces a bijection `T₂E → T₂E_p`.** -/
theorem tate_bijective (hpP : ((p : ℤ) : integralClosure ℤ (AlgebraicClosure ℚ)) ∈ 𝔓)
    (hΔ : ¬ (p : ℤ) ∣ W.Δ) (hΔp : padicValRat p (W.map (Int.castRingHom ℚ)).Δ = 0) (hp2 : p ≠ 2) :
    Function.Bijective (TauCeti.TateModule.mapLinearMap (p := 2) (redMap 𝔓 W p hpP hΔ)) := by
  have hinj := redLevel_injective 𝔓 W p hpP hΔ hp2
  have hbij := redLevel_bijective 𝔓 W p hpP hΔ hΔp hp2
  refine ⟨?_, fun s => ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro t ht
    refine TauCeti.TateModule.ext fun n => hinj n ?_
    have := congrArg (TauCeti.TateModule.proj n) ht
    rw [TauCeti.TateModule.mapLinearMap_apply, TauCeti.TateModule.proj_map, map_zero] at this
    rw [this, map_zero, map_zero]
  · let inv : ∀ n, TauCeti.TateModuleLevel 2 (ellRedPoints W p) n →
        TauCeti.TateModuleLevel 2 (ellPoints (W.map (Int.castRingHom ℚ)) (AlgebraicClosure ℚ)) n :=
      fun n => (Equiv.ofBijective _ (hbij n)).symm
    have hinv : ∀ n y, redLevel 𝔓 W p hpP hΔ n (inv n y) = y := fun n y =>
      Equiv.ofBijective_apply_symm_apply _ (hbij n) y
    refine ⟨TauCeti.TateModule.mk (fun n => inv n (TauCeti.TateModule.proj n s)) (fun n => ?_), ?_⟩
    · apply hinj n
      rw [levelMap_transition, hinv, hinv, TauCeti.TateModule.proj_succ]
    · refine TauCeti.TateModule.ext fun n => ?_
      rw [TauCeti.TateModule.mapLinearMap_apply, TauCeti.TateModule.proj_map,
        TauCeti.TateModule.proj_mk]
      exact hinv n _

/-- **Equivariance**: the reduction iso carries `ρ(σ)` to the Frobenius element. -/
theorem tate_equivariant (hpP : ((p : ℤ) : integralClosure ℤ (AlgebraicClosure ℚ)) ∈ 𝔓)
    (hΔ : ¬ (p : ℤ) ∣ W.Δ) (hp2 : p ≠ 2) (σ : Gal(AlgebraicClosure ℚ/ℚ))
    (hfrob : ∀ x : integralClosure ℤ (AlgebraicClosure ℚ), ∃ y : integralClosure ℤ (AlgebraicClosure ℚ),
      (y : AlgebraicClosure ℚ) = σ (x : AlgebraicClosure ℚ) ∧ y - x ^ p ∈ 𝔓) :
    (TauCeti.TateModule.mapLinearMap (p := 2) (redMap 𝔓 W p hpP hΔ)) ∘ₗ
        (ellTateRep (W.map (Int.castRingHom ℚ)) (AlgebraicClosure ℚ) σ).toLinearMap =
      ellRedTateFrobAut W p ∘ₗ TauCeti.TateModule.mapLinearMap (p := 2) (redMap 𝔓 W p hpP hΔ) := by
  refine LinearMap.ext fun t => TauCeti.TateModule.ext fun n => Subtype.ext ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ellRedTateFrobAut,
    TauCeti.TateModule.mapLinearMap_apply, TauCeti.TateModule.proj_map,
    TauCeti.TateModule.levelMap_apply]
  rw [coe_proj_ellTateRep]
  exact redMap_frob 𝔓 W p hpP hΔ hp2 σ hfrob _
    (AddSubgroup.torsionBy.nsmul_iff.mp (TauCeti.TateModule.proj n t).2)

end Points

end ZInQ.Manuscript.RC.Even.Red83

namespace ZInQ.Manuscript.RC.Even

/-! ### Milne's reduction step -/

attribute [local instance] ellRedFbarDecEq

/-- **`MilneEC2Red83` is PROVED.** For `p ∉ S ∋ 2` with `v_p(Δ) = 0` and an arithmetic Frobenius
`σ` at a prime `𝔓 | p`, reduction modulo `𝔓` gives a `ℤ₂`-linear isomorphism `T₂E ≃ T₂E_p`
carrying `ρ(σ)` to the Frobenius element of `Gal(𝔽̄_p/𝔽_p)`. -/
theorem milneEC2Red83_proved (W : WeierstrassCurve ℤ) [(W.map (Int.castRingHom ℚ)).IsElliptic]
    (S : Finset ℕ) : MilneEC2Red83 W S := by
  intro h2 hΔ p hpF hpS σ hσ
  obtain ⟨𝔓, h𝔓, hpP, hfrob⟩ := hσ
  have hp2 : p ≠ 2 := fun h => hpS (h ▸ h2)
  have hΔp := hΔ p hpF.out hpS
  have hΔ' : ¬ (p : ℤ) ∣ W.Δ := by
    have hne : (W.map (Int.castRingHom ℚ)).Δ ≠ 0 :=
      ((W.map (Int.castRingHom ℚ)).isElliptic_iff.mp inferInstance).ne_zero
    have hv := hΔp
    rw [WeierstrassCurve.map_Δ, eq_intCast] at hne hv
    rw [padicValRat.of_int, Nat.cast_eq_zero] at hv
    have hW : W.Δ ≠ 0 := by exact_mod_cast hne
    intro hd
    rcases (padicValInt_dvd_iff 1 W.Δ).mp (by rwa [pow_one]) with h0 | h1
    · exact hW h0
    · omega
  have hb := @Red83.tate_bijective 𝔓 h𝔓 W _ p hpF hpP hΔ' hΔp hp2
  refine ⟨LinearEquiv.ofBijective _ hb, ?_⟩
  have hcoe : (LinearEquiv.ofBijective _ hb).toLinearMap =
      TauCeti.TateModule.mapLinearMap (p := 2) (@Red83.redMap 𝔓 h𝔓 W p hpF hpP hΔ') :=
    LinearMap.ext fun _ => rfl
  rw [hcoe]
  exact @Red83.tate_equivariant 𝔓 h𝔓 W _ p hpF hpP hΔ' hp2 σ hfrob

/-- **Milne 8.3 with its determinant clause, from two printed leaves** (PROVED): the reduction step
`MilneEC2Red83` is no longer an input. -/
theorem milneEC2Prop83C_of_points_red (W : WeierstrassCurve ℤ)
    [(W.map (Int.castRingHom ℚ)).IsElliptic] (S : Finset ℕ) (hTr : MilneEC2Prop83Tr W S)
    (hDeg : MilneEC2Deg46Frob W S) : MilneEC2Prop83C W S :=
  milneEC2Prop83C_of_points W S hTr (milneEC2Red83_proved W S) hDeg

end ZInQ.Manuscript.RC.Even
