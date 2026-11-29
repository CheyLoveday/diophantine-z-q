import ZInQKernel.Contrib.OneProof.Ms7TS.Reduction

/-!
# Reduction of `2`-power torsion for `E/ℚ` at an odd prime of good reduction

For `E/ℚ` with good reduction at an odd prime `r` (`GoodRat E r`: `r`-integral coefficients and
an `r`-unit discriminant), `K` an algebraically closed algebraic extension of `ℚ`, and `O` a
valuation subring of `K` over `r` (`v(r) < 1`):

* `goodModel_of_goodRat`: `E` is a good model at `O`.
* `redHom`: the reduction `O →+* (ZMod r)‾`, through the residue field of `O`, which is algebraic
  over `ZMod r` (`isAlgebraic_residue`), embedded by `IsAlgClosed.lift`.
* `isReduction_redHom`: it reduces `E` to `E mod r` (`modP`).
* **`exists_tateEquiv_frob_rat`**: if a `ℚ`-algebra endomorphism `σ` of `K` preserves `O` and
  induces `x ↦ x^r` on its residue field, then reduction gives a `ℤ₂`-linear isomorphism
  `T₂(E(K)) ≃ T₂(Ẽ(𝔽̄_r))` carrying `T₂(σ)` to the Frobenius `frobT`.

All results are PROVED. The module imports only `Ms7TS.Reduction` (and its imports).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7TS

open WeierstrassCurve WeierstrassCurve.Affine Polynomial TauCeti ZInQ.Contrib.OneProof.Ms7HK

attribute [local instance] Classical.propDecidable

/-- **Good reduction of `E/ℚ` at `r`, for the displayed model**: the coefficients of `E` itself are
`r`-integral and its discriminant is an `r`-unit (no change of model is allowed). -/
def GoodRat (E : WeierstrassCurve ℚ) (r : ℕ) : Prop :=
  ¬r ∣ E.a₁.den ∧ ¬r ∣ E.a₂.den ∧ ¬r ∣ E.a₃.den ∧ ¬r ∣ E.a₄.den ∧ ¬r ∣ E.a₆.den ∧ E.Δ ≠ 0 ∧
    padicValRat r E.Δ = 0

/-- **`E mod r`**: the coefficients of `E` cast to `ZMod r` (`Rat.cast`, i.e. `num / den`). For
`r`-integral coefficients this is the reduction of the displayed model. A coefficient with
`r ∣ den` is sent to `0` (division by zero in `ZMod r`), so `modP` is meaningful under
`GoodRat`. -/
def modP (E : WeierstrassCurve ℚ) (r : ℕ) [Fact r.Prime] : WeierstrassCurve (ZMod r) :=
  ⟨(E.a₁ : ZMod r), (E.a₂ : ZMod r), (E.a₃ : ZMod r), (E.a₄ : ZMod r), (E.a₆ : ZMod r)⟩

section Place

variable {K : Type*} [Field K] [Algebra ℚ K] (O : ValuationSubring K) {r : ℕ} [hr : Fact r.Prime]

omit [Algebra ℚ K] in
/-- Integers have valuation `≤ 1`. -/
theorem val_intCast_le (m : ℤ) : O.valuation (m : K) ≤ 1 :=
  (O.valuation_le_one_iff _).mpr (intCast_mem O m)

variable {O} (hO : O.valuation (r : K) < 1)
include hO

omit [Algebra ℚ K] in
/-- **Integers prime to `r` are `O`-units.** -/
theorem val_intCast_eq_one {m : ℤ} (hm : ¬(r : ℤ) ∣ m) : O.valuation (m : K) = 1 := by
  have hcop : IsCoprime (r : ℤ) m := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact (Nat.Prime.coprime_iff_not_dvd hr.out).mpr (by rwa [Int.natCast_dvd] at hm)
  obtain ⟨a, b, hab⟩ := hcop
  have hK : (a : K) * (r : K) + (b : K) * (m : K) = 1 := by
    exact_mod_cast congrArg (Int.cast (R := K)) hab
  have har : O.valuation ((a : K) * (r : K)) < 1 := by
    rw [map_mul]
    calc O.valuation (a : K) * O.valuation (r : K) ≤ 1 * O.valuation (r : K) :=
          mul_le_mul_of_nonneg_right (val_intCast_le O a) zero_le
      _ = O.valuation (r : K) := one_mul _
      _ < 1 := hO
  have hbm : O.valuation ((b : K) * (m : K)) = 1 := by
    rw [show (b : K) * (m : K) = 1 - (a : K) * (r : K) by rw [← hK]; ring]
    exact Valuation.map_one_sub_of_lt _ har
  rw [map_mul] at hbm
  refine le_antisymm (val_intCast_le O m) (not_lt.mp fun hlt => ?_)
  have : O.valuation (b : K) * O.valuation (m : K) < 1 :=
    calc O.valuation (b : K) * O.valuation (m : K) ≤ 1 * O.valuation (m : K) :=
          mul_le_mul_of_nonneg_right (val_intCast_le O b) zero_le
      _ = O.valuation (m : K) := one_mul _
      _ < 1 := hlt
  rw [hbm] at this
  exact lt_irrefl 1 this

omit [Algebra ℚ K] in
/-- Natural numbers prime to `r` are `O`-units. -/
theorem val_natCast_eq_one {m : ℕ} (hm : ¬r ∣ m) : O.valuation (m : K) = 1 := by
  have h := val_intCast_eq_one hO (m := (m : ℤ)) (by exact_mod_cast hm)
  exact_mod_cast h

/-- **`r`-integral rationals lie in `O`.** -/
theorem val_ratCast_le {q : ℚ} (hq : ¬r ∣ q.den) : O.valuation (algebraMap ℚ K q) ≤ 1 := by
  rw [eq_ratCast, Rat.cast_def, map_div₀, val_natCast_eq_one hO hq, div_one]
  exact val_intCast_le O _

/-- **`r`-units of `ℚ` are `O`-units.** -/
theorem val_ratCast_eq_one {q : ℚ} (hq0 : q ≠ 0) (hq : padicValRat r q = 0) :
    O.valuation (algebraMap ℚ K q) = 1 := by
  have hnum0 : q.num ≠ 0 := Rat.num_ne_zero.mpr hq0
  have hcop := q.reduced
  have hdef := padicValRat_def r q
  rw [hq] at hdef
  have hden : ¬r ∣ q.den := by
    intro hd
    have h1 := one_le_padicValNat_of_dvd q.den_ne_zero hd
    have hn : ¬r ∣ q.num.natAbs := fun hn =>
      hr.out.one_lt.ne' ((Nat.Coprime.coprime_dvd_left hn hcop).eq_one_of_dvd hd)
    have h0 : padicValInt r q.num = 0 := padicValNat.eq_zero_of_not_dvd hn
    rw [h0] at hdef
    omega
  have hnum : ¬(r : ℤ) ∣ q.num := by
    rw [Int.natCast_dvd]
    intro hn
    have h1 := one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.mpr hnum0) hn
    have h0 : padicValNat r q.den = 0 := padicValNat.eq_zero_of_not_dvd hden
    rw [h0] at hdef
    have : padicValInt r q.num = padicValNat r q.num.natAbs := rfl
    omega
  rw [eq_ratCast, Rat.cast_def, map_div₀, val_intCast_eq_one hO hnum, val_natCast_eq_one hO hden,
    div_one]

/-- **`E` is a good model at `O`** when `E` has good reduction at the odd prime `r`. -/
theorem goodModel_of_goodRat {E : WeierstrassCurve ℚ} (hr2 : r ≠ 2) (hE : GoodRat E r) :
    GoodModel O E := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆, hΔ0, hΔ⟩ := hE
  have hm : ∀ q : ℚ, ¬r ∣ q.den → algebraMap ℚ K q ∈ O :=
    fun q hq => (O.valuation_le_one_iff _).mp (val_ratCast_le hO hq)
  refine ⟨hm _ h₁, hm _ h₂, hm _ h₃, hm _ h₄, hm _ h₆, ?_, val_ratCast_eq_one hO hΔ0 hΔ⟩
  have h2 := val_natCast_eq_one hO (m := 2) (fun hd =>
    hr2 ((Nat.prime_dvd_prime_iff_eq hr.out Nat.prime_two).mp hd))
  exact_mod_cast h2

/-! ### The residue field and the reduction map -/

omit [Algebra ℚ K] in
/-- The residue field of `O` has characteristic `r`. -/
theorem charP_residue : CharP (IsLocalRing.ResidueField O) r :=
  (CharP.charP_iff_prime_eq_zero hr.out).mpr (by
    rw [← map_natCast (IsLocalRing.residue O), IsLocalRing.residue_eq_zero_iff,
      ValuationSubring.valuation_lt_one_iff]
    exact_mod_cast hO)

omit [Algebra ℚ K] in
/-- The residue field of `O` as a `ZMod r`-algebra. -/
abbrev residueAlgebra : Algebra (ZMod r) (IsLocalRing.ResidueField O) :=
  haveI := charP_residue hO
  ZMod.algebra _ r

/-- **The residue field of `O` is algebraic over `ZMod r`** (`K` algebraic over `ℚ`): the primitive
part of an integer polynomial killing `o ∈ O` reduces to a nonzero polynomial killing `ō`. -/
theorem isAlgebraic_residue [Algebra.IsAlgebraic ℚ K] :
    letI := residueAlgebra hO
    Algebra.IsAlgebraic (ZMod r) (IsLocalRing.ResidueField O) := by
  let _ := residueAlgebra hO
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  refine ⟨fun z => ?_⟩
  obtain ⟨o, rfl⟩ := IsLocalRing.residue_surjective z
  have hQ : IsAlgebraic ℚ (o : K) := Algebra.IsAlgebraic.isAlgebraic _
  obtain ⟨g, hg0, hg⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr hQ
  have hc0 : g.content ≠ 0 := by rwa [ne_eq, Polynomial.content_eq_zero_iff]
  have hh : aeval (o : K) g.primPart = 0 := by
    have h := hg
    rw [Polynomial.eq_C_content_mul_primPart g, map_mul, aeval_C] at h
    refine (mul_eq_zero.mp h).resolve_left ?_
    rw [algebraMap_int_eq, eq_intCast]
    exact Int.cast_ne_zero.mpr hc0
  refine ⟨g.primPart.map (Int.castRingHom (ZMod r)), ?_, ?_⟩
  · intro h0
    have hdvd : Polynomial.C (r : ℤ) ∣ g.primPart := by
      rw [Polynomial.C_dvd_iff_dvd_coeff]
      intro i
      have := congrArg (fun p => Polynomial.coeff p i) h0
      simp only [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast] at this
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mp this
    have hu := Polynomial.isPrimitive_primPart g _ hdvd
    exact hr.out.one_lt.ne' (by simpa using Int.isUnit_iff_natAbs_eq.mp hu)
  · have h1 : O.subtype (eval₂ (Int.castRingHom O) o g.primPart) = 0 := by
      rw [hom_eval₂, RingHom.eq_intCast' (O.subtype.comp (Int.castRingHom O))]
      rw [aeval_def, algebraMap_int_eq] at hh
      exact hh
    have h0 : eval₂ (Int.castRingHom O) o g.primPart = 0 := Subtype.ext h1
    rw [aeval_def, eval₂_map,
      RingHom.eq_intCast' ((algebraMap (ZMod r) (IsLocalRing.ResidueField O)).comp
        (Int.castRingHom (ZMod r))),
      ← RingHom.eq_intCast' ((IsLocalRing.residue O).comp (Int.castRingHom O)), ← hom_eval₂, h0,
      map_zero]

variable [Algebra.IsAlgebraic ℚ K]

/-- The embedding of the residue field of `O` into `(ZMod r)‾`. -/
def liftResidue : IsLocalRing.ResidueField O →+* AlgebraicClosure (ZMod r) :=
  letI := residueAlgebra hO
  haveI := isAlgebraic_residue hO
  (IsAlgClosed.lift (M := AlgebraicClosure (ZMod r)) (R := ZMod r)
    (S := IsLocalRing.ResidueField O)).toRingHom

/-- **The reduction map** `O →+* (ZMod r)‾`: residue map, then `liftResidue`. -/
def redHom : O →+* AlgebraicClosure (ZMod r) :=
  (liftResidue hO).comp (IsLocalRing.residue O)

/-- The kernel of `redHom` is the maximal ideal. -/
theorem redHom_eq_zero_iff (o : O) : redHom hO o = 0 ↔ O.valuation (o : K) < 1 := by
  rw [redHom, RingHom.comp_apply, map_eq_zero_iff _ (liftResidue hO).injective,
    IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]

/-- `redHom` on an `r`-integral rational is its image in `ZMod r`. -/
theorem redHom_rat {q : ℚ} (hq : ¬r ∣ q.den) (hmem : algebraMap ℚ K q ∈ O) :
    redHom hO ⟨_, hmem⟩ = algebraMap (ZMod r) (AlgebraicClosure (ZMod r)) (q : ZMod r) := by
  have hdZ : ((q.den : ℕ) : ZMod r) ≠ 0 := by
    rwa [ne_eq, CharP.cast_eq_zero_iff (ZMod r) r]
  have hden : ((q.den : ℕ) : AlgebraicClosure (ZMod r)) ≠ 0 := by
    rw [← map_natCast (algebraMap (ZMod r) (AlgebraicClosure (ZMod r)))]
    exact (_root_.map_ne_zero _).mpr hdZ
  have hO' : (⟨_, hmem⟩ : O) * (q.den : O) = (q.num : O) := Subtype.ext (by
    push_cast
    have h := congrArg (algebraMap ℚ K) (Rat.mul_den_eq_num q)
    rwa [map_mul, map_natCast, map_intCast] at h)
  have h1 := congrArg (redHom hO) hO'
  rw [map_mul, map_natCast, map_intCast] at h1
  have h2 : algebraMap (ZMod r) (AlgebraicClosure (ZMod r)) (q : ZMod r) *
      ((q.den : ℕ) : AlgebraicClosure (ZMod r)) = (q.num : AlgebraicClosure (ZMod r)) := by
    rw [← map_natCast (algebraMap (ZMod r) (AlgebraicClosure (ZMod r))),
      ← map_intCast (algebraMap (ZMod r) (AlgebraicClosure (ZMod r))), ← map_mul,
      Rat.cast_def, div_mul_cancel₀ _ hdZ]
  exact mul_right_cancel₀ hden (h1.trans h2.symm)

/-- **`redHom` reduces `E` onto `E mod r`.** -/
theorem isReduction_redHom {E : WeierstrassCurve ℚ} (hr2 : r ≠ 2) (hE : GoodRat E r) :
    IsReduction (goodModel_of_goodRat hO hr2 hE) (modP E r) (redHom hO) where
  ker := redHom_eq_zero_iff hO
  map := WeierstrassCurve.ext (redHom_rat hO hE.1 _) (redHom_rat hO hE.2.1 _)
    (redHom_rat hO hE.2.2.1 _) (redHom_rat hO hE.2.2.2.1 _) (redHom_rat hO hE.2.2.2.2.1 _)

/-- **Frobenius on the residue field**: if `σ` preserves `O` and `σ x ≡ x^r` modulo the maximal
ideal, then `redHom (σ o) = (redHom o)^r`. -/
theorem redHom_frob (σ : K →ₐ[ℚ] K) (hσ : ∀ x, x ∈ O ↔ σ x ∈ O)
    (hfrob : ∀ x ∈ O, O.valuation (σ x - x ^ r) < 1) (o : O) :
    redHom hO ⟨σ o, (hσ o).mp o.2⟩ = redHom hO o ^ Fintype.card (ZMod r) := by
  rw [ZMod.card, ← map_pow, ← sub_eq_zero, ← map_sub, redHom_eq_zero_iff]
  push_cast
  exact hfrob o o.2

end Place

/-! ### The statements for `E/ℚ` -/

section Statements

variable {K : Type*} [Field K] [Algebra ℚ K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
  {O : ValuationSubring K} {r : ℕ} [Fact r.Prime] (hO : O.valuation (r : K) < 1)
  {E : WeierstrassCurve ℚ} (hr2 : r ≠ 2) (hE : GoodRat E r)
include hO hr2 hE

omit [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K] in
/-- **(1) Integrality**: the `2ⁿ`-torsion points of `E(K)` have `O`-integral coordinates. -/
theorem torsion_integral_rat {x y : K} (h : (E.toAffine.baseChange K).Nonsingular x y) {n : ℕ}
    (hn : ((2 ^ n : ℕ) : ℤ) • Point.some x y h = 0) : x ∈ O ∧ y ∈ O := by
  have hW := goodModel_of_goodRat hO hr2 hE
  have hx := x_mem_of_torsion hW.bounds h hn
  exact ⟨hx, y_mem_of_x_mem hW.bounds h.1 hx⟩

/-- **(2)+(3) Reduction on torsion**: `E(K)[2ⁿ] ≃+ (E mod r)(𝔽̄_r)[2ⁿ]`, given on points by
reduction of coordinates (`redTors`). -/
def torsRedEquivRat (n : ℕ) :
    torsTwoPow (E.toAffine.baseChange K) n ≃+
      torsTwoPow ((modP E r).toAffine.baseChange (AlgebraicClosure (ZMod r))) n :=
  redTorsEquiv (isReduction_redHom hO hr2 hE) n

/-- **(3)+(4) Tate modules and Frobenius**: if a `ℚ`-algebra endomorphism `σ` of `K` preserves
`O` and `σ x ≡ x^r` modulo its maximal ideal, then reduction gives a `ℤ₂`-linear isomorphism
`T₂(E(K)) ≃ T₂((E mod r)(𝔽̄_r))` carrying `T₂(σ)` to the `r`-power Frobenius `frobT`. -/
theorem exists_tateEquiv_frob_rat (σ : K →ₐ[ℚ] K) (hσ : ∀ x, x ∈ O ↔ σ x ∈ O)
    (hfrob : ∀ x ∈ O, O.valuation (σ x - x ^ r) < 1) :
    ∃ e : TateModule 2 (E.toAffine.baseChange K).Point ≃ₗ[ℤ_[2]] T2Red (ZMod r) (modP E r),
      ∀ x, e (TateModule.mapLinearMap (Point.map (W' := E.toAffine) σ) x) =
        frobT (ZMod r) (modP E r) (e x) :=
  exists_tateEquiv_frob (isReduction_redHom hO hr2 hE) σ hσ (redHom_frob hO σ hσ hfrob)

end Statements

end ZInQ.Contrib.OneProof.Ms7TS
