import ZInQKernel.Contrib.OneProof.RC.Even.AppEConeBadLocal

/-!
# Appendix E: constant coefficients of the determinants of the generic cone

PROVED:
* `det_frobTOfAction_of_twist` — a sign twist does not change the determinant in rank two;
* `gen_det_exists_constantCoeff` — at a place of the generic construction, the determinant of the
  local endomorphism is the image of one global element whose power series has nonzero constant
  coefficient, given the determinant of the Tate representation on inertia and at Frobenius and
  the absence of nonzero twisted vectors fixed by inertia and Frobenius.

Local instances only. The data-carrying instance arguments of the generic statements are implicit
binders, so specialisations unify them against the concrete cone.
-/

namespace ZInQ.Manuscript.RC.Even.ConeBad

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.Even ZInQ.Contrib.K16LocalCone
  ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.TwoAdicCohomology
  ZInQ.Manuscript.RC.IwasawaLimit

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra
  katoGapAResidueTowerAlgebra katoGapAResidueAlgebra
  katoGapAΩAlgebra katoGapAΩ_isScalarTower katoGapAΩ'FracAlgebra katoGapAΩ'StrictAlgebra
  katoGapAΩ'_isScalarTowerFrac katoGapAΩ'_isScalarTowerStrict katoGapAΩ_isSeparableHensel
  katoK16ConcΩField katoK16ConcΩ'Field katoK16ConcΩResAlgebra katoK16ConcΩ'FracStrictAlgebra
  katoK16ConcΩ_isSepClosure katoK16ConcΩ'_isSepClosure katoK16ConcΩ_isSepClosed
  katoK16ConcΩ'_isSepClosed k16Place_compactSpace k16Place_t2Space k16Place_totallyDisconnectedSpace
  katoK16ConcGenAcgW katoK16ConcGenModW

attribute [local instance] Nat.fact_prime_two

/-- A sign twist does not change the determinant of an action in rank two (PROVED). -/
theorem det_frobTOfAction_of_twist {D : Type} [Group D] {T : Type} [AddCommGroup T]
    [Module ℤ_[2] T] [Module.Free ℤ_[2] T] (hrank : Module.finrank ℤ_[2] T = 2)
    {J : DistribMulAction D T} {s : SMulCommClass D ℤ_[2] T} (g : D) (c : ℤˣ)
    (L : T ≃ₗ[ℤ_[2]] T) (h : ∀ t : T, g • t = (c : ℤ) • L t) :
    LinearMap.det (frobTOfAction g : T →ₗ[ℤ_[2]] T) = LinearMap.det (L : T →ₗ[ℤ_[2]] T) := by
  have e : (frobTOfAction g : T →ₗ[ℤ_[2]] T) = (((c : ℤ) : ℤ_[2])) • (L : T →ₗ[ℤ_[2]] T) := by
    refine LinearMap.ext fun t => ?_
    rw [LinearMap.smul_apply, Int.cast_smul_eq_zsmul]
    exact h t
  have hc : (((c : ℤ) : ℤ_[2])) ^ 2 = 1 := by
    rw [← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one, Int.cast_one]
  rw [e, LinearMap.det_smul, hrank, hc, one_mul]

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

/-- **Constant coefficient at a place of the generic cone** (PROVED). Given that the Tate
representation has determinant one on inertia and `q` at the Frobenius lift, and that no nonzero
twisted vector is fixed by inertia and Frobenius, the determinant at `v` is the image of one
global element whose power series has nonzero constant coefficient, uniformly in the coefficient
ring. -/
theorem gen_det_exists_constantCoeff (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (χ : Gal(Qb/ℚ) →* ℤˣ) (hχ : IsOpen (χ.ker : Set (Gal(Qb/ℚ)))) (v : ↑(oddClosedSupport ℚ M))
    (hq1 : Nat.card (IsLocalRing.ResidueField (katoOddPlaceLocalRing ℚ v)) ≠ 1)
    (hD1 : ∀ σ : ↥(katoOddPlaceD ℚ v (Ω v) (Ω' v)), σ ∈ katoOddPlaceI ℚ v (Ω v) (Ω' v) →
      LinearMap.det ((ellTateRep E Qb ((katoK16GenEmb Ω Ω' v).ρ σ) :
        ellTate E Qb ≃ₗ[ℤ_[2]] ellTate E Qb) : ellTate E Qb →ₗ[ℤ_[2]] ellTate E Qb) = 1)
    (hD2 : LinearMap.det ((ellTateRep E Qb ((katoK16GenEmb Ω Ω' v).ρ (katoK16GenΦ Ω Ω' v)) :
        ellTate E Qb ≃ₗ[ℤ_[2]] ellTate E Qb) : ellTate E Qb →ₗ[ℤ_[2]] ellTate E Qb) =
      ((Nat.card (IsLocalRing.ResidueField (katoOddPlaceLocalRing ℚ v)) : ℕ) : ℤ_[2]))
    (hfix : ∀ t : ellTate E Qb, (∀ σ ∈ katoOddPlaceI ℚ v (Ω v) (Ω' v),
      katoK16GenρT Ω Ω' E χ v σ t = t) →
        katoK16GenρT Ω Ω' E χ v (katoK16GenΦ Ω Ω' v) t = t → t = 0) :
    ∃ d : cycIwasawaRing,
      PowerSeries.constantCoeff (ZInQ.Manuscript.RC.K16Shapiro.iwasawaEquiv.symm d) ≠ 0 ∧
      ∀ (R : Type) {_ : CommRing R} {_ : Algebra cycIwasawaRing R}
        {_ : Module.Flat cycIwasawaRing R} (_ : IsDomain R)
        (hR : Function.Injective (algebraMap cycIwasawaRing R)) (h2 : IsUnit (2 : R)),
        LinearMap.det ((katoK16ConeDataConcGen Ω Ω' E χ hχ R hR h2).φ v) =
          algebraMap cycIwasawaRing R d := by
  refine ⟨_, ?_, fun _ _ _ _ _ hR h2 => katoK16ConcGen_det _ _ _ _ hR h2 v⟩
  unfold cycFrobUnit
  have : IsNoetherian ℤ_[2] (ellTate E Qb) := isNoetherian_of_isNoetherianRing_of_finite _ _
  rw [constantCoeff_badConeDet]
  refine det_one_sub_badFrob_ne_zero _ _ _ (finrank_ellTate E Qb) _ _ _ _ _ _ hq1 _ _
    ?_ ?_ ?_
  · rw [det_frobTOfAction_of_twist (finrank_ellTate E Qb) _
      (χ ((katoK16GenEmb Ω Ω' v).ρ (k16PlaceF ℚ v (Ω v) (Ω' v) : _)))
      (ellTateRep E Qb ((katoK16GenEmb Ω Ω' v).ρ (k16PlaceF ℚ v (Ω v) (Ω' v) : _))) fun _ => rfl]
    exact hD1 _ (k16PlaceF ℚ v (Ω v) (Ω' v)).2
  · rw [det_frobTOfAction_of_twist (finrank_ellTate E Qb) _
      (χ ((katoK16GenEmb Ω Ω' v).ρ (katoK16GenΦ Ω Ω' v)))
      (ellTateRep E Qb ((katoK16GenEmb Ω Ω' v).ρ (katoK16GenΦ Ω Ω' v))) fun _ => rfl]
    exact hD2
  · intro t hI hΦ
    exact hfix t (fun σ hσ => hI ⟨σ, hσ⟩) hΦ

end Gen

end ZInQ.Manuscript.RC.Even.ConeBad
