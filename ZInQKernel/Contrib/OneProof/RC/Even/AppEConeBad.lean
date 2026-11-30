import ZInQKernel.Contrib.OneProof.RC.Even.AppEConeBadCC
import ZInQKernel.Contrib.OneProof.RC.Even.AppEConeBadSum
import ZInQKernel.Contrib.OneProof.RC.Even.AppEEllTateDet
import ZInQKernel.Contrib.OneProof.K16GenFixedZero

/-!
# Appendix E: the bad-place cone bound for the elliptic cone

PROVED:
* `ellDet_constantCoeff_ne_zero` — every global determinant of the elliptic cone has a power series
  with nonzero constant coefficient;
* `ellCone_bad_bound` — the bad series has nonzero constant coefficient, is nonzero in every
  height-one localisation, and dominates the old bad places of every family member, in the exact
  shape of the corresponding cone clauses.

Inputs beyond the world: Milne's finiteness of `2`-power torsion over `ℚ_p` (`hpr`) and the
characteristic polynomial of Frobenius at good primes (`h83`).

Local instances only.
-/

namespace ZInQ.Manuscript.RC.Even.ConeBad

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.Even ZInQ.Contrib.K16LocalCone
  ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.IwasawaLimit
  ZInQ.Manuscript.RC.Even.Assembled

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra
  katoGapAResidueTowerAlgebra katoGapAResidueAlgebra
  katoGapAΩAlgebra katoGapAΩ_isScalarTower katoGapAΩ'FracAlgebra katoGapAΩ'StrictAlgebra
  katoGapAΩ'_isScalarTowerFrac katoGapAΩ'_isScalarTowerStrict katoGapAΩ_isSeparableHensel
  katoK16ConcΩField katoK16ConcΩ'Field katoK16ConcΩResAlgebra katoK16ConcΩ'FracStrictAlgebra
  katoK16ConcΩ_isSepClosure katoK16ConcΩ'_isSepClosure katoK16ConcΩ_isSepClosed
  katoK16ConcΩ'_isSepClosed k16Place_compactSpace k16Place_t2Space k16Place_totallyDisconnectedSpace
  katoK16ConcGenAcgW katoK16ConcGenModW

attribute [local instance] katoK16Ell_isElliptic K16ConeData.acgW K16ConeData.modW K16ConeData.finι
  Nat.fact_prime_two katoK16EllM_neZero instDecidableEqOddPrimeType

-- reason: unifying the generic cone with the elliptic cone unfolds the level construction
set_option maxHeartbeats 300000 in
/-- **Constant coefficients of the elliptic determinants** (PROVED). -/
theorem ellDet_constantCoeff_ne_zero (ℓ : ℕ) [NeZero ℓ]
    (hpr : ∀ p : Nat.Primes, ZInQ.Contrib.GaloisPT.MilneADT_I_3_3_printed ↑p)
    (h83 : MilneEC2Prop83C (ecurveZ ℓ) (ellBadSet ℓ)) {N : ℕ} (fam : BinaryFamily N)
    (x : Fin fam.b → ZMod 2) (q : ↑(oddClosedSupport ℚ (ellFamilyM ℓ fam))) :
    PowerSeries.constantCoeff
      (ZInQ.Manuscript.RC.K16Shapiro.iwasawaEquiv.symm (ellDet ℓ fam x q)) ≠ 0 := by
  obtain ⟨d, hd, hdet⟩ := gen_det_exists_constantCoeff (M := ellFamilyM ℓ fam)
    (Ω := katoGapAΩ ℚ) (Ω' := katoGapAΩ' ℚ)
    (i1 := fun v => katoK16ConcΩField v) (i2 := fun v => katoGapAΩAlgebra ℚ v)
    (i3 := fun v => katoK16ConcΩResAlgebra v) (i5 := fun v => katoK16ConcΩ'Field v)
    (i6 := fun v => katoK16ConcΩ'FracStrictAlgebra v) (i7 := fun v => katoGapAΩ'FracAlgebra ℚ v)
    (i9 := fun v => katoGapAΩ'StrictAlgebra ℚ v)
    (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_quadChar _ _ _) q
    (card_residue_prime q).one_lt.ne'
    (fun σ hσ => gen_ellTate_det_inertia ℓ h83 q σ hσ)
    (gen_ellTate_det_frob ℓ h83 q)
    (fun t hI hΦ => genρT_fixed_eq_zero hpr (Ecurve ℓ) rfl rfl _ _ _ q t hI hΦ)
  have h2 : LinearMap.det ((ellCone ℓ fam x ⊥).φ (show (ellCone ℓ fam x ⊥).ι from q)) =
      cycToLocalization ⊥ d :=
    hdet _ (k16RSide ⊥).isDomain (k16RSide ⊥).hR (k16RSide ⊥).h2
  have h1 := ellDet_spec ℓ fam x ⊥ q
  have hd' : ellDet ℓ fam x q = d := (k16RSide (⊥ : Ideal ↥lamHalf)).hR (h1.symm.trans h2)
  rw [hd']
  exact hd

/-- **The elliptic cone bound at old bad places** (PROVED). The bad series has nonzero constant
coefficient, and for every family member and every height-one prime it is nonzero in the
localisation and its length dominates the total length at the old bad places. -/
theorem ellCone_bad_bound (ℓ : ℕ) [NeZero ℓ] (N : ℕ)
    (hpr : ∀ p : Nat.Primes, ZInQ.Contrib.GaloisPT.MilneADT_I_3_3_printed ↑p)
    (h83 : MilneEC2Prop83C (ecurveZ ℓ) (ellBadSet ℓ)) :
    ∃ Fbad : PowerSeries ℤ_[2], PowerSeries.constantCoeff Fbad ≠ 0 ∧
      ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2)
        (𝔭 : Ideal ↥ZInQ.Manuscript.RC.Even.lamHalf) [𝔭.IsPrime], 𝔭.height = 1 →
        (algebraMap _ (Localization.AtPrime 𝔭)) (ZInQ.Manuscript.RC.Even.Assembled.lamOf Fbad) ≠ 0 ∧
        ∑ q ∈ @Finset.filter (ZInQ.Manuscript.RC.Even.Assembled.ellCone ℓ fam x 𝔭).ι
            (fun q => ZInQ.Manuscript.RC.KatoSupport.katoK16EllType ℓ fam x q =
              ZInQ.Manuscript.RC.Even.OddPrimeType.oldBad)
            (fun q => ZInQ.Manuscript.RC.Even.instDecidableEqOddPrimeType
              (ZInQ.Manuscript.RC.KatoSupport.katoK16EllType ℓ fam x q)
              ZInQ.Manuscript.RC.Even.OddPrimeType.oldBad) Finset.univ,
          Module.length (Localization.AtPrime 𝔭)
            (Localization.AtPrime 𝔭 ⧸ Ideal.span
              {LinearMap.det ((ZInQ.Manuscript.RC.Even.Assembled.ellCone ℓ fam x 𝔭).φ q)}) ≤
          Module.length (Localization.AtPrime 𝔭)
            (Localization.AtPrime 𝔭 ⧸ Ideal.span
              {(algebraMap _ (Localization.AtPrime 𝔭))
                (ZInQ.Manuscript.RC.Even.Assembled.lamOf Fbad)}) :=
  ellCone_bad_bound_of ℓ N fun fam x q _ => ellDet_constantCoeff_ne_zero ℓ hpr h83 fam x q

end ZInQ.Manuscript.RC.Even.ConeBad
