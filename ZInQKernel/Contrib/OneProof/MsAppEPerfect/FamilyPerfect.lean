import ZInQKernel.Contrib.OneProof.MsAppEPerfect.ToPosLambdaPerfect
import ZInQKernel.Contrib.OneProof.MsAppEPerfect.FamilyCoefficientsLeaf

/-!
# Perfection of the positive complex of the family coefficients `ℤ[Γ_n × G](χ₀ψκ⁻¹) ⊗ E[2^i]`

Appendix E, Proposition `ex:app-even-scalar`, its first assertion (tex 7369–7372; proof
tex 7386–7426), for the genuine coefficients of
(K1) (`famTower`). Two statements, both PROVED from the printed leaf `MilneADT_I_4_10_rat` (Tate's
theorems for `G_{ℚ,S}`) and the tree's class `HasFullTwoTorsion` (`E[2^∞] ⊆ E(ℚ_S)`, a GLUE input of
the tree, from which the structure `E(ℚ_S)[2^i] ≅ (ℤ/2^i)²` compatible with multiplication by two
is derived in `FamilyCoefficientsLeaf.lean`):

* `famTower_posLambdaPerfect` — the tree's own statement `PosLambdaPerfect` for `famTower`
  (over `Λ`, with `(ℤ/2^i)[Γ_n]`-models at every level and precision);
* `famTower_lambdaGPerfect` — the manuscript's statement over `Λ[G]` with derived coefficient
  change (`LambdaGPerfect`): one bounded complex of finite free `Λ[G]`-modules in degrees `[0, 3]`
  whose coefficient change to `(ℤ/2^{j+1})[Γ_{j+3}][G]` is a minimal model of the positive complex
  at that level, with exactly compatible comparison quasi-isomorphisms and the inverse-limit
  quasi-isomorphism.

Also PROVED: `familyPlaces fam` is finite and contains the places above `2`.
-/

noncomputable section

namespace ZInQ.Contrib.MsAppEPerfect

open ZInQ.Manuscript.RC.Limits ZInQ.Contrib.CloudB3RC53.PairedFunctional
  ZInQ.Manuscript.AppEK1 ZInQ.Manuscript.RC.SelmerComplex NumberField IsDedekindDomain
  ZInQ.Manuscript.RC.AppEK1 ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.LambdaCoef

variable (E : WeierstrassCurve ℚ) {N : ℕ} (fam : BinaryFamily N) (hN : N ≠ 0)

/-- The family's set of places is finite. -/
theorem familyPlaces_finite : (familyPlaces fam).Finite := by
  have hsub : familyPlaces fam ⊆ ⋃ p ∈ (2 * N * supportProduct fam).primeFactors,
      {v : HeightOneSpectrum (𝓞 ℚ) | v.asIdeal ∣ Ideal.span {((p : ℕ) : 𝓞 ℚ)}} := by
    rintro v ⟨p, hp, hpv⟩
    refine Set.mem_biUnion hp ?_
    change v.asIdeal ∣ Ideal.span {((p : ℕ) : 𝓞 ℚ)}
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    exact hpv
  refine Set.Finite.subset (Set.Finite.biUnion (Finset.finite_toSet _) fun p hp => ?_) hsub
  refine Ideal.finite_factors ?_
  rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero

include hN in
/-- The family's set of places contains the places above `2`. -/
theorem two_mem_familyPlaces (v : HeightOneSpectrum (𝓞 ℚ)) (hv : (2 : 𝓞 ℚ) ∈ v.asIdeal) :
    v ∈ familyPlaces fam := by
  refine mem_familyPlaces_of_primes fam hN (m := 2) (fun p hp hp2 => ?_) v (by exact_mod_cast hv)
  rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2]
  exact dvd_mul_of_dvd_left (dvd_mul_right 2 N) _

variable [E.IsElliptic] [HasFullTwoTorsion ℚ (familyPlaces fam) E]

/-- The coefficient-change hypotheses for `famTower`, from `HasFullTwoTorsion`. -/
theorem famTower_towerHyp :
    TowerHyp (famTower E fam hN) := by
  have hSil := silvermanIII_6_4b_twoPower_of_full (E := E) (S := familyPlaces fam)
  exact
    { flat := tower_flat_diag E fam hN hSil
      fin := tower_finite E fam hN hSil
      prec_surj := tower_prec_surjective E fam hN hSil
      prec_ker := tower_prec_ker E fam hN hSil
      lev_surj := tower_lev_surjective E fam hN hSil
      lev_ker := tower_lev_ker E fam hN hSil }

/-- **The tree's `PosLambdaPerfect` for the family coefficients**, PROVED from the printed leaf
`MilneADT_I_4_10_rat` and the tree's `HasFullTwoTorsion`. -/
theorem famTower_posLambdaPerfect (hT : MilneADT_I_4_10_rat) :
    PosLambdaPerfect (familyPlaces fam) (famTower E fam hN)
      (fun k i => tower_smulCommClass E fam hN k i) :=
  posLambdaPerfect_of_tate (famTower_towerHyp E fam hN) hT (familyPlaces_finite fam)
    (two_mem_familyPlaces fam hN)

/-- **The family tower along the diagonal, over `(ℤ/2^{j+1})[Γ_{j+3}][G]`.** -/
def famGTower : GTower (familyPlaces fam) (FamG fam) where
  M j := (famTower E fam hN).M (j + 1) (j + 1)
  mod j := famModule' E fam hN (j + 1) (j + 1)
  comm j := tower_famRing_smulCommClass_diag E fam hN j
  flat j := tower_famRing_flat_diag E fam hN
    (silvermanIII_6_4b_twoPower_of_full (E := E) (S := familyPlaces fam)) j
  fin j := tower_finite E fam hN
    (silvermanIII_6_4b_twoPower_of_full (E := E) (S := familyPlaces fam)) (j + 1) (j + 1)
  π j := towerDiag E fam hN j
  π_smul j := towerDiag_smul E fam hN j
  π_surj j := towerDiag_surjective E fam hN
    (silvermanIII_6_4b_twoPower_of_full (E := E) (S := familyPlaces fam)) j
  π_ker j := towerDiag_ker E fam hN
    (silvermanIII_6_4b_twoPower_of_full (E := E) (S := familyPlaces fam)) j

instance famG_isPGroup_fact : Fact (IsPGroup 2 (FamG fam)) := ⟨isPGroup_famGDiag fam⟩

/-- **The manuscript's `Λ[G]`-perfection with derived coefficient change for the family
coefficients** (Proposition `ex:app-even-scalar`, first assertion, tex 7369–7372), PROVED from
the printed leaf
`MilneADT_I_4_10_rat` and the tree's `HasFullTwoTorsion`. -/
theorem famTower_lambdaGPerfect (hT : MilneADT_I_4_10_rat) :
    LambdaGPerfect (famGTower E fam hN) (diagRing_nil (FamG fam)) :=
  gTower_lambdaG_perfect_of_pGroup hT (familyPlaces_finite fam) (two_mem_familyPlaces fam hN)
    (famGTower E fam hN)

end ZInQ.Contrib.MsAppEPerfect
