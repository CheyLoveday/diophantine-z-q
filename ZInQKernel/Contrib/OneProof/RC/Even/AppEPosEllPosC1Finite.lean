import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosElliotTower
import ZInQKernel.Contrib.OneProof.EtaleGaloisContCohFinite

/-!
# Appendix E: finiteness of `H¹(C⁺)` at the levels of the `E_ℓ` tower

* `finite_of_exact_moduleCat` (generic): the middle term of an exact sequence of `ℤ`-modules with
  finite ends is finite.
* `finite_posComplex_homology_one` (generic): for a finite discrete `G`-module `M` and any `H ≤ G`,
  `H¹(C⁺(M))` is finite once `H¹_cts(G, M)` is, by the exact sequence
  `H⁰(H, M) → H¹(C⁺(M)) → H¹(G, M)` (`exact_cohomologyToPos_posToCohomology`), `H⁰(H, M)` being the
  invariants of the finite `M`.
* `ellTowM_posC1_finite`: at the levels `towM (ellTowerData …) k`, with `H¹_cts(G_S, ·)` finite by
  `contCohFinite_one` (ADT II 2.13(a) and ADT II 2.9 in degree one).
-/

universe w

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open CategoryTheory

section Generic

/-- PROVED: the middle term of an exact sequence of `ℤ`-modules with finite ends is finite. -/
theorem finite_of_exact_moduleCat {S : ShortComplex (ModuleCat.{0} ℤ)} (hS : S.Exact)
    [Finite S.X₁] [Finite S.X₃] : Finite S.X₂ := by
  have hker := hS.moduleCat_range_eq_ker
  have h1 : Finite (LinearMap.range S.f.hom) :=
    Finite.of_surjective _ (LinearMap.surjective_rangeRestrict S.f.hom)
  have h1' : Finite (LinearMap.ker S.g.hom) := hker ▸ h1
  have h2 : Finite (S.X₂ ⧸ LinearMap.ker S.g.hom) :=
    Finite.of_equiv _ (LinearMap.quotKerEquivRange S.g.hom).toEquiv.symm
  apply Nat.finite_of_card_ne_zero
  rw [Submodule.card_eq_card_quotient_mul_card (LinearMap.ker S.g.hom)]
  exact mul_ne_zero (Nat.card_ne_zero.2 ⟨inferInstance, h1'⟩) (Nat.card_ne_zero.2 ⟨inferInstance, h2⟩)

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- PROVED: **`H¹(C⁺(M))` is finite** for a finite discrete `G`-module `M` with `H¹_cts(G, M)` finite. -/
theorem finite_posComplex_homology_one (M : Type) [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction G M] [ContinuousSMul G M] [Finite M] (H : Subgroup G)
    (h1 : Finite ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj
      (continuousCohomology 1 (TauCeti.ofDiscreteModule ℤ G M)))) :
    Finite ((posComplex (TauCeti.ofDiscreteModule ℤ G M) H).homology ((1 : ℕ) : ℤ)) := by
  have hE := exact_cohomologyToPos_posToCohomology (TauCeti.ofDiscreteModule ℤ G M) H 0
  have hV : Finite ↑(TopRep.res (subgroupInclusion H : H →* G) (TauCeti.ofDiscreteModule ℤ G M)).V :=
    (inferInstance : Finite M)
  have hinv : Finite ↥(TopRep.res (subgroupInclusion H : H →* G)
      (TauCeti.ofDiscreteModule ℤ G M)).ρ.invariants := @Subtype.finite _ hV _
  have h0 : Finite ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj (continuousCohomology 0
      (TopRep.res (subgroupInclusion H : H →* G) (TauCeti.ofDiscreteModule ℤ G M)))) :=
    @Finite.of_equiv _ _ hinv ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).mapIso
      (ContinuousCohomology.zeroIso _)).toLinearEquiv.symm.toEquiv
  exact @finite_of_exact_moduleCat _ hE h0 h1

end Generic

end ZInQ.Manuscript.RC.Even.AppE

namespace ZInQ.Manuscript.RC.Even.AssembledV2

open IsLocalRing NumberField
open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Even.Assembled ZInQ.Contrib.K16LocalCone
  ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.K16KatoModular ZInQ.Contrib.CloudB3RC53
  ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.K16Shapiro ZInQ.Manuscript.RC.Even.ExpStar
  ZInQ.Manuscript.RC.Even.AppE ZInQ.Contrib.GaloisPT CategoryTheory
  ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.MilneII29Printed

attribute [local instance] katoK16EllM_neZero katoK16Ell_isElliptic

attribute [local instance] ZInQ.Manuscript.RC.Even.AppE.TwTensor.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instModule
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instModuleRight
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instDiscreteTopology
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instContinuousSMulRight
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instFinite
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instDistribMulAction
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instSMulCommClass
  ZInQ.Manuscript.RC.Even.AppE.fact_one_lt_two_pow
  ZInQ.Manuscript.RC.Even.AppE.towRTop
  ZInQ.Manuscript.RC.Even.AppE.discreteTopology_towR
  ZInQ.Manuscript.RC.Even.AppE.finite_towR
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instModule
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instDiscreteTopology
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instDistribMulAction
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instSMulCommClass
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instContinuousSMul
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instFinite
  ZInQ.Manuscript.RC.Even.AppE.continuousSMul_towM

variable (ℓ : ℕ) [NeZero ℓ] {N : ℕ}

/-- PROVED: **`H¹(C⁺)` is finite at every level of the `E_ℓ` tower**, from ADT II 2.13(a) and the
printed instance of ADT II 2.9 in degree one (through `contCohFinite_one`); no tower model is used. -/
theorem ellTowM_posC1_finite (fam : BinaryFamily N)
    (hM : MilneEC2Prop81C (Ecurve ℓ) (k16S (ellFamilyM ℓ fam)))
    (W : WeierstrassCurve ℤ) (hW : W.map (Int.castRingHom ℚ) = Ecurve ℓ)
    (hgood : ∀ p : ℕ, p.Prime → p ∉ k16S (ellFamilyM ℓ fam) → padicValRat p (Ecurve ℓ).Δ = 0)
    (hFin : ADTII213aGlobal)
    (hP1 : ∀ (Nm : DiscreteModCat (GS (k16S (ellFamilyM ℓ fam)))) (hNm : IsFiniteTwoPower Nm),
      MilneADTII29Printed (ellFamilyM ℓ fam) ((k16SModuleSheaf (ellFamilyM ℓ fam)).obj Nm)
        (galoisSheafLocallyConstant (ellFamilyM ℓ fam) Nm hNm) Nm
        (k16GenericStalk_nonempty (ellFamilyM ℓ fam) Nm) 1) :
    ∀ k, Finite ((posComplex (TauCeti.ofDiscreteModule ℤ (GS (k16S (ellFamilyM ℓ fam)))
      (towM (ellTowerData ℓ fam (NeZero.ne ℓ) hM W hW hgood) k)) (HrealS (k16S (ellFamilyM ℓ fam)))).homology
        ((1 : ℕ) : ℤ)) :=
  fun k => finite_posComplex_homology_one _ _
    (contCohFinite_one (ellFamilyM ℓ fam) hFin hP1 ⟨k + 1, towM_two_pow_smul _ k⟩)

end ZInQ.Manuscript.RC.Even.AssembledV2
