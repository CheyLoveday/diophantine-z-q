import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosEllCoef
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosRenorm

/-!
# Appendix E: the positive model of `E_ℓ`

* `TowerModel D`: the output of E5 and E8 for a coefficient tower `D`, bundled. It holds
  - minimal two-term models `g_k : [R_k^{n₁} → R_k^{n₂}] → C⁺_k` at every level, quasi-isomorphisms,
    with residue zero;
  - one matrix `DA` over `Λ[G]` specializing to every level, with the transition compatibility;
  - `n₁ = 2 + n₂`, and a pivot `e₀` whose block is invertible over `𝒪₀[G]`;
  - (edition 2) the transfer compatibility up to homotopy (`compatH`).
* `TowerModel.posModel`, `TowerModel.posNorm`: the positive model `twoTermComplex DA` with given
  degree-one cycles `aΛ`, `bΛ`, and its normalized two-term model (the inputs `Pm`, `Nrm` of the
  ELLIOT assembly).
* `nonempty_ellTowerModel` (PROVED): a tower model exists for the tower of `E_ℓ` (`ellTowerData`),
  from E5 (`exists_tower_twoTerm_models`, with `hresZ` discharged), E8 (`e8_tower`, with `hcoef`
  discharged) and the pivot (`exists_pivot_unit_of_surjective`). `ellTowerModel` is a chosen one.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open CategoryTheory CategoryTheory.Limits ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53
  ZInQ.Contrib.MilneII29Printed

attribute [local instance high] ZInQ.Contrib.GaloisPT.ksDecEq

attribute [local instance] ZInQ.Manuscript.RC.Even.AppE.zmodTwoAlgebra
  ZInQ.Manuscript.RC.Even.AppE.ellT.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.ellT.instModule
  ZInQ.Manuscript.RC.Even.AppE.ellT.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.ellT.instDiscreteTopology
  ZInQ.Manuscript.RC.Even.AppE.ellT.instDistribMulAction
  ZInQ.Manuscript.RC.Even.AppE.ellT.instSMulCommClass
  ZInQ.Manuscript.RC.Even.AppE.ellT.instContinuousSMul
  ZInQ.Manuscript.RC.Even.AppE.ellT.instFinite
  ZInQ.Manuscript.RC.Even.AppE.tensorDistribMulAction

attribute [local instance] tensorTopologicalSpace tensorDiscreteTopology
  tensorSMulCommClass tensorContinuousSMul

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
  ZInQ.Manuscript.RC.Even.AppE.finite_cycLevel
  ZInQ.Manuscript.RC.Even.AppE.finite_towR
  ZInQ.Manuscript.RC.Even.AppE.isLocalRing_towR
  ZInQ.Manuscript.RC.Even.AppE.isLocalHom_towRho
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instModule
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instDiscreteTopology
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instDistribMulAction
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instSMulCommClass
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instContinuousSMul
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instFinite
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.T_free
  ZInQ.Manuscript.RC.Even.AppE.continuousSMul_towM

section Generic

variable {S : Finset ℕ} {nb : ℕ} (D : PosTowerData S nb)

/-- **The output of E5 and E8 for the tower `D`**, bundled. -/
structure TowerModel where
  n₁ : ℕ
  n₂ : ℕ
  DA : Matrix (Fin n₂) (Fin n₁) (Outer.LamGroupRing nb)
  Dk : ∀ k, Matrix (Fin n₂) (Fin n₁) (towR nb k)
  g : ∀ k, twoTermComplex (Dk k) ⟶ posC S (towR nb k) (towM D k)
  quasiIso : ∀ k, QuasiIso (g k)
  residue : ∀ k, (Dk k).map (IsLocalRing.residue (towR nb k)) = 0
  map : ∀ k, DA.map (towLam nb k) = Dk k
  hmap : ∀ k, bcMat (towRho nb k) (Dk (k + 1)) = Dk k
  compat : ∀ k (i : ℤ),
    HomologicalComplex.homologyMap (E5.transfer (towRho nb k) (towBeta D k) (Dk (k + 1))
      (g (k + 1))) i =
    HomologicalComplex.homologyMap
      (E5.matHom (bcMat (towRho nb k) (Dk (k + 1))) (Dk k) 1 1
        (by rw [hmap k, Matrix.mul_one, Matrix.one_mul]) ≫ g k) i
  rank : n₁ = 2 + n₂
  /-- The compatibility up to homotopy (edition 2): it survives non-flat base change. -/
  compatH : ∀ k, Nonempty (Homotopy
    (E5.transfer (towRho nb k) (towBeta D k) (Dk (k + 1)) (g (k + 1)))
    (E5.matHom (bcMat (towRho nb k) (Dk (k + 1))) (Dk k) 1 1
      (by rw [hmap k, Matrix.mul_one, Matrix.one_mul]) ≫ g k))
  e₀ : Fin 2 ⊕ Fin n₂ ≃ Fin n₁
  hpiv : IsUnit (pivotBlock (bcMat (S := Outer.LamTwoGroupRing nb) (Outer.lamGroupToOuter nb) DA) e₀).det

variable {D}

variable {A : Subring (PowerSeries ℚ_[2])} (hΛ : ∀ l : PowerSeries ℤ_[2], Outer.coeLam l ∈ A)

/-- **The positive model of a tower model** with degree-one cycles `aΛ`, `bΛ`. -/
def TowerModel.posModel (Mo : TowerModel D) (aΛ bΛ : ↥(twoTermDbar (twoTermComplex Mo.DA)).ker) :
    EvenPosModel hΛ (Outer.LamGroupRing nb) (Outer.lamGroupToOuter nb) :=
  posModelOfTwoTerm Mo.DA Mo.e₀ Mo.hpiv aΛ bΛ

/-- **Its normalized two-term model.** -/
def TowerModel.posNorm (Mo : TowerModel D) (aΛ bΛ : ↥(twoTermDbar (twoTermComplex Mo.DA)).ker) :
    (Mo.posModel hΛ aΛ bΛ).TwoTermNorm :=
  twoTermNormOfTwoTerm Mo.DA Mo.e₀ Mo.hpiv aΛ bΛ

theorem TowerModel.posModel_P (Mo : TowerModel D)
    (aΛ bΛ : ↥(twoTermDbar (twoTermComplex Mo.DA)).ker) :
    (Mo.posModel hΛ aΛ bΛ).P = twoTermComplex Mo.DA := rfl

end Generic

section Ell

variable (ℓ : ℕ) {N : ℕ} (fam : BinaryFamily N) (hℓ : ℓ ≠ 0)
  [(Ecurve ℓ).IsElliptic] (hM : MilneEC2Prop81C (Ecurve ℓ) (k16S (ellFamilyM ℓ fam)))
  (W : WeierstrassCurve ℤ) (hW : W.map (Int.castRingHom ℚ) = Ecurve ℓ)
  (hgood : ∀ p : ℕ, p.Prime → p ∉ k16S (ellFamilyM ℓ fam) → padicValRat p (Ecurve ℓ).Δ = 0)

/-- **A tower model of `E_ℓ` exists** (PROVED). -/
theorem nonempty_ellTowerModel (hN : NSW8610ii (k16S (ellFamilyM ℓ fam)))
    (hL1 : E7.NSW834 (k16S (ellFamilyM ℓ fam)))
    (hL2 : ∀ n, E7.NSW8311ii (two_mem_ellS ℓ fam hℓ) n)
    (hL3 : ∀ n, E7.NSW8311iii (two_mem_ellS ℓ fam hℓ) n)
    (hWeb : E7.WeberE7 (two_mem_ellS ℓ fam hℓ))
    (h1 : ∀ k, Finite ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj (continuousCohomology 1
      (TauCeti.ofDiscreteModule ℤ (GS (k16S (ellFamilyM ℓ fam)))
        (towM (ellTowerData ℓ fam hℓ hM W hW hgood) k)))))
    (h2 : ∀ k, Finite ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj (continuousCohomology 2
      (TauCeti.ofDiscreteModule ℤ (GS (k16S (ellFamilyM ℓ fam)))
        (towM (ellTowerData ℓ fam hℓ hM W hW hgood) k))))) :
    Nonempty (TowerModel (ellTowerData ℓ fam hℓ hM W hW hgood)) := by
  obtain ⟨n₁, n₂, DA, Dk, g, hg, hres, hDA, hmap, hhtpy, hcompat⟩ :=
    exists_tower_twoTerm_models_htpy (ellTowerData ℓ fam hℓ hM W hW hgood) hN
      (two_mem_ellS ℓ fam hℓ) h1 h2
      (fun k i hi1 hi2 => ellTowerData_hresZ ℓ fam hℓ hM W hW hgood hN k i hi1 hi2)
  obtain ⟨hsurj, hn⟩ := e8_tower (ellTowerData ℓ fam hℓ hM W hW hgood) (two_mem_ellS ℓ fam hℓ) hN
    hL1 hL2 hL3 hWeb DA Dk hDA g hg (ellTower_hcoef ℓ fam hℓ hM W hW hgood)
  obtain ⟨e₀, hpiv⟩ :=
    exists_pivot_unit_of_surjective (toOuter := Outer.lamGroupToOuter fam.b) DA hn hsurj
  exact ⟨⟨n₁, n₂, DA, Dk, g, hg, hres, hDA, hmap, hcompat, hn, hhtpy, e₀, hpiv⟩⟩

end Ell

end ZInQ.Manuscript.RC.Even.AppE

end
