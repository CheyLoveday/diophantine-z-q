import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosTowerGal
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosTowerEllT
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosCoefWire

/-!
# Appendix E: the coefficient tower of `E_ℓ` for a binary family

`ellTowerData ℓ fam …` (a definition, every field PROVED): the tower data of tex 6836–6864 (K1)
for `E = E_ℓ` and the family `fam`, over `S = k16S (ellFamilyM ℓ fam)`:
* `κ_k` from the cyclotomic `ζ_{2^{k+3}}` (`ellKappa`), `ψ` and `χ₀` from the family characters
  (`ellPsi`, `ellChi0`, with `familyChar Qb fam x = χ₀ · (−1)^{x·ψ}`), all factored through `G_S`;
* `T_k = E_ℓ[2^{k+1}](K_S)` (`ellT`), free of rank two, with the doubling transitions (`ellTau`).

`ellTowerData_hresZ` (PROVED): the residual vanishing outside degrees one and two at every level,
from `M_k ⊗ k ≅ T_k ⊗ 𝔽₂ ≅ 𝔽₂²` with trivial action (the rational two-torsion, E7.4), E7.2 at level
zero and NSW (8.6.10)(ii). This is the input `hresZ` of `exists_tower_twoTerm_models`.

`ecurve_isElliptic` (PROVED): `E_ℓ` is elliptic for `ℓ ≠ 0` (`Δ = 2^8 3^2 ℓ^6`).

The inputs of the `T`-side that remain explicit: Milne's 8.1 for `E_ℓ` over `k16S`, an integral
model and good reduction outside `S` (those of `ksTorsEquiv`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open CategoryTheory CategoryTheory.Limits ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53
  ZInQ.Contrib.MilneII29Printed ZInQ.Contrib.EtaleGaloisComparison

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
  ZInQ.Manuscript.RC.Even.AppE.ellTorsionOne.instModule
  ZInQ.Manuscript.RC.Even.AppE.ellTorsionOne.instModuleTow
  ZInQ.Manuscript.RC.Even.AppE.ellTorsionOne.instIsScalarTower
  ZInQ.Manuscript.RC.Even.AppE.isLocalHom_towAug
  ZInQ.Manuscript.RC.Even.AppE.towM_smulCommClass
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

/-- **`E_ℓ` is elliptic** for `ℓ ≠ 0` (PROVED): `Δ = 2^8 · 3^2 · ℓ^6`. -/
theorem ecurve_isElliptic {ℓ : ℕ} (hℓ : ℓ ≠ 0) : (Ecurve ℓ).IsElliptic := by
  refine ⟨?_⟩
  rw [isUnit_iff_ne_zero, Ecurve_eq_E7]
  have hℓ' : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hℓ
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  ring_nf
  exact mul_ne_zero (pow_ne_zero 6 hℓ') (by norm_num)

section Data

variable (ℓ : ℕ) {N : ℕ} (fam : BinaryFamily N) (hℓ : ℓ ≠ 0)

include hℓ in
theorem ellFamilyM_neZero : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩

include hℓ in
/-- `2 ∈ k16S (ellFamilyM ℓ fam)`. -/
theorem two_mem_ellS : 2 ∈ k16S (ellFamilyM ℓ fam) := by
  have := ellFamilyM_neZero ℓ fam hℓ
  exact two_mem_k16S _

variable [(Ecurve ℓ).IsElliptic] (hM : MilneEC2Prop81C (Ecurve ℓ) (k16S (ellFamilyM ℓ fam)))
  (W : WeierstrassCurve ℤ) (hW : W.map (Int.castRingHom ℚ) = Ecurve ℓ)
  (hgood : ∀ p : ℕ, p.Prime → p ∉ k16S (ellFamilyM ℓ fam) → padicValRat p (Ecurve ℓ).Δ = 0)

/-- **The coefficient tower of `E_ℓ` for the family `fam`** (every field PROVED). -/
noncomputable def ellTowerData : PosTowerData (k16S (ellFamilyM ℓ fam)) fam.b where
  κ := ellKappa (two_mem_ellS ℓ fam hℓ)
  κ_cont := ellKappa_continuous (two_mem_ellS ℓ fam hℓ)
  κ_comp := ellKappa_comp (two_mem_ellS ℓ fam hℓ)
  ψ := ellPsi fam (ker_resKS_le_familyChar_k16S fam hℓ)
  ψ_cont := ellPsi_continuous fam (ker_resKS_le_familyChar_k16S fam hℓ)
  χ₀ := ellChi0 fam (ker_resKS_le_familyChar_k16S fam hℓ)
  χ₀_cont := ellChi0_continuous fam (ker_resKS_le_familyChar_k16S fam hℓ)
  T := ellT (k16S (ellFamilyM ℓ fam)) ℓ
  instAddCommGroup := ellT.instAddCommGroup _ ℓ
  instModule := ellT.instModule _ ℓ
  instTopologicalSpace := ellT.instTopologicalSpace _ ℓ
  instDiscreteTopology := ellT.instDiscreteTopology _ ℓ
  instDistribMulAction := ellT.instDistribMulAction _ ℓ
  instSMulCommClass := ellT.instSMulCommClass _ ℓ
  instContinuousSMul := ellT.instContinuousSMul _ ℓ
  instFinite := ellT.instFinite _ ℓ
  T_free := ellT_free _ ℓ hM W hW (two_mem_ellS ℓ fam hℓ) hgood
  T_rank := ellT_rank _ ℓ hM W hW (two_mem_ellS ℓ fam hℓ) hgood
  τ := ellTau _ ℓ
  τ_smul := ellTau_smul _ ℓ
  τ_gsmul := ellTau_gsmul _ ℓ
  τ_surjective := ellTau_surjective _ ℓ hM W hW (two_mem_ellS ℓ fam hℓ) hgood
  τ_ker := ellTau_ker _ ℓ hM W hW (two_mem_ellS ℓ fam hℓ) hgood

/-- **The residual vanishing along the tower of `E_ℓ`** (PROVED): the input `hresZ`. -/
theorem ellTowerData_hresZ (hN : NSW8610ii (k16S (ellFamilyM ℓ fam))) (k : ℕ) (i : ℤ)
    (hi1 : i ≠ 1) (hi2 : i ≠ 2) :
    IsZero ((posC (k16S (ellFamilyM ℓ fam)) (towR fam.b k)
      (TensorProduct (towR fam.b k) (towM (ellTowerData ℓ fam hℓ hM W hW hgood) k)
        (IsLocalRing.ResidueField (towR fam.b k)))).homology i) := by
  refine isZero_homology_posC_of_trivEquiv hN (two_mem_ellS ℓ fam hℓ)
    ((towM_residue_equiv (ellTowerData ℓ fam hℓ hM W hW hgood) k).trans
      (ellT_modTwo_triv _ ℓ hM W hW (two_mem_ellS ℓ fam hℓ) hgood hℓ k)) (fun σ m => ?_) i hi1 hi2
  have h1 := towM_residue_equiv_gsmul (ellTowerData ℓ fam hℓ hM W hW hgood) k σ m
  have h2 := ellT_modTwo_triv_gsmul _ ℓ hM W hW (two_mem_ellS ℓ fam hℓ) hgood hℓ k σ
    (towM_residue_equiv (ellTowerData ℓ fam hℓ hM W hW hgood) k m)
  exact (congrArg (ellT_modTwo_triv _ ℓ hM W hW (two_mem_ellS ℓ fam hℓ) hgood hℓ k) h1).trans h2

end Data

end ZInQ.Manuscript.RC.Even.AppE

end
