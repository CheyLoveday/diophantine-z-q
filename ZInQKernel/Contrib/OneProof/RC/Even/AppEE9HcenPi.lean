import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9PiSix
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9HaReal

/-! # The π-side at σ₀: the six-term cone class of `b` through the chosen `Ext ≃ H_cts`

For a class `cls` of `H¹(P ⊗_{σ₀} ℤ₂)`, level `k+1` of the six-term cone map applied to `sigmaE1 cls`, read through lane
(a)'s `extContCohEquiv`, is `posToCohomology` of the root-`s` twist of component `k` of lane (c)'s S
(`coneB_sigmaE1_level`; checkpoint 4's `levQ_coneB`, `sysQPosEquiv_apply`).
-/

noncomputable section

open CategoryTheory ZInQ.Manuscript.RC.Even ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53
  ZInQ.Contrib.HochschildSerre ZInQ.Contrib.MilneII29Printed

namespace ZInQ.Manuscript.RC.Even.AppE

section Sigma

attribute [local instance] gsDataS_compact gsDataS_t2 gsDataS_td
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instModule
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instDiscreteTopology
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instDistribMulAction
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instSMulCommClass
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instContinuousSMul
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instModule
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instModuleRight
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instDiscreteTopology
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instContinuousSMulRight
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instDistribMulAction
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instSMulCommClass
  ZInQ.Manuscript.RC.Even.AppE.fact_one_lt_two_pow
  ZInQ.Manuscript.RC.Even.AppE.towRTop
  ZInQ.Manuscript.RC.Even.AppE.discreteTopology_towR
  ZInQ.Manuscript.RC.Even.AppE.continuousSMul_towM
  ZInQ.Manuscript.RC.Even.AppE.TowTw.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.TowTw.instModule
  ZInQ.Manuscript.RC.Even.AppE.TowTw.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.TowTw.instDistribMulAction
  towTw_discrete towTw_finite towTw_smulComm towTw_contSMul towTw_contSMulR
  instAddCommGroupDiscModCarrier instTopologicalSpaceDiscModCarrier instDiscreteTopologyDiscModCarrier
  instDistribMulActionDiscModCarrier

variable (ℓ : ℕ) {N : ℕ} (fam : BinaryFamily N) (hℓ : ℓ ≠ 0)
  [(Ecurve ℓ).IsElliptic] (hM : MilneEC2Prop81C (Ecurve ℓ) (k16S (ellFamilyM ℓ fam)))
  (W : WeierstrassCurve ℤ) (hW : W.map (Int.castRingHom ℚ) = Ecurve ℓ)
  (hgood : ∀ p : ℕ, p.Prime → p ∉ k16S (ellFamilyM ℓ fam) → padicValRat p (Ecurve ℓ).Δ = 0)
  (x : Fin fam.b → ZMod 2) (s : Qbar) (hs : s ^ 2 = (((fam.h x : ℤ) : ℚ) : Qbar)) (hs0 : s ≠ 0)
  (Mo : TowerModel (ellTowerData ℓ fam hℓ hM W hW hgood)) (hN : NSW8610ii (k16S (ellFamilyM ℓ fam)))
  (invv : ∀ v : placesS (k16S (ellFamilyM ℓ fam)),
    CategoryTheory.Abelian.Ext.{0} (trivialZDisc (GvS (k16S (ellFamilyM ℓ fam)) v))
      ((pullbackDisc (φvS (k16S (ellFamilyM ℓ fam)) v)).obj (μS (k16S (ellFamilyM ℓ fam)))) 2 →+ Λ₂)
  (invR : CategoryTheory.Abelian.Ext.{0} (trivialZDisc (HrealS (k16S (ellFamilyM ℓ fam))))
    ((pullbackDisc (subgroupIncl (HrealS (k16S (ellFamilyM ℓ fam))))).obj (μS (k16S (ellFamilyM ℓ fam)))) 2 →+ Λ₂)
  [(ellE ℓ (fam.h x)).IsElliptic]
  (h1 : (gsDataS (k16S (ellFamilyM ℓ fam)) invv invR).FiniteCohGS)
  (h3 : (gsDataS (k16S (ellFamilyM ℓ fam)) invv invR).FiniteCohReal)

theorem e9ExtContCoh_levH {D : GSData} (T : GSTower D) [CompactSpace D.G] (n : ℕ) (ξ : D.H 1 (T.A n)) :
    extContCohEquiv (T.A n) 1 ξ = (cochainsZHomologyIso ((discModToTopRep D.G).obj (T.A n)) 1).hom (levH T 1 n ξ) := by
  simp [levH, extContNatA]

/-- PROVED: **level `k+1` of the cone class of `sigmaE1 cls`**. -/
theorem coneB_sigmaE1_level
    (cls : (baseChangeComplex (centralSpec x) (twoTermComplex Mo.DA)).homology 1) (k : ℕ) :
    extContCohEquiv ((gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) invv invR).A (k + 1)) 1
      ((((gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) invv invR).coneBHom 0 1 rfl h1 h3).lim
        (sigmaE1 ℓ fam hℓ hM W hW hgood x s hs hs0 Mo hN invv invR h1 h3 cls)).1 (k + 1)) =
      (posToCohomology ((discModToTopRep (GS (k16S (ellFamilyM ℓ fam)))).obj
        (towerA (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) (k + 1))) (HrealS (k16S (ellFamilyM ℓ fam))) 1).hom
        ((towTwPosHomologyIso ℓ fam hℓ hM W hW hgood x s hs hs0 k ((1 : ℕ) : ℤ)).hom
          ((towSigmaLimH1 (ellTowerData ℓ fam hℓ hM W hW hgood) Mo x hN (two_mem_ellS ℓ fam hℓ) cls).1 k)) := by
  refine (e9ExtContCoh_levH (gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) invv invR) (k + 1) _).trans ?_
  have hq := levQ_coneB (gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) invv invR) 0 (k + 1)
    ((sigmaE1 ℓ fam hℓ hM W hW hgood x s hs hs0 Mo hN invv invR h1 h3 cls).1 (k + 1))
  have hs1 := sysQPosEquiv_apply (gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) invv invR)
    (extContNatA _) 0 h1 h3 (sigmaE1 ℓ fam hℓ hM W hW hgood x s hs hs0 Mo hN invv invR h1 h3 cls) (k + 1)
  have hs2 : sysQPosEquiv (gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) invv invR) (extContNatA _) 0 h1 h3
      (sigmaE1 ℓ fam hℓ hM W hW hgood x s hs hs0 Mo hN invv invR h1 h3 cls) =
      sigmaAdd1 ℓ fam hℓ hM W hW hgood x s hs hs0 Mo hN invv invR h1 h3 cls :=
    haSigmaE1_pos ℓ fam hℓ hM W hW hgood x s hs hs0 invv invR Mo hN h1 h3 cls
  rw [hs2] at hs1
  change (cochainsZHomologyIso _ 1).hom (levH _ 1 (k + 1) ((gsDataS (k16S (ellFamilyM ℓ fam)) invv invR).coneB
    ((gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) invv invR).A (k + 1)) 0 1 rfl
      ((sigmaE1 ℓ fam hℓ hM W hW hgood x s hs hs0 Mo hN invv invR h1 h3 cls).1 (k + 1)))) = _
  rw [hq, ← hs1]
  rfl

-- The `centralSpec`/`towCentral` defeq of the class argument is deep: measured, 625 fails and 650 passes.
set_option maxRecDepth 650 in
/-- PROVED: **level `k+1` of the cone class of `b` at `bΛ = bLam Mo F w`**, through `posToCohomology`: the twist of
`(σ_x F mod 2^{k+1}) · 2 · H¹(σ_{x,k})(v_k)`, given the lifting property of `w` against `v`. -/
theorem coneB_sigmaE1_bLam_level (F : Outer.LamGroupRing fam.b) (w : Mo.kerFamilies) (k : ℕ)
    (v : (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj (continuousCohomology 1
      (TauCeti.ofDiscreteModule ℤ (GS (k16S (ellFamilyM ℓ fam))) (towM (ellTowerData ℓ fam hℓ hM W hW hgood) k))))
    (hv : (posToCohomology (TauCeti.ofDiscreteModule ℤ (GS (k16S (ellFamilyM ℓ fam)))
        (towM (ellTowerData ℓ fam hℓ hM W hW hgood) k)) (HrealS (k16S (ellFamilyM ℓ fam))) 1).hom
      (towLevelH1 Mo k ⟨w.1 k, LinearMap.mem_ker.2 (w.2.1 k)⟩) = (2 : ℤ) • v) :
    extContCohEquiv ((gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) invv invR).A (k + 1)) 1
      ((((gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) invv invR).coneBHom 0 1 rfl h1 h3).lim
        (sigmaE1 ℓ fam hℓ hM W hW hgood x s hs hs0 Mo hN invv invR h1 h3
          ((twoTermHomologyOneEquiv _).symm (innerUnitH1 ℤ_[2] (centralSpec x) (twoTermComplex Mo.DA)
            (bLam Mo F w))))).1 (k + 1)) =
      ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map (ContinuousCohomology.map
        (ContinuousMonoidHom.id (GS (k16S (ellFamilyM ℓ fam))))
        (TauCeti.ofDiscreteModuleIso (towTwTwistEquiv ℓ fam hℓ hM W hW hgood x s hs hs0 k)
          (towTwTwistEquiv_smul ℓ fam hℓ hM W hW hgood x s hs hs0 k)).hom 1)).hom
        ((PadicInt.toZModPow (k + 1) (towCentral x F)).val • (2 : ℤ) •
          ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map (ContinuousCohomology.map
            (ContinuousMonoidHom.id (GS (k16S (ellFamilyM ℓ fam))))
            (posTrCoeffZ (towSigmaCoeff (ellTowerData ℓ fam hℓ hM W hW hgood) x k)
              (towSigmaCoeff_gsmul (ellTowerData ℓ fam hℓ hM W hW hgood) x k)) 1)).hom v) := by
  rw [coneB_sigmaE1_level, posToCohomology_towTwPosHomologyIso]
  congr 1
  exact posToCohomology_towSigma_bLam (ellTowerData ℓ fam hℓ hM W hW hgood) Mo x hN (two_mem_ellS ℓ fam hℓ) F w k v hv

end Sigma

end ZInQ.Manuscript.RC.Even.AppE
