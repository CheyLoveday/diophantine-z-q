import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9ExtUniv
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9SigmaCoeff
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9HcenPi
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9Sigma0Asm

/-! # The z-side at σ₀ and the composite coefficient map

* `extContCoh_of_sixCq`: if level `n` of `sixCqLim m` is `(e9ExtCont N').symm v ∘ g` (the shape of lane (d)'s H4), then
  lane (a)'s `extContCohEquiv` of level `n` of `m` is `H¹(g)(v)` (bridge (ii) `e9ExtCont_sixCqExt`, `e9ExtCont_naturality`);
* `towSigmaTwist_comp`: `H¹` of the root-`s` twist after `H¹` of `σ_{x,k}` is `H¹` of lane (d)'s `e9SigmaCoeffCq`.
-/

noncomputable section

open CategoryTheory Limits Abelian ZInQ.Contrib.HochschildSerre ZInQ.Contrib.GaloisPT
  ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.MilneII29Printed ZInQ.Manuscript.RC.Even.ExpStar

namespace ZInQ.Manuscript.RC.Even.AppE

attribute [local instance] sixToCqEquiv_functor_additive sixToCqEquiv_inverse_additive

/-- PROVED: two elements of the limit `lim_n H¹(G_S, A_n)` agreeing, through the chosen `Ext ≃ H_cts`, at every level `≥ 1`
are equal. -/
theorem sysH_ext_of_levels {D : GSData} (T : GSTower D) [CompactSpace D.G] (h1 : D.FiniteCohGS)
    (m₁ m₂ : (T.sysH 1 h1).L)
    (h : ∀ k, extContCohEquiv (T.A (k + 1)) 1 (m₁.1 (k + 1)) = extContCohEquiv (T.A (k + 1)) 1 (m₂.1 (k + 1))) :
    m₁ = m₂ := by
  have hs : ∀ k, m₁.1 (k + 1) = m₂.1 (k + 1) := fun k => (extContCohEquiv (T.A (k + 1)) 1).injective (h k)
  apply Subtype.ext
  funext n
  cases n with
  | zero => rw [← m₁.2 0, ← m₂.2 0, hs 0]
  | succ k => exact hs k

/-- PROVED: **the z-side level formula** from an H4-shaped identity. -/
theorem extContCoh_of_sixCq (M : ℕ) [NeZero M] (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (invv : ∀ v : placesS (k16S M),
      Ext.{0} (trivialZDisc (GvS (k16S M) v)) ((pullbackDisc (φvS (k16S M) v)).obj (μS (k16S M))) 2 →+ Λ₂)
    (invR : Ext.{0} (trivialZDisc (HrealS (k16S M)))
      ((pullbackDisc (subgroupIncl (HrealS (k16S M)))).obj (μS (k16S M))) 2 →+ Λ₂)
    (h1 : (gsDataS (k16S M) invv invR).FiniteCohGS)
    (m : ((gsTowerS (k16S M) E invv invR).sysH 1 h1).L) (n : ℕ) (N' : DiscreteModCat (GS (k16S M)))
    (vK : (continuousCohomology 1 ((discModToTopRep (GS (k16S M))).obj N')).toModuleCat)
    (g : N' ⟶ towerCq (k16S M) E n)
    (hH4 : (sixCqLim M E invv invR h1 m).1 n = ((e9ExtCont N').symm vK).comp (Ext.mk₀ g) (add_zero 1)) :
    extContCohEquiv ((gsTowerS (k16S M) E invv invR).A n) 1 (m.1 n) =
      ContinuousCohomology.map (ContinuousMonoidHom.id (GS (k16S M))) ((discModToTopRep (GS (k16S M))).map g) 1 vK := by
  have h := congrArg (e9ExtCont (towerCq (k16S M) E n)) hH4
  rw [sixCqLim_apply, e9ExtCont_naturality, AddEquiv.apply_symm_apply] at h
  exact (e9ExtCont_sixCqExt (M := M) (towerA (k16S M) E n) (m.1 n)).symm.trans h

section Sigma

open ZInQ.Manuscript.RC.Even ZInQ.Contrib.CloudB3RC53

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

omit [(ellE ℓ (fam.h x)).IsElliptic] in
/-- PROVED: **the composite coefficient map**: `H¹` of the twist after `H¹` of `σ_{x,k}` is `H¹` of `e9SigmaCoeffCq`. -/
theorem towSigmaTwist_comp (k : ℕ)
    (v : (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj (continuousCohomology 1
      (TauCeti.ofDiscreteModule ℤ (GS (k16S (ellFamilyM ℓ fam))) (towM (ellTowerData ℓ fam hℓ hM W hW hgood) k)))) :
    ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map (ContinuousCohomology.map
        (ContinuousMonoidHom.id (GS (k16S (ellFamilyM ℓ fam))))
        (TauCeti.ofDiscreteModuleIso (towTwTwistEquiv ℓ fam hℓ hM W hW hgood x s hs hs0 k)
          (towTwTwistEquiv_smul ℓ fam hℓ hM W hW hgood x s hs hs0 k)).hom 1)).hom
      (((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map (ContinuousCohomology.map
        (ContinuousMonoidHom.id (GS (k16S (ellFamilyM ℓ fam))))
        (posTrCoeffZ (towSigmaCoeff (ellTowerData ℓ fam hℓ hM W hW hgood) x k)
          (towSigmaCoeff_gsmul (ellTowerData ℓ fam hℓ hM W hW hgood) x k)) 1)).hom v) =
      ContinuousCohomology.map (ContinuousMonoidHom.id (GS (k16S (ellFamilyM ℓ fam))))
        ((discModToTopRep (GS (k16S (ellFamilyM ℓ fam)))).map
          (e9SigmaCoeffCq ℓ fam hℓ hM W hW hgood x s hs hs0 k)) 1 v := by
  have hc := TauCeti.ContinuousCohomology.coeffMap_comp
    (posTrCoeffZ (towSigmaCoeff (ellTowerData ℓ fam hℓ hM W hW hgood) x k)
      (towSigmaCoeff_gsmul (ellTowerData ℓ fam hℓ hM W hW hgood) x k))
    (TauCeti.ofDiscreteModuleIso (towTwTwistEquiv ℓ fam hℓ hM W hW hgood x s hs hs0 k)
      (towTwTwistEquiv_smul ℓ fam hℓ hM W hW hgood x s hs hs0 k)).hom 1
  have hv := congrArg (fun φ => (ConcreteCategory.hom φ) v) hc
  refine hv.symm.trans ?_
  rfl

/-- PROVED: **the π = 2z identity in the six-term limit at `F = 1`**: the cone class of `sigmaE1` at `bLam Mo 1 w`
equals `2 · m` for any `m` whose `sixCqLim` levels have lane (d)'s H4 shape against the same `vZ`. -/
theorem coneB_sigmaE1_bLam_one [NeZero (ellFamilyM ℓ fam)] (w : Mo.kerFamilies)
    (vZ : ∀ k, (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj (continuousCohomology 1
      (TauCeti.ofDiscreteModule ℤ (GS (k16S (ellFamilyM ℓ fam))) (towM (ellTowerData ℓ fam hℓ hM W hW hgood) k))))
    (hvZ : ∀ k, (posToCohomology (TauCeti.ofDiscreteModule ℤ (GS (k16S (ellFamilyM ℓ fam)))
        (towM (ellTowerData ℓ fam hℓ hM W hW hgood) k)) (HrealS (k16S (ellFamilyM ℓ fam))) 1).hom
      (towLevelH1 Mo k ⟨w.1 k, LinearMap.mem_ker.2 (w.2.1 k)⟩) = (2 : ℤ) • vZ k)
    (m : ((gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) invv invR).sysH 1 h1).L)
    (hH4 : ∀ k, (sixCqLim (ellFamilyM ℓ fam) (ellE ℓ (fam.h x)) invv invR h1 m).1 (k + 1) =
      ((e9ExtCont (towMDisc (ellTowerData ℓ fam hℓ hM W hW hgood) k)).symm (vZ k)).comp
        (Abelian.Ext.mk₀ (e9SigmaCoeffCq ℓ fam hℓ hM W hW hgood x s hs hs0 k)) (add_zero 1)) :
    ((gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) invv invR).coneBHom 0 1 rfl h1 h3).lim
        (sigmaE1 ℓ fam hℓ hM W hW hgood x s hs hs0 Mo hN invv invR h1 h3
          ((twoTermHomologyOneEquiv _).symm (innerUnitH1 ℤ_[2] (centralSpec x) (twoTermComplex Mo.DA)
            (bLam Mo 1 w)))) =
      (2 : ℤ_[2]) • m := by
  apply sysH_ext_of_levels
  intro k
  have : Fact (1 < 2 ^ (k + 1)) := ⟨Nat.one_lt_two_pow (Nat.succ_ne_zero k)⟩
  rw [coneB_sigmaE1_bLam_level ℓ fam hℓ hM W hW hgood x s hs hs0 Mo hN invv invR h1 h3 1 w k (vZ k) (hvZ k),
    map_one, map_one, ZMod.val_one, one_smul, map_zsmul, towSigmaTwist_comp]
  have hY := extContCoh_of_sixCq (ellFamilyM ℓ fam) (ellE ℓ (fam.h x)) invv invR h1 m (k + 1)
    (towMDisc (ellTowerData ℓ fam hℓ hM W hW hgood) k) (vZ k) (e9SigmaCoeffCq ℓ fam hℓ hM W hW hgood x s hs hs0 k)
    (hH4 k)
  have hz : ∀ v : (gsDataS (k16S (ellFamilyM ℓ fam)) invv invR).H 1
      ((gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) invv invR).A (k + 1)),
      extContCohEquiv ((gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) invv invR).A (k + 1)) 1 ((2 : ℤ) • v) =
        (2 : ℤ) • extContCohEquiv ((gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) invv invR).A (k + 1)) 1 v :=
    fun v => map_zsmul _ 2 v
  refine (congrArg ((2 : ℤ) • ·) hY).symm.trans ((hz _).symm.trans (congrArg _ ?_))
  change _ = @HSMul.hSMul ℤ_[2] _ _ (@instHSMul _ _
      (((gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) invv invR).sysH 1 h1).md (k + 1)).toSMul) 2
      (m.1 (k + 1))
  rw [e9FinSysMdSmul]
  have h2 : (2 : ℤ) • m.1 (k + 1) = (2 : ℕ) • m.1 (k + 1) := by rw [two_zsmul, two_nsmul]
  refine h2.trans ?_
  apply e9NsmulCongrOfPow (((gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) invv invR).sysH 1 h1).hk
    (k + 1) (m.1 (k + 1)))
  rw [ZMod.natCast_zmod_val, map_ofNat]
  rfl

/-- `bLam Mo F w = F • bLam Mo 1 w`. -/
theorem bLam_eq_smul_one (F : Outer.LamGroupRing fam.b) (w : Mo.kerFamilies) :
    bLam Mo F w = F • bLam Mo 1 w := by
  rw [bLam, bLam, one_smul]

omit [(ellE ℓ (fam.h x)).IsElliptic] in
/-- PROVED: the central class of `bLam Mo F w` is `σ_x(F)` times that of `bLam Mo 1 w`. -/
theorem centralClass_bLam (F : Outer.LamGroupRing fam.b) (w : Mo.kerFamilies) :
    (twoTermHomologyOneEquiv _).symm (innerUnitH1 ℤ_[2] (centralSpec x) (twoTermComplex Mo.DA) (bLam Mo F w)) =
      centralSpec x F • (twoTermHomologyOneEquiv _).symm
        (innerUnitH1 ℤ_[2] (centralSpec x) (twoTermComplex Mo.DA) (bLam Mo 1 w)) := by
  rw [bLam_eq_smul_one, LinearMap.map_smulₛₗ, LinearEquiv.map_smul]

/-- PROVED: **the π = 2z identity in the six-term limit**: the cone class of `sigmaE1` at `bLam Mo F w` is
`σ_x(F) · 2 · m` for any `m` whose `sixCqLim` levels have lane (d)'s H4 shape against `vZ`. -/
theorem coneB_sigmaE1_bLam_eq [NeZero (ellFamilyM ℓ fam)] (F : Outer.LamGroupRing fam.b) (w : Mo.kerFamilies)
    (vZ : ∀ k, (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj (continuousCohomology 1
      (TauCeti.ofDiscreteModule ℤ (GS (k16S (ellFamilyM ℓ fam))) (towM (ellTowerData ℓ fam hℓ hM W hW hgood) k))))
    (hvZ : ∀ k, (posToCohomology (TauCeti.ofDiscreteModule ℤ (GS (k16S (ellFamilyM ℓ fam)))
        (towM (ellTowerData ℓ fam hℓ hM W hW hgood) k)) (HrealS (k16S (ellFamilyM ℓ fam))) 1).hom
      (towLevelH1 Mo k ⟨w.1 k, LinearMap.mem_ker.2 (w.2.1 k)⟩) = (2 : ℤ) • vZ k)
    (m : ((gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) invv invR).sysH 1 h1).L)
    (hH4 : ∀ k, (sixCqLim (ellFamilyM ℓ fam) (ellE ℓ (fam.h x)) invv invR h1 m).1 (k + 1) =
      ((e9ExtCont (towMDisc (ellTowerData ℓ fam hℓ hM W hW hgood) k)).symm (vZ k)).comp
        (Abelian.Ext.mk₀ (e9SigmaCoeffCq ℓ fam hℓ hM W hW hgood x s hs hs0 k)) (add_zero 1)) :
    ((gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) invv invR).coneBHom 0 1 rfl h1 h3).lim
        (sigmaE1 ℓ fam hℓ hM W hW hgood x s hs hs0 Mo hN invv invR h1 h3
          ((twoTermHomologyOneEquiv _).symm (innerUnitH1 ℤ_[2] (centralSpec x) (twoTermComplex Mo.DA)
            (bLam Mo F w)))) =
      centralSpec x F • (2 : ℤ_[2]) • m := by
  rw [centralClass_bLam, LinearEquiv.map_smul, LinearMap.map_smul,
    coneB_sigmaE1_bLam_one ℓ fam hℓ hM W hW hgood x s hs hs0 Mo hN invv invR h1 h3 w vZ hvZ m hH4]

end Sigma

end ZInQ.Manuscript.RC.Even.AppE
