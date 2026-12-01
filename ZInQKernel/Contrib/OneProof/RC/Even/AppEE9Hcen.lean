import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9HcenZ
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9AtSData
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9HaRealGen
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosElliot
import ZInQKernel.Contrib.OneProof.RC.Even.AppEFamSEqK16S
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9BLam
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9SigmaZero

/-! # E9's central clause at one corank-zero character

`e9HcenAt`: the central clause (hcen) of `ellElliot_of_posModel` for `Mo.posModel _ (Mo.realA hR) (bLam Mo FΛ wK)`, at one
character `x`, from

* the Kato-side witness `(P0, hZ, FE, hFE, he)` (a binder; its fields are those of the clause),
* the transcription `FE = σ_x(FΛ)` (binder `hFEΛ`),
* the lifting property of `wK` against `vZ` (binder `hvZ`; `e9BLamFam_spec` provides it for `e9BLamFam`),
* H4 at the model (binder `hH4`, in the shape of `e9H4_model`).

The proof chooses `t₀ := eT⁻¹(haT₀)` (lane (a)), `eP := σ₀`'s `sigmaE1` after the place-set identification
`e9AtS_data`, `eH := sigmaE2` likewise, `b := eP⁻¹(class bΛ)`, and derives `π b = 2 z` from `coneB_sigmaE1_bLam_eq`
and the six-term transport `e9HcenX` of the Kato `spAdd` class.

Options (measured): `e9HcenAt_core` carries `maxRecDepth 625` (600 fails; the `centralSpec`/`towCentral` defeq, as in
lane (a)'s `haReal`); `e9HcenAt` carries `maxRecDepth 600` (550 fails) and `maxHeartbeats 300000` (250000 fails).
-/

universe w

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open IsLocalRing NumberField
open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Even.Assembled ZInQ.Contrib.K16LocalCone
  ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.K16KatoModular ZInQ.Contrib.CloudB3RC53
  ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.K16Shapiro ZInQ.Manuscript.RC.Even.ExpStar
  ZInQ.Contrib.GaloisPT CategoryTheory ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.MilneII29Printed
  ZInQ.Manuscript.RC.Even.AssembledV2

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

attribute [local instance] katoK16EllM_neZero katoK16Ell_isElliptic katoEllNeZero katoEllFNeZero
attribute [local instance] Nat.fact_prime_two

variable (ℓ : ℕ) [NeZero ℓ] {N : ℕ}

attribute [local instance] ellE_isElliptic_fam

/-- The π-equation from its limit form (generic in the core `P`). -/
theorem e9HcenPiOfLim [HasDerivedCategory.{w} AddCommGrpCat.{0}]
    (hN : EllPinnedN ℓ N) (hN6 : N.primeFactors ⊆ (6 * ℓ).primeFactors)
    (L : CentralNormalization (Ecurve ℓ)) (cE : ℕ) (K : EllKatoUniform ℓ N (NeZero.ne ℓ) hN L cE)
    (fam : BinaryFamily N) (Zl : KatoZetaDataLoc K.W (ellFamilyM ℓ fam) K.Pd) (zl : Zl.ZlocCoord) (e : ℕ)
    (hK5 : ExpStar.K5Shape K.W.N (familyF fam) e (ellNode Zl zl).c (ellNode Zl zl).ds)
    (hP : KatoNorm812c (ellNode Zl zl))
    (x : Fin fam.b → ZMod 2)
    (H : EllSixTermHyp.{w} (h := fam.h x) hN (unusedPrimes fam.support (fam.h x)))
    (hB : ∀ n : ℕ, EtaleGaloisCqBij (ellFamilyM ℓ fam) (etaleGaloisExactE (ellFamilyM ℓ fam))
        (towerCq (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) n) 1)
    (P : ExpStar.EllKatoCore (ellKatoAtLevel ℓ K (ellFamilyM ℓ fam)) fam x
      H.invv H.invR H.h1' H.hloc' H.C H.eM)
    (hZ : (⟨P.Zl, P.zl⟩ : Σ Z' : KatoZetaDataLoc K.W (ellFamilyM ℓ fam) K.Pd, Z'.ZlocCoord) =
      ⟨Zl.withNativeSpTw ellFac, zl⟩)
    (FE : ℤ_[2]) (hFE : (FE : ℚ_[2]) = P.FE0)
    (he : ExpStar.NativeExpStarIdentification P (ExpStar.hMk_ellFamilyM rfl hN6))
    {Mt : Type} [AddCommGroup Mt] [Module ℤ_[2] Mt] (eM' : H.C.M ≃ₗ[ℤ_[2]] Mt) (b : H.C.P) (m' : Mt) (c : ℤ_[2])
    (hb : eM' ((H.C.π b : LinearMap.ker H.C.ρ) : H.C.M) = c • (2 : ℤ_[2]) • m')
    (hX : eM' (spAddCtrlW P (ExpStar.hMk_ellFamilyM rfl hN6) (etaleGaloisExactE (ellFamilyM ℓ fam)) hB P.ctrlyF) = m')
    (hc : FE = c) :
    ((H.C.π b : LinearMap.ker H.C.ρ) : H.C.M) =
      (2 : ℤ_[2]) • (ExpStar.ellKatoConstituentOfCmpV2 P (ExpStar.hMk_ellFamilyM rfl hN6)
        (etaleGaloisExactE (ellFamilyM ℓ fam)) hB
        (ExpStar.hTr_of_native_zero P (ExpStar.hMk_ellFamilyM rfl hN6)
          (etaleGaloisExactE (ellFamilyM ℓ fam)) hB he)
        (norm812c_of_tie hZ hP) (k5Shape_of_tie hZ hK5) FE hFE
        (ExpStar.sixTermHyp_HR1_two_smul H)).z := by
  rw [ExpStar.ellKatoConstituentOfCmpV2_z, map_smul]
  apply eM'.injective
  rw [hb, map_smul, map_smul]
  change _ = (2 : ℤ_[2]) • FE • eM' (spAddCtrlW P (ExpStar.hMk_ellFamilyM rfl hN6)
    (etaleGaloisExactE (ellFamilyM ℓ fam)) hB P.ctrlyF)
  rw [hX, hc, smul_comm]

/-- The six-term transport of the Kato-side `spAdd` class (generic in the core `P`). -/
theorem e9HcenX [HasDerivedCategory.{w} AddCommGrpCat.{0}]
    (hN : EllPinnedN ℓ N) (hN6 : N.primeFactors ⊆ (6 * ℓ).primeFactors)
    (L : CentralNormalization (Ecurve ℓ)) (cE : ℕ) (K : EllKatoUniform ℓ N (NeZero.ne ℓ) hN L cE)
    (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2)
    (H : EllSixTermHyp.{w} (h := fam.h x) hN (unusedPrimes fam.support (fam.h x)))
    (hB : ∀ n : ℕ, EtaleGaloisCqBij (ellFamilyM ℓ fam) (etaleGaloisExactE (ellFamilyM ℓ fam))
        (towerCq (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) n) 1)
    (P : ExpStar.EllKatoCore (ellKatoAtLevel ℓ K (ellFamilyM ℓ fam)) fam x
      H.invv H.invR H.h1' H.hloc' H.C H.eM)
    (hS : ellS N (fam.h x) (unusedPrimes fam.support (fam.h x)) = k16S (ellFamilyM ℓ fam))
    (eM : H.C.M ≃ₗ[ℤ_[2]] ((gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) (H.atS hS).invv
      (H.atS hS).invR).sysH 1 (H.atS hS).h1).L)
    (hS1 : ∀ (M : ℕ) [NeZero M]
        (bridge : (F : Sheaf (katoTowU M).smallEtaleTopology AddCommGrpCat) →
          ↑((katoK16HqU ℚ M 1).obj F) ≃+ F.H 1)
        (hnat : ∀ {F F' : Sheaf (katoTowU M).smallEtaleTopology AddCommGrpCat} (f : F ⟶ F')
          (x : ↑((katoK16HqU ℚ M 1).obj F)),
          (bridge F') ((AddCommGrpCat.Hom.hom ((katoK16HqU ℚ M 1).map f)) x) = (Sheaf.H.map f 1) ((bridge F) x))
        (hMk : k16S M = ellS N (fam.h x) (unusedPrimes fam.support (fam.h x))) (hMk' : k16S M = k16S (ellFamilyM ℓ fam))
        (hMe : MilneEC2Prop81C (ellE ℓ (fam.h x)) (ellS N (fam.h x) (unusedPrimes fam.support (fam.h x))))
        (hMe' : MilneEC2Prop81C (ellE ℓ (fam.h x)) (k16S (ellFamilyM ℓ fam)))
        (W : WeierstrassCurve ℤ) (hW : W.map (Int.castRingHom ℚ) = ellE ℓ (fam.h x))
        (h2e : 2 ∈ ellS N (fam.h x) (unusedPrimes fam.support (fam.h x))) (h2e' : 2 ∈ k16S (ellFamilyM ℓ fam))
        (hge : ∀ p : ℕ, p.Prime → p ∉ ellS N (fam.h x) (unusedPrimes fam.support (fam.h x)) →
          padicValRat p (ellE ℓ (fam.h x)).Δ = 0)
        (hge' : ∀ p : ℕ, p.Prime → p ∉ k16S (ellFamilyM ℓ fam) → padicValRat p (ellE ℓ (fam.h x)).Δ = 0)
        (s : Qb) (hs : s ^ 2 = (((fam.h x : ℤ) : ℚ) : Qb)) (hs0 : s ≠ 0)
        (hE : EtaleGaloisExactE M) (hB : ∀ n, EtaleGaloisCqBij M hE (towerCq (k16S M) (ellE ℓ (fam.h x)) n) 1) (y),
        eM (H.eM.symm (globalCmpOf ℓ (fam.h x) M bridge hnat (ellS N (fam.h x) (unusedPrimes fam.support (fam.h x)))
          hMk hMe W hW h2e hge s hs hs0 hE hB H.invv H.invR H.h1' y)) =
          globalCmpOf ℓ (fam.h x) M bridge hnat (k16S (ellFamilyM ℓ fam)) hMk' hMe' W hW h2e' hge' s hs hs0 hE hB
            (H.atS hS).invv (H.atS hS).invR (H.atS hS).h1 y)
    (hM' : MilneEC2Prop81C (ellE ℓ (fam.h x)) (k16S (ellFamilyM ℓ fam)))
    (hW' : (ecurveTwistZ ℓ (fam.h x)).map (Int.castRingHom ℚ) = ellE ℓ (fam.h x))
    (h2' : 2 ∈ k16S (ellFamilyM ℓ fam))
    (hgood' : ∀ p : ℕ, p.Prime → p ∉ k16S (ellFamilyM ℓ fam) → padicValRat p (ellE ℓ (fam.h x)).Δ = 0)
    (hnat : ∀ {F F' : Sheaf (katoTowU (ellFamilyM ℓ fam)).smallEtaleTopology AddCommGrpCat} (f : F ⟶ F')
      (y : ↑((katoK16HqU ℚ (ellFamilyM ℓ fam) 1).obj F)),
      (katoK16HqU_equiv_sheafH (ellFamilyM ℓ fam) 1 F') ((AddCommGrpCat.Hom.hom ((katoK16HqU ℚ (ellFamilyM ℓ fam) 1).map f)) y) =
        (Sheaf.H.map f 1) ((katoK16HqU_equiv_sheafH (ellFamilyM ℓ fam) 1 F) y)) :
    eM (spAddCtrlW P (ExpStar.hMk_ellFamilyM rfl hN6) (etaleGaloisExactE (ellFamilyM ℓ fam)) hB P.ctrlyF) =
      globalCmpAt ℓ (fam.h x) (ellFamilyM ℓ fam) hM' (ecurveTwistZ ℓ (fam.h x)) hW' h2' hgood'
        (ctrlCharEmb P.D P.s) (ctrlCharEmb_sq P.hs2) (ctrlCharEmb_ne_zero P.hs)
        (katoK16HqU_equiv_sheafH (ellFamilyM ℓ fam) 1) hnat (etaleGaloisExactE (ellFamilyM ℓ fam)) hB
        (H.atS hS).invv (H.atS hS).invR (H.atS hS).h1 P.ctrlyF := by
  rw [← H.eM.symm_apply_apply (spAddCtrlW P (ExpStar.hMk_ellFamilyM rfl hN6) (etaleGaloisExactE (ellFamilyM ℓ fam))
    hB P.ctrlyF), eM_spAddCtrlW]
  exact hS1 (ellFamilyM ℓ fam) (katoK16HqU_equiv_sheafH (ellFamilyM ℓ fam) 1) hnat _ rfl _ hM'
    (ecurveTwistZ ℓ (fam.h x)) hW' _ h2' _ hgood' (ctrlCharEmb P.D P.s) (ctrlCharEmb_sq P.hs2)
    (ctrlCharEmb_ne_zero P.hs) (etaleGaloisExactE (ellFamilyM ℓ fam)) hB P.ctrlyF

-- The `centralSpec`/`towCentral` defeq in the `ha` step is deep: measured, 600 fails and 625 passes.
set_option maxRecDepth 625 in
/-- The central clause from abstract six-term data (core of `e9HcenAt`). -/
theorem e9HcenAt_core [HasDerivedCategory.{w} AddCommGrpCat.{0}]
    (hN : EllPinnedN ℓ N) (hN6 : N.primeFactors ⊆ (6 * ℓ).primeFactors)
    (L : CentralNormalization (Ecurve ℓ)) (cE : ℕ) (K : EllKatoUniform ℓ N (NeZero.ne ℓ) hN L cE)
    (fam : BinaryFamily N) (Zl : KatoZetaDataLoc K.W (ellFamilyM ℓ fam) K.Pd) (zl : Zl.ZlocCoord) (e : ℕ)
    (hK5 : ExpStar.K5Shape K.W.N (familyF fam) e (ellNode Zl zl).c (ellNode Zl zl).ds)
    (hP : KatoNorm812c (ellNode Zl zl))
    (x : Fin fam.b → ZMod 2)
    (H : EllSixTermHyp.{w} (h := fam.h x) hN (unusedPrimes fam.support (fam.h x)))
    (hB : ∀ n : ℕ, EtaleGaloisCqBij (ellFamilyM ℓ fam) (etaleGaloisExactE (ellFamilyM ℓ fam))
        (towerCq (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) n) 1)
    (hM : MilneEC2Prop81C (Ecurve ℓ) (k16S (ellFamilyM ℓ fam)))
    (W : WeierstrassCurve ℤ) (hW : W.map (Int.castRingHom ℚ) = Ecurve ℓ)
    (hgood : ∀ p : ℕ, p.Prime → p ∉ k16S (ellFamilyM ℓ fam) → padicValRat p (Ecurve ℓ).Δ = 0)
    (Mo : TowerModel (ellTowerData ℓ fam (NeZero.ne ℓ) hM W hW hgood))
    (hR : RealX2.RealSplit (ellTowerData ℓ fam (NeZero.ne ℓ) hM W hW hgood))
    (FΛ : Outer.LamGroupRing fam.b) (wK : Mo.kerFamilies)
    (P0 : ExpStar.EllKatoCore (ellKatoAtLevel ℓ K (ellFamilyM ℓ fam)) fam x
      H.invv H.invR H.h1' H.hloc' H.C H.eM)
    (hZ : (⟨P0.Zl, P0.zl⟩ : Σ Z' : KatoZetaDataLoc K.W (ellFamilyM ℓ fam) K.Pd, Z'.ZlocCoord) =
      ⟨Zl.withNativeSpTw ellFac, zl⟩)
    (FE : ℤ_[2]) (hFE : (FE : ℚ_[2]) = P0.FE0)
    (he : ExpStar.NativeExpStarIdentification P0 (ExpStar.hMk_ellFamilyM rfl hN6))
    (hFEΛ : FE = towCentral x FΛ)
    (hM' : MilneEC2Prop81C (ellE ℓ (fam.h x)) (k16S (ellFamilyM ℓ fam)))
    (hW' : (ecurveTwistZ ℓ (fam.h x)).map (Int.castRingHom ℚ) = ellE ℓ (fam.h x))
    (h2' : 2 ∈ k16S (ellFamilyM ℓ fam))
    (hgood' : ∀ p : ℕ, p.Prime → p ∉ k16S (ellFamilyM ℓ fam) → padicValRat p (ellE ℓ (fam.h x)).Δ = 0)
    (hnat : ∀ {F F' : Sheaf (katoTowU (ellFamilyM ℓ fam)).smallEtaleTopology AddCommGrpCat} (f : F ⟶ F')
      (y : ↑((katoK16HqU ℚ (ellFamilyM ℓ fam) 1).obj F)),
      (katoK16HqU_equiv_sheafH (ellFamilyM ℓ fam) 1 F') ((AddCommGrpCat.Hom.hom ((katoK16HqU ℚ (ellFamilyM ℓ fam) 1).map f)) y) =
        (Sheaf.H.map f 1) ((katoK16HqU_equiv_sheafH (ellFamilyM ℓ fam) 1 F) y))
    (hS : ellS N (fam.h x) (unusedPrimes fam.support (fam.h x)) = k16S (ellFamilyM ℓ fam))
    (eT : H.C.Tp ≃ₗ[ℤ_[2]] ((gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) (H.atS hS).invv (H.atS hS).invR).sysHR 0 (finiteCohReal_S (k16S (ellFamilyM ℓ fam)) (H.atS hS).invv (H.atS hS).invR)).L)
    (eP' : H.C.P ≃ₗ[ℤ_[2]] ((gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) (H.atS hS).invv (H.atS hS).invR).sysQ 0 (H.atS hS).h1 (finiteCohReal_S (k16S (ellFamilyM ℓ fam)) (H.atS hS).invv (H.atS hS).invR)).L)
    (eH' : H.C.H2p ≃ₗ[ℤ_[2]] ((gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) (H.atS hS).invv (H.atS hS).invR).sysQ 1 (H.atS hS).h1 (finiteCohReal_S (k16S (ellFamilyM ℓ fam)) (H.atS hS).invv (H.atS hS).invR)).L)
    (eM' : H.C.M ≃ₗ[ℤ_[2]] ((gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) (H.atS hS).invv (H.atS hS).invR).sysH 1 (H.atS hS).h1).L)
    (hA : ∀ t, eP' (H.C.a t) = ((gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) (H.atS hS).invv (H.atS hS).invR).coneAHom 0 (H.atS hS).h1 (finiteCohReal_S (k16S (ellFamilyM ℓ fam)) (H.atS hS).invv (H.atS hS).invR)).lim (eT t))
    (hPi : ∀ b, eM' ((H.C.π b : LinearMap.ker H.C.ρ) : H.C.M) =
      ((gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) (H.atS hS).invv (H.atS hS).invR).coneBHom 0 1 rfl (H.atS hS).h1 (finiteCohReal_S (k16S (ellFamilyM ℓ fam)) (H.atS hS).invv (H.atS hS).invR)).lim (eP' b))
    (hS1 : ∀ (M : ℕ) [NeZero M]
        (bridge : (F : Sheaf (katoTowU M).smallEtaleTopology AddCommGrpCat) →
          ↑((katoK16HqU ℚ M 1).obj F) ≃+ F.H 1)
        (hnat : ∀ {F F' : Sheaf (katoTowU M).smallEtaleTopology AddCommGrpCat} (f : F ⟶ F')
          (x : ↑((katoK16HqU ℚ M 1).obj F)),
          (bridge F') ((AddCommGrpCat.Hom.hom ((katoK16HqU ℚ M 1).map f)) x) = (Sheaf.H.map f 1) ((bridge F) x))
        (hMk : k16S M = ellS N (fam.h x) (unusedPrimes fam.support (fam.h x))) (hMk' : k16S M = k16S (ellFamilyM ℓ fam))
        (hMe : MilneEC2Prop81C (ellE ℓ (fam.h x)) (ellS N (fam.h x) (unusedPrimes fam.support (fam.h x))))
        (hMe' : MilneEC2Prop81C (ellE ℓ (fam.h x)) (k16S (ellFamilyM ℓ fam)))
        (W : WeierstrassCurve ℤ) (hW : W.map (Int.castRingHom ℚ) = ellE ℓ (fam.h x))
        (h2e : 2 ∈ ellS N (fam.h x) (unusedPrimes fam.support (fam.h x))) (h2e' : 2 ∈ k16S (ellFamilyM ℓ fam))
        (hge : ∀ p : ℕ, p.Prime → p ∉ ellS N (fam.h x) (unusedPrimes fam.support (fam.h x)) →
          padicValRat p (ellE ℓ (fam.h x)).Δ = 0)
        (hge' : ∀ p : ℕ, p.Prime → p ∉ k16S (ellFamilyM ℓ fam) → padicValRat p (ellE ℓ (fam.h x)).Δ = 0)
        (s : Qb) (hs : s ^ 2 = (((fam.h x : ℤ) : ℚ) : Qb)) (hs0 : s ≠ 0)
        (hE : EtaleGaloisExactE M) (hB : ∀ n, EtaleGaloisCqBij M hE (towerCq (k16S M) (ellE ℓ (fam.h x)) n) 1) (y),
        eM' (H.eM.symm (globalCmpOf ℓ (fam.h x) M bridge hnat (ellS N (fam.h x) (unusedPrimes fam.support (fam.h x)))
          hMk hMe W hW h2e hge s hs hs0 hE hB H.invv H.invR H.h1' y)) =
          globalCmpOf ℓ (fam.h x) M bridge hnat (k16S (ellFamilyM ℓ fam)) hMk' hMe' W hW h2e' hge' s hs hs0 hE hB
            (H.atS hS).invv (H.atS hS).invR (H.atS hS).h1 y)
    (σ1 : (baseChangeComplex (S := ℤ_[2]) (centralSpec x) (twoTermComplex Mo.DA)).homology 1 ≃ₗ[ℤ_[2]]
      ((gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) (H.atS hS).invv (H.atS hS).invR).sysQ 0 (H.atS hS).h1 (finiteCohReal_S (k16S (ellFamilyM ℓ fam)) (H.atS hS).invv (H.atS hS).invR)).L)
    (σ2 : (baseChangeComplex (S := ℤ_[2]) (centralSpec x) (twoTermComplex Mo.DA)).homology 2 ≃ₗ[ℤ_[2]]
      ((gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) (H.atS hS).invv (H.atS hS).invR).sysQ 1 (H.atS hS).h1 (finiteCohReal_S (k16S (ellFamilyM ℓ fam)) (H.atS hS).invv (H.atS hS).invR)).L)
    (T₀ : ((gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) (H.atS hS).invv (H.atS hS).invR).sysHR 0 (finiteCohReal_S (k16S (ellFamilyM ℓ fam)) (H.atS hS).invv (H.atS hS).invR)).L)
    (hreal : σ1 ((twoTermHomologyOneEquiv _).symm (innerUnitH1 ℤ_[2] (towCentral x) (twoTermComplex Mo.DA) (Mo.realA hR))) = ((gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) (H.atS hS).invv (H.atS hS).invR).coneAHom 0 (H.atS hS).h1 (finiteCohReal_S (k16S (ellFamilyM ℓ fam)) (H.atS hS).invv (H.atS hS).invR)).lim T₀)
    (hsp : ℤ_[2] ∙ T₀ = ⊤)
    (hπ0 : ∀ ht₀ : ℤ_[2] ∙ eT.symm T₀ = ⊤,
      ((gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) (H.atS hS).invv (H.atS hS).invR).coneBHom 0 1 rfl (H.atS hS).h1 (finiteCohReal_S (k16S (ellFamilyM ℓ fam)) (H.atS hS).invv (H.atS hS).invR)).lim (σ1 ((twoTermHomologyOneEquiv _).symm (innerUnitH1 ℤ_[2] (centralSpec x) (twoTermComplex Mo.DA) (bLam Mo FΛ wK)))) =
        centralSpec x FΛ • (2 : ℤ_[2]) • globalCmpAt ℓ (fam.h x) (ellFamilyM ℓ fam) hM' (ecurveTwistZ ℓ (fam.h x)) hW' h2'
          hgood' (ctrlCharEmb P0.D P0.s) (ctrlCharEmb_sq P0.hs2) (ctrlCharEmb_ne_zero P0.hs)
          (katoK16HqU_equiv_sheafH (ellFamilyM ℓ fam) 1) hnat (etaleGaloisExactE (ellFamilyM ℓ fam)) hB
          (H.atS hS).invv (H.atS hS).invR (H.atS hS).h1 (ExpStar.EllKatoCore.ctrlyF ({ P0 with t₀ := eT.symm T₀, ht₀ := ht₀ } : ExpStar.EllKatoCore (ellKatoAtLevel ℓ K (ellFamilyM ℓ fam)) fam x H.invv H.invR H.h1' H.hloc' H.C H.eM))) :
    ∃ P : ExpStar.EllKatoCore (ellKatoAtLevel ℓ K (ellFamilyM ℓ fam)) fam x
        H.invv H.invR H.h1' H.hloc' H.C H.eM,
      ∃ (hZ : (⟨P.Zl, P.zl⟩ : Σ Z' : KatoZetaDataLoc K.W (ellFamilyM ℓ fam) K.Pd, Z'.ZlocCoord) =
          ⟨Zl.withNativeSpTw ellFac, zl⟩)
        (FE : ℤ_[2]) (hFE : (FE : ℚ_[2]) = P.FE0)
        (he : ExpStar.NativeExpStarIdentification P (ExpStar.hMk_ellFamilyM rfl hN6))
        (b : H.C.P),
        (((H.C.π b : ↥(LinearMap.ker H.C.ρ)) : H.C.M) =
          (2 : ℤ_[2]) • (ExpStar.ellKatoConstituentOfCmpV2 P (ExpStar.hMk_ellFamilyM rfl hN6)
            (etaleGaloisExactE (ellFamilyM ℓ fam)) hB
            (ExpStar.hTr_of_native_zero P (ExpStar.hMk_ellFamilyM rfl hN6)
              (etaleGaloisExactE (ellFamilyM ℓ fam)) hB he)
            (norm812c_of_tie hZ hP) (k5Shape_of_tie hZ hK5) FE hFE
            (ExpStar.sixTermHyp_HR1_two_smul H)).z) ∧
        ∃ (eP : H.C.P ≃ₗ[ℤ_[2]] (baseChangeComplex (S := ℤ_[2]) (centralSpec x) (twoTermComplex Mo.DA)).homology 1)
          (_eH : H.C.H2p ≃ₗ[ℤ_[2]] (baseChangeComplex (S := ℤ_[2]) (centralSpec x) (twoTermComplex Mo.DA)).homology 2),
          eP (H.C.a P.t₀) = (twoTermHomologyOneEquiv _).symm
              (innerUnitH1 ℤ_[2] (centralSpec x) (twoTermComplex Mo.DA) (Mo.realA hR)) ∧
            eP b = (twoTermHomologyOneEquiv _).symm
              (innerUnitH1 ℤ_[2] (centralSpec x) (twoTermComplex Mo.DA) (bLam Mo FΛ wK)) := by
  have ht₀ : ℤ_[2] ∙ eT.symm T₀ = ⊤ := by
    have hm := congrArg (Submodule.map eT.symm.toLinearMap) hsp
    rw [Submodule.map_span, Set.image_singleton, Submodule.map_top, LinearEquiv.range] at hm
    exact hm
  refine ⟨({ P0 with t₀ := eT.symm T₀, ht₀ := ht₀ } : ExpStar.EllKatoCore (ellKatoAtLevel ℓ K (ellFamilyM ℓ fam)) fam x H.invv H.invR H.h1' H.hloc' H.C H.eM), hZ, FE, hFE, he, eP'.symm (σ1 ((twoTermHomologyOneEquiv _).symm (innerUnitH1 ℤ_[2] (centralSpec x) (twoTermComplex Mo.DA) (bLam Mo FΛ wK)))), ?_, eP'.trans σ1.symm, eH'.trans σ2.symm, ?_, ?_⟩
  · exact e9HcenPiOfLim ℓ hN hN6 L cE K fam Zl zl e hK5 hP x H hB ({ P0 with t₀ := eT.symm T₀, ht₀ := ht₀ } : ExpStar.EllKatoCore (ellKatoAtLevel ℓ K (ellFamilyM ℓ fam)) fam x H.invv H.invR H.h1' H.hloc' H.C H.eM) hZ FE hFE he eM' _ _ (centralSpec x FΛ)
      ((hPi _).trans ((congrArg _ (eP'.apply_symm_apply _)).trans (hπ0 ht₀)))
      (e9HcenX ℓ hN hN6 L cE K fam x H hB ({ P0 with t₀ := eT.symm T₀, ht₀ := ht₀ } : ExpStar.EllKatoCore (ellKatoAtLevel ℓ K (ellFamilyM ℓ fam)) fam x H.invv H.invR H.h1' H.hloc' H.C H.eM) hS eM' hS1 hM' hW' h2' hgood' hnat) hFEΛ
  · change σ1.symm (eP' (H.C.a (eT.symm T₀))) = _
    rw [hA, LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_eq]
    exact hreal.symm
  · change σ1.symm (eP' (eP'.symm _)) = _
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]

-- Instantiating the core: measured, 250000 heartbeats fail and 300000 pass; recursion depth 550 fails and 600 passes.
set_option maxHeartbeats 300000 in
set_option maxRecDepth 600 in
/-- **E9's central clause at one corank-zero character** (hcen of `ellElliot_of_posModel` for
`Mo.posModel _ (Mo.realA hR) (bLam Mo FΛ w)`), from the Kato-side witness `(P0, hZ, FE, hFE, he)`, the transcription
`FE = σ_x(FΛ)`, the lifting property of `w` against `vZ`, and lane (d)'s H4 at the model (`hH4`). -/
theorem e9HcenAt [HasDerivedCategory.{w} AddCommGrpCat.{0}]
    (hN : EllPinnedN ℓ N) (hN6 : N.primeFactors ⊆ (6 * ℓ).primeFactors)
    (L : CentralNormalization (Ecurve ℓ)) (cE : ℕ) (K : EllKatoUniform ℓ N (NeZero.ne ℓ) hN L cE)
    (fam : BinaryFamily N) (Zl : KatoZetaDataLoc K.W (ellFamilyM ℓ fam) K.Pd) (zl : Zl.ZlocCoord) (e : ℕ)
    (hK5 : ExpStar.K5Shape K.W.N (familyF fam) e (ellNode Zl zl).c (ellNode Zl zl).ds)
    (hP : KatoNorm812c (ellNode Zl zl))
    (x : Fin fam.b → ZMod 2)
    (H : EllSixTermHyp.{w} (h := fam.h x) hN (unusedPrimes fam.support (fam.h x)))
    (hB : ∀ n : ℕ, EtaleGaloisCqBij (ellFamilyM ℓ fam) (etaleGaloisExactE (ellFamilyM ℓ fam))
        (towerCq (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) n) 1)
    (hM : MilneEC2Prop81C (Ecurve ℓ) (k16S (ellFamilyM ℓ fam)))
    (W : WeierstrassCurve ℤ) (hW : W.map (Int.castRingHom ℚ) = Ecurve ℓ)
    (hgood : ∀ p : ℕ, p.Prime → p ∉ k16S (ellFamilyM ℓ fam) → padicValRat p (Ecurve ℓ).Δ = 0)
    (hNSW : NSW8610ii (k16S (ellFamilyM ℓ fam)))
    (Mo : TowerModel (ellTowerData ℓ fam (NeZero.ne ℓ) hM W hW hgood))
    (hR : RealX2.RealSplit (ellTowerData ℓ fam (NeZero.ne ℓ) hM W hW hgood))
    (FΛ : Outer.LamGroupRing fam.b) (wK : Mo.kerFamilies)
    (vZ : ∀ k, (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj (continuousCohomology 1
      (TauCeti.ofDiscreteModule ℤ (GS (k16S (ellFamilyM ℓ fam)))
        (towM (ellTowerData ℓ fam (NeZero.ne ℓ) hM W hW hgood) k))))
    (hvZ : ∀ k, (posToCohomology (TauCeti.ofDiscreteModule ℤ (GS (k16S (ellFamilyM ℓ fam)))
        (towM (ellTowerData ℓ fam (NeZero.ne ℓ) hM W hW hgood) k)) (HrealS (k16S (ellFamilyM ℓ fam))) 1).hom
      (towLevelH1 Mo k ⟨wK.1 k, LinearMap.mem_ker.2 (wK.2.1 k)⟩) = (2 : ℤ) • vZ k)
    (P0 : ExpStar.EllKatoCore (ellKatoAtLevel ℓ K (ellFamilyM ℓ fam)) fam x
      H.invv H.invR H.h1' H.hloc' H.C H.eM)
    (hZ : (⟨P0.Zl, P0.zl⟩ : Σ Z' : KatoZetaDataLoc K.W (ellFamilyM ℓ fam) K.Pd, Z'.ZlocCoord) =
      ⟨Zl.withNativeSpTw ellFac, zl⟩)
    (FE : ℤ_[2]) (hFE : (FE : ℚ_[2]) = P0.FE0)
    (he : ExpStar.NativeExpStarIdentification P0 (ExpStar.hMk_ellFamilyM rfl hN6))
    (hFEΛ : FE = towCentral x FΛ)
    (hM' : MilneEC2Prop81C (ellE ℓ (fam.h x)) (k16S (ellFamilyM ℓ fam)))
    (hW' : (ecurveTwistZ ℓ (fam.h x)).map (Int.castRingHom ℚ) = ellE ℓ (fam.h x))
    (h2' : 2 ∈ k16S (ellFamilyM ℓ fam))
    (hgood' : ∀ p : ℕ, p.Prime → p ∉ k16S (ellFamilyM ℓ fam) → padicValRat p (ellE ℓ (fam.h x)).Δ = 0)
    (hnat : ∀ {F F' : Sheaf (katoTowU (ellFamilyM ℓ fam)).smallEtaleTopology AddCommGrpCat} (f : F ⟶ F')
      (y : ↑((katoK16HqU ℚ (ellFamilyM ℓ fam) 1).obj F)),
      (katoK16HqU_equiv_sheafH (ellFamilyM ℓ fam) 1 F') ((AddCommGrpCat.Hom.hom ((katoK16HqU ℚ (ellFamilyM ℓ fam) 1).map f)) y) =
        (Sheaf.H.map f 1) ((katoK16HqU_equiv_sheafH (ellFamilyM ℓ fam) 1 F) y))
    (hH4 : ∀ P : ExpStar.EllKatoCore (ellKatoAtLevel ℓ K (ellFamilyM ℓ fam)) fam x
        H.invv H.invR H.h1' H.hloc' H.C H.eM,
      (⟨P.Zl, P.zl⟩ : Σ Z' : KatoZetaDataLoc K.W (ellFamilyM ℓ fam) K.Pd, Z'.ZlocCoord) = ⟨Zl.withNativeSpTw ellFac, zl⟩ →
      ∀ k, (sixCqLim (ellFamilyM ℓ fam) (ellE ℓ (fam.h x))
        (H.atS (famS_eq_k16S hN hN6 (NeZero.ne ℓ) fam x)).invv (H.atS (famS_eq_k16S hN hN6 (NeZero.ne ℓ) fam x)).invR
        (H.atS (famS_eq_k16S hN hN6 (NeZero.ne ℓ) fam x)).h1
        (globalCmpAt ℓ (fam.h x) (ellFamilyM ℓ fam) hM' (ecurveTwistZ ℓ (fam.h x)) hW' h2' hgood'
          (ctrlCharEmb P.D P.s) (ctrlCharEmb_sq P.hs2) (ctrlCharEmb_ne_zero P.hs)
          (katoK16HqU_equiv_sheafH (ellFamilyM ℓ fam) 1) hnat (etaleGaloisExactE (ellFamilyM ℓ fam)) hB
          (H.atS (famS_eq_k16S hN hN6 (NeZero.ne ℓ) fam x)).invv (H.atS (famS_eq_k16S hN hN6 (NeZero.ne ℓ) fam x)).invR
          (H.atS (famS_eq_k16S hN hN6 (NeZero.ne ℓ) fam x)).h1 P.ctrlyF)).1 (k + 1) =
      ((e9ExtCont (towMDisc (ellTowerData ℓ fam (NeZero.ne ℓ) hM W hW hgood) k)).symm (vZ k)).comp
        (Abelian.Ext.mk₀ (e9SigmaCoeffCq ℓ fam (NeZero.ne ℓ) hM W hW hgood x (ctrlCharEmb P.D P.s)
          (ctrlCharEmb_sq P.hs2) (ctrlCharEmb_ne_zero P.hs) k)) (add_zero 1)) :
    ∃ P : ExpStar.EllKatoCore (ellKatoAtLevel ℓ K (ellFamilyM ℓ fam)) fam x
        H.invv H.invR H.h1' H.hloc' H.C H.eM,
      ∃ (hZ : (⟨P.Zl, P.zl⟩ : Σ Z' : KatoZetaDataLoc K.W (ellFamilyM ℓ fam) K.Pd, Z'.ZlocCoord) =
          ⟨Zl.withNativeSpTw ellFac, zl⟩)
        (FE : ℤ_[2]) (hFE : (FE : ℚ_[2]) = P.FE0)
        (he : ExpStar.NativeExpStarIdentification P (ExpStar.hMk_ellFamilyM rfl hN6))
        (b : H.C.P),
        (((H.C.π b : ↥(LinearMap.ker H.C.ρ)) : H.C.M) =
          (2 : ℤ_[2]) • (ExpStar.ellKatoConstituentOfCmpV2 P (ExpStar.hMk_ellFamilyM rfl hN6)
            (etaleGaloisExactE (ellFamilyM ℓ fam)) hB
            (ExpStar.hTr_of_native_zero P (ExpStar.hMk_ellFamilyM rfl hN6)
              (etaleGaloisExactE (ellFamilyM ℓ fam)) hB he)
            (norm812c_of_tie hZ hP) (k5Shape_of_tie hZ hK5) FE hFE
            (ExpStar.sixTermHyp_HR1_two_smul H)).z) ∧
        ∃ (eP : H.C.P ≃ₗ[ℤ_[2]] (baseChangeComplex (S := ℤ_[2]) (centralSpec x) (twoTermComplex Mo.DA)).homology 1)
          (_eH : H.C.H2p ≃ₗ[ℤ_[2]] (baseChangeComplex (S := ℤ_[2]) (centralSpec x) (twoTermComplex Mo.DA)).homology 2),
          eP (H.C.a P.t₀) = (twoTermHomologyOneEquiv _).symm
              (innerUnitH1 ℤ_[2] (centralSpec x) (twoTermComplex Mo.DA) (Mo.realA hR)) ∧
            eP b = (twoTermHomologyOneEquiv _).symm
              (innerUnitH1 ℤ_[2] (centralSpec x) (twoTermComplex Mo.DA) (bLam Mo FΛ wK)) := by
  have hS : ellS N (fam.h x) (unusedPrimes fam.support (fam.h x)) = k16S (ellFamilyM ℓ fam) :=
    famS_eq_k16S hN hN6 (NeZero.ne ℓ) fam x
  obtain ⟨eT, eP', eH', eM', hA, hPi, hS1⟩ := H.e9AtS_data hS (H.atS hS).invv (H.atS hS).invR
    (H.atS_invv_heq hS) (H.atS_invR_heq hS) (H.atS hS).h1
  exact e9HcenAt_core ℓ hN hN6 L cE K fam Zl zl e hK5 hP x H hB hM W hW hgood Mo hR FΛ wK P0 hZ FE hFE he hFEΛ
    hM' hW' h2' hgood' hnat hS eT eP' eH' eM' hA hPi hS1
    (sigmaE1 ℓ fam (NeZero.ne ℓ) hM W hW hgood x (ctrlCharEmb P0.D P0.s) (ctrlCharEmb_sq P0.hs2) (ctrlCharEmb_ne_zero P0.hs) Mo hNSW (H.atS hS).invv (H.atS hS).invR (H.atS hS).h1 (finiteCohReal_S (k16S (ellFamilyM ℓ fam)) (H.atS hS).invv (H.atS hS).invR))
    (sigmaE2 ℓ fam (NeZero.ne ℓ) hM W hW hgood x (ctrlCharEmb P0.D P0.s) (ctrlCharEmb_sq P0.hs2) (ctrlCharEmb_ne_zero P0.hs) Mo hNSW (H.atS hS).invv (H.atS hS).invR (H.atS hS).h1 (finiteCohReal_S (k16S (ellFamilyM ℓ fam)) (H.atS hS).invv (H.atS hS).invR))
    (haT₀ ℓ fam (NeZero.ne ℓ) hM W hW hgood x (ctrlCharEmb P0.D P0.s) (ctrlCharEmb_sq P0.hs2) (ctrlCharEmb_ne_zero P0.hs) hR (H.atS hS).invv (H.atS hS).invR (finiteCohReal_S (k16S (ellFamilyM ℓ fam)) (H.atS hS).invv (H.atS hS).invR))
    (haReal ℓ fam (NeZero.ne ℓ) hM W hW hgood x (ctrlCharEmb P0.D P0.s) (ctrlCharEmb_sq P0.hs2) (ctrlCharEmb_ne_zero P0.hs) hR (H.atS hS).invv (H.atS hS).invR Mo hNSW (H.atS hS).h1 (finiteCohReal_S (k16S (ellFamilyM ℓ fam)) (H.atS hS).invv (H.atS hS).invR))
    (haT₀_span ℓ fam (NeZero.ne ℓ) hM W hW hgood x (ctrlCharEmb P0.D P0.s) (ctrlCharEmb_sq P0.hs2) (ctrlCharEmb_ne_zero P0.hs) hR (H.atS hS).invv (H.atS hS).invR (finiteCohReal_S (k16S (ellFamilyM ℓ fam)) (H.atS hS).invv (H.atS hS).invR))
    (fun ht₀ => coneB_sigmaE1_bLam_eq ℓ fam (NeZero.ne ℓ) hM W hW hgood x (ctrlCharEmb P0.D P0.s) (ctrlCharEmb_sq P0.hs2) (ctrlCharEmb_ne_zero P0.hs) Mo hNSW (H.atS hS).invv (H.atS hS).invR (H.atS hS).h1 (finiteCohReal_S (k16S (ellFamilyM ℓ fam)) (H.atS hS).invv (H.atS hS).invR)
      FΛ wK vZ hvZ _ (hH4 ({ P0 with t₀ := eT.symm (haT₀ ℓ fam (NeZero.ne ℓ) hM W hW hgood x (ctrlCharEmb P0.D P0.s) (ctrlCharEmb_sq P0.hs2) (ctrlCharEmb_ne_zero P0.hs) hR (H.atS hS).invv (H.atS hS).invR (finiteCohReal_S (k16S (ellFamilyM ℓ fam)) (H.atS hS).invv (H.atS hS).invR)), ht₀ := ht₀ } : ExpStar.EllKatoCore (ellKatoAtLevel ℓ K (ellFamilyM ℓ fam)) fam x H.invv H.invR H.h1' H.hloc' H.C H.eM) hZ))

end ZInQ.Manuscript.RC.Even.AppE
