import ZInQKernel.Contrib.OneProof.RC.Even.ExpStarHiFinal
import ZInQKernel.Contrib.OneProof.RC.Even.ExpStarS4Line
import ZInQKernel.Contrib.OneProof.K16KatoExpStarTwistLink

/-! # `hi` at a constituent, with only headline-level inputs

`ell_nativeTwistLinkLat` is the headline's `NativeTwistLinkLat P hMk` at every constituent `P` from the leaves
(Tate–Sen, L-C for `E′` and `E^h`, L-C and L-D for `E¹`, the family `hK`, `hP352`) and the pin conjunct with the
**canonical** coordinate `ellCoord1 K`. It instantiates PK-F ed10b's `ctrl_nativeTwistLinkLat` with the PK-D1 lane's
piece-4 line (`ExpStarS4Line`: `ctrlY0`, `ctrlBU`, `coe_ctrlBU`, `ctrl_hproj`) and lane (b)'s `hx` bridge
(`katoCod_hx_of_twistLink_int`):

* `isModuleTopology_ellTateGT`: the Tate-module topology of `T₂E′` (over `ℚ̄ = AlgebraicClosure ℚ`) is the `ℤ₂`-module
  topology (transport of `isModuleTopology_T2E` along the homeomorphism `tateBridge`). With the twisted action
  (`DistribMulAction.compHom`) and `katoLT_continuousSMul`, the instance binders of ed10b are discharged.
* `ctrl_f₀_ne_zero`: `f₀ ≠ 0` at every constituent (`hper`, `heB`, `hcompat`, `Ω^±_L > 0`).
* `ellCoord1 K`: the canonical coordinate `ctrlCoord1 (ctrlY0 K)` when `f₀ ≠ 0` (always, once a constituent exists) and
  a fixed nonzero coordinate otherwise; `ker_ellCoord1` holds unconditionally, so the pin conjunct needs no `f₀` binder.
* `ctrl_hx`: `katoExpStarF_chi`'s hypothesis at Kato's class, from `P.hT` (lane (b)'s bridge, value at the native
  node; `katoCod` reads only `Z.L`), the identification `cycQuadChar = ψ_N` (`ctrl_cycSigma_s`) and C2's
  `katoH1locNatLCont_one_tmul`. -/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.AppE ZInQ.Contrib.K16CoeffSheaf
  ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.MilneII29Printed WeierstrassCurve ZInQ.Contrib.PAdicHodge
open ZInQ.Contrib.G9.PkgI4 (GQp BdR bdrAct)
open scoped TensorProduct

attribute [local instance] decEqQ2bar hasExt_gp2 hasExt_galQ2 FinSys.md

attribute [local instance] v2Top v2_isModuleTopology v2_continuousSMul v2_isTopologicalAddGroup katoRVTop
  katoRV_isModuleTopology katoRV_isTopologicalAddGroup

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ KatoNewformRep.tower

attribute [local instance] katoShapT_free katoShapT_finite katoShapTTop katoShapT_isModuleTopology katoShapAction
  katoShapT_continuousSMul free_ellTate finite_ellTate isModuleTopology_T2E

section Tate

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

/-- `tateBridge⁻¹ : T₂(E) ≃ T₂E′ over AlgebraicClosure ℚ`, a homeomorphism (`continuous_tateBridge(_symm)`). -/
def tateBridgeCL : T2Carrier E ≃L[ℤ_[2]] ellTate E katoGTOmega where
  toLinearEquiv := (tateBridge E).symm
  continuous_toFun := continuous_tateBridge_symm E
  continuous_invFun := continuous_tateBridge E

/-- **The Tate-module topology of `T₂E` over `AlgebraicClosure ℚ` is the `ℤ₂`-module topology.** -/
theorem isModuleTopology_ellTateGT : IsModuleTopology ℤ_[2] (ellTate E katoGTOmega) :=
  IsModuleTopology.iso (tateBridgeCL E)

end Tate

section Coord1U

variable {ℓ N : ℕ} {hℓ : ℓ ≠ 0} {hNp : EllPinnedN ℓ N} [(Ecurve ℓ).IsElliptic]
  {L : CentralNormalization (Ecurve ℓ)} {cE : ℕ} [(ellE ℓ 1).IsElliptic]

omit [(Ecurve ℓ).IsElliptic] in
/-- `Fil⁰ D_dR(V₂(E¹))` has a nonzero vector (it is a line). -/
theorem exists_ne_zero_Fil0 (hC1 : V2DeRhamLeaf (ellE ℓ 1)) (hD1 : V2HodgeTateLeaf (ellE ℓ 1)) :
    ∃ f : Fil (V2E (ellE ℓ 1)) 0, f ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have : Subsingleton (Fil (V2E (ellE ℓ 1)) 0) := ⟨fun a b => (hcon a).trans (hcon b).symm⟩
  have h1 := (finrank_Fil0_V2E (ellE ℓ 1) hC1 hD1).2
  rw [Module.finrank_zero_of_subsingleton] at h1
  exact absurd h1 (by norm_num)

open Classical in
/-- **The canonical `coord₁` of `K`**: `ctrlCoord1 (ctrlY0 K)` (value `1` at `f₀′ = fil0OfMeeting (ctrlY0 K)`) when
Kato's newform class `f₀` is nonzero, a fixed nonzero coordinate otherwise. -/
def ellCoord1 (K : EllKatoUniform ℓ N hℓ hNp L cE) (hC1 : V2DeRhamLeaf (ellE ℓ 1))
    (hD1 : V2HodgeTateLeaf (ellE ℓ 1)) : Fil (V2E (ellE ℓ 1)) 0 →ₗ[ℚ_[2]] ℚ_[2] :=
  if hf : K.PdDR.f₀ = 0 then
    coordOfFil0 (exists_ne_zero_Fil0 hC1 hD1).choose (exists_ne_zero_Fil0 hC1 hD1).choose_spec
      (finrank_Fil0_V2E (ellE ℓ 1) hC1 hD1).2
  else ctrlCoord1 (ctrlY0 K) (ctrlY0_ne_zero K hf) hC1 hD1

theorem ellCoord1_eq (K : EllKatoUniform ℓ N hℓ hNp L cE) (hC1 : V2DeRhamLeaf (ellE ℓ 1))
    (hD1 : V2HodgeTateLeaf (ellE ℓ 1)) (hf : K.PdDR.f₀ ≠ 0) :
    ellCoord1 K hC1 hD1 = ctrlCoord1 (ctrlY0 K) (ctrlY0_ne_zero K hf) hC1 hD1 := by
  unfold ellCoord1
  exact dite_eq_right_of_eq_false (eq_false hf)

theorem ker_ellCoord1 (K : EllKatoUniform ℓ N hℓ hNp L cE) (hC1 : V2DeRhamLeaf (ellE ℓ 1))
    (hD1 : V2HodgeTateLeaf (ellE ℓ 1)) : LinearMap.ker (ellCoord1 K hC1 hD1) = ⊥ := by
  unfold ellCoord1
  split_ifs with hf
  · exact ker_coordOfFil0 _ _ _
  · exact ker_ctrlCoord1 _ _ _ _

end Coord1U

section Control

variable {ℓ N : ℕ} {hℓ : ℓ ≠ 0} {hNp : EllPinnedN ℓ N} [(Ecurve ℓ).IsElliptic]
  {L : CentralNormalization (Ecurve ℓ)} {cE : ℕ}
  {K : EllKatoUniform ℓ N hℓ hNp L cE} {fam : BinaryFamily N} {x : Fin fam.b → ZMod 2}
  [(ellE ℓ (fam.h x)).IsElliptic]
  {invv : ∀ v : placesS (famS N fam x),
    Ext.{0} (trivialZDisc (GvS _ v)) ((pullbackDisc (φvS _ v)).obj (μS _)) 2 →+ Λ₂}
  {invR : Ext.{0} (trivialZDisc (HrealS (famS N fam x)))
    ((pullbackDisc (subgroupIncl (HrealS _))).obj (μS _)) 2 →+ Λ₂}
  {h1 : (gsDataS (famS N fam x) invv invR).FiniteCohGS}
  {hloc : (gsDataS (famS N fam x) invv invR).FiniteCohLocal}
  {C : CentralLengthGalois}
  {eM : C.M ≃ₗ[ℤ_[2]] ((gsTowerS (famS N fam x) (ellE ℓ (fam.h x)) invv invR).sysH 1 h1).L}

/-- **Kato's newform class is nonzero at every constituent**: otherwise `hper` gives `Ω^± • (1 ⊗ e_B^±) = 0`, while
`Ω^± = r^± Ω^±_L` (`hcompat`) is nonzero and `e_B^± ≠ 0` (`heB`). -/
theorem ctrl_f₀_ne_zero (P : EllKatoCore K fam x invv invR h1 hloc C eM) : K.PdDR.f₀ ≠ 0 := by
  intro h0
  obtain ⟨hr, hΩeq⟩ := P.hcompat
  have hΩ : (P.Zl.toZetaDataWith P.zl).Ωper (decide (0 < fam.h x)) ≠ 0 := by
    rw [hΩeq]
    by_cases h : 0 < fam.h x
    · simp only [h, ↓reduceIte] at hr ⊢
      exact mul_ne_zero (mul_ne_zero (Rat.cast_ne_zero.2 hr) (Complex.ofReal_ne_zero.2 L.Ωp_pos.ne')) one_ne_zero
    · simp only [h, ↓reduceIte] at hr ⊢
      exact mul_ne_zero (mul_ne_zero (Rat.cast_ne_zero.2 hr) (Complex.ofReal_ne_zero.2 L.Ωm_pos.ne'))
        Complex.I_ne_zero
  have hper := P.hper
  rw [show (P.Zl.toZetaDataWith P.zl).f₀ = 0 from h0, map_zero, map_zero] at hper
  have e := congrArg (fun y => ((P.Zl.toZetaDataWith P.zl).Ωper (decide (0 < fam.h x)))⁻¹ • y) hper
  simp only [smul_zero, smul_smul, inv_mul_cancel₀ hΩ, one_smul] at e
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℚ (P.Zl.toZetaDataWith P.zl).VB,
      φ ((P.Zl.toZetaDataWith P.zl).eB (decide (0 < fam.h x))) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact P.heB ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 hcon)
  have e2 := congrArg (fun y => TensorProduct.rid ℚ ℂ (LinearMap.lTensor ℂ φ y)) e
  simp only [map_zero, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, Rat.smul_one_eq_cast] at e2
  exact hφ (Rat.cast_eq_zero.1 e2.symm)

-- `maxRecDepth 672`: `hw` identifies the bridge's domain map at `Z₀.L` with Kato's class at the constituent's
-- `P.Z.L` (the same lattice by unfolding `toZetaDataWith`, `katoNodeOf` and `withExpStar` inside the `katoNATA` levels of
-- `ctrlX P`). Measured singly on this lemma: the default and 656 fail, 672 passes.
set_option maxRecDepth 672 in
/-- **The two spellings of Kato's class meet**: lane (b)'s bridge form of `katoExpStarF_chi`'s hypothesis, at the
level-`0` limit `z = 1 ⊗ ctrlX P`, is the hypothesis of `ctrl_hproj` (`katoNativeBridge_dom`, C2's
`katoH1locNatLCont_one_tmul`; the codomain map and the representation agree definitionally). -/
theorem ctrl_hx_of_bridge (P : EllKatoCore K fam x invv invR h1 hloc C eM) (hTS : TateSenH1)
    (hLCE : V2DeRhamLeaf (Ecurve ℓ)) (hKm : KatoFormulaInput (logChi 2 ⊥) (katoRVV (ctrlRhoN P)))
    (z : katoH1locNatL P.Zl₀.L (Nat.toPNat' (4 * ((ctrlD P : ℕ+) : ℕ))))
    (hz : z = (1 : ℚ_[2]) ⊗ₜ[ℤ_[2]] ctrlX P)
    (h0 : ∑ a : (ZMod (4 * ((ctrlD P : ℕ+) : ℕ)))ˣ,
        (((ctrlPsiN P (katoUnitsCast (4 * ((ctrlD P : ℕ+) : ℕ)) a) : ℤˣ) : ℤ) : ℚ_[2]) •
          katoCycAct K.PdDR.Sf (4 * ((ctrlD P : ℕ+) : ℕ)) a
            ((katoNativeBridge K.PdDR P.Zl₀ hTS hLCE).cod (4 * ((ctrlD P : ℕ+) : ℕ))
              (expStar ((katoNativeBridge K.PdDR P.Zl₀ hTS hLCE).Vm (4 * ((ctrlD P : ℕ+) : ℕ)))
                ((katoNativeBridge K.PdDR P.Zl₀ hTS hLCE).hK (4 * ((ctrlD P : ℕ+) : ℕ)))
                ((katoNativeBridge K.PdDR P.Zl₀ hTS hLCE).dom (4 * ((ctrlD P : ℕ+) : ℕ)) z))) =
      P.κ • ((1 : ℚ_[2]) ⊗ₜ[ℚ] (K.PdDR.f₀ ⊗ₜ[ℚ] (P.s : CyclotomicField (4 * ((ctrlD P : ℕ+) : ℕ)) ℚ)))) :
    ∑ a : (ZMod (4 * ((ctrlD P : ℕ+) : ℕ)))ˣ,
        (((ctrlPsiN P (katoUnitsCast (4 * ((ctrlD P : ℕ+) : ℕ)) a) : ℤˣ) : ℤ) : ℚ_[2]) •
          katoCycAct K.PdDR.Sf (4 * ((ctrlD P : ℕ+) : ℕ)) a
            (katoCod K.PdDR P.Zl (4 * ((ctrlD P : ℕ+) : ℕ))
              (katoArtinBasisDatum (4 * ((ctrlD P : ℕ+) : ℕ)))
              (expStar (katoRVV (ctrlRhoN P)) hKm (katoRRat (ctrlRhoN P)
                (katoRPhi (ctrlRhoN P) (ctrlHcN P) (fun _ _ => rfl) (ctrlX P))))) =
      P.κ • ((1 : ℚ_[2]) ⊗ₜ[ℚ] (K.PdDR.f₀ ⊗ₜ[ℚ]
        (P.s : CyclotomicField (4 * ((ctrlD P : ℕ+) : ℕ)) ℚ))) := by
  subst hz
  have hw : (katoNativeBridge K.PdDR P.Zl₀ hTS hLCE).dom (4 * ((ctrlD P : ℕ+) : ℕ))
      ((1 : ℚ_[2]) ⊗ₜ[ℤ_[2]] ctrlX P) =
      katoRRat (ctrlRhoN P) (katoRPhi (ctrlRhoN P) (ctrlHcN P) (fun _ _ => rfl) (ctrlX P)) :=
    katoH1locNatLCont_one_tmul P.Z.L (ctrlDN P) (ctrlX P)
  have hpt : katoCod K.PdDR P.Zl (4 * ((ctrlD P : ℕ+) : ℕ)) (katoArtinBasisDatum (4 * ((ctrlD P : ℕ+) : ℕ)))
        (expStar (katoRVV (ctrlRhoN P)) hKm (katoRRat (ctrlRhoN P)
          (katoRPhi (ctrlRhoN P) (ctrlHcN P) (fun _ _ => rfl) (ctrlX P)))) =
      (katoNativeBridge K.PdDR P.Zl₀ hTS hLCE).cod (4 * ((ctrlD P : ℕ+) : ℕ))
        (expStar ((katoNativeBridge K.PdDR P.Zl₀ hTS hLCE).Vm (4 * ((ctrlD P : ℕ+) : ℕ)))
          ((katoNativeBridge K.PdDR P.Zl₀ hTS hLCE).hK (4 * ((ctrlD P : ℕ+) : ℕ)))
          ((katoNativeBridge K.PdDR P.Zl₀ hTS hLCE).dom (4 * ((ctrlD P : ℕ+) : ℕ))
            ((1 : ℚ_[2]) ⊗ₜ[ℤ_[2]] ctrlX P))) :=
    (congrArg (fun w => katoCod K.PdDR P.Zl (4 * ((ctrlD P : ℕ+) : ℕ))
      (katoArtinBasisDatum (4 * ((ctrlD P : ℕ+) : ℕ))) (expStar (katoRVV (ctrlRhoN P)) hKm w)) hw.symm).trans rfl
  exact (Finset.sum_congr rfl fun a _ => congrArg (fun y =>
    (((ctrlPsiN P (katoUnitsCast (4 * ((ctrlD P : ℕ+) : ℕ)) a) : ℤˣ) : ℤ) : ℚ_[2]) •
      katoCycAct K.PdDR.Sf (4 * ((ctrlD P : ℕ+) : ℕ)) a y) hpt).trans h0

/-- **`katoExpStarF_chi`'s hypothesis at Kato's class** (from `P.hT` and the leaves): lane (b)'s
`katoCod_hx_of_twistLink_int` with `c a = ψ_N(a)` (`cycQuadChar = ψ_N` by `ctrl_cycSigma_s`, `P.s ≠ 0`). -/
theorem ctrl_hx (P : EllKatoCore K fam x invv invR h1 hloc C eM) (hTS : TateSenH1)
    (hLCE : V2DeRhamLeaf (Ecurve ℓ)) (hKm : KatoFormulaInput (logChi 2 ⊥) (katoRVV (ctrlRhoN P))) :
    ∑ a : (ZMod (4 * ((ctrlD P : ℕ+) : ℕ)))ˣ,
        (((ctrlPsiN P (katoUnitsCast (4 * ((ctrlD P : ℕ+) : ℕ)) a) : ℤˣ) : ℤ) : ℚ_[2]) •
          katoCycAct K.PdDR.Sf (4 * ((ctrlD P : ℕ+) : ℕ)) a
            (katoCod K.PdDR P.Zl (4 * ((ctrlD P : ℕ+) : ℕ))
              (katoArtinBasisDatum (4 * ((ctrlD P : ℕ+) : ℕ)))
              (expStar (katoRVV (ctrlRhoN P)) hKm (katoRRat (ctrlRhoN P)
                (katoRPhi (ctrlRhoN P) (ctrlHcN P) (fun _ _ => rfl) (ctrlX P))))) =
      P.κ • ((1 : ℚ_[2]) ⊗ₜ[ℚ] (K.PdDR.f₀ ⊗ₜ[ℚ]
        (P.s : CyclotomicField (4 * ((ctrlD P : ℕ+) : ℕ)) ℚ))) :=
  ctrl_hx_of_bridge P hTS hLCE hKm _ rfl
    (katoCod_hx_of_twistLink_int K.PdDR P.Zl₀ hTS hLCE P.zl _ _ _ _ _ P.hT
      (fun a => ((ctrlPsiN P (katoUnitsCast (4 * ((ctrlD P : ℕ+) : ℕ)) a) : ℤˣ) : ℤ)) (fun a => by
        have e := (cycSigma_eq_cycQuadChar_smul P.hs P.hs2 a).symm.trans (ctrl_cycSigma_s P a)
        rw [← Int.cast_smul_eq_zsmul ℚ] at e
        exact smul_left_injective ℚ P.hs e))

/-- **`hi` at a constituent, from headline-level inputs only** (`NativeTwistLinkLat`): the leaves (Tate–Sen, L-C for
`E′` and `E^h`, L-C and L-D for `E¹`, the family `hK`, `hP352`) and the pin conjunct with the canonical coordinate
`ellCoord1 K`. PK-F ed10b's `ctrl_nativeTwistLinkLat` with `Y₀ = ctrlY0 K`, `bU = ctrlBU P`, `hproj = ctrl_hproj`
(its hypothesis `ctrl_hx`), and the twisted action on `T₂E′` with its module topology and continuity. -/
theorem ell_nativeTwistLinkLat [(ellE ℓ 1).IsElliptic]
    (P : EllKatoCore K fam x invv invR h1 hloc C eM) (hMk : k16S K.Mk = famS N fam x)
    (hfin : ∀ (h : ℤ), Odd h → ∀ n, Finite (Ext.{0} (trivialZDisc (Gp 2))
      (torsMod (ellE ℓ h) (MonoidHom.id (Gp 2)) isOpenStab2 n) 1))
    (hKfam : ∀ h : ℤ, Odd h → KatoFormulaInput (logChi 2 ⊥) (V2E (ellE ℓ h)))
    (hTS : TateSenH1) (hLCE : V2DeRhamLeaf (Ecurve ℓ)) (hLCh : V2DeRhamLeaf (ellE ℓ (fam.h x)))
    (hC1 : V2DeRhamLeaf (ellE ℓ 1)) (hD1 : V2HodgeTateLeaf (ellE ℓ 1))
    (hP352 : ∀ (h : ℤ) (hh : Odd h) (y : (sysΩ2 (ellE ℓ h) (hfin h hh)).L),
      y ∈ @KΩ2 (ellE ℓ h) (ellE_isElliptic_of_odd hℓ hh) (hfin h hh) ↔
        @ratV2 (ellE ℓ h) (ellE_isElliptic_of_odd hℓ hh)
          (katoBetaHFam (fun _ hh => ellE_isElliptic_of_odd hℓ hh) hfin h hh y) ∈ H1g (V2E (ellE ℓ h)))
    (hK2 : K.loc2 = loc2V2Fam (fun _ hh => ellE_isElliptic_of_odd hℓ hh) hfin
      (katoBetaHFam (fun _ hh => ellE_isElliptic_of_odd hℓ hh) hfin) hKfam
      (coordFamN (ellCoord1 K hC1 hD1)) (ker_coordFamN _ (ker_ellCoord1 K hC1 hD1)) hP352) :
    NativeTwistLinkLat P hMk := by
  let _ : DistribMulAction (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (ellTate (Ecurve ℓ) katoGTOmega) :=
    DistribMulAction.compHom _ ((katoRTTwistRep (Ecurve ℓ) (ctrlχ P)).comp katoLCIota)
  have hact' : ∀ (σ : katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (y : ellTate (Ecurve ℓ) katoGTOmega),
      σ • y = katoRTTwistRep (Ecurve ℓ) (ctrlχ P) (katoLCIota σ) y := fun _ _ => rfl
  have := isModuleTopology_ellTateGT (Ecurve ℓ)
  have := katoLT_continuousSMul (katoRTTwistRep (Ecurve ℓ) (ctrlχ P))
    (rhoPrime_cont (ℓ := ℓ) (ctrlCharEmb_sq P.hs2) (ctrlCharEmb_ne_zero P.hs)) hact'
  have hf := ctrl_f₀_ne_zero P
  have hKm : KatoFormulaInput (logChi 2 ⊥) (katoRVV (ctrlRhoN P)) :=
    katoH1locNatV_katoFormulaInput hTS P.Z.L (4 * ((ctrlD P : ℕ+) : ℕ)) (katoVf1_isDeRham_of_leaf P.Z.L hLCE)
  have hK2' : K.loc2 = loc2V2Fam (fun _ hh => ellE_isElliptic_of_odd hℓ hh) hfin
      (katoBetaHFam (fun _ hh => ellE_isElliptic_of_odd hℓ hh) hfin) hKfam
      (coordFamN (ctrlCoord1 (ctrlY0 K) (ctrlY0_ne_zero K hf) hC1 hD1))
      (ker_coordFamN _ (ker_ctrlCoord1 (ctrlY0 K) (ctrlY0_ne_zero K hf) hC1 hD1)) hP352 :=
    hK2.trans (by congr 2; exact ellCoord1_eq K hC1 hD1 hf)
  exact ctrl_nativeTwistLinkLat P hMk hfin hKfam hTS hLCh hC1 hD1 (ctrlY0 K) (ctrlY0_ne_zero K hf) hP352 hK2'
    hact' (ctrlBU P) (coe_ctrlBU P) hKm (ctrl_hproj P hKm (ctrl_hx P hTS hLCE hKm))

end Control

end ZInQ.Manuscript.RC.Even.ExpStar
