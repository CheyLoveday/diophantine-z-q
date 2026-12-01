import ZInQKernel.Contrib.OneProof.RC.Even.ExpStarS4Ctrl
import ZInQKernel.Contrib.OneProof.K16KatoDeRhamLC
import ZInQKernel.Contrib.OneProof.RC.Even.ExpStarV2Witness
import ZInQKernel.Contrib.OneProof.RC.Even.ExpStarFil0Coord

/-! # The rational step: the class identity in `H¹(ℚ₂ ⊗ T₂E′(χ))`

The rational meeting object is `U = katoRVV ρ′ = ℚ₂ ⊗ T₂E′(χ)` (`ρ′ = katoRTTwistRep E′ χ`). On it:

* `tauU = V(τ′) : V₂(E^h) → U` (the base change of `τ′`), equivariant (`tauU_equivariant`, from
  `V2TauPrime_equivariant`) and continuous; `pinU : V₂(E¹) → U` (the base change of
  `(tateBridge E′)⁻¹ ∘ (twist by 1)⁻¹`), injective, with `tauU = pinU ∘ V₂(φ_r)` (`tauU_eq_pinU`);
* **`ctrl_hclass`**: for every local class `Ξ` with layers `nativeSix P hMk (ctrlψ₄ P) _`,
  `H¹(V(τ′)) (ratV2 (β_h (compareLocal Ξ))) = H¹(V(Φ)) (katoRRat (katoRPhi ctrlX))`, from the integral identity
  `ctrl_tauPrime_beta_eq` by rationalization (`H1_twist_eq_of_integral`). -/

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

/-- Linear maps out of `V₂(E)` are continuous (`V₂(E)` carries the module topology). -/
theorem continuous_of_V2E_linearMap {E : WeierstrassCurve ℚ} [E.IsElliptic] {W : TopRep.{0} ℚ_[2] (GK 2 ⊥)}
    [ContinuousAdd W] [ContinuousSMul ℚ_[2] W] (f : V2E E →ₗ[ℚ_[2]] W) : Continuous f := by
  have : IsModuleTopology ℚ_[2] (V2E E) := v2_isModuleTopology E
  exact IsModuleTopology.continuous_of_linearMap f

section Meeting

attribute [local instance] free_ellTate finite_ellTate

variable {ℓ : ℕ} {h : ℤ} (hh : Odd h) [(ellE ℓ h).IsElliptic] {r : algebraicClosure ℚ (PadicAlgCl 2)}
  (hr : r ^ 2 = algebraMap ℚ (algebraicClosure ℚ (PadicAlgCl 2)) ((h : ℤ) : ℚ))
  {s : katoGTOmega} (hs : s ^ 2 = (((h : ℤ) : ℚ) : katoGTOmega)) (hs0 : s ≠ 0) (hrs : r = katoQbarEquiv s)

/-- **`V(τ′)`** as a map of representation carriers `V₂(E^h) → ℚ₂ ⊗ T₂E′(χ)`. -/
def tauU : V2E (ellE ℓ h) →ₗ[ℚ_[2]] katoRVV (rhoPrime (ℓ := ℓ) hs hs0) :=
  (V2TauPrime hh hr).toLinearMap

omit [(ellE ℓ h).IsElliptic] in
theorem tauU_apply (v : V2E (ellE ℓ h)) : tauU hh hr hs hs0 v = V2TauPrime hh hr v := rfl

/-- The `h = 1` meeting map `V₂(E¹) ≃ ℚ₂ ⊗ T₂E′` (the base change of `(tateBridge)⁻¹ ∘ (twist by 1)⁻¹`), the
curve part of the coordinate pin. -/
def V2PinBase : V2Carrier (ellE ℓ 1) ≃ₗ[ℚ_[2]] ℚ_[2] ⊗[ℤ_[2]] ellTate (Ecurve ℓ) katoGTOmega :=
  LinearEquiv.baseChange ℤ_[2] ℚ_[2] _ _
    ((tateTwistR (ℓ := ℓ) odd_one one_sq_rootQ).symm.trans (tateBridge (Ecurve ℓ)).symm)

theorem V2PinBase_tmul (a : ℚ_[2]) (t : T2Carrier (ellE ℓ 1)) :
    V2PinBase (ℓ := ℓ) (a ⊗ₜ t) =
      a ⊗ₜ (tateBridge (Ecurve ℓ)).symm ((tateTwistR (ℓ := ℓ) odd_one one_sq_rootQ).symm t) := rfl

omit [(ellE ℓ h).IsElliptic] in
/-- **`V(τ′)` factors through PK-F's coordinate `V2PhiR`**: `V(τ′) = V2PinBase ∘ V₂(φ_r)`
(from `tateTwistR_one_symm_T2Phi`). -/
theorem V2TauPrime_eq_pinBase (v : V2E (ellE ℓ h)) :
    V2TauPrime hh hr v = V2PinBase (ℓ := ℓ) (V2PhiR hh hr v) := by
  change V2TauPrime hh hr v = V2PinBase (ℓ := ℓ) (V2Phi hh hr v)
  induction v using TensorProduct.inductionOn with
  | tmul a t =>
    rw [V2TauPrime_tmul, V2Phi_tmul, V2PinBase_tmul, tateTwistR_one_symm_T2Phi]
    rfl
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- **`pinU`**: the base change of `(tateBridge E′)⁻¹ ∘ (twist by 1)⁻¹`, `V₂(E¹) → ℚ₂ ⊗ T₂E′(χ)`. -/
def pinU : V2E (ellE ℓ 1) →ₗ[ℚ_[2]] katoRVV (rhoPrime (ℓ := ℓ) hs hs0) :=
  (V2PinBase (ℓ := ℓ)).toLinearMap

omit [(ellE ℓ h).IsElliptic] in
theorem pinU_injective : Function.Injective (pinU (ℓ := ℓ) hs hs0) :=
  (V2PinBase (ℓ := ℓ)).injective

omit [(ellE ℓ h).IsElliptic] in
/-- `V(τ′) = pinU ∘ V₂(φ_r)`. -/
theorem tauU_eq_pinU (v : V2E (ellE ℓ h)) :
    tauU hh hr hs hs0 v = pinU hs hs0 (V2PhiR hh hr v) :=
  V2TauPrime_eq_pinBase hh hr v

omit [(ellE ℓ h).IsElliptic] in
include hrs in
/-- **`V(τ′)` is a map of representations** `V₂(E^h) → ℚ₂ ⊗ T₂E′(χ)` (from `V2TauPrime_equivariant`). -/
theorem tauU_equivariant (g : GK 2 ⊥) (v : V2E (ellE ℓ h)) :
    tauU hh hr hs hs0 ((V2E (ellE ℓ h)).ρ g v) = (katoRVV (rhoPrime (ℓ := ℓ) hs hs0)).ρ g (tauU hh hr hs hs0 v) := by
  change V2TauPrime hh hr (v2Rho (ellE ℓ h) g v) =
    LinearMap.baseChange ℚ_[2] (katoRTTwistRep (Ecurve ℓ) (quadChar s hs hs0) (katoLCIota (g : GQp 2)))
      (V2TauPrime hh hr v)
  rw [V2TauPrime_equivariant hh hr hs hs0 hrs g v]
  generalize V2TauPrime hh hr v = y
  induction y using TensorProduct.inductionOn with
  | tmul a t =>
    rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, katoRTTwistRep_apply, TensorProduct.tmul_smul,
      Int.cast_smul_eq_zsmul ℤ_[2], Int.cast_smul_eq_zsmul ℚ_[2]]
    rfl
  | add x y hx hy => rw [map_add, map_add, smul_add, hx, hy]

/-- `V(τ′)` is continuous (the source carries the module topology). -/
theorem tauU_continuous : Continuous (tauU (ℓ := ℓ) hh hr hs hs0) :=
  continuous_of_V2E_linearMap _

include hh hr hrs in
/-- **`ℚ₂ ⊗ T₂E′(χ)` is de Rham**: the L-C leaf for `E^h`, transported along the isomorphism `V(τ′)`. -/
theorem isDeRham_rhoPrime [(Ecurve ℓ).IsElliptic] (hLC : V2DeRhamLeaf (ellE ℓ h)) :
    IsDeRham (katoRVV (rhoPrime (ℓ := ℓ) hs hs0)) := by
  have := finiteDimensional_V2E (ellE ℓ h)
  have : FiniteDimensional ℚ_[2] (katoRVV (rhoPrime (ℓ := ℓ) hs hs0)) :=
    Module.Finite.base_change ℤ_[2] ℚ_[2] (ellTate (Ecurve ℓ) katoGTOmega)
  exact (katoIsDeRham_iff_of_equiv (V := V2E (ellE ℓ h)) (W := katoRVV (rhoPrime (ℓ := ℓ) hs hs0))
    (V2TauPrime hh hr) (tauU_equivariant hh hr hs hs0 hrs)).1 hLC

include hh hr hrs in
/-- **Kato's formula input on `ℚ₂ ⊗ T₂E′(χ)`** (`hKU`): Tate–Sen and the L-C leaf for `E^h`. -/
theorem katoFormulaInput_rhoPrime [(Ecurve ℓ).IsElliptic] (hTS : TateSenH1) (hLC : V2DeRhamLeaf (ellE ℓ h))
    [IsModuleTopology ℤ_[2] (ellTate (Ecurve ℓ) katoGTOmega)]
    [DistribMulAction (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (ellTate (Ecurve ℓ) katoGTOmega)]
    (hact' : ∀ (σ : katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (y : ellTate (Ecurve ℓ) katoGTOmega),
      σ • y = katoRTTwistRep (Ecurve ℓ) (quadChar s hs hs0) (katoLCIota σ) y)
    [ContinuousSMul (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (ellTate (Ecurve ℓ) katoGTOmega)] :
    KatoFormulaInput (logChi 2 ⊥) (katoRVV (rhoPrime (ℓ := ℓ) hs hs0)) := by
  have : FiniteDimensional ℚ_[2] (katoRVV (rhoPrime (ℓ := ℓ) hs hs0)) :=
    Module.Finite.base_change ℤ_[2] ℚ_[2] (ellTate (Ecurve ℓ) katoGTOmega)
  have := katoRVV_t2Space (rhoPrime (ℓ := ℓ) hs hs0)
  exact katoFormulaLeaf_of_tateSen' hTS 2 ⊥ _ (katoRVV_isContAct (rhoPrime (ℓ := ℓ) hs hs0) hact')
    (isDeRham_rhoPrime hh hr hs hs0 hrs hLC)

end Meeting

section Control

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ KatoNewformRep.tower

attribute [local instance] katoShapT_free katoShapT_finite katoShapTTop katoShapT_isModuleTopology katoShapAction
  katoShapT_continuousSMul free_ellTate finite_ellTate isModuleTopology_T2E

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

/-- **The rational class identity at a constituent** (item 4, `hclass`): for every local class `Ξ` with layers
`nativeSix P hMk (ctrlψ₄ P) _`, `H¹(V(τ′))` of the rationalized six-term class equals `H¹(V(Φ))` of the
rationalization of Kato's class, in `H¹(ℚ₂ ⊗ T₂E′(χ))` (rationalizing `ctrl_tauPrime_beta_eq`). -/
theorem ctrl_hclass (P : EllKatoCore K fam x invv invR h1 hloc C eM) (hMk : k16S K.Mk = famS N fam x)
    (hfin : ∀ n, Finite (Ext.{0} (trivialZDisc (Gp 2))
      (torsMod (ellE ℓ (fam.h x)) (MonoidHom.id (Gp 2)) isOpenStab2 n) 1))
    (Ξ : (sysLoc (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
      (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))))).L)
    (hΞ : ∀ n, Ξ.1 n = nativeSix P hMk (ctrlψ₄ P) (ctrlψ₂_eq P) n)
    [DistribMulAction (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (ellTate (Ecurve ℓ) katoGTOmega)]
    (hact' : ∀ (σ : katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (y : ellTate (Ecurve ℓ) katoGTOmega),
      σ • y = katoRTTwistRep (Ecurve ℓ) (ctrlχ P) (katoLCIota σ) y)
    [IsModuleTopology ℤ_[2] (ellTate (Ecurve ℓ) katoGTOmega)]
    [ContinuousSMul (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (ellTate (Ecurve ℓ) katoGTOmega)] :
    H1.map (tauU (fam.odd x) (katoQbarEquiv_sq_of (ctrlCharEmb_sq P.hs2)) (ctrlCharEmb_sq P.hs2)
        (ctrlCharEmb_ne_zero P.hs))
        (tauU_equivariant (fam.odd x) (katoQbarEquiv_sq_of (ctrlCharEmb_sq P.hs2)) (ctrlCharEmb_sq P.hs2)
          (ctrlCharEmb_ne_zero P.hs) rfl)
        (tauU_continuous (fam.odd x) (katoQbarEquiv_sq_of (ctrlCharEmb_sq P.hs2)) (ctrlCharEmb_sq P.hs2)
          (ctrlCharEmb_ne_zero P.hs))
        (ratV2 (ellE ℓ (fam.h x)) (katoBetaH (ellE ℓ (fam.h x)) hfin
          (compareLocal (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
            (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))) P.hM
            (ecurveTwistZ ℓ (fam.h x)) (ecurveTwistZ_map ℓ (fam.h x))
            (hgood_ell hℓ hNp (fam.sqfree x).ne_zero (unusedPrimes fam.support (fam.h x))) hfin Ξ))) =
      H1.map (katoRVMap (ctrlRhoN P) (katoRTTwistRep (Ecurve ℓ) (ctrlχ P)) (ctrlPhi P))
        (katoRVMap_equivariant _ _ (ctrlPhi_equivariant P)) (katoRVMap_continuous _ _)
        (katoRRat (ctrlRhoN P) (katoRPhi (ctrlRhoN P) (ctrlHcN P) (fun _ _ => rfl) (ctrlX P))) :=
  H1_twist_eq_of_integral (T := T2E (ellE ℓ (fam.h x))) (UZ := katoRTT (katoRTTwistRep (Ecurve ℓ) (ctrlχ P)))
    (VmZ := katoRTT (ctrlRhoN P)) (V := V2E (ellE ℓ (fam.h x)))
    (U := katoRVV (katoRTTwistRep (Ecurve ℓ) (ctrlχ P))) (Vm := katoRVV (ctrlRhoN P))
    (tauPrime (fam.odd x) (katoQbarEquiv_sq_of (ctrlCharEmb_sq P.hs2)))
    (tauPrime_rtt_equivariant (fam.odd x) (katoQbarEquiv_sq_of (ctrlCharEmb_sq P.hs2))
      (ctrlCharEmb_sq P.hs2) (ctrlCharEmb_ne_zero P.hs) rfl)
    (continuous_tauPrime (fam.odd x) (katoQbarEquiv_sq_of (ctrlCharEmb_sq P.hs2)))
    (ctrlPhi P) (katoRTT_equivariant _ _ (ctrlPhi_equivariant P)) (IsModuleTopology.continuous_of_linearMap _)
    (iotaE _) (iotaE_smul _) (continuous_iotaE _) (iotaE_equivariant _)
    (katoRι _) (katoRι_smul _) (katoRι_isOpenEmbedding _).continuous (katoRι_equivariant _)
    (katoRι _) (katoRι_smul _) (katoRι_isOpenEmbedding _).continuous (katoRι_equivariant _)
    _ _ (tauU_continuous (fam.odd x) (katoQbarEquiv_sq_of (ctrlCharEmb_sq P.hs2)) (ctrlCharEmb_sq P.hs2)
          (ctrlCharEmb_ne_zero P.hs))
    _ _ (katoRVMap_continuous _ _)
    (fun t => (V2TauPrime_tmul (fam.odd x) (katoQbarEquiv_sq_of (ctrlCharEmb_sq P.hs2)) 1 t).symm)
    (fun _ => rfl) _ _ (ctrl_tauPrime_beta_eq P hMk hfin Ξ hΞ hact')

end Control

end ZInQ.Manuscript.RC.Even.ExpStar
