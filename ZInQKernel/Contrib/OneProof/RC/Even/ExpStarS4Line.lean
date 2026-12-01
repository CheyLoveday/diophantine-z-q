import ZInQKernel.Contrib.OneProof.RC.Even.ExpStarS4Ctrl
import ZInQKernel.Contrib.OneProof.K16KatoExpStarChi
import ZInQKernel.Contrib.OneProof.K16KatoArtinRB
import ZInQKernel.Contrib.OneProof.K16KatoDeRhamPin
import ZInQKernel.Contrib.PAdicHodge.LogChi
import ZInQKernel.Contrib.PAdicHodge.ExpStar

/-! # The uniform vector `Y₀`, the constituent's line `b_U`, and `hproj`

Kato's comparison `cmpF : ℚ₂ ⊗ S(f) ≃ Fil⁰ D_dR(V(f)(1))` lives at the base lattice `L₀ = Pd.L₀`;
`cmpFAt L` transports it to a lattice `L`. The Tate inclusion `katoTateIncl L c_L` scales by
`2^{c_L}` (`katoTateMap_katoTateIncl`), so its normalization
`katoS4TateT L = 2^{-c_L} · (ℚ₂ ⊗ katoTateIncl L c_L) : ℚ₂ ⊗ L → ℚ₂ ⊗ T₂E` is independent of the
lattice (`katoS4TateT_vf1Equiv`: both sides map to `W.e⁻¹` of the base-change identification).

* `katoY0 Pd f₀ = (id ⊗ katoS4TateT L₀)(cmpF(1 ⊗ f₀))` (`katoY0Fil`: in `Fil⁰ D_dR(V(E))`,
  untwisted); `katoY0_cmpFAt`: the same vector at every lattice; `katoY0_ne_zero`.
* `katoS4Line`: the image of `katoChiLine` (`t_h · cmpF_L(1 ⊗ f₀)` in `Fil⁰ D_dR(U_ψ)`) under the
  normalized Tate inclusion `U_ψ → V(E)(χ)`; **`coe_katoS4Line_rB`**: `katoS4Line = rB(√h) · Y₀`
  (`coe_katoS4Line` and `katoArtinB_one_tmul_eq_rB`).
* **`katoS4_hproj`**: under `katoExpStarF_chi`'s hypothesis on `x`,
  `D_dR(V(katoPhiLat L c_L ψ))(x) = (2^{c_L} · v) · katoS4Line` (`katoS4_phiLat_eq`:
  `V(katoPhiLat) = 2^{c_L} · katoS4TateVTw ∘ katoChiProj`).

At a constituent `P` (`ExpStarS4Ctrl`'s data): `ctrlY0 K` (uniform), `ctrlY0_ne_zero`,
`ctrl_hs` (the eigen-condition `σ_a s = ψ_N(a) s`), `ctrlBU P`, `coe_ctrlBU`
(`b_U = rB(√h) · Y₀`) and `ctrl_hproj`.

All results are PROVED.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.PAdicHodge ZInQ.Contrib.K16KatoModular ZInQ.Contrib.G9.PkgI4
open scoped TensorProduct

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'}

section Uniform

/-- `katoTateIncl` is equivariant into the untwisted Tate module `katoRTTwistRep E' 1`. -/
theorem katoS4_tateIncl_equivariant_one (L : KatoLattice W) (c : ℕ)
    (idx : ∀ v ∈ L.L, 2 ^ c • v ∈ katoTateLat W) :
    KatoEquivariant (katoTateIncl L c idx) (katoL1Rep W L) (katoRTTwistRep E' 1) :=
  ⟨fun σ t => (katoTateIncl_equivariant L c idx σ t).trans (by simp [katoRTTwistRep])⟩

/-- The normalized Tate inclusion `2^{-c_L} · (ℚ₂ ⊗ katoTateIncl L c_L)` on carriers. -/
def katoS4TateT (L : KatoLattice W) :
    ℚ_[2] ⊗[ℤ_[2]] L.L →ₗ[ℚ_[2]] ℚ_[2] ⊗[ℤ_[2]] ZInQ.Manuscript.RC.Even.ellTate E' katoGTOmega :=
  ((2 : ℚ_[2]) ^ katoLatIdx L)⁻¹ •
    LinearMap.baseChange ℚ_[2] (katoTateIncl L (katoLatIdx L) (katoLatIdx_spec L))

/-- `W.e ∘ katoS4TateT L` is the base-change identification `ℚ₂ ⊗ L ≃ V` of the lattice. -/
theorem katoS4TateT_e (L : KatoLattice W) (x : ℚ_[2] ⊗[ℤ_[2]] L.L) :
    W.e (katoS4TateT L x) = L.baseChangeEquiv x := by
  induction x using TensorProduct.inductionOn with
  | tmul q v =>
    have h2 : q ⊗ₜ[ℤ_[2]] (katoTateIncl L (katoLatIdx L) (katoLatIdx_spec L) v) =
        q • ((1 : ℚ_[2]) ⊗ₜ[ℤ_[2]] katoTateIncl L (katoLatIdx L) (katoLatIdx_spec L) v) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [katoS4TateT, LinearMap.smul_apply, LinearMap.baseChange_tmul, map_smul, h2, map_smul,
      KatoLattice.baseChangeEquiv_tmul]
    change ((2 : ℚ_[2]) ^ katoLatIdx L)⁻¹ • q •
      katoTateMap W (katoTateIncl L (katoLatIdx L) (katoLatIdx_spec L) v) = q • (v : W.V)
    rw [katoTateMap_katoTateIncl, ← algebraMap_smul ℚ_[2] ((2 : ℤ_[2]) ^ katoLatIdx L), map_pow,
      map_ofNat, smul_smul, smul_smul]
    congr 1
    rw [mul_comm _ q, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), mul_one]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

/-- `katoS4TateT L` is injective. -/
theorem katoS4TateT_injective (L : KatoLattice W) : Function.Injective (katoS4TateT L) :=
  fun x y h => L.baseChangeEquiv.injective (by rw [← katoS4TateT_e, ← katoS4TateT_e, h])

/-- **Independence of the lattice**: `katoS4TateT L' ∘ katoVf1Equiv L L' = katoS4TateT L`. -/
theorem katoS4TateT_vf1Equiv (L L' : KatoLattice W) (x : ℚ_[2] ⊗[ℤ_[2]] L.L) :
    katoS4TateT L' (katoVf1Equiv L L' x) = katoS4TateT L x :=
  W.e.injective ((katoS4TateT_e L' _).trans
    (((((katoVf1Carrier L').trans L'.baseChangeEquiv)).apply_symm_apply _).trans
      (katoS4TateT_e L x).symm))

/-- The normalized Tate inclusion as a map of representations `V(f)(1)_L → V(E)`. -/
def katoS4TateV (L : KatoLattice W) : ↑(katoVf1 L) →ₗ[ℚ_[2]] ↑(katoRVV (katoRTTwistRep E' 1)) :=
  katoS4TateT L

/-- `katoS4TateV L` is `G`-equivariant. -/
theorem katoS4TateV_equivariant (L : KatoLattice W) (g : GK 2 ⊥) (v : ↑(katoVf1 L)) :
    katoS4TateV L ((katoVf1 L).ρ g v) =
      (katoRVV (katoRTTwistRep E' 1)).ρ g (katoS4TateV L v) :=
  (congrArg (fun y => ((2 : ℚ_[2]) ^ katoLatIdx L)⁻¹ • y)
    (katoRVMap_equivariant (katoL1Rep W L) (katoRTTwistRep E' 1)
      (katoS4_tateIncl_equivariant_one L _ _) g v)).trans
    (map_smul ((katoRVV (katoRTTwistRep E' 1)).ρ g) _ _).symm

end Uniform

section Y0

/-- **The uniform vector** `Y₀ = (id ⊗ katoS4TateV L₀)(cmpF(1 ⊗ f₀)) ∈ B_dR ⊗ V(E)`, at the base
lattice `L₀ = Pd.L₀` (no character, no constituent). -/
def katoY0 (Pd : KatoPeriodDatumDR W) (f₀ : Pd.Sf) :
    BdR 2 ⊗[ℚ_[2]] ↑(katoRVV (katoRTTwistRep E' 1)) :=
  tensorMap (katoS4TateV Pd.L₀)
    ((Pd.cmpF ((1 : ℚ_[2]) ⊗ₜ f₀) : DdR (katoVf1 Pd.L₀)) : BdR 2 ⊗[ℚ_[2]] katoVf1 Pd.L₀)

/-- `Y₀` as an element of `Fil⁰ D_dR(V(E))` (untwisted). -/
def katoY0Fil (Pd : KatoPeriodDatumDR W) (f₀ : Pd.Sf) : Fil (katoRVV (katoRTTwistRep E' 1)) 0 :=
  DdR.mapFil0 (katoS4TateV Pd.L₀) (katoS4TateV_equivariant Pd.L₀)
    (Pd.cmpF ((1 : ℚ_[2]) ⊗ₜ f₀))

/-- `katoY0Fil` has underlying vector `katoY0`. -/
theorem coe_katoY0Fil (Pd : KatoPeriodDatumDR W) (f₀ : Pd.Sf) :
    ((katoY0Fil Pd f₀ : DdR (katoRVV (katoRTTwistRep E' 1))) :
      BdR 2 ⊗[ℚ_[2]] ↑(katoRVV (katoRTTwistRep E' 1))) = katoY0 Pd f₀ :=
  rfl

/-- **`Y₀` at any lattice**: `(id ⊗ katoS4TateV L)(cmpF_L(1 ⊗ f₀)) = Y₀`. -/
theorem katoY0_cmpFAt (Pd : KatoPeriodDatumDR W) (f₀ : Pd.Sf) (L : KatoLattice W) :
    tensorMap (katoS4TateV L)
        ((Pd.cmpFAt L ((1 : ℚ_[2]) ⊗ₜ f₀) : DdR (katoVf1 L)) : BdR 2 ⊗[ℚ_[2]] katoVf1 L) =
      katoY0 Pd f₀ := by
  have h : (katoS4TateV L).comp (katoVf1Equiv Pd.L₀ L).toLinearMap = katoS4TateV Pd.L₀ :=
    LinearMap.ext fun x => katoS4TateT_vf1Equiv Pd.L₀ L x
  change LinearMap.lTensor (BdR 2) (katoS4TateV L)
      (LinearMap.lTensor (BdR 2) (katoVf1Equiv Pd.L₀ L).toLinearMap
        ((Pd.cmpF ((1 : ℚ_[2]) ⊗ₜ f₀) : DdR (katoVf1 Pd.L₀)) : BdR 2 ⊗[ℚ_[2]] katoVf1 Pd.L₀)) =
    LinearMap.lTensor (BdR 2) (katoS4TateV Pd.L₀)
      ((Pd.cmpF ((1 : ℚ_[2]) ⊗ₜ f₀) : DdR (katoVf1 Pd.L₀)) : BdR 2 ⊗[ℚ_[2]] katoVf1 Pd.L₀)
  exact (LinearMap.lTensor_comp_apply (BdR 2) (katoS4TateV L) (katoVf1Equiv Pd.L₀ L).toLinearMap
    _).symm.trans (congrArg (fun F => LinearMap.lTensor (BdR 2) F
      ((Pd.cmpF ((1 : ℚ_[2]) ⊗ₜ f₀) : DdR (katoVf1 Pd.L₀)) : BdR 2 ⊗[ℚ_[2]] katoVf1 Pd.L₀)) h)

/-- `Y₀ ≠ 0` for `f₀ ≠ 0`. -/
theorem katoY0_ne_zero (Pd : KatoPeriodDatumDR W) {f₀ : Pd.Sf} (hf : f₀ ≠ 0) :
    katoY0 Pd f₀ ≠ 0 := by
  intro h
  have hinj : Function.Injective (tensorMap (katoS4TateV Pd.L₀)) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ (katoS4TateT_injective Pd.L₀)
  have h0 : ((Pd.cmpF ((1 : ℚ_[2]) ⊗ₜ f₀) : DdR (katoVf1 Pd.L₀)) :
      BdR 2 ⊗[ℚ_[2]] katoVf1 Pd.L₀) = 0 := hinj (h.trans (map_zero _).symm)
  have h1 : Pd.cmpF ((1 : ℚ_[2]) ⊗ₜ f₀) = 0 := Subtype.ext (Subtype.ext h0)
  have h2 : ((1 : ℚ_[2]) ⊗ₜ[ℚ] f₀) = 0 := Pd.cmpF.injective (h1.trans (map_zero _).symm)
  have h3 : ((1 : ℚ) ⊗ₜ[ℚ] f₀ : ℚ ⊗[ℚ] Pd.Sf) = 0 := by
    apply Module.Flat.rTensor_preserves_injective_linearMap (M := Pd.Sf)
      (Algebra.linearMap ℚ ℚ_[2]) (algebraMap ℚ ℚ_[2]).injective
    rw [LinearMap.rTensor_tmul, map_zero, Algebra.linearMap_apply, map_one]
    exact h2
  apply hf
  have h4 := congrArg (TensorProduct.lid ℚ Pd.Sf) h3
  rwa [TensorProduct.lid_tmul, one_smul, map_zero] at h4

end Y0

section Twist

variable (L : KatoLattice W) (D : ℕ) [NeZero D] (ψ : (ZMod D)ˣ →* ℤˣ)
  (χ : Gal(katoGTOmega/ℚ) →* ℤˣ)

/-- The normalized Tate inclusion as a map of representations `U_ψ → V(E)(χ)`. -/
def katoS4TateVTw : ↑(katoVf1Twist L D ψ) →ₗ[ℚ_[2]] ↑(katoRVV (katoRTTwistRep E' χ)) :=
  katoS4TateT L

/-- `katoS4TateVTw` is `G`-equivariant when `χ = ψ ∘ κ_D`. -/
theorem katoS4TateVTw_equivariant (hχ : ∀ σ, χ σ = ψ (katoCycD D σ)) (g : GK 2 ⊥)
    (v : ↑(katoVf1Twist L D ψ)) :
    katoS4TateVTw L D ψ χ ((katoVf1Twist L D ψ).ρ g v) =
      (katoRVV (katoRTTwistRep E' χ)).ρ g (katoS4TateVTw L D ψ χ v) :=
  (congrArg (fun y => ((2 : ℚ_[2]) ^ katoLatIdx L)⁻¹ • y)
    (katoRVMap_equivariant (katoL1RepTw L D ψ) (katoRTTwistRep E' χ)
      (katoTateIncl_tw_equivariant_of L _ (katoLatIdx_spec L) D ψ χ hχ) g v)).trans
    (map_smul ((katoRVV (katoRTTwistRep E' χ)).ρ g) _ _).symm

end Twist

section Line

variable (Pd : KatoPeriodDatumDR W) (L : KatoLattice W) (m : ℕ) [NeZero m]
  (ψ : (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ →* ℤˣ) (χ : Gal(katoGTOmega/ℚ) →* ℤˣ)
  (hχ : ∀ σ, χ σ = ψ (katoCycD ((Nat.toPNat' m : ℕ+) : ℕ) σ))
  (s : CyclotomicField m ℚ) (hs : ∀ a, katoArtinSig m a s = ((ψ a : ℤˣ) : ℤ) • s) (f₀ : Pd.Sf)

/-- **The `χ`-line in `Fil⁰ D_dR(V(E)(χ))`**: the image of `katoChiLine` under the normalized
Tate inclusion `2^{-c_L} · V(katoTateIncl L c_L)`. -/
def katoS4Line : Fil (katoRVV (katoRTTwistRep E' χ)) 0 :=
  DdR.mapFil0 (katoS4TateVTw L _ ψ χ) (katoS4TateVTw_equivariant L _ ψ χ hχ)
    (katoChiLine Pd L m ψ s hs f₀)

omit [NeZero m] in
/-- `katoS4TateVTw ∘ katoChiId = katoS4TateV` (both are `katoS4TateT` on the carrier). -/
theorem katoS4TateVTw_comp_chiId (D : ℕ) [NeZero D] (ψ' : (ZMod D)ˣ →* ℤˣ) :
    (katoS4TateVTw L D ψ' χ).comp (katoChiId L D ψ').toLinearMap = katoS4TateV L :=
  LinearMap.ext fun _ => rfl

omit [NeZero m] in
/-- **`katoS4Line = t_h · Y₀`** in `B_dR ⊗ V(E)`, with `t_h = katoArtinB m (1 ⊗ s)`. -/
theorem coe_katoS4Line :
    ((katoS4Line Pd L m ψ χ hχ s hs f₀ : DdR (katoRVV (katoRTTwistRep E' χ))) :
      BdR 2 ⊗[ℚ_[2]] ↑(katoRVV (katoRTTwistRep E' χ))) =
      katoArtinB m ((1 : ℚ_[2]) ⊗ₜ s) • katoY0 Pd f₀ := by
  change tensorMap (katoS4TateVTw L _ ψ χ) (katoArtinB m ((1 : ℚ_[2]) ⊗ₜ s) •
    tensorMap (katoChiId L _ ψ).toLinearMap
      ((Pd.cmpFAt L ((1 : ℚ_[2]) ⊗ₜ f₀) : DdR (katoVf1 L)) : BdR 2 ⊗[ℚ_[2]] katoVf1 L)) = _
  rw [katoChi_tensorMap_smul]
  refine congrArg (fun Y => katoArtinB m ((1 : ℚ_[2]) ⊗ₜ s) • Y) ?_
  refine (LinearMap.lTensor_comp_apply (BdR 2) (katoS4TateVTw L _ ψ χ)
    (katoChiId L _ ψ).toLinearMap _).symm.trans ?_
  refine (congrArg (fun F => LinearMap.lTensor (BdR 2) F
    ((Pd.cmpFAt L ((1 : ℚ_[2]) ⊗ₜ f₀) : DdR (katoVf1 L)) : BdR 2 ⊗[ℚ_[2]] katoVf1 L))
    (katoS4TateVTw_comp_chiId L χ _ ψ)).trans ?_
  exact katoY0_cmpFAt Pd f₀ L

omit [NeZero m] in
/-- The projection `V(katoPhiLat)` is `2^{c_L}` times the normalized Tate inclusion after the
`χ`-projection. -/
theorem katoS4_phiLat_eq :
    katoRVMap (katoShapRho L.L (katoL1Rep W L) ((Nat.toPNat' m : ℕ+) : ℕ)) (katoRTTwistRep E' χ)
        (katoPhiLat L (katoLatIdx L) (katoLatIdx_spec L) ψ) =
      ((2 : ℚ_[2]) ^ katoLatIdx L) •
        ((katoS4TateVTw L _ ψ χ).comp (katoChiProj L (Nat.toPNat' m) ψ)) := by
  refine LinearMap.ext fun w => ?_
  change LinearMap.baseChange ℚ_[2] ((katoTateIncl L (katoLatIdx L) (katoLatIdx_spec L)).comp
      (katoChiProjT L _ ψ)) w =
    ((2 : ℚ_[2]) ^ katoLatIdx L) • (((2 : ℚ_[2]) ^ katoLatIdx L)⁻¹ •
      LinearMap.baseChange ℚ_[2] (katoTateIncl L (katoLatIdx L) (katoLatIdx_spec L))
        (LinearMap.baseChange ℚ_[2] (katoChiProjT L _ ψ) w))
  rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero), one_smul, LinearMap.baseChange_comp,
    LinearMap.comp_apply]

/-- **`hproj`, generic form**: if `x ∈ Fil⁰ D_dR(V_m)` satisfies `katoExpStarF_chi`'s hypothesis
`Σ_a ψ(a) σ_a(cod x) = v · (1 ⊗ f₀ ⊗ s)`, then `D_dR(V(katoPhiLat L c_L ψ))(x)` is
`(2^{c_L} · v) · katoS4Line`. -/
theorem katoS4_hproj {M : ℕ} [NeZero M] (Z : KatoZetaDataLoc W M Pd.toKatoPeriodDatum)
    (v : ℚ_[2])
    (x : Fil (katoH1locNatV Z.L (Nat.toPNat' m)) 0)
    (hx : ∑ a : (ZMod m)ˣ, (((ψ (katoUnitsCast m a) : ℤˣ) : ℤ) : ℚ_[2]) •
        katoCycAct Pd.Sf m a (katoCod Pd Z m (katoArtinBasisDatum m) x) =
      v • ((1 : ℚ_[2]) ⊗ₜ (f₀ ⊗ₜ s))) :
    DdR.mapFil0 (katoRVMap (katoShapRho Z.L.L (katoL1Rep W Z.L) ((Nat.toPNat' m : ℕ+) : ℕ))
        (katoRTTwistRep E' χ) (katoPhiLat Z.L (katoLatIdx Z.L) (katoLatIdx_spec Z.L) ψ))
        (katoRVMap_equivariant _ _
          (katoPhiLat_equivariant Z.L _ (katoLatIdx_spec Z.L) ψ χ hχ)) x =
      ((2 : ℚ_[2]) ^ katoLatIdx Z.L * v) • katoS4Line Pd Z.L m ψ χ hχ s hs f₀ := by
  apply Subtype.ext
  apply Subtype.ext
  have e1 := congrArg (fun F => LinearMap.lTensor (BdR 2) F
      ((x : DdR (katoH1locNatV Z.L (Nat.toPNat' m))) :
        BdR 2 ⊗[ℚ_[2]] katoH1locNatV Z.L (Nat.toPNat' m)))
    (katoS4_phiLat_eq Z.L m ψ χ)
  have e4 := katoExpStarF_chi_coe Pd Z m ψ s hs f₀ v x hx
  refine e1.trans ?_
  refine (LinearMap.congr_fun (LinearMap.lTensor_smul (M := BdR 2) ((2 : ℚ_[2]) ^ katoLatIdx Z.L)
    ((katoS4TateVTw Z.L _ ψ χ).comp (katoChiProj Z.L (Nat.toPNat' m) ψ))) _).trans ?_
  refine (congrArg (fun Y => ((2 : ℚ_[2]) ^ katoLatIdx Z.L) • Y)
    (LinearMap.lTensor_comp_apply (BdR 2) (katoS4TateVTw Z.L _ ψ χ)
      (katoChiProj Z.L (Nat.toPNat' m) ψ) _)).trans ?_
  refine (congrArg (fun Y => ((2 : ℚ_[2]) ^ katoLatIdx Z.L) •
    LinearMap.lTensor (BdR 2) (katoS4TateVTw Z.L _ ψ χ) Y) e4).trans ?_
  rw [map_smul, smul_smul]
  rfl

omit [NeZero m] in
/-- **`katoS4Line = rB(√h) · Y₀`**: `t_h` is `rB 2` of `ctrlCharEmb m s` read in `ℚ̄₂`
(`katoArtinB_one_tmul_eq_rB`). -/
theorem coe_katoS4Line_rB [NeZero m] :
    ((katoS4Line Pd L m ψ χ hχ s hs f₀ : DdR (katoRVV (katoRTTwistRep E' χ))) :
      BdR 2 ⊗[ℚ_[2]] ↑(katoRVV (katoRTTwistRep E' χ))) =
      rB 2 ((katoQbarEquiv (ZInQ.Manuscript.RC.Even.ExpStar.ctrlCharEmb m s) :
        algebraicClosure ℚ (PadicAlgCl 2)) : PadicAlgCl 2) • katoY0 Pd f₀ := by
  rw [coe_katoS4Line, katoArtinB_one_tmul_eq_rB]

end Line

end ZInQ.Manuscript.RC.KatoSupport

namespace ZInQ.Manuscript.RC.Even.ExpStar

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.AppE ZInQ.Contrib.K16CoeffSheaf
  ZInQ.Contrib.PAdicHodge
open ZInQ.Contrib.G9.PkgI4 (BdR)
open scoped TensorProduct

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

attribute [local instance] katoRVTop katoRV_isModuleTopology katoRV_isTopologicalAddGroup

attribute [local instance] katoShapT_free katoShapT_finite katoShapTTop katoShapT_isModuleTopology
  katoShapAction katoShapT_continuousSMul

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

/-- **The uniform vector `Y₀ ∈ Fil⁰ D_dR(V(E))`** (untwisted): `katoY0Fil` at `K.PdDR` and its
`f₀`. It depends on the uniform datum `K` only. -/
def ctrlY0 (K : EllKatoUniform ℓ N hℓ hNp L cE) : Fil (katoRVV (katoRTTwistRep (Ecurve ℓ) 1)) 0 :=
  katoY0Fil K.PdDR K.PdDR.f₀

/-- `Y₀ ≠ 0` when `f₀ ≠ 0`. -/
theorem ctrlY0_ne_zero (K : EllKatoUniform ℓ N hℓ hNp L cE) (hf₀ : K.PdDR.f₀ ≠ 0) :
    ctrlY0 K ≠ 0 := by
  intro h
  apply katoY0_ne_zero K.PdDR hf₀
  rw [← coe_katoY0Fil]
  change ((ctrlY0 K : DdR (katoRVV (katoRTTwistRep (Ecurve ℓ) 1))) :
    BdR 2 ⊗[ℚ_[2]] ↑(katoRVV (katoRTTwistRep (Ecurve ℓ) 1))) = 0
  rw [h]
  rfl

/-- Level compatibility of the cyclotomic character:
`katoUnitsCast m (κ_m σ) = κ_{toPNat' m} σ`. -/
theorem ctrl_unitsCast_cycD (m : ℕ) [NeZero m] (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) :
    katoUnitsCast m (katoCycD m σ) = katoCycD ((Nat.toPNat' m : ℕ+) : ℕ) σ := by
  have hd : ((Nat.toPNat' m : ℕ+) : ℕ) ∣ m := by rw [katoRB_coe_toPNat']
  have e1 := katoUnitsCast_unitsMap m hd (dvd_refl _) (katoCycD m σ)
  rw [ZMod.unitsMap_self, MonoidHom.id_apply] at e1
  rw [e1, katoCycD_unitsMap]

/-- **The eigen-condition of `P.s`**: `σ_a s = ψ_N(a) · s` for every `a ∈ (ℤ/4d)ˣ`
(from `ctrlχ = ψ_N ∘ κ`, `ctrlCharChi_smul` and `ctrlCharEmb_galois`). -/
theorem ctrl_hs (P : EllKatoCore K fam x invv invR h1 hloc C eM) :
    ∀ a, katoArtinSig (4 * ((ctrlD P : ℕ+) : ℕ)) a P.s = ((ctrlPsiN P a : ℤˣ) : ℤ) • P.s := by
  intro a
  obtain ⟨σ, hσ⟩ := ctrlChar_katoCycD_surj (4 * ((ctrlD P : ℕ+) : ℕ))
    ((katoUnitsCast (4 * ((ctrlD P : ℕ+) : ℕ))).symm a)
  have ha : a = katoUnitsCast _ (katoCycD (4 * ((ctrlD P : ℕ+) : ℕ)) σ) := by
    rw [hσ, MulEquiv.apply_symm_apply]
  have hψ : ctrlPsiN P a = ctrlχ P σ := by
    rw [ha, ctrl_unitsCast_cycD]
    exact (ctrlχ_eq_psiN P σ).symm
  rw [hψ, ha, katoArtinSig_unitsCast]
  refine (ctrlCharEmb (4 * ((ctrlD P : ℕ+) : ℕ))).injective ?_
  refine (ctrlCharEmb_galois (4 * ((ctrlD P : ℕ+) : ℕ)) σ P.s).symm.trans ?_
  refine (ctrlCharChi_smul (4 * ((ctrlD P : ℕ+) : ℕ)) P.s P.hs ((fam.h x : ℤ) : ℚ) P.hs2 σ).trans ?_
  exact (map_zsmul (ctrlCharEmb (4 * ((ctrlD P : ℕ+) : ℕ))) _ P.s).symm


/-- `ctrl_hs` at `a = katoUnitsCast _ g` for `g ∈ (ℤ/4d)ˣ`. -/
theorem ctrl_hs_units (P : EllKatoCore K fam x invv invR h1 hloc C eM)
    (g : (ZMod (4 * ((ctrlD P : ℕ+) : ℕ)))ˣ) :
    katoArtinSig (4 * ((ctrlD P : ℕ+) : ℕ)) (katoUnitsCast _ g) P.s =
      ((ctrlPsiN P (katoUnitsCast _ g) : ℤˣ) : ℤ) • P.s :=
  ctrl_hs P (katoUnitsCast _ g)

/-- **`σ_g s = ψ_N(g) · s`** for `g ∈ (ℤ/4d)ˣ`, with `σ_g = cycSigma (4d) g`. -/
theorem ctrl_cycSigma_s (P : EllKatoCore K fam x invv invR h1 hloc C eM)
    (g : (ZMod (4 * ((ctrlD P : ℕ+) : ℕ)))ˣ) :
    cycSigma (4 * ((ctrlD P : ℕ+) : ℕ)) g P.s =
      ((ctrlPsiN P (katoUnitsCast _ g) : ℤˣ) : ℤ) • P.s :=
  (congrArg (fun τ => τ P.s) (katoArtinSig_unitsCast (4 * ((ctrlD P : ℕ+) : ℕ)) g)).symm.trans
    (ctrl_hs_units P g)


/-- **The constituent's line `b_U ∈ Fil⁰ D_dR(U)`**, `U = ℚ₂ ⊗ T₂E′(χ)`: `katoS4Line` at level
`4d`, character `ψ_N`, `s = P.s` (eigen-condition `ctrl_hs`), lattice `P.Z.L`. -/
def ctrlBU (P : EllKatoCore K fam x invv invR h1 hloc C eM) :
    Fil (katoRVV (katoRTTwistRep (Ecurve ℓ) (ctrlχ P))) 0 :=
  katoS4Line K.PdDR P.Z.L (4 * ((ctrlD P : ℕ+) : ℕ)) (ctrlPsiN P) (ctrlχ P) (ctrlχ_eq_psiN P) P.s
    (ctrl_hs P) K.PdDR.f₀

/-- **`b_U = rB(√h) · Y₀`**, with `√h = katoQbarEquiv (ctrlCharEmb P.D P.s)`. -/
theorem coe_ctrlBU (P : EllKatoCore K fam x invv invR h1 hloc C eM) :
    ((ctrlBU P : DdR (katoRVV (katoRTTwistRep (Ecurve ℓ) (ctrlχ P)))) :
      BdR 2 ⊗[ℚ_[2]] katoRVV (katoRTTwistRep (Ecurve ℓ) (ctrlχ P))) =
      rB 2 ((katoQbarEquiv (ctrlCharEmb P.D P.s) : algebraicClosure ℚ (PadicAlgCl 2)) :
        PadicAlgCl 2) •
        ((ctrlY0 K : DdR (katoRVV (katoRTTwistRep (Ecurve ℓ) 1))) :
          BdR 2 ⊗[ℚ_[2]] katoRVV (katoRTTwistRep (Ecurve ℓ) 1)) :=
  coe_katoS4Line_rB K.PdDR P.Z.L (4 * ((ctrlD P : ℕ+) : ℕ)) (ctrlPsiN P) (ctrlχ P)
    (ctrlχ_eq_psiN P) P.s (ctrl_hs P) K.PdDR.f₀

/-- **`hproj` at the constituent**: for Kato's rational class `w = katoRRat (katoRPhi (ctrlX P))`
and any `hKm`, if `x = expStar (katoRVV (ctrlRhoN P)) hKm w` satisfies `katoExpStarF_chi`'s
hypothesis `Σ_a ψ_N(a) σ_a(cod x) = κ · (1 ⊗ f₀ ⊗ s)` at level `4d`, then
`D_dR(V(Φ))(x) = (2^{c_L} · κ) · b_U`. -/
theorem ctrl_hproj (P : EllKatoCore K fam x invv invR h1 hloc C eM)
    (hKm : KatoFormulaInput (logChi 2 ⊥) (katoRVV (ctrlRhoN P)))
    (hx : ∑ a : (ZMod (4 * ((ctrlD P : ℕ+) : ℕ)))ˣ,
        (((ctrlPsiN P (katoUnitsCast (4 * ((ctrlD P : ℕ+) : ℕ)) a) : ℤˣ) : ℤ) : ℚ_[2]) •
          katoCycAct K.PdDR.Sf (4 * ((ctrlD P : ℕ+) : ℕ)) a
            (katoCod K.PdDR P.Zl (4 * ((ctrlD P : ℕ+) : ℕ))
              (katoArtinBasisDatum (4 * ((ctrlD P : ℕ+) : ℕ)))
              (expStar (katoRVV (ctrlRhoN P)) hKm (katoRRat (ctrlRhoN P)
                (katoRPhi (ctrlRhoN P) (ctrlHcN P) (fun _ _ => rfl) (ctrlX P))))) =
      P.κ • ((1 : ℚ_[2]) ⊗ₜ[ℚ] (K.PdDR.f₀ ⊗ₜ[ℚ]
        (P.s : CyclotomicField (4 * ((ctrlD P : ℕ+) : ℕ)) ℚ)))) :
    DdR.mapFil0 (katoRVMap (ctrlRhoN P) (katoRTTwistRep (Ecurve ℓ) (ctrlχ P)) (ctrlPhi P))
        (katoRVMap_equivariant _ _ (ctrlPhi_equivariant P))
        (expStar (katoRVV (ctrlRhoN P)) hKm (katoRRat (ctrlRhoN P)
          (katoRPhi (ctrlRhoN P) (ctrlHcN P) (fun _ _ => rfl) (ctrlX P)))) =
      ((2 : ℚ_[2]) ^ katoLatIdx P.Z.L * P.κ) • ctrlBU P :=
  katoS4_hproj K.PdDR (4 * ((ctrlD P : ℕ+) : ℕ)) (ctrlPsiN P) (ctrlχ P) (ctrlχ_eq_psiN P) P.s
    (ctrl_hs P) K.PdDR.f₀ P.Zl P.κ _ hx


end Control

end ZInQ.Manuscript.RC.Even.ExpStar
