import ZInQKernel.Contrib.OneProof.K16KatoInducedTensor
import ZInQKernel.Contrib.OneProof.K16KatoExpStarBridgeDom
import ZInQKernel.Contrib.PAdicHodge.DeRhamTensor

/-!
# The bridge's target identification `cod` and its intertwining `cod_act`

For a node `Z : KatoZetaDataLoc W M Pd.toKatoPeriodDatum` (`Pd : KatoPeriodDatumDR W`) and a level `m`, from a
**basis datum** `B : KatoArtinBasisDatum m` for the Artin factor `W_m = katoArtinRep m` (a `ℚ₂`-basis `w`, elements
`y j ∈ D_dR(W_m)` with `B_dR⁺`-matrices `C`, `D` inverse to each other — lane (a)'s finite-image datum — together with a
`ℚ`-basis `b` of `ℚ(ζ_m)` such that `D_dR([g])` acts on `y` by the matrix of `σ_g` in `b`):

  `katoCod Pd Z B : Fil⁰ D_dR(V_m) ≃ₗ[ℚ₂] ℚ₂ ⊗_ℚ (S(f) ⊗_ℚ ℚ(ζ_m))`
  `= (coordinates in b) ∘ (cmpF at Z.L)⁻¹ⁿ ∘ (lane (a)'s filZeroTensorEquiv)⁻¹`,

with `V_m = katoH1locNatV Z.L m ≅ katoVf1 Z.L ⊗ W_m` (`katoInducedTensor`).

* **`katoCod_act`** (PROVED): `katoCod (D_dR(id ⊗ [g]) y) = σ_g (katoCod y)` — from lane (a)'s Pi-form naturality
  `filZeroTensorMap_natural` at `f = [g]`, `F' = katoShapMulGQ g` (hcomm = `katoInducedTensor_mulG`) and the datum's
  matrix identity.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.PAdicHodge ZInQ.Contrib.K16KatoModular ZInQ.Contrib.PAdicHodge.ArtinDdR ZInQ.Contrib.G9.PkgI4
open scoped TensorProduct

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

theorem katoArtinMulG_equivariant (m : ℕ) (g : (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ) :
    ∀ σ x, katoArtinMulG m g ((katoArtinRep m).ρ σ x) = (katoArtinRep m).ρ σ (katoArtinMulG m g x) :=
  fun σ x => katoArtinRep_mulG_equivariant m g σ x

/-- **A basis datum for the Artin factor at level `m`** (supplied by the Artin-basis file). -/
structure KatoArtinBasisDatum (m : ℕ) where
  k : ℕ
  w : Module.Basis (Fin k) ℚ_[2] (katoArtinRep m)
  y : Fin k → DdR (katoArtinRep m)
  C : Fin k → Fin k → BDeRhamPlus 𝓞_ℂ_[2] 2
  D : Fin k → Fin k → BDeRhamPlus 𝓞_ℂ_[2] 2
  hy : ∀ j, ((y j : DdR (katoArtinRep m)) : BdR 2 ⊗[ℚ_[2]] katoArtinRep m) =
    ∑ i, algebraMap (BDeRhamPlus 𝓞_ℂ_[2] 2) (BdR 2) (C j i) ⊗ₜ w i
  hCD : ∀ j l, ∑ i, C j i * D i l = if j = l then 1 else 0
  hDC : ∀ i i', ∑ l, D i l * C l i' = if i = i' then 1 else 0
  /-- a `ℚ`-basis of `ℚ(ζ_m)` -/
  b : Module.Basis (Fin k) ℚ (CyclotomicField m ℚ)
  /-- `D_dR([g])` acts on `y` by the matrix of `σ_g` in `b` -/
  hmap : ∀ [NeZero m] (g : (ZMod m)ˣ) (j : Fin k),
    DdR.map (katoArtinMulG m (katoUnitsCast m g)) (katoArtinMulG_equivariant m (katoUnitsCast m g)) (y j) =
      ∑ l, algebraMap ℚ ℚ_[2] (b.repr (katoCycSigma m g (b j)) l) • y l

variable {E' : WeierstrassCurve ℚ} {W : KatoNewformRep E'}

/-- The coordinates `ℚ₂ ⊗_ℚ (S ⊗_ℚ F) ≃ (Fin k → ℚ₂ ⊗_ℚ S)` in a `ℚ`-basis `b` of `F`. -/
def katoCodCoord (S : Type) [AddCommGroup S] [Module ℚ S] {F : Type} [AddCommGroup F] [Module ℚ F] {k : ℕ}
    (b : Module.Basis (Fin k) ℚ F) :
    (Fin k → TensorProduct ℚ ℚ_[2] S) ≃ₗ[ℚ_[2]] TensorProduct ℚ ℚ_[2] (TensorProduct ℚ S F) :=
  (TensorProduct.piRight ℚ ℚ_[2] ℚ_[2] (fun _ : Fin k => S)).symm.trans
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℚ_[2] ℚ_[2])
      ((TensorProduct.equivFinsuppOfBasisRight b).trans (Finsupp.linearEquivFunOnFinite ℚ S (Fin k))).symm)

theorem katoCodCoord_single (S : Type) [AddCommGroup S] [Module ℚ S] {F : Type} [AddCommGroup F] [Module ℚ F]
    {k : ℕ} (b : Module.Basis (Fin k) ℚ F) (j : Fin k) (q : ℚ_[2]) (s : S) :
    katoCodCoord S b (Pi.single j (q ⊗ₜ s)) = q ⊗ₜ (s ⊗ₜ b j) := by
  rw [katoCodCoord, LinearEquiv.trans_apply, TensorProduct.piRight_symm_single,
    TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply]
  congr 1
  rw [LinearEquiv.symm_trans_apply, Finsupp.linearEquivFunOnFinite_symm_single,
    TensorProduct.equivFinsuppOfBasisRight_symm_apply]
  exact Finsupp.sum_single_index (TensorProduct.zero_tmul _ _)

/-- The matrix action `c ↦ (l ↦ Σ_j A j l • c j)` on coordinates. -/
def katoCodMat {S : Type} [AddCommGroup S] [Module ℚ S] {k : ℕ} (A : Fin k → Fin k → ℚ) :
    (Fin k → TensorProduct ℚ ℚ_[2] S) →ₗ[ℚ] (Fin k → TensorProduct ℚ ℚ_[2] S) where
  toFun c l := ∑ j, A j l • c j
  map_add' c c' := funext fun l => by
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' r c := funext fun l => by
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_comm (A _ l) r]

/-- **`σ_g` in coordinates** (PROVED): `σ_g ∘ coord = coord ∘ (matrix of σ_g in b)`. -/
theorem katoCodCoord_cycAct (S : Type) [AddCommGroup S] [Module ℚ S] (m : ℕ) [NeZero m] {k : ℕ}
    (b : Module.Basis (Fin k) ℚ (CyclotomicField m ℚ)) (g : (ZMod m)ˣ) (c : Fin k → TensorProduct ℚ ℚ_[2] S) :
    katoCycAct S m g (katoCodCoord S b c) =
      katoCodCoord S b (katoCodMat (fun j l => b.repr (katoCycSigma m g (b j)) l) c) := by
  have h : katoCycAct S m g ∘ₗ ((katoCodCoord S b).toLinearMap.restrictScalars ℚ) =
      ((katoCodCoord S b).toLinearMap.restrictScalars ℚ) ∘ₗ
        katoCodMat (fun j l => b.repr (katoCycSigma m g (b j)) l) := by
    refine LinearMap.pi_ext fun j t => ?_
    induction t using TensorProduct.inductionOn with
    | tmul q s =>
      simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearEquiv.coe_coe]
      rw [katoCodCoord_single]
      have hc : katoCodMat (S := S) (fun j l => b.repr (katoCycSigma m g (b j)) l) (Pi.single j (q ⊗ₜ s)) =
          ∑ l, Pi.single l ((b.repr (katoCycSigma m g (b j)) l : ℚ) • (q ⊗ₜ s)) := by
        funext l'
        simp only [katoCodMat, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.single_apply,
          smul_ite, smul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [hc, map_sum]
      show LinearMap.lTensor ℚ_[2] (LinearMap.lTensor S (katoCycSigma m g).toLinearMap) (q ⊗ₜ (s ⊗ₜ b j)) = _
      rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, AlgEquiv.toLinearMap_apply,
        ← b.sum_repr (katoCycSigma m g (b j)), TensorProduct.tmul_sum, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [TensorProduct.smul_tmul', katoCodCoord_single, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul', b.sum_repr]
    | add x y hx hy => rw [Pi.single_add, map_add, map_add, hx, hy]
  exact LinearMap.congr_fun h c

variable [E'.IsElliptic] {M : ℕ} [NeZero M] {Pd₀ : KatoPeriodDatum W}

/-- Lane (a)'s Fil⁰ tensor equivalence at `V_m ≅ katoVf1 Z.L ⊗ W_m`. -/
def katoCodE (Z : KatoZetaDataLoc W M Pd₀) (m : ℕ) (B : KatoArtinBasisDatum m) :
    (Fin B.k → Fil (katoVf1 Z.L) 0) ≃ₗ[ℚ_[2]] Fil (katoH1locNatV Z.L (Nat.toPNat' m)) 0 :=
  filZeroTensorEquiv (katoInducedTensor Z.L m) (katoInducedTensor_equivariant Z.L m) B.w B.y B.C B.D B.hy B.hCD
    B.hDC

/-- `cmpF⁻¹` coordinatewise. -/
def katoCodP (Pd : KatoPeriodDatumDR W) (L : KatoLattice W) (k : ℕ) :
    (Fin k → Fil (katoVf1 L) 0) ≃ₗ[ℚ_[2]] (Fin k → TensorProduct ℚ ℚ_[2] Pd.Sf) :=
  LinearEquiv.piCongrRight fun _ => (Pd.cmpFAt L).symm

/-- **The target identification** `Fil⁰ D_dR(V_m) ≃ ℚ₂ ⊗_ℚ (S(f) ⊗_ℚ ℚ(ζ_m))` (module docstring). -/
def katoCod (Pd : KatoPeriodDatumDR W) (Z : KatoZetaDataLoc W M Pd.toKatoPeriodDatum) (m : ℕ)
    (B : KatoArtinBasisDatum m) :
    Fil (katoH1locNatV Z.L (Nat.toPNat' m)) 0 ≃ₗ[ℚ_[2]]
      TensorProduct ℚ ℚ_[2] (TensorProduct ℚ Pd.Sf (CyclotomicField m ℚ)) :=
  ((katoCodE Z m B).symm.trans (katoCodP Pd Z.L B.k)).trans (katoCodCoord Pd.Sf B.b)

theorem katoCod_apply (Pd : KatoPeriodDatumDR W) (Z : KatoZetaDataLoc W M Pd.toKatoPeriodDatum) (m : ℕ)
    (B : KatoArtinBasisDatum m) (y : Fil (katoH1locNatV Z.L (Nat.toPNat' m)) 0) :
    katoCod Pd Z m B y = katoCodCoord Pd.Sf B.b (katoCodP Pd Z.L B.k ((katoCodE Z m B).symm y)) :=
  rfl

omit [E'.IsElliptic] in
-- Elaborating the `Fil (katoVf1 L) 0`-valued sum through `katoCodP` (measured minimum: 450000 passes, 400000 fails).
set_option maxHeartbeats 450000 in
theorem katoCodP_mat (Pd : KatoPeriodDatumDR W) (L : KatoLattice W) {k : ℕ} (A : Fin k → Fin k → ℚ)
    (x : Fin k → Fil (katoVf1 L) 0) :
    katoCodP Pd L k (fun l => ∑ j, algebraMap ℚ ℚ_[2] (A j l) • x j) = katoCodMat A (katoCodP Pd L k x) := by
  funext l
  change (Pd.cmpFAt L).symm.toLinearMap (∑ j, algebraMap ℚ ℚ_[2] (A j l) • x j) =
    ∑ j, A j l • (Pd.cmpFAt L).symm.toLinearMap (x j)
  rw [map_sum (Pd.cmpFAt L).symm.toLinearMap]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.map_smul, algebraMap_smul]

theorem katoCod_act_aux (Pd : KatoPeriodDatumDR W) (Z : KatoZetaDataLoc W M Pd.toKatoPeriodDatum) (m : ℕ)
    (B : KatoArtinBasisDatum m) [NeZero m] (g : (ZMod m)ˣ) (x : Fin B.k → Fil (katoVf1 Z.L) 0) :
    katoCod Pd Z m B (DdR.mapFil0 (katoShapMulGQ Z.L (Nat.toPNat' m) (katoUnitsCast m g))
      (katoShapMulGQ_equivariant Z.L (Nat.toPNat' m) (katoUnitsCast m g)) (katoCodE Z m B x)) =
      katoCycAct Pd.Sf m g (katoCod Pd Z m B (katoCodE Z m B x)) := by
  have nat : DdR.mapFil0 (katoShapMulGQ Z.L (Nat.toPNat' m) (katoUnitsCast m g))
      (katoShapMulGQ_equivariant Z.L (Nat.toPNat' m) (katoUnitsCast m g)) (katoCodE Z m B x) =
      katoCodE Z m B (fun l => ∑ j, algebraMap ℚ ℚ_[2] (B.b.repr (katoCycSigma m g (B.b j)) l) • x j) :=
    filZeroTensorMap_natural (katoInducedTensor Z.L m) (katoInducedTensor_equivariant Z.L m) B.w B.y
      B.C B.hy (katoInducedTensor Z.L m) (katoInducedTensor_equivariant Z.L m) B.w B.y B.C B.hy
      (katoArtinMulG m (katoUnitsCast m g)) (katoArtinMulG_equivariant m (katoUnitsCast m g))
      (katoShapMulGQ Z.L (Nat.toPNat' m) (katoUnitsCast m g))
      (katoShapMulGQ_equivariant Z.L (Nat.toPNat' m) (katoUnitsCast m g))
      (fun v w => katoInducedTensor_mulG Z.L m (katoUnitsCast m g) v w)
      (fun j l => algebraMap ℚ ℚ_[2] (B.b.repr (katoCycSigma m g (B.b j)) l)) (B.hmap g) x
  calc katoCod Pd Z m B (DdR.mapFil0 (katoShapMulGQ Z.L (Nat.toPNat' m) (katoUnitsCast m g))
        (katoShapMulGQ_equivariant Z.L (Nat.toPNat' m) (katoUnitsCast m g)) (katoCodE Z m B x))
      = katoCodCoord Pd.Sf B.b (katoCodP Pd Z.L B.k ((katoCodE Z m B).symm (katoCodE Z m B
          (fun l => ∑ j, algebraMap ℚ ℚ_[2] (B.b.repr (katoCycSigma m g (B.b j)) l) • x j)))) :=
        congrArg (fun z => katoCodCoord Pd.Sf B.b (katoCodP Pd Z.L B.k ((katoCodE Z m B).symm z))) nat
    _ = katoCodCoord Pd.Sf B.b (katoCodP Pd Z.L B.k
          (fun l => ∑ j, algebraMap ℚ ℚ_[2] (B.b.repr (katoCycSigma m g (B.b j)) l) • x j)) :=
        congrArg (fun z => katoCodCoord Pd.Sf B.b (katoCodP Pd Z.L B.k z)) ((katoCodE Z m B).symm_apply_apply _)
    _ = katoCodCoord Pd.Sf B.b (katoCodMat (fun j l => B.b.repr (katoCycSigma m g (B.b j)) l)
          (katoCodP Pd Z.L B.k x)) :=
        congrArg (katoCodCoord Pd.Sf B.b) (katoCodP_mat Pd Z.L _ x)
    _ = katoCycAct Pd.Sf m g (katoCodCoord Pd.Sf B.b (katoCodP Pd Z.L B.k x)) :=
        (katoCodCoord_cycAct Pd.Sf m B.b g _).symm
    _ = katoCycAct Pd.Sf m g (katoCod Pd Z m B (katoCodE Z m B x)) :=
        congrArg (fun z => katoCycAct Pd.Sf m g (katoCodCoord Pd.Sf B.b (katoCodP Pd Z.L B.k z)))
          ((katoCodE Z m B).symm_apply_apply x).symm

/-- **`cod` intertwines `D_dR(id ⊗ [g])` with `σ_g`** (PROVED). -/
theorem katoCod_act (Pd : KatoPeriodDatumDR W) (Z : KatoZetaDataLoc W M Pd.toKatoPeriodDatum) (m : ℕ)
    (B : KatoArtinBasisDatum m) [NeZero m] (g : (ZMod m)ˣ)
    (y : Fil (katoH1locNatV Z.L (Nat.toPNat' m)) 0) :
    katoCod Pd Z m B (DdR.mapFil0 (katoShapMulGQ Z.L (Nat.toPNat' m) (katoUnitsCast m g))
      (katoShapMulGQ_equivariant Z.L (Nat.toPNat' m) (katoUnitsCast m g)) y) =
      katoCycAct Pd.Sf m g (katoCod Pd Z m B y) := by
  have h := katoCod_act_aux Pd Z m B g ((katoCodE Z m B).symm y)
  have hy : katoCodE Z m B ((katoCodE Z m B).symm y) = y := (katoCodE Z m B).apply_symm_apply y
  exact (congrArg (fun z => katoCod Pd Z m B (DdR.mapFil0 (katoShapMulGQ Z.L (Nat.toPNat' m) (katoUnitsCast m g))
    (katoShapMulGQ_equivariant Z.L (Nat.toPNat' m) (katoUnitsCast m g)) z)) hy).symm.trans
      (h.trans (congrArg (fun z => katoCycAct Pd.Sf m g (katoCod Pd Z m B z)) hy))

end ZInQ.Manuscript.RC.KatoSupport
