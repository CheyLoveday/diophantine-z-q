import ZInQKernel.Contrib.OneProof.K16KatoCod
import ZInQKernel.Contrib.OneProof.K16KatoArtinBasis

/-!
# The Artin basis datum, `cod` at the node, and O1 with only `hK` left

* `katoArtinBasisDatum m : KatoArtinBasisDatum m` from the Artin-basis file (`katoArtinBasis`, `katoArtinY`,
  `katoArtinC`, `katoArtinD`, `katoArtinB0`); its matrix identity `katoArtinBasisDatum_hmap` (PROVED) from
  `katoArtinDdREquiv_mulG`, lane (c)'s `katoArtinPhi_mulG` and `katoArtinBasis_y`.
* **`katoExpStarEquivariant_of_hK`** (PROVED): for `Pd : KatoPeriodDatumDR W` and a node
  `Z : KatoZetaDataLoc W M Pd.toKatoPeriodDatum`, given P1's `hK` on `katoH1locNatV Z.L m` for every `m`, and that the
  node's `expStarF` is the bridge's (`cod := katoCod Pd Z m (katoArtinBasisDatum m)`), O1 holds.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.PAdicHodge ZInQ.Contrib.K16KatoModular ZInQ.Contrib.PAdicHodge.ArtinDdR ZInQ.Contrib.G9.PkgI4
open scoped TensorProduct

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

theorem katoArtinDdREquiv_y (m : ℕ) (l : Fin (Fintype.card (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ)) :
    katoArtinDdREquiv m (katoArtinY m l) = (katoArtinPhi m).symm ((1 : ℚ_[2]) ⊗ₜ katoArtinB0 m l) := by
  rw [katoArtinBasis_y, LinearEquiv.apply_symm_apply]

/-- **The datum's matrix identity** (PROVED). -/
theorem katoArtinBasisDatum_hmap (m : ℕ) [NeZero m] (g : (ZMod m)ˣ)
    (j : Fin (Fintype.card (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ)) :
    DdR.map (katoArtinMulG m (katoUnitsCast m g)) (katoArtinMulG_equivariant m (katoUnitsCast m g))
        (katoArtinY m j) =
      ∑ l, algebraMap ℚ ℚ_[2] ((katoArtinB0 m).repr (katoCycSigma m g (katoArtinB0 m j)) l) • katoArtinY m l := by
  apply (katoArtinDdREquiv m).injective
  apply (katoArtinPhi m).injective
  have h1 := katoArtinDdREquiv_mulG m (katoUnitsCast m g) (katoArtinY m j)
  have h2 := katoArtinPhi_mulG m g ((katoArtinPhi m).symm ((1 : ℚ_[2]) ⊗ₜ katoArtinB0 m j))
  have hsub : (⟨LinearMap.lTensor (PadicAlgCl 2) (mulG ℚ_[2] _ (katoUnitsCast m g))
      ((katoArtinDdREquiv m (katoArtinY m j) : artinInv (E := ℚ_[2]) (Ω := PadicAlgCl 2) (GK 2 ⊥).subtype
        (katoArtinKappa m)) : PadicAlgCl 2 ⊗[ℚ_[2]] W ℚ_[2] _),
      lTensor_mulG_mem _ _ _ (katoArtinDdREquiv m (katoArtinY m j)).2⟩ :
        artinInv (E := ℚ_[2]) (Ω := PadicAlgCl 2) (GK 2 ⊥).subtype (katoArtinKappa m)) =
      ⟨LinearMap.lTensor (PadicAlgCl 2) (mulG ℚ_[2] _ (katoUnitsCast m g))
        (((katoArtinPhi m).symm ((1 : ℚ_[2]) ⊗ₜ katoArtinB0 m j) : artinInv (E := ℚ_[2]) (Ω := PadicAlgCl 2)
          (GK 2 ⊥).subtype (katoArtinKappa m)) : PadicAlgCl 2 ⊗[ℚ_[2]] W ℚ_[2] _),
        lTensor_mulG_mem _ _ _ ((katoArtinPhi m).symm ((1 : ℚ_[2]) ⊗ₜ katoArtinB0 m j)).2⟩ :=
    Subtype.ext (congrArg (fun z : artinInv (E := ℚ_[2]) (Ω := PadicAlgCl 2) (GK 2 ⊥).subtype (katoArtinKappa m) =>
      LinearMap.lTensor (PadicAlgCl 2) (mulG ℚ_[2] _ (katoUnitsCast m g)) (z : PadicAlgCl 2 ⊗[ℚ_[2]] W ℚ_[2] _))
        (katoArtinDdREquiv_y m j))
  have hR : katoArtinPhi m (katoArtinDdREquiv m
      (∑ l, algebraMap ℚ ℚ_[2] ((katoArtinB0 m).repr (katoCycSigma m g (katoArtinB0 m j)) l) • katoArtinY m l)) =
      ∑ l, algebraMap ℚ ℚ_[2] ((katoArtinB0 m).repr (katoCycSigma m g (katoArtinB0 m j)) l) •
        ((1 : ℚ_[2]) ⊗ₜ katoArtinB0 m l) := by
    change (katoArtinPhi m).toLinearMap ((katoArtinDdREquiv m).toLinearMap
      (∑ l, algebraMap ℚ ℚ_[2] ((katoArtinB0 m).repr (katoCycSigma m g (katoArtinB0 m j)) l) • katoArtinY m l)) = _
    rw [map_sum (katoArtinDdREquiv m).toLinearMap, map_sum (katoArtinPhi m).toLinearMap]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [LinearMap.map_smul, LinearMap.map_smul]
    congr 1
    exact (congrArg (katoArtinPhi m) (katoArtinDdREquiv_y m l)).trans (LinearEquiv.apply_symm_apply _ _)
  refine (congrArg (katoArtinPhi m) h1).trans ((congrArg (katoArtinPhi m) hsub).trans (h2.trans ?_))
  rw [LinearEquiv.apply_symm_apply, LinearMap.lTensor_tmul, AlgEquiv.toLinearMap_apply, hR]
  conv_lhs => rw [← (katoArtinB0 m).sum_repr (katoCycSigma m g (katoArtinB0 m j))]
  rw [TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [TensorProduct.tmul_smul, algebraMap_smul]

/-- **The Artin basis datum at level `m`.** -/
def katoArtinBasisDatum (m : ℕ) : KatoArtinBasisDatum m where
  k := Fintype.card (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ
  w := katoArtinBasis m
  y := katoArtinY m
  C := katoArtinC m
  D := katoArtinD m
  hy := katoArtinY_eq m
  hCD := katoArtinCD m
  hDC := katoArtinDC m
  b := katoArtinB0 m
  hmap g j := katoArtinBasisDatum_hmap m g j

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} {M : ℕ} [NeZero M]

/-- **O1 with only P1's `hK` left** (PROVED). -/
theorem katoExpStarEquivariant_of_hK (Pd : KatoPeriodDatumDR W) (Z : KatoZetaDataLoc W M Pd.toKatoPeriodDatum)
    (ψ : GK 2 ⊥ →* Multiplicative ℚ_[2])
    (hK : ∀ m : ℕ, KatoFormulaInput ψ (katoH1locNatV Z.L (Nat.toPNat' m)))
    (hZ : ∀ m, Z.expStarF m = (katoExpStarBridgeOfCod Z ψ hK (fun m => katoCod Pd Z m (katoArtinBasisDatum m))
      (fun m _ g y => katoCod_act Pd Z m (katoArtinBasisDatum m) g y)).expStarF m) :
    KatoExpStarEquivariant Z :=
  katoExpStarEquivariant_of_cod Z ψ hK _ _ hZ

end ZInQ.Manuscript.RC.KatoSupport
