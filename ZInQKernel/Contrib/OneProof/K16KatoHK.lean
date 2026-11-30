import ZInQKernel.Contrib.OneProof.K16KatoCodInst
import ZInQKernel.Contrib.PAdicHodge.KatoFormulaLeaf
import ZInQKernel.Contrib.PAdicHodge.DeRhamTensor

/-!
# P1's `hK` on the induced representation, and O1 from Tate–Sen

* `katoVf1_finiteDimensional` (PROVED); `katoH1locNatV_isDeRham` (PROVED): `V(f)(1)` de Rham ⇒ `V_m` de Rham, by lane (a)'s
  `isDeRham_of_tensor` at `katoInducedTensor` with the Artin basis datum and lane (c)'s `bdRInvK_clean 2 ⊥`.
* `katoH1locNatV_katoFormulaInput` (PROVED): `TateSenH1` and `V(f)(1)` de Rham ⇒ `KatoFormulaInput (logChi 2 ⊥) V_m`, by
  the six-term lane's `katoFormulaLeaf_of_tateSen'` with C2's `katoH1locNatV_t2Space` / `_isContAct`.
* **`katoExpStarEquivariant_of_tateSen`** (PROVED): O1 for a node whose `expStarF` is the bridge's, given `TateSenH1`
  (Fontaine, Astérisque 295, Thm 1.2 i) p. 12 / Prop. 2.15 p. 43) and `IsDeRham (katoVf1 Z.L)` (Kato 9.4, p. 188:
  "`V_{F_λ}(f)` is a de Rham representation of `Gal(ℚ̄_p/ℚ_p)`").
-/

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.PAdicHodge ZInQ.Contrib.K16KatoModular
open scoped TensorProduct

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {E' : WeierstrassCurve ℚ} {W : KatoNewformRep E'}

theorem katoVf1_finiteDimensional (L : KatoLattice W) : FiniteDimensional ℚ_[2] (katoVf1 L) :=
  haveI := katoShapL_free L
  haveI := katoShapL_finite L
  inferInstanceAs (Module.Finite ℚ_[2] (ℚ_[2] ⊗[ℤ_[2]] L.L))

attribute [local instance] katoVf1_finiteDimensional

/-- **`V_m` is de Rham** (PROVED) when `V(f)(1)` is. -/
theorem katoH1locNatV_isDeRham (L : KatoLattice W) (m : ℕ) (hdR : IsDeRham (katoVf1 L)) :
    haveI := katoH1locNatV_finiteDimensional L (Nat.toPNat' m)
    IsDeRham (katoH1locNatV L (Nat.toPNat' m)) :=
  haveI := katoArtinRep_finiteDimensional m
  haveI := katoH1locNatV_finiteDimensional L (Nat.toPNat' m)
  isDeRham_of_tensor (katoInducedTensor L m) (katoInducedTensor_equivariant L m) (katoArtinBasis m) (katoArtinY m)
    (katoArtinC m) (katoArtinD m) (katoArtinY_eq m) (katoArtinCD m) (katoArtinDC m) (bdRInvK_clean 2 ⊥) hdR

/-- **P1's `hK` on `V_m`** (PROVED from Tate–Sen and `V(f)(1)` de Rham). -/
theorem katoH1locNatV_katoFormulaInput [E'.IsElliptic] (hTS : TateSenH1) (L : KatoLattice W) (m : ℕ)
    (hdR : IsDeRham (katoVf1 L)) : KatoFormulaInput (logChi 2 ⊥) (katoH1locNatV L (Nat.toPNat' m)) :=
  haveI := katoH1locNatV_finiteDimensional L (Nat.toPNat' m)
  haveI := katoH1locNatV_t2Space L (Nat.toPNat' m)
  katoFormulaLeaf_of_tateSen' hTS 2 ⊥ (katoH1locNatV L (Nat.toPNat' m)) (katoH1locNatV_isContAct L (Nat.toPNat' m))
    (katoH1locNatV_isDeRham L m hdR)

variable [E'.IsElliptic] {M : ℕ} [NeZero M]

/-- **O1 from Tate–Sen** (PROVED). -/
theorem katoExpStarEquivariant_of_tateSen (Pd : KatoPeriodDatumDR W) (Z : KatoZetaDataLoc W M Pd.toKatoPeriodDatum)
    (hTS : TateSenH1) (hdR : IsDeRham (katoVf1 Z.L))
    (hZ : ∀ m, Z.expStarF m = (katoExpStarBridgeOfCod Z (logChi 2 ⊥)
      (fun m => katoH1locNatV_katoFormulaInput hTS Z.L m hdR)
      (fun m => katoCod Pd Z m (katoArtinBasisDatum m))
      (fun m _ g y => katoCod_act Pd Z m (katoArtinBasisDatum m) g y)).expStarF m) :
    KatoExpStarEquivariant Z :=
  katoExpStarEquivariant_of_hK Pd Z (logChi 2 ⊥) (fun m => katoH1locNatV_katoFormulaInput hTS Z.L m hdR) hZ

end ZInQ.Manuscript.RC.KatoSupport
