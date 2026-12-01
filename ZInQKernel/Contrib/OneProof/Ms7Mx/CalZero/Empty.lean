import ZInQKernel.Contrib.OneProof.Ms6Final.EmptyChain.Cal

/-!
# The per-address calibration inputs force a nonzero central slot coordinate

`Ms6Final.EmptyChain.Ms6AddressInputs` (tex 3987–4141) carries, at one address of a final family,
the central primitive model `hPc` at every `t`-expansion of the slot's primitive coordinate, and the
Lemma 8.8 tie `tie` (tex 3940–3985, 4050–4064). The field `tie.acyclic` is a contraction of the
augmented two-term complex `[Λ → Λⁿ → Λⁿ → Λ]` whose end maps are `z_K` and `w_K`. At `t = 0`:

* the contraction gives `∑ₖ h(e₀, k) z_K(k) = 1` and `∑ⱼ w_K(j) h(j, e₃) = 1`, so the central
  vectors `z_K(0)` and `w_K(0)` are nonzero (`exists_central_ne_zero_left`,
  `exists_central_ne_zero_right`);
* the central primitive model at `U` gives `z_P ⊗ w_P = U(0) • adj(…)` with `z_P`, `w_P` extending
  `z_K(0)`, `w_K(0)`, so `U(0) ≠ 0` (`central_ne_zero_of_primitiveModel`); likewise the central
  class functional coordinate gives `u_K(0) ≠ 0` (`central_ne_zero_of_classFunctional`).

Consequences for the inputs `M` at one address:

* `Ms6AddressInputsZero.central_ne_zero`: every `t`-expansion `U` of the slot's primitive
  coordinate has `U(0) ≠ 0`;
* `Ms6AddressInputsZero.central_uK_ne_zero`: the central Kummer coordinate `u_K(0)` is nonzero;
* `Ms6AddressInputsZero.isEmpty_of_uPrim_zero`: **the inputs are empty at an address whose slot
  primitive coordinate is zero.**

Only the fields `hPc`, `tie` (through `tie.acyclic`) and `hKc` are used.

Kinds: all PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.CalZero

open Matrix
open ZInQ.Manuscript.RC (central)
open ZInQ.Contrib.CloudB3RC53.Torsion (Contraction twoTerm FourCx)
open ZInQ.Contrib.OneProof.Ms2Calibration.Blocks (central_eq_constantCoeff)
open ZInQ.Manuscript.RC.Wiring (IsTExpansion)

/-! ### The central specialization -/

/-- `central 0 = 0`. PROVED. -/
theorem central_zero' : central (0 : PowerSeries ℚ_[2]) = 0 := by
  rw [central_eq_constantCoeff, map_zero]

/-- `central 1 = 1`. PROVED. -/
theorem central_one' : central (1 : PowerSeries ℚ_[2]) = 1 := by
  rw [central_eq_constantCoeff, map_one]

/-- `central` is multiplicative. PROVED. -/
theorem central_mul' (a b : PowerSeries ℚ_[2]) : central (a * b) = central a * central b := by
  rw [central_eq_constantCoeff, central_eq_constantCoeff, central_eq_constantCoeff, map_mul]

/-- `central` of a sum of products. PROVED. -/
theorem central_sum_mul {ι : Type*} [Fintype ι] (a b : ι → PowerSeries ℚ_[2]) :
    central (∑ k, a k * b k) = ∑ k, central (a k) * central (b k) := by
  simp only [central_eq_constantCoeff, map_sum, map_mul]

/-! ### Contractions of the augmented two-term complex -/

section Contraction

variable {R : Type*} [CommRing R] {n : ℕ} {D : Matrix (Fin n) (Fin n) R} {z w : Fin n → R}
  {hz : (twoTerm D).d1.mulVec z = 0} {hw : Matrix.vecMul w (twoTerm D).d1 = 0}

/-- **The left end of a contraction**: the end map `z` has a left inverse (the degree-0 diagonal
entry of the even homotopy identity). PROVED. -/
theorem sum_hEO_mul_eq_one (c : Contraction ((twoTerm D).aug z w hz hw).toBased) :
    ∑ k, c.hEO (Sum.inl (Sum.inr ())) (Sum.inl k) * z k = 1 := by
  have h := congrFun (congrFun c.htpy_E (Sum.inl (Sum.inr ()))) (Sum.inl (Sum.inr ()))
  simpa [FourCx.toBased, FourCx.aug, twoTerm, Matrix.mul_apply, Fintype.sum_sum_type,
    Matrix.one_apply] using h

/-- **The right end of a contraction**: the end map `w` has a right inverse (the degree-3
diagonal entry of the odd homotopy identity). PROVED. -/
theorem sum_mul_hEO_eq_one (c : Contraction ((twoTerm D).aug z w hz hw).toBased) :
    ∑ j, w j * c.hEO (Sum.inr j) (Sum.inr (Sum.inr ())) = 1 := by
  have h := congrFun (congrFun c.htpy_O (Sum.inr (Sum.inr ()))) (Sum.inr (Sum.inr ()))
  simpa [FourCx.toBased, FourCx.aug, twoTerm, Matrix.mul_apply, Fintype.sum_sum_type,
    Matrix.one_apply] using h

end Contraction

section CentralEnds

variable {n : ℕ} {D : Matrix (Fin n) (Fin n) (PowerSeries ℚ_[2])}
  {z w : Fin n → PowerSeries ℚ_[2]}
  {hz : (twoTerm D).d1.mulVec z = 0} {hw : Matrix.vecMul w (twoTerm D).d1 = 0}

/-- A contraction of the augmented complex makes the central left end vector nonzero. PROVED. -/
theorem exists_central_ne_zero_left (c : Contraction ((twoTerm D).aug z w hz hw).toBased) :
    ∃ i, central (z i) ≠ 0 := by
  by_contra hcon
  have h1 := congrArg central (sum_hEO_mul_eq_one c)
  rw [central_sum_mul, central_one'] at h1
  have h0 : ∀ k, central (z k) = 0 := fun k => by
    by_contra hk
    exact hcon ⟨k, hk⟩
  simp only [h0, mul_zero, Finset.sum_const_zero] at h1
  exact zero_ne_one h1

/-- A contraction of the augmented complex makes the central right end vector nonzero.
PROVED. -/
theorem exists_central_ne_zero_right (c : Contraction ((twoTerm D).aug z w hz hw).toBased) :
    ∃ j, central (w j) ≠ 0 := by
  by_contra hcon
  have h1 := congrArg central (sum_mul_hEO_eq_one c)
  rw [central_sum_mul, central_one'] at h1
  have h0 : ∀ j, central (w j) = 0 := fun j => by
    by_contra hj
    exact hcon ⟨j, hj⟩
  simp only [h0, zero_mul, Finset.sum_const_zero] at h1
  exact zero_ne_one h1

end CentralEnds

/-! ### The coordinate identities at `t = 0` -/

/-- **The central primitive model forces a nonzero central coordinate** once the central Kummer
vectors are nonzero. PROVED. -/
theorem central_ne_zero_of_primitiveModel {nK : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    {DK : Matrix (Fin nK) (Fin nK) (PowerSeries ℚ_[2])} {zK wK : Fin nK → PowerSeries ℚ_[2]}
    {DW : Matrix κ κ (PowerSeries ℚ_[2])} {U : PowerSeries ℚ_[2]}
    (hM : Ms3Calibration.CentralPrimitiveModelAt DK zK wK DW U)
    {i j : Fin nK} (hi : central (zK i) ≠ 0) (hj : central (wK j) ≠ 0) : central U ≠ 0 := by
  obtain ⟨-, X, zP, wP, hzP, hwP, hP⟩ := hM
  intro hU
  have hP' : vecMulVec zP wP =
      central U • (fromBlocks (DK.map central) X 0 (DW.map central)).adjugate := hP
  have h := congrFun (congrFun hP' (Sum.inl i)) (Sum.inl j)
  rw [vecMulVec_apply, hzP, hwP, Matrix.smul_apply, hU, zero_smul] at h
  exact mul_ne_zero hi hj h

/-- **The class functional coordinate forces a nonzero central coordinate** once the central
Kummer vectors are nonzero. PROVED. -/
theorem central_ne_zero_of_classFunctional {n : ℕ}
    {D : Matrix (Fin n) (Fin n) (PowerSeries ℚ_[2])} {z w : Fin n → PowerSeries ℚ_[2]}
    {u : PowerSeries ℚ_[2]} (h : ZInQ.Manuscript.RC.Central.IsClassFunctionalCoord D z w u)
    {i j : Fin n} (hi : central (z i) ≠ 0) (hj : central (w j) ≠ 0) : central u ≠ 0 := by
  intro hu
  have h' : vecMulVec z w = u • D.adjugate := h
  have e := congrArg central (congrFun (congrFun h' i) j)
  rw [vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, central_mul', central_mul', hu,
    zero_mul] at e
  exact mul_ne_zero hi hj e

/-- The zero coordinate is a `t`-expansion of the zero element. PROVED. -/
theorem isTExpansion_zero_zero : IsTExpansion 0 0 := by
  unfold IsTExpansion
  exact ⟨0, 1, one_ne_zero, by simp, by simp⟩

/-! ### The per-address inputs -/

section Ms6

open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain (Ms6AddressInputs)

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]
  {W : ZInQ.Manuscript.RC.Wiring.WData ℓ}
  {pkg : ZInQ.Contrib.OneProof.Ms5Final.EmptyChain.GenuineSelmerPackageE W}
  {B : ZInQ.Manuscript.RC.Wiring.CalibrationBookProps}
  {hc : ZInQ.Manuscript.RC.CalibrationLeaf.CompanionFacts W.toRCData} {vL : ℤ} {cE : ℕ}
  {hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ →
    q ∣ 2 * ZInQ.Contrib.CloudB3RC53.CST.newformLevel (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)}
  {hT : ZInQ.Contrib.OneProof.Ms6Final.EmptyChain.PackageMovingTraceBoundE pkg cE}
  {hPr : ZInQ.Contrib.OneProof.Ms6Final.EmptyChain.PackagePresentationsE pkg} {hℓ : 0 < ℓ}
  {Pr : ZInQ.Contrib.CloudB3RC53.Prints} {hK1 : ZInQ.Manuscript.RC.KummerCorankOneGlue}
  {hMW : ZInQ.Contrib.RC53Assist.DiskOrders.MordellWeilNumberFieldPrint}
  {Co Ce : ℤ} {F : ZInQ.Manuscript.RC.Family} {hF : W.toRCData.FinalFamilyAt Co Ce F}
  {x : ZInQ.Manuscript.RC.Addr F.b}
  {h1 : ZInQ.Contrib.CloudB3RC53.AnalyticRank (ZInQ.Manuscript.RC.Etw ℓ (F.h x)) 1}
  {h0 : ZInQ.Contrib.CloudB3RC53.AnalyticRank
    (ZInQ.Manuscript.RC.Etw ℓ (F.h x * W.toRCData.kfin)) 0}

namespace Ms6AddressInputsZero

/-- The tie's contraction makes both central Kummer vectors nonzero. PROVED. -/
theorem central_zK_wK (M : Ms6AddressInputs pkg B hc vL cE hN hT hPr hℓ Pr hK1 hMW hF x h1 h0) :
    (∃ i, central (M.zK i) ≠ 0) ∧ (∃ j, central (M.wK j) ≠ 0) :=
  ⟨exists_central_ne_zero_left M.tie.acyclic, exists_central_ne_zero_right M.tie.acyclic⟩

/-- **Every `t`-expansion of the slot's primitive coordinate is nonzero at `t = 0`.** PROVED. -/
theorem central_ne_zero (M : Ms6AddressInputs pkg B hc vL cE hN hT hPr hℓ Pr hK1 hMW hF x h1 h0)
    {u : PowerSeries ℚ_[2]} (hu : IsTExpansion ((pkg.fam Co Ce F hF).addr x).uPrim u) :
    central u ≠ 0 := by
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := central_zK_wK M
  exact central_ne_zero_of_primitiveModel (M.hPc u hu) hi hj

/-- **The central Kummer coordinate is nonzero.** PROVED. -/
theorem central_uK_ne_zero
    (M : Ms6AddressInputs pkg B hc vL cE hN hT hPr hℓ Pr hK1 hMW hF x h1 h0) :
    central M.uK ≠ 0 := by
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := central_zK_wK M
  exact central_ne_zero_of_classFunctional M.hKc hi hj

/-- **The per-address inputs are empty at an address whose slot primitive coordinate is zero.**
PROVED. -/
theorem isEmpty_of_uPrim_zero (h : ((pkg.fam Co Ce F hF).addr x).uPrim = 0) :
    IsEmpty (Ms6AddressInputs pkg B hc vL cE hN hT hPr hℓ Pr hK1 hMW hF x h1 h0) := by
  refine ⟨fun M => ?_⟩
  have hu : IsTExpansion ((pkg.fam Co Ce F hF).addr x).uPrim 0 := by
    rw [h]
    exact isTExpansion_zero_zero
  exact central_ne_zero M hu central_zero'

end Ms6AddressInputsZero

end Ms6

end ZInQ.Contrib.OneProof.Ms7Mx.CalZero
