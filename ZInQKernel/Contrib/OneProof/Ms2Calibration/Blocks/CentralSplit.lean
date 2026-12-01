import ZInQKernel.Contrib.RC53Assist.Calibration.GenuineLocalBlocks
import ZInQKernel.Contrib.OneProof.Ms2Calibration.Blocks.TameModel

/-!
# The central splitting `hDW` of the local-block model, from the central quotient length

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-central-calibration` (tex 3987–4141),
the central specialization at the moving prime (tex 4066–4080) and the splitting of the tame
model at augmentation (tex 3483–3485, file `TameModel`).

The block fields of `GenuineLocalBlockModel` ask for a factorization over `ℚ₂[[t]]`
`D_W = P_W · diag(twoPlaceBlock Fr r z z', B_act)^{e_W} · Q_W` with `v₂ det P_W(0) = v₂ det Q_W(0) = 0`,
`Fr(0) = Fr_ℤ` integral of trace `a_r` and determinant `r`, `z(0) = z'(0) = χ`, `B_act(0) = 2 · 1`.

* `CentralBlockSplit DW r a χ ω FrZ` (definition, data): exactly these fields of
  `GenuineLocalBlockModel` (same names and types), for a given integral Frobenius `FrZ`.
* `constBlock` (definition): the central block `diag(χ Fr_ℤ − r, χ Fr_ℤ − r, 2 · 1)^{e_W}` over `ℚ₂`;
  `constBlock_det_valuation` (PROVED): its determinant has valuation `2 v₂ N + 4ω`,
  `N = r + 1 − χ a_r`.
* **`centralBlockSplit_of_length`** (PROVED): for the genuine integral Frobenius `FrZ` (any
  integral matrix of trace `a_r` and determinant `r`, `r` odd, `χ = ±1`, `N ≠ 0`) and any `D_W`
  whose central determinant has the manuscript's quotient length `v₂ det D_W(0) = 2 v₂ N + 4ω`,
  the split exists, with `Fr` the constant lift of `FrZ` (the Frobenius of the Tate module does
  not depend on `t`; the variable `t` enters only through the moving character, which is trivial
  at the centre), `z = z' = χ`, `B_act = 2 · 1`, `P_W = 1` and
  `Q_W = (central block)⁻¹ · D_W`. Nothing about `D_W` is replaced: `D_W` is the leaf's own block.
* **`length_of_centralBlockSplit`** (PROVED, the existing `hδ_of_local_blocks`) and
  **`centralBlockSplit_iff_length`** (PROVED): the split exists iff the central quotient length is
  `2 v₂ N + 4ω`. So the power-series field `hDW` carries exactly the information of the
  quotient length (tex 4066–4080); it is not stronger than the manuscript's central statement.

Kinds: definitions and PROVED theorems.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Calibration.Blocks

open Matrix ZInQ.Manuscript.RC
open ZInQ.Contrib.CloudB3RC53.CommonCoordinate (twoPlaceBlock)

/-- **The block fields of the local-block model** for a given integral Frobenius `FrZ` (the same
names and types as the fields `Fr` … `hFrZ` of `GenuineLocalBlockModel`). Definition (data). -/
structure CentralBlockSplit {κ : Type} [Fintype κ] [DecidableEq κ]
    (DW : Matrix κ κ (PowerSeries ℚ_[2])) (rmov : ℕ) (amov chimov : ℤ) (ω : ℕ)
    (FrZ : Matrix (Fin 2) (Fin 2) ℤ_[2]) where
  /-- the Frobenius at the moving prime, over `ℚ₂[[t]]` -/
  Fr : Matrix (Fin 2) (Fin 2) (PowerSeries ℚ_[2])
  /-- its central value has trace `a_r` -/
  hFtr : (Fr.map central).trace = (amov : ℚ_[2])
  /-- its central value has determinant `r` -/
  hFdet : (Fr.map central).det = (rmov : ℚ_[2])
  /-- the change of basis on the left -/
  PW : Matrix κ κ (PowerSeries ℚ_[2])
  /-- the change of basis on the right -/
  QW : Matrix κ κ (PowerSeries ℚ_[2])
  /-- the relabelling of the quotient block by the moving and active places -/
  eW : κ ≃ (Fin 2 ⊕ Fin 2) ⊕ Fin (4 * ω)
  /-- the moving scalar at the first place above `r` -/
  zmov : PowerSeries ℚ_[2]
  /-- the moving scalar at the second place above `r` -/
  zmov' : PowerSeries ℚ_[2]
  /-- the block at the active places -/
  Bact : Matrix (Fin (4 * ω)) (Fin (4 * ω)) (PowerSeries ℚ_[2])
  /-- the quotient block is the direct sum of the local blocks, up to the changes of basis -/
  hDW : DW = PW * (fromBlocks (twoPlaceBlock Fr (rmov : PowerSeries ℚ_[2]) zmov zmov') 0 0
    Bact).submatrix eW eW * QW
  /-- the left change of basis has a unit determinant at the centre -/
  hPW : v2 (central PW.det) = 0
  /-- the right change of basis has a unit determinant at the centre -/
  hQW : v2 (central QW.det) = 0
  /-- the first moving scalar is `χ` at the centre -/
  hzmov : central zmov = chimov
  /-- the second moving scalar is `χ` at the centre -/
  hzmov' : central zmov' = chimov
  /-- the active block is `2 · 1` at the centre -/
  hact : Bact.map central = (2 : ℚ_[2]) • (1 : Matrix (Fin (4 * ω)) (Fin (4 * ω)) ℚ_[2])
  /-- the central Frobenius is the given integral Frobenius -/
  hFrZ : Fr.map central = FrZ.map PadicInt.Coe.ringHom

/-! ### Constant lifts -/

/-- `central` is the constant coefficient. PROVED. -/
theorem central_eq_constantCoeff (u : PowerSeries ℚ_[2]) :
    central u = PowerSeries.constantCoeff u := by
  simp [central, PowerSeries.coeff_zero_eq_constantCoeff]

/-- `central (C x) = x`. PROVED. -/
theorem central_C (x : ℚ_[2]) : central (PowerSeries.C x) = x :=
  PowerSeries.coeff_zero_C x

/-- `central` is multiplicative. PROVED. -/
theorem central_mul (u w : PowerSeries ℚ_[2]) : central (u * w) = central u * central w := by
  simp only [central_eq_constantCoeff, map_mul]

/-- `central` of a determinant is the determinant of the central matrix. PROVED. -/
theorem central_det {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (PowerSeries ℚ_[2])) :
    central M.det = (M.map central).det := by
  have h : (M.map central) = (PowerSeries.constantCoeff : PowerSeries ℚ_[2] →+* ℚ_[2]).mapMatrix M := by
    ext i j
    simp [central_eq_constantCoeff]
  rw [h, ← RingHom.map_det, central_eq_constantCoeff]

/-- The central matrix of a constant lift. PROVED. -/
theorem map_central_C {ι ι' : Type} (M : Matrix ι ι' ℚ_[2]) :
    (M.map PowerSeries.C).map central = M := by
  ext i j
  simp [central_C]

/-- `central det (M.map C) = det M`. PROVED. -/
theorem central_det_C {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℚ_[2]) :
    central (M.map PowerSeries.C).det = M.det := by
  rw [central_det, map_central_C]

/-- `twoPlaceBlock` commutes with ring maps. PROVED. -/
theorem twoPlaceBlock_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (F : Matrix (Fin 2) (Fin 2) A) (q z zi : A) :
    (twoPlaceBlock F q z zi).map f = twoPlaceBlock (F.map f) (f q) (f z) (f zi) := by
  ext (a | a) (b | b) <;>
    simp [twoPlaceBlock, Matrix.one_apply] <;> split_ifs <;> simp

/-! ### The central block -/

/-- **The central block** `diag(χ Fr_ℤ − r, χ Fr_ℤ − r, 2 · 1)^{e_W}` over `ℚ₂`. Definition. -/
def constBlock {κ : Type} (ω : ℕ) (eW : κ ≃ (Fin 2 ⊕ Fin 2) ⊕ Fin (4 * ω))
    (FrZ : Matrix (Fin 2) (Fin 2) ℤ_[2]) (rmov : ℕ) (chimov : ℤ) : Matrix κ κ ℚ_[2] :=
  (fromBlocks (twoPlaceBlock (FrZ.map PadicInt.Coe.ringHom) (rmov : ℚ_[2]) (chimov : ℚ_[2])
    (chimov : ℚ_[2])) 0 0 ((2 : ℚ_[2]) • (1 : Matrix (Fin (4 * ω)) (Fin (4 * ω)) ℚ_[2]))).submatrix
    eW eW

/-- The constant-lift data: the block of the split built from `FrZ`, `χ`, `2 · 1` is the constant
lift of the central block. PROVED. -/
theorem lift_block_eq {κ : Type} (ω : ℕ) (eW : κ ≃ (Fin 2 ⊕ Fin 2) ⊕ Fin (4 * ω))
    (FrZ : Matrix (Fin 2) (Fin 2) ℤ_[2]) (rmov : ℕ) (chimov : ℤ) :
    (fromBlocks (twoPlaceBlock ((FrZ.map PadicInt.Coe.ringHom).map PowerSeries.C)
      (rmov : PowerSeries ℚ_[2]) (PowerSeries.C (chimov : ℚ_[2])) (PowerSeries.C (chimov : ℚ_[2])))
      0 0 (((2 : ℚ_[2]) • (1 : Matrix (Fin (4 * ω)) (Fin (4 * ω)) ℚ_[2])).map PowerSeries.C)).submatrix
      eW eW = (constBlock ω eW FrZ rmov chimov).map PowerSeries.C := by
  rw [constBlock, ← Matrix.submatrix_map, Matrix.fromBlocks_map, twoPlaceBlock_map, map_natCast,
    Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _)]

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- **The determinant of the central block has valuation `2 v₂ N + 4ω`** (tex 4066–4080), from
`hδ_of_local_blocks` at `P = Q = 1`. PROVED. -/
theorem constBlock_det_valuation (ω : ℕ) (eW : κ ≃ (Fin 2 ⊕ Fin 2) ⊕ Fin (4 * ω))
    (FrZ : Matrix (Fin 2) (Fin 2) ℤ_[2]) (rmov : ℕ) (amov chimov : ℤ)
    (htr : FrZ.trace = (amov : ℤ_[2])) (hdet : FrZ.det = (rmov : ℤ_[2])) (hr : Odd rmov)
    (hχ : chimov = 1 ∨ chimov = -1) (hN : (rmov : ℤ) + 1 - chimov * amov ≠ 0) :
    v2 (constBlock ω eW FrZ rmov chimov).det =
      ((2 * ((padicValInt 2 ((rmov : ℤ) + 1 - chimov * amov) : ℕ) : ℤ) + 4 * (ω : ℤ) : ℤ) :
        WithTop ℤ) := by
  have h := ZInQ.Contrib.CloudB3RC53.Calibration.hδ_of_local_blocks ω
    ((constBlock ω eW FrZ rmov chimov).map PowerSeries.C) 1 1 eW
    ((FrZ.map PadicInt.Coe.ringHom).map PowerSeries.C) rmov (PowerSeries.C (chimov : ℚ_[2]))
    (PowerSeries.C (chimov : ℚ_[2]))
    (((2 : ℚ_[2]) • (1 : Matrix (Fin (4 * ω)) (Fin (4 * ω)) ℚ_[2])).map PowerSeries.C)
    (by rw [lift_block_eq, Matrix.one_mul, Matrix.mul_one])
    (by rw [Matrix.det_one, central_eq_constantCoeff, map_one]; exact AddValuation.map_one _)
    (by rw [Matrix.det_one, central_eq_constantCoeff, map_one]; exact AddValuation.map_one _)
    (FrZ.map PadicInt.Coe.ringHom) hr amov chimov hχ
    (by rw [← AddMonoidHom.map_trace]
        exact (congrArg PadicInt.Coe.ringHom htr).trans (map_intCast _ _))
    (by rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hdet]; exact map_natCast _ _)
    hN (map_central_C _) (central_C _) (central_C _) (map_central_C _)
  rwa [central_det_C] at h

/-- **The split from the central quotient length** (tex 3483–3485, 4066–4080). PROVED. -/
def centralBlockSplit_of_length {DW : Matrix κ κ (PowerSeries ℚ_[2])} {rmov : ℕ}
    {amov chimov : ℤ} {ω : ℕ} (FrZ : Matrix (Fin 2) (Fin 2) ℤ_[2])
    (htr : FrZ.trace = (amov : ℤ_[2])) (hdet : FrZ.det = (rmov : ℤ_[2])) (hr : Odd rmov)
    (hχ : chimov = 1 ∨ chimov = -1) (hN : (rmov : ℤ) + 1 - chimov * amov ≠ 0)
    (eW : κ ≃ (Fin 2 ⊕ Fin 2) ⊕ Fin (4 * ω))
    (hlen : v2 (central DW.det) =
      ((2 * ((padicValInt 2 ((rmov : ℤ) + 1 - chimov * amov) : ℕ) : ℤ) + 4 * (ω : ℤ) : ℤ) :
        WithTop ℤ)) :
    CentralBlockSplit DW rmov amov chimov ω FrZ :=
  have hv := constBlock_det_valuation ω eW FrZ rmov amov chimov htr hdet hr hχ hN
  have hne : (constBlock ω eW FrZ rmov chimov).det ≠ 0 := by
    intro h0
    rw [h0] at hv
    rw [v2, AddValuation.map_zero] at hv
    exact WithTop.top_ne_coe hv
  have hu : IsUnit (constBlock ω eW FrZ rmov chimov).det := isUnit_iff_ne_zero.mpr hne
  { Fr := (FrZ.map PadicInt.Coe.ringHom).map PowerSeries.C
    hFtr := by
      rw [map_central_C, ← AddMonoidHom.map_trace]
      exact (congrArg PadicInt.Coe.ringHom htr).trans (map_intCast _ _)
    hFdet := by
      rw [map_central_C, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hdet]
      exact map_natCast _ _
    PW := 1
    QW := (constBlock ω eW FrZ rmov chimov)⁻¹.map PowerSeries.C * DW
    eW := eW
    zmov := PowerSeries.C (chimov : ℚ_[2])
    zmov' := PowerSeries.C (chimov : ℚ_[2])
    Bact := ((2 : ℚ_[2]) • (1 : Matrix (Fin (4 * ω)) (Fin (4 * ω)) ℚ_[2])).map PowerSeries.C
    hDW := by
      rw [lift_block_eq, Matrix.one_mul, ← Matrix.mul_assoc, ← Matrix.map_mul,
        Matrix.mul_nonsing_inv _ hu, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
    hPW := by rw [Matrix.det_one, central_eq_constantCoeff, map_one]; exact AddValuation.map_one _
    hQW := by
      rw [Matrix.det_mul, central_mul, central_det_C, Matrix.det_nonsing_inv, v2,
        AddValuation.map_mul]
      rw [show Padic.addValuation (central DW.det) =
        Padic.addValuation (constBlock ω eW FrZ rmov chimov).det from hlen.trans hv.symm]
      rw [← AddValuation.map_mul, Ring.inverse_mul_cancel _ hu]
      exact AddValuation.map_one _
    hzmov := central_C _
    hzmov' := central_C _
    hact := map_central_C _
    hFrZ := map_central_C _ }

/-- **The split determines the central quotient length** (the existing `hδ_of_local_blocks`).
PROVED. -/
theorem length_of_centralBlockSplit {DW : Matrix κ κ (PowerSeries ℚ_[2])} {rmov : ℕ}
    {amov chimov : ℤ} {ω : ℕ} {FrZ : Matrix (Fin 2) (Fin 2) ℤ_[2]}
    (S : CentralBlockSplit DW rmov amov chimov ω FrZ) (hr : Odd rmov)
    (hχ : chimov = 1 ∨ chimov = -1) (hN : (rmov : ℤ) + 1 - chimov * amov ≠ 0) :
    v2 (central DW.det) =
      ((2 * ((padicValInt 2 ((rmov : ℤ) + 1 - chimov * amov) : ℕ) : ℤ) + 4 * (ω : ℤ) : ℤ) :
        WithTop ℤ) :=
  ZInQ.Contrib.CloudB3RC53.Calibration.hδ_of_local_blocks ω DW S.PW S.QW S.eW S.Fr rmov S.zmov
    S.zmov' S.Bact S.hDW S.hPW S.hQW (S.Fr.map central) hr amov chimov hχ S.hFtr S.hFdet hN rfl
    S.hzmov S.hzmov' S.hact

/-- **`hDW` is exactly the central quotient length**: for the integral Frobenius `FrZ` of trace
`a_r` and determinant `r` and a relabelling `e_W`, the block fields exist iff
`v₂ det D_W(0) = 2 v₂ N + 4ω` (tex 4066–4080). PROVED. -/
theorem centralBlockSplit_iff_length {DW : Matrix κ κ (PowerSeries ℚ_[2])} {rmov : ℕ}
    {amov chimov : ℤ} {ω : ℕ} (FrZ : Matrix (Fin 2) (Fin 2) ℤ_[2])
    (htr : FrZ.trace = (amov : ℤ_[2])) (hdet : FrZ.det = (rmov : ℤ_[2])) (hr : Odd rmov)
    (hχ : chimov = 1 ∨ chimov = -1) (hN : (rmov : ℤ) + 1 - chimov * amov ≠ 0)
    (eW : κ ≃ (Fin 2 ⊕ Fin 2) ⊕ Fin (4 * ω)) :
    Nonempty (CentralBlockSplit DW rmov amov chimov ω FrZ) ↔
      v2 (central DW.det) =
        ((2 * ((padicValInt 2 ((rmov : ℤ) + 1 - chimov * amov) : ℕ) : ℤ) + 4 * (ω : ℤ) : ℤ) :
          WithTop ℤ) :=
  ⟨fun ⟨S⟩ => length_of_centralBlockSplit S hr hχ hN,
    fun h => ⟨centralBlockSplit_of_length FrZ htr hdet hr hχ hN eW h⟩⟩

end ZInQ.Contrib.OneProof.Ms2Calibration.Blocks
