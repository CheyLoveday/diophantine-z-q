import ZInQKernel.Contrib.OneProof.MsCalibration.Leaf
import ZInQKernel.Contrib.OneProof.Ms2Calibration.Blocks.CentralSplit

/-!
# The primitive-coordinate field `hP`: reduction and isolated gaps

Manuscript `diophantine_zq.tex`, Definition `ex:arith-coordinate` (tex 3877–3892), Proposition
`ex:arith-central-calibration` (tex 3987–4141, the determinant bookkeeping tex 4041–4080), the
support comparison (tex 3486–3494) and the common coordinate (tex 4142–4194).

The leaf field is
`hP : ∀ u, IsTExpansion (pkg.at_ hF x).uPrimG u → IsCoordOn (fromBlocks DK X 0 DW) zP wP u`,
where `uPrimG = limV … 0 ∈ Frac Λ` is the value at `0` of the package's limit chain
(`AddressPackage.uPrimG`) and `IsCoordOn D z w u` means `z ⊗ w = u · adj D`.

* `hP_iff_coord` (PROVED): `IsTExpansion` is unique on the right (`IsTExpansion.unique_right`), so
  for any `U₀` with `IsTExpansion uG U₀` the field is equivalent to the single identity
  `IsCoordOn (fromBlocks DK X 0 DW) zP wP U₀`. `hP_iff_uPrim` (PROVED): for an address package the
  field is equivalent to `IsCoordOn (fromBlocks DK X 0 DW) zP wP (u_{prim,x})`, `u_{prim,x}` the
  data's primitive coordinate (`A.uPrimG_isTExpansion`).
* `det_mul_coord_of_hP` (PROVED, the support triangle `triangular_coord` with `e = 1`): with the
  restrictions `hz`, `hw`, the Kummer coordinate `hKc` and `adj D_K ≠ 0`,
  `det D_W · u_prim = u_K` over `ℚ₂[[t]]`; `central_det_mul_coord` (PROVED): the same at `t = 0`.
* `isCoordOn_central` (PROVED): a coordinate identity over `ℚ₂[[t]]` specializes to `t = 0`.
* **`length_iff_coord_valuation`** (PROVED): given `hP`, the central quotient length
  `v₂ det D_W(0) = L` holds iff `v₂ u_K(0) = L + v₂ u_prim(0)`; hence
  **`centralBlockSplit_iff_coord`** (PROVED): the block fields `hDW` … of the local-block model
  exist iff `v₂ u_K(0) = 2 v₂ N + 4ω + v₂ u_prim(0)`: the field `hDW` is exactly the determinant
  bookkeeping of tex 4041–4080 (the Kummer coordinate minus the local quotient lengths).

Isolated gaps (Lean statements):

* `CentralQuotientLengthGap` (GLUE + PRINT): `v₂ det D_W(0) = 2 v₂ N + 4ω`, i.e. the central
  quotient block of the primitive model is, up to unit determinants, the sum of the two-term
  models of the genuine central local quotients (tex 4066–4080). Printed input: multiplicativity
  of determinants of perfect complexes in exact triangles (F. Knudsen and D. Mumford, Math. Scand.
  39 (1976), 19–55, Theorem 1; UNREAD) and the support change (J. Nekovář, *Selmer complexes*,
  Astérisque 310 (2006), Proposition 7.8.8(ii); UNREAD). The local lengths themselves are already
  proved in the tree from the presentations (`GenuineLocalBlockModel.length_moving`,
  `length_active`).
* `LambdaPrimitiveTriangularModel` (MANUSCRIPT-SCOPE GAP): the `Λ`-level upper triangular two-term
  model of the primitive complex over the Kummer model, with class and functional restricting to
  the Kummer ones and coordinate `u_{prim,x}`. The manuscript supplies the support triangle at the
  moving prime only after central specialization (tex 3486–3488: the support change "is not
  applied ... to `r_i` before central specialization"), so it does not supply this `Λ`-level
  statement at `r_i`.
* `CentralPrimitiveTriangularModel` (PRINT + GLUE): its central specialization, which is what the
  manuscript does supply (tex 4041–4080 with Lemma `ex:arith-central-specialization` and the
  support change); `centralModel_of_lambdaModel` (PROVED): the `Λ`-level model gives the central
  one.

Kinds: definitions (Prop gaps) and PROVED theorems.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Calibration.Blocks

open Matrix ZInQ.Manuscript.RC
open ZInQ.Manuscript.RC.Wiring (IsTExpansion)
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Manuscript.RC.Central (IsClassFunctionalCoord)
open ZInQ.Contrib.CloudB3RC53.CommonCoordinate (IsCoordOn triangular_coord)

/-! ### Reduction of `hP` to one coordinate identity -/

/-- **`hP` is one coordinate identity**: `IsTExpansion` is unique on the right. PROVED. -/
theorem hP_iff_coord {uG : FractionRing Lambda} {U₀ : PowerSeries ℚ_[2]}
    (h₀ : IsTExpansion uG U₀) {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι (PowerSeries ℚ_[2])) (z w : ι → PowerSeries ℚ_[2]) :
    (∀ u : PowerSeries ℚ_[2], IsTExpansion uG u → IsCoordOn D z w u) ↔ IsCoordOn D z w U₀ :=
  ⟨fun h => h U₀ h₀, fun h u hu => by rw [hu.unique_right h₀]; exact h⟩

/-- **`hP` at an address package is the coordinate identity at `u_{prim,x}`.** PROVED. -/
theorem hP_iff_uPrim {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]
    {C : ZInQ.Manuscript.RC.Wiring.TateCoef (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)} {D : RCData ℓ}
    {F : Family} {x : Addr F.b}
    {Ψ : ZInQ.Manuscript.RC.Wiring.GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
    {hU : (U : Filter ℕ) ≤ Filter.cofinite} {h28 : ZInQ.Manuscript.RC.Limits.MilneADT_I_2_8}
    {hI : ZInQ.Manuscript.RC.Local.IwasawaGenerators}
    (A : ZInQ.Contrib.OneProof.GenuineSelmer.AddressPackage C D F x Ψ U hU h28 hI)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (PowerSeries ℚ_[2])) (z w : ι → PowerSeries ℚ_[2]) :
    (∀ u : PowerSeries ℚ_[2], IsTExpansion A.uPrimG u → IsCoordOn M z w u) ↔
      IsCoordOn M z w (D.uPrim F x) :=
  hP_iff_coord A.uPrimG_isTExpansion M z w

/-! ### The support triangle on coordinates -/

variable {nK : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- **`det D_W · u_prim = u_K`** (tex 4041–4080, the support triangle `triangular_coord` with
`e = 1`). PROVED. -/
theorem det_mul_coord_of_hP (DK : Matrix (Fin nK) (Fin nK) (PowerSeries ℚ_[2]))
    (X : Matrix (Fin nK) κ (PowerSeries ℚ_[2])) (DW : Matrix κ κ (PowerSeries ℚ_[2]))
    (zK wK : Fin nK → PowerSeries ℚ_[2]) (zP wP : Fin nK ⊕ κ → PowerSeries ℚ_[2])
    (uK uP : PowerSeries ℚ_[2]) (hz : ∀ i, zP (Sum.inl i) = zK i)
    (hw : ∀ i, wP (Sum.inl i) = wK i) (hP : IsCoordOn (fromBlocks DK X 0 DW) zP wP uP)
    (hKc : IsClassFunctionalCoord DK zK wK uK) (hadj : DK.adjugate ≠ 0) :
    DW.det * uP = uK := by
  have h := triangular_coord DK X DW zK wK zP wP 1 uK uP (fun i => by rw [hz, one_mul])
    (fun i => by rw [hw, one_mul]) hP hKc hadj
  rw [h, one_pow, one_mul]

/-- **The same at the centre**: `det D_W(0) · u_prim(0) = u_K(0)`. PROVED. -/
theorem central_det_mul_coord (DK : Matrix (Fin nK) (Fin nK) (PowerSeries ℚ_[2]))
    (X : Matrix (Fin nK) κ (PowerSeries ℚ_[2])) (DW : Matrix κ κ (PowerSeries ℚ_[2]))
    (zK wK : Fin nK → PowerSeries ℚ_[2]) (zP wP : Fin nK ⊕ κ → PowerSeries ℚ_[2])
    (uK uP : PowerSeries ℚ_[2]) (hz : ∀ i, zP (Sum.inl i) = zK i)
    (hw : ∀ i, wP (Sum.inl i) = wK i) (hP : IsCoordOn (fromBlocks DK X 0 DW) zP wP uP)
    (hKc : IsClassFunctionalCoord DK zK wK uK) (hadj : DK.adjugate ≠ 0) :
    central DW.det * central uP = central uK := by
  rw [← central_mul, det_mul_coord_of_hP DK X DW zK wK zP wP uK uP hz hw hP hKc hadj]

/-- **A coordinate identity specializes to `t = 0`.** PROVED. -/
theorem isCoordOn_central {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (PowerSeries ℚ_[2])) (z w : ι → PowerSeries ℚ_[2]) (u : PowerSeries ℚ_[2])
    (h : IsCoordOn M z w u) :
    IsCoordOn (M.map central) (fun i => central (z i)) (fun i => central (w i)) (central u) := by
  have hm : M.map central =
      (PowerSeries.constantCoeff : PowerSeries ℚ_[2] →+* ℚ_[2]).mapMatrix M := by
    ext i j; simp [central_eq_constantCoeff]
  unfold IsCoordOn at h ⊢
  rw [hm, ← RingHom.map_adjugate]
  ext i j
  have := congrFun (congrFun h i) j
  simp only [vecMulVec_apply, Matrix.smul_apply, smul_eq_mul] at this
  simp only [vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, RingHom.mapMatrix_apply,
    Matrix.map_apply, central_eq_constantCoeff]
  rw [← map_mul, this, map_mul]

/-! ### `hDW` is the coordinate bookkeeping -/

/-- **Given `hP`, the central quotient length is the valuation gap of the two coordinates.**
PROVED. -/
theorem length_iff_coord_valuation (DK : Matrix (Fin nK) (Fin nK) (PowerSeries ℚ_[2]))
    (X : Matrix (Fin nK) κ (PowerSeries ℚ_[2])) (DW : Matrix κ κ (PowerSeries ℚ_[2]))
    (zK wK : Fin nK → PowerSeries ℚ_[2]) (zP wP : Fin nK ⊕ κ → PowerSeries ℚ_[2])
    (uK uP : PowerSeries ℚ_[2]) (hz : ∀ i, zP (Sum.inl i) = zK i)
    (hw : ∀ i, wP (Sum.inl i) = wK i) (hP : IsCoordOn (fromBlocks DK X 0 DW) zP wP uP)
    (hKc : IsClassFunctionalCoord DK zK wK uK) (hadj : DK.adjugate ≠ 0)
    (hu : central uP ≠ 0) (L : ℤ) :
    v2 (central DW.det) = (L : WithTop ℤ) ↔ v2 (central uK) = (L : WithTop ℤ) + v2 (central uP) := by
  rw [← central_det_mul_coord DK X DW zK wK zP wP uK uP hz hw hP hKc hadj]
  simp only [v2, AddValuation.map_mul]
  have hne : Padic.addValuation (central uP) ≠ ⊤ := by
    rw [Ne, AddValuation.top_iff]; exact hu
  exact (WithTop.add_right_inj hne).symm

/-- **The block fields exist iff the coordinate bookkeeping of tex 4041–4080 holds**: given `hP`,
`Nonempty (CentralBlockSplit …)` iff `v₂ u_K(0) = 2 v₂ N + 4ω + v₂ u_prim(0)`. PROVED. -/
theorem centralBlockSplit_iff_coord (DK : Matrix (Fin nK) (Fin nK) (PowerSeries ℚ_[2]))
    (X : Matrix (Fin nK) κ (PowerSeries ℚ_[2])) (DW : Matrix κ κ (PowerSeries ℚ_[2]))
    (zK wK : Fin nK → PowerSeries ℚ_[2]) (zP wP : Fin nK ⊕ κ → PowerSeries ℚ_[2])
    (uK uP : PowerSeries ℚ_[2]) (hz : ∀ i, zP (Sum.inl i) = zK i)
    (hw : ∀ i, wP (Sum.inl i) = wK i) (hP : IsCoordOn (fromBlocks DK X 0 DW) zP wP uP)
    (hKc : IsClassFunctionalCoord DK zK wK uK) (hadj : DK.adjugate ≠ 0)
    (hu : central uP ≠ 0) {rmov : ℕ} {amov chimov : ℤ} {ω : ℕ}
    (FrZ : Matrix (Fin 2) (Fin 2) ℤ_[2]) (htr : FrZ.trace = (amov : ℤ_[2]))
    (hdet : FrZ.det = (rmov : ℤ_[2])) (hr : Odd rmov) (hχ : chimov = 1 ∨ chimov = -1)
    (hN : (rmov : ℤ) + 1 - chimov * amov ≠ 0) (eW : κ ≃ (Fin 2 ⊕ Fin 2) ⊕ Fin (4 * ω)) :
    Nonempty (CentralBlockSplit DW rmov amov chimov ω FrZ) ↔
      v2 (central uK) =
        ((2 * ((padicValInt 2 ((rmov : ℤ) + 1 - chimov * amov) : ℕ) : ℤ) + 4 * (ω : ℤ) : ℤ) :
          WithTop ℤ) + v2 (central uP) := by
  rw [centralBlockSplit_iff_length FrZ htr hdet hr hχ hN eW]
  exact length_iff_coord_valuation DK X DW zK wK zP wP uK uP hz hw hP hKc hadj hu _

/-! ### Isolated gaps -/

/-- **GAP (GLUE + PRINT)**: the central quotient length of the primitive model's quotient block,
`v₂ det D_W(0) = 2 v₂ N + 4ω` (tex 4066–4080). Definition (Prop). -/
def CentralQuotientLengthGap (DW : Matrix κ κ (PowerSeries ℚ_[2])) (rmov : ℕ) (amov chimov : ℤ)
    (ω : ℕ) : Prop :=
  v2 (central DW.det) =
    ((2 * ((padicValInt 2 ((rmov : ℤ) + 1 - chimov * amov) : ℕ) : ℤ) + 4 * (ω : ℤ) : ℤ) :
      WithTop ℤ)

/-- **GAP (MANUSCRIPT SCOPE)**: the `Λ`-level upper triangular two-term model of the primitive
complex over the Kummer model `(D_K, z_K, w_K)`, with coordinate `U₀` (`u_{prim,x}`).
Definition (Prop). -/
def LambdaPrimitiveTriangularModel (DK : Matrix (Fin nK) (Fin nK) (PowerSeries ℚ_[2]))
    (zK wK : Fin nK → PowerSeries ℚ_[2]) (U₀ : PowerSeries ℚ_[2]) : Prop :=
  ∃ (κ' : Type) (_ : Fintype κ') (_ : DecidableEq κ') (X : Matrix (Fin nK) κ' (PowerSeries ℚ_[2]))
    (DW : Matrix κ' κ' (PowerSeries ℚ_[2])) (zP wP : Fin nK ⊕ κ' → PowerSeries ℚ_[2]),
    (∀ i, zP (Sum.inl i) = zK i) ∧ (∀ i, wP (Sum.inl i) = wK i) ∧
      IsCoordOn (fromBlocks DK X 0 DW) zP wP U₀

/-- **GAP (PRINT + GLUE)**: the central upper triangular model of the central primitive complex
over the central Kummer model, with coordinate `U₀(0)` (tex 4041–4080, Lemma
`ex:arith-central-specialization`, Nekovář 7.8.8(ii)). Definition (Prop). -/
def CentralPrimitiveTriangularModel (DK : Matrix (Fin nK) (Fin nK) (PowerSeries ℚ_[2]))
    (zK wK : Fin nK → PowerSeries ℚ_[2]) (U₀ : PowerSeries ℚ_[2]) : Prop :=
  ∃ (κ' : Type) (_ : Fintype κ') (_ : DecidableEq κ') (X : Matrix (Fin nK) κ' ℚ_[2])
    (DW : Matrix κ' κ' ℚ_[2]) (zP wP : Fin nK ⊕ κ' → ℚ_[2]),
    (∀ i, zP (Sum.inl i) = central (zK i)) ∧ (∀ i, wP (Sum.inl i) = central (wK i)) ∧
      IsCoordOn (fromBlocks (DK.map central) X 0 DW) zP wP (central U₀)

/-- **The `Λ`-level model gives the central model.** PROVED. -/
theorem centralModel_of_lambdaModel (DK : Matrix (Fin nK) (Fin nK) (PowerSeries ℚ_[2]))
    (zK wK : Fin nK → PowerSeries ℚ_[2]) (U₀ : PowerSeries ℚ_[2])
    (h : LambdaPrimitiveTriangularModel DK zK wK U₀) :
    CentralPrimitiveTriangularModel DK zK wK U₀ := by
  obtain ⟨κ', _, _, X, DW, zP, wP, hz, hw, hc⟩ := h
  refine ⟨κ', inferInstance, inferInstance, X.map central, DW.map central,
    fun i => central (zP i), fun i => central (wP i), fun i => by simp only [hz], fun i => by simp only [hw], ?_⟩
  have := isCoordOn_central _ _ _ _ hc
  rwa [Matrix.fromBlocks_map, Matrix.map_zero _ (by simp [central])] at this

end ZInQ.Contrib.OneProof.Ms2Calibration.Blocks
