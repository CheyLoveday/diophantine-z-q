import ZInQKernel.Contrib.OneProof.Ms2Calibration.Blocks.PrimitiveCoord
import ZInQKernel.Contrib.OneProof.Ms3Calibration.Torsion

/-!
# The primitive model: its consumer needs only the central specialization

Manuscript `diophantine_zq.tex`, Definition `ex:arith-coordinate` (tex 3877–3892) and
Proposition `ex:arith-central-calibration` (tex 3987–4141; the determinant bookkeeping
tex 4041–4080). The proposition is a statement about `v₂ u_prim(0)` only.

**The consumer of `hP`.** The field `hP` of the calibration model (`IsCoordOn (fromBlocks D_K X 0
D_W) z_P w_P u_{prim,x}` over `ℚ₂[[t]]`) is passed unchanged through the model chain of the tree to
`CalibrationModelH`, and is used in exactly one place: `CalibrationModelH.nonempty_modelP` feeds it
to `hvprim_of_model_and_local_blocks`, whose conclusion is the field `hvprim` of
`CalibrationModelP`,
`v₂ u_prim(0) = primValuation …`, a statement at `t = 0`. The assembly of Theorem 5.3 reads the
calibration only through `calibrationTarget_of_H`, which goes through `CalibrationModelP`.
So the consumer needs only the central specialization of the primitive model, which is what the
manuscript supplies (tex 3486–3488: the support change at the moving prime is applied only after
central specialization).

* `CentralPrimitiveModelAt D_K z_K w_K D_W U₀` (definition): the central upper triangular model of
  the central primitive complex over the central Kummer model, with quotient block `D_W(0)` (the
  local-block block) and coordinate `U₀(0)`, and nonzero central Kummer adjugate (tex 4041–4080).
* `centralPrimitiveModelAt_of_hP` (PROVED): the `Λ`-level field `hP` (with `hz`, `hw` and a nonzero
  central adjugate) gives it.
* **`hvprim_of_centralModel`** (PROVED): the consumer's conclusion `v₂ u_prim(0) = primValuation …`
  from the central model, the central Kummer coordinate, the central quotient length and the Kummer
  valuation: the same conclusion as `hvprim_of_model_and_local_blocks`, without the `Λ`-level model.

Kinds: definition, PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3Calibration

open Matrix
open ZInQ.Manuscript.RC (central v2)
open ZInQ.Manuscript.RC.Central (IsClassFunctionalCoord diskContribution)
open ZInQ.Contrib.CloudB3RC53.CommonCoordinate (IsCoordOn triangular_coord)
open ZInQ.Contrib.OneProof.Ms2Calibration.Blocks (isCoordOn_central CentralQuotientLengthGap)

variable {nK : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- **The central primitive model** pinned to the quotient block `D_W` (tex 4041–4080).
Definition (Prop). -/
def CentralPrimitiveModelAt (DK : Matrix (Fin nK) (Fin nK) (PowerSeries ℚ_[2]))
    (zK wK : Fin nK → PowerSeries ℚ_[2]) (DW : Matrix κ κ (PowerSeries ℚ_[2]))
    (U₀ : PowerSeries ℚ_[2]) : Prop :=
  (DK.map central).adjugate ≠ 0 ∧
    ∃ (X : Matrix (Fin nK) κ ℚ_[2]) (zP wP : Fin nK ⊕ κ → ℚ_[2]),
      (∀ i, zP (Sum.inl i) = central (zK i)) ∧ (∀ i, wP (Sum.inl i) = central (wK i)) ∧
        IsCoordOn (fromBlocks (DK.map central) X 0 (DW.map central)) zP wP (central U₀)

/-- **The `Λ`-level field `hP` gives the central model.** PROVED. -/
theorem centralPrimitiveModelAt_of_hP (DK : Matrix (Fin nK) (Fin nK) (PowerSeries ℚ_[2]))
    (X : Matrix (Fin nK) κ (PowerSeries ℚ_[2])) (DW : Matrix κ κ (PowerSeries ℚ_[2]))
    (zK wK : Fin nK → PowerSeries ℚ_[2]) (zP wP : Fin nK ⊕ κ → PowerSeries ℚ_[2])
    (U₀ : PowerSeries ℚ_[2]) (hz : ∀ i, zP (Sum.inl i) = zK i) (hw : ∀ i, wP (Sum.inl i) = wK i)
    (hP : IsCoordOn (fromBlocks DK X 0 DW) zP wP U₀) (hadj0 : (DK.map central).adjugate ≠ 0) :
    CentralPrimitiveModelAt DK zK wK DW U₀ := by
  refine ⟨hadj0, X.map central, fun i => central (zP i), fun i => central (wP i),
    fun i => by simp only [hz], fun i => by simp only [hw], ?_⟩
  have := isCoordOn_central _ _ _ _ hP
  rwa [Matrix.fromBlocks_map, Matrix.map_zero _ (by simp [central])] at this

/-- **The consumer's conclusion from the central model**: with the central Kummer coordinate, the
central quotient length `v₂ det D_W(0) = 2 v₂ N + 4ω` and the Kummer valuation
`v₂ u_K(0) = 2(j + v_L + v_m) + disks`, `v₂ u_prim(0) = primValuation …`. PROVED. -/
theorem hvprim_of_centralModel (DK : Matrix (Fin nK) (Fin nK) (PowerSeries ℚ_[2]))
    (zK wK : Fin nK → PowerSeries ℚ_[2]) (uK : PowerSeries ℚ_[2])
    (DW : Matrix κ κ (PowerSeries ℚ_[2])) (U₀ : PowerSeries ℚ_[2])
    (hM : CentralPrimitiveModelAt DK zK wK DW U₀) (hKc : IsClassFunctionalCoord DK zK wK uK)
    {rmov : ℕ} {amov chimov : ℤ} {ω : ℕ} (hlen : CentralQuotientLengthGap DW rmov amov chimov ω)
    (j vL vm gA sA : ℤ)
    (hK : v2 (central uK) = ((j + vL + vm + (j + vL + vm) + (diskContribution 1 gA +
      diskContribution 2 sA + diskContribution 3 gA) : ℤ) : WithTop ℤ)) :
    v2 (central U₀) = ((ZInQ.Manuscript.RC.Wiring.primValuation j vL vm gA sA
      ((padicValInt 2 ((rmov : ℤ) + 1 - chimov * amov) : ℕ) : ℤ) ω : ℤ) : WithTop ℤ) := by
  obtain ⟨hadj, X, zP, wP, hz, hw, hP⟩ := hM
  have hKc0 : IsClassFunctionalCoord (DK.map central) (fun i => central (zK i))
      (fun i => central (wK i)) (central uK) := isCoordOn_central DK zK wK uK hKc
  have : IsDomain ℚ_[2] := DivisionRing.isDomain
  have h := triangular_coord (DK.map central) X (DW.map central) (fun i => central (zK i))
    (fun i => central (wK i)) zP wP 1 (central uK) (central U₀)
    (fun i => by rw [hz, one_mul]) (fun i => by rw [hw, one_mul]) hP hKc0 hadj
  rw [one_pow, one_mul] at h
  have hdet : (DW.map central).det = central DW.det := by
    have hm : DW.map central =
        (PowerSeries.constantCoeff : PowerSeries ℚ_[2] →+* ℚ_[2]).mapMatrix DW := by
      ext i j; simp [ZInQ.Contrib.OneProof.Ms2Calibration.Blocks.central_eq_constantCoeff]
    rw [hm, ← RingHom.map_det, ZInQ.Contrib.OneProof.Ms2Calibration.Blocks.central_eq_constantCoeff]
  rw [hdet] at h
  have hv : v2 (central DW.det) + v2 (central U₀) = v2 (central uK) := by
    rw [← h]; simp only [v2, AddValuation.map_mul]
  unfold CentralQuotientLengthGap at hlen
  rw [hlen, hK] at hv
  have hne : v2 (central U₀) ≠ ⊤ := by
    intro htop
    rw [htop] at hv
    simp only [WithTop.add_top] at hv
    have hc : (⊤ : WithTop ℤ) ≠ ((j + vL + vm + (j + vL + vm) + (diskContribution 1 gA +
      diskContribution 2 sA + diskContribution 3 gA) : ℤ) : WithTop ℤ) := WithTop.top_ne_coe
    push_cast at hc
    exact hc hv
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hne
  rw [← ha] at hv ⊢
  have hv' := hv
  norm_cast at hv'
  simp only [ZInQ.Manuscript.RC.Wiring.primValuation, diskContribution] at hv' ⊢
  norm_cast
  push_cast at hv' ⊢
  omega

end ZInQ.Contrib.OneProof.Ms3Calibration
