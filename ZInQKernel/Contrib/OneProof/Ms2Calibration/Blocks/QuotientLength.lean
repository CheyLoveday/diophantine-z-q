import ZInQKernel.Contrib.OneProof.Ms2Calibration.Blocks.Assemble
import ZInQKernel.Contrib.OneProof.Ms2Calibration.Blocks.PrimitiveCoord

/-!
# The central quotient length from a presentation of the sum of the local quotients

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-central-calibration` (tex 4066–4080):
"At either place above the split moving prime `r_i`, the central full/Kummer quotient has
degree-two length `v₂(N_i)` ... At each active split place the corresponding quotient has only
degree-two cohomology `E[2]`, of length two."

The numerical gap `CentralQuotientLengthGap` (`v₂ det D_W(0) = 2 v₂ N + 4ω`) is reduced here to a
structural statement, `CentralQuotientPresentation`: the central quotient block `D_W(0)` is, up to
relabelling, an integral matrix whose cokernel at every precision `i` has the order of
`H²(K_w, M_i) × H²(K_{w'}, M_i) × ∏_a H²(K_{v_a}, M_i)`, the degree-two groups of the genuine
central local quotients (the quotient complex of the support triangle is the sum of the local
quotients, tex 3486–3494).

* `LocalPlaces.swap`, `LocalPresentations.swap` (definitions): exchange the two moving places.
* **`centralQuotientLength_of_presentation`** (PROVED): the presentation, the local presentations
  `LocalPresentations` (the existing inputs) and the integral Frobenius of trace `a_r` and
  determinant `r` give `CentralQuotientLengthGap`. The local orders are the tree's
  `GenuineLocalBlockModel.length_moving`, `length_active` (applied to the local data only).

Kinds: definitions (one Prop gap) and PROVED theorems.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Calibration.Blocks

open NumberField IsDedekindDomain Matrix ZInQ.Manuscript.RC
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.KummerMaps
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Contrib.RC53Assist.Calibration

variable {K : Type} [Field K] [NumberField K] {E₀ : WeierstrassCurve ℚ} {hZ : ℤ} {rmov : ℕ}
  {ω : ℕ}

/-- The places with the two moving places exchanged. Definition. -/
def LocalPlaces.swap (P : LocalPlaces K E₀ hZ rmov ω) : LocalPlaces K E₀ hZ rmov ω :=
  { P with
    wmov := P.wmov'
    wmov' := P.wmov
    hwmov := P.hwmov'
    hwmov' := P.hwmov
    hwne := P.hwne.symm }

/-- The presentations with the two moving places exchanged. Definition. -/
def LocalPresentations.swap {P : LocalPlaces K E₀ hZ rmov ω} {chimov : ℤ}
    {FrZ : Matrix (Fin 2) (Fin 2) ℤ_[2]} (Pr : LocalPresentations P chimov FrZ) :
    LocalPresentations P.swap chimov FrZ where
  presMov := Pr.presMov'
  presMov' := Pr.presMov
  presAct := Pr.presAct

/-- **GAP (GLUE, structural form)**: `D_W(0)` is, up to relabelling, an integral presentation of
the sum of the degree-two groups of the genuine central local quotients (tex 4066–4080,
3486–3494). Definition (Prop). -/
def CentralQuotientPresentation (P : LocalPlaces K E₀ hZ rmov ω) {κ : Type} [Fintype κ]
    [DecidableEq κ] (DW : Matrix κ κ (PowerSeries ℚ_[2])) : Prop :=
  ∃ (m : ℕ) (B : Matrix (Fin m) (Fin m) ℤ_[2]) (e : Fin m ≃ κ),
    B.det ≠ 0 ∧ B.map PadicInt.Coe.ringHom = (DW.map central).submatrix e e ∧
    ∀ i : ℕ, i ≠ 0 →
      Nat.card ((Fin m → Acoef i) ⧸ (B.map (constRed i)).mulVecLin.range) =
        Nat.card (locH P.W i (centralChar i P.s P.hs P.hs0) P.wmov 2) *
          Nat.card (locH P.W i (centralChar i P.s P.hs P.hs0) P.wmov' 2) *
          ∏ a : Fin (2 * ω), Nat.card (locH P.W i (centralChar i P.s P.hs P.hs0) (P.act a) 2)

/-- **The central quotient length from the structural presentation** (tex 4066–4080). PROVED. -/
theorem centralQuotientLength_of_presentation (P : LocalPlaces K E₀ hZ rmov ω) {amov chimov : ℤ}
    (FrZ : Matrix (Fin 2) (Fin 2) ℤ_[2]) (htr : FrZ.trace = (amov : ℤ_[2]))
    (hdet : FrZ.det = (rmov : ℤ_[2])) (hr : Odd rmov) (hχ : chimov = 1 ∨ chimov = -1)
    (hN : (rmov : ℤ) + 1 - chimov * amov ≠ 0)
    (Pr : LocalPresentations P chimov FrZ) {κ : Type} [Fintype κ] [DecidableEq κ]
    {DW : Matrix κ κ (PowerSeries ℚ_[2])} (hpres : CentralQuotientPresentation P DW) :
    CentralQuotientLengthGap DW rmov amov chimov ω := by
  obtain ⟨m, B, e, hB0, hBmap, hcard⟩ := hpres
  let eW0 : (Fin 2 ⊕ Fin 2) ⊕ Fin (4 * ω) ≃ (Fin 2 ⊕ Fin 2) ⊕ Fin (4 * ω) := Equiv.refl _
  -- auxiliary models carrying only the local data (the block is the constant central block)
  have hlen0 := constBlock_det_valuation ω eW0 FrZ rmov amov chimov htr hdet hr hχ hN
  have hlen0' : v2 (central ((constBlock ω eW0 FrZ rmov chimov).map PowerSeries.C).det) =
      ((2 * ((padicValInt 2 ((rmov : ℤ) + 1 - chimov * amov) : ℕ) : ℤ) + 4 * (ω : ℤ) : ℤ) :
        WithTop ℤ) := by rw [central_det_C]; exact hlen0
  let G0 := GenuineLocalBlockModel.ofParts P
    (centralBlockSplit_of_length FrZ htr hdet hr hχ hN eW0 hlen0') Pr
  let G1 := GenuineLocalBlockModel.ofParts P.swap
    (centralBlockSplit_of_length FrZ htr hdet hr hχ hN eW0 hlen0') Pr.swap
  set L := padicValInt 2 ((rmov : ℤ) + 1 - chimov * amov) with hL
  set vB := B.det.valuation with hvB
  set i := vB + L + 2 with hi
  have hi0 : i ≠ 0 := by omega
  have hm := (G0.length_moving hχ hr hN i hi0 (by omega)).1
  have hm' := (G1.length_moving hχ hr hN i hi0 (by omega)).1
  have ha := fun a => (G0.length_active i (by omega) a).1
  have hc := card_coker_acoef B hB0 i hi0 (by omega)
  rw [hcard i hi0] at hc
  have e1 : Nat.card (locH P.W i (centralChar i P.s P.hs P.hs0) P.wmov 2) = 2 ^ (L * i) := hm
  have e2 : Nat.card (locH P.W i (centralChar i P.s P.hs P.hs0) P.wmov' 2) = 2 ^ (L * i) := hm'
  have e3 : ∀ a : Fin (2 * ω),
      Nat.card (locH P.W i (centralChar i P.s P.hs P.hs0) (P.act a) 2) = 2 ^ (2 * i) := ha
  rw [e1, e2, Finset.prod_congr rfl (fun a _ => e3 a), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← pow_add, ← pow_mul, ← pow_add] at hc
  have hexp := Nat.pow_right_injective (le_refl 2) hc
  have hv : vB = 2 * L + 4 * ω := by
    have h' : (2 * L + 4 * ω) * i = vB * i := by rw [← hexp]; ring
    exact (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hi0) h').symm
  -- the valuation of the central determinant
  unfold CentralQuotientLengthGap
  have hdetDW : central DW.det = ((B.det : ℤ_[2]) : ℚ_[2]) := by
    rw [central_det, ← Matrix.det_submatrix_equiv_self e (DW.map central), ← hBmap,
      ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rfl
  rw [hdetDW, v2, Padic.addValuation.apply (fun h => hB0 (Subtype.ext h)), PadicInt.valuation_coe,
    ← hvB, hv]
  push_cast
  rfl

end ZInQ.Contrib.OneProof.Ms2Calibration.Blocks
