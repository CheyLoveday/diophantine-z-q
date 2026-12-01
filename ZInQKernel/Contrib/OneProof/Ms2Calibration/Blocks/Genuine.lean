import ZInQKernel.Contrib.OneProof.Ms2Calibration.Blocks.Assemble
import ZInQKernel.Contrib.OneProof.Ms2Calibration.Blocks.FrobeniusConj

/-!
# The genuine local-block model over a quadratic field, with the reduced prints

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-central-calibration` (tex 4066–4080).

Over a field `K` with `[K : ℚ] ≤ 2` (the leaf's `K = ℚ(√k)`, `finrank_quadraticField_le`):

* `moving_sign` (PROVED): the moving sign `χ = (h/r)` of `MovingPrimeData` is `±1`.
* `hN_of_hasse` (PROVED from the tree's statement `HasseBound`, Hasse's theorem, Silverman AEC
  Theorem V.1.1, PRINT UNREAD): `N = r + 1 − χ a_r ≠ 0`.
* `hres_of_places` (PROVED): the two moving places have residue fields of cardinality `r`
  (`card_residue_of_two_places`, from `w_mov ≠ w_mov'`).
* **`genuineBlocksQ`** (definition, from the trace print `FrobeniusTateTracePrint` only): the full
  `GenuineLocalBlockModel` with `FrZ = localTateMatrix E w_mov φ`, from the places, a Frobenius
  lift at `w_mov`, `N ≠ 0`, the relabelling, the central quotient length and the presentations.
* **`genuineBlocksQ_hFrGal`** (PROVED) and **`genuineBlocksQ_hFrGal'`** (PROVED from the inertia
  print `TateInertiaTrivialPrint`): the leaf's ties `hFrGal`, `hFrGal'`.

Remaining inputs (all named): `FrobeniusTateTracePrint`, `TateInertiaTrivialPrint` (prints,
UNREAD), `hN` (`N ≠ 0`, from `HasseBound` by `hN_of_hasse`), the central quotient length
(`CentralQuotientLengthGap`), and the
presentations `LocalPresentations` (the existing inputs of `GenuineLocalBlockModel`).

Kinds: definitions and PROVED theorems.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Calibration.Blocks

open NumberField IsDedekindDomain Matrix ZInQ.Manuscript.RC
open ZInQ.Manuscript.RC.SelmerComplex (Places Gloc urRes)
open ZInQ.Contrib.RC53Assist.Calibration
open ZInQ.Contrib.CloudB3RC53.UnramifiedComplex (frobElt eUr)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.Calibration (E0Z)

/-- **The moving sign is `±1`.** PROVED. -/
theorem moving_sign {ℓ : ℕ} {hZ : ℤ} {r : ℕ} {a χ : ℤ} (M : MovingPrimeData ℓ hZ r a χ) :
    χ = 1 ∨ χ = -1 := by
  have : Fact r.Prime := ⟨M.hprime⟩
  rw [M.hsign]
  apply legendreSym.eq_one_or_neg_one
  intro h0
  apply M.hgood
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h0 _) _

/-- **`N ≠ 0` from the Hasse bound** (the tree's statement `HasseBound`, Hasse's theorem,
Silverman AEC Theorem V.1.1; PRINT, UNREAD): `|a_r| ≤ 2√r < r + 1`. PROVED. -/
theorem hN_of_hasse (hH : ZInQ.Contrib.CloudB3RC53.Hasse.HasseBound) {ℓ : ℕ} {hZ : ℤ} {r : ℕ}
    {a χ : ℤ} (M : MovingPrimeData ℓ hZ r a χ) (hχ : χ = 1 ∨ χ = -1) :
    (r : ℤ) + 1 - χ * a ≠ 0 := by
  have : Fact r.Prime := ⟨M.hprime⟩
  have hΔ := not_dvd_discriminant M.hprime M.hgood
  have hell : ((E0Z ℓ 1).map (Int.castRingHom (ZMod r))).IsElliptic := by
    refine ⟨?_⟩
    rw [WeierstrassCurve.map_Δ, isUnit_iff_ne_zero, eq_intCast, Ne,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hΔ
  have hb := hH (ZMod r) ((E0Z ℓ 1).map (Int.castRingHom (ZMod r)))
  rw [ZMod.card] at hb
  have ha := M.htrace
  intro hN
  have hr1 : (1 : ℝ) < r := by exact_mod_cast M.hprime.one_lt
  set c := Nat.card ((E0Z ℓ 1).map (Int.castRingHom (ZMod r))).toAffine.Point
  have hca : (a : ℝ) = (r : ℝ) + 1 - (c : ℝ) := by rw [ha]; push_cast; ring
  have habs : |(a : ℝ)| ≤ 2 * Real.sqrt r := by
    rw [hca]
    have : (r : ℝ) + 1 - (c : ℝ) = -((c : ℝ) - r - 1) := by ring
    rw [this, abs_neg]
    exact hb
  have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ Real.sqrt r := Real.sqrt_nonneg _
  have hNa : |(a : ℝ)| = (r : ℝ) + 1 := by
    rcases hχ with rfl | rfl
    · have : (a : ℝ) = r + 1 := by
        have := congrArg (fun z : ℤ => (z : ℝ)) hN; push_cast at this; linarith
      rw [this, abs_of_pos (by linarith)]
    · have : (a : ℝ) = -(r + 1) := by
        have := congrArg (fun z : ℤ => (z : ℝ)) hN; push_cast at this; linarith
      rw [this, abs_neg, abs_of_pos (by linarith)]
  rw [hNa] at habs
  nlinarith [sq_nonneg (Real.sqrt r - 1)]

variable {K : Type} [Field K] [NumberField K] {hZ : ℤ} {κ : Type} [Fintype κ] [DecidableEq κ]
  {DW : Matrix κ κ (PowerSeries ℚ_[2])} {rmov : ℕ} {amov chimov : ℤ} {ω : ℕ}

/-- **The residue fields at the two moving places have cardinality `r`.** PROVED. -/
theorem hres_of_places (hK : Module.finrank ℚ K ≤ 2) {E₀ : WeierstrassCurve ℚ}
    (P : LocalPlaces K E₀ hZ rmov ω) (hr : rmov.Prime) :
    Nat.card (𝓞 K ⧸ P.wmov.1.asIdeal) = rmov ∧ Nat.card (𝓞 K ⧸ P.wmov'.1.asIdeal) = rmov := by
  have hne : P.wmov.1 ≠ P.wmov'.1 := fun h => P.hwne (Subtype.ext h)
  exact ⟨card_residue_of_two_places hK rmov hr _ _ P.hwmov P.hwmov' hne,
    card_residue_of_two_places hK rmov hr _ _ P.hwmov' P.hwmov (Ne.symm hne)⟩

/-- **The genuine local-block model over a field of degree at most two**, from the trace print.
Definition. -/
def genuineBlocksQ (hT : FrobeniusTateTracePrint) (hK : Module.finrank ℚ K ≤ 2) {ℓ : ℕ}
    [(Ecurve ℓ).IsElliptic] (P : LocalPlaces K (Ecurve ℓ) hZ rmov ω)
    (M : MovingPrimeData ℓ hZ rmov amov chimov) (φ : Gloc K P.wmov.1)
    (hφ : urRes K P.wmov.1 φ = frobElt (eUr K P.wmov.1))
    (hN : (rmov : ℤ) + 1 - chimov * amov ≠ 0) (eW : κ ≃ (Fin 2 ⊕ Fin 2) ⊕ Fin (4 * ω))
    (hlen : v2 (central DW.det) =
      ((2 * ((padicValInt 2 ((rmov : ℤ) + 1 - chimov * amov) : ℕ) : ℤ) + 4 * (ω : ℤ) : ℤ) :
        WithTop ℤ))
    (Pr : LocalPresentations P chimov (localTateMatrix (Ecurve ℓ) P.wmov φ)) :
    GenuineLocalBlockModel K (Ecurve ℓ) hZ DW rmov amov chimov ω :=
  genuineBlocks (frobeniusTateCharPolyPrint_of_trace hT) P M φ (hres_of_places hK P M.hprime).1
    hφ (moving_sign M) hN eW hlen Pr

/-- The genuine model's integral Frobenius is the Tate-module Frobenius at `w_mov`. PROVED. -/
theorem genuineBlocksQ_FrZ (hT : FrobeniusTateTracePrint) (hK : Module.finrank ℚ K ≤ 2) {ℓ : ℕ}
    [(Ecurve ℓ).IsElliptic] (P : LocalPlaces K (Ecurve ℓ) hZ rmov ω)
    (M : MovingPrimeData ℓ hZ rmov amov chimov) (φ : Gloc K P.wmov.1)
    (hφ : urRes K P.wmov.1 φ = frobElt (eUr K P.wmov.1))
    (hN : (rmov : ℤ) + 1 - chimov * amov ≠ 0) (eW : κ ≃ (Fin 2 ⊕ Fin 2) ⊕ Fin (4 * ω))
    (hlen : v2 (central DW.det) =
      ((2 * ((padicValInt 2 ((rmov : ℤ) + 1 - chimov * amov) : ℕ) : ℤ) + 4 * (ω : ℤ) : ℤ) :
        WithTop ℤ))
    (Pr : LocalPresentations P chimov (localTateMatrix (Ecurve ℓ) P.wmov φ)) :
    (genuineBlocksQ hT hK P M φ hφ hN eW hlen Pr).FrZ = localTateMatrix (Ecurve ℓ) P.wmov φ ∧
      (genuineBlocksQ hT hK P M φ hφ hN eW hlen Pr).wmov = P.wmov ∧
      (genuineBlocksQ hT hK P M φ hφ hN eW hlen Pr).wmov' = P.wmov' :=
  ⟨rfl, rfl, rfl⟩

/-- **The leaf's tie `hFrGal`**, with `P = 1`. PROVED. -/
theorem genuineBlocksQ_hFrGal (hT : FrobeniusTateTracePrint) (hK : Module.finrank ℚ K ≤ 2)
    {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] (P : LocalPlaces K (Ecurve ℓ) hZ rmov ω)
    (M : MovingPrimeData ℓ hZ rmov amov chimov) (φ : Gloc K P.wmov.1)
    (hφ : urRes K P.wmov.1 φ = frobElt (eUr K P.wmov.1))
    (hN : (rmov : ℤ) + 1 - chimov * amov ≠ 0) (eW : κ ≃ (Fin 2 ⊕ Fin 2) ⊕ Fin (4 * ω))
    (hlen : v2 (central DW.det) =
      ((2 * ((padicValInt 2 ((rmov : ℤ) + 1 - chimov * amov) : ℕ) : ℤ) + 4 * (ω : ℤ) : ℤ) :
        WithTop ℤ))
    (Pr : LocalPresentations P chimov (localTateMatrix (Ecurve ℓ) P.wmov φ)) :
    ∃ Q : (Matrix (Fin 2) (Fin 2) ℤ_[2])ˣ,
      (genuineBlocksQ hT hK P M φ hφ hN eW hlen Pr).FrZ =
        (Q : Matrix (Fin 2) (Fin 2) ℤ_[2]) *
          localTateMatrix (Ecurve ℓ) (genuineBlocksQ hT hK P M φ hφ hN eW hlen Pr).wmov φ *
          ((Q⁻¹ : (Matrix (Fin 2) (Fin 2) ℤ_[2])ˣ) : Matrix (Fin 2) (Fin 2) ℤ_[2]) :=
  hFrGal_genuine P.wmov φ

/-- **The leaf's second tie `hFrGal'`**, from the inertia print. PROVED. -/
theorem genuineBlocksQ_hFrGal' (hT : FrobeniusTateTracePrint) (hI : TateInertiaTrivialPrint)
    (hK : Module.finrank ℚ K ≤ 2) {ℓ : ℕ} [(Ecurve ℓ).IsElliptic]
    (P : LocalPlaces K (Ecurve ℓ) hZ rmov ω) (M : MovingPrimeData ℓ hZ rmov amov chimov)
    (φ : Gloc K P.wmov.1) (hφ : urRes K P.wmov.1 φ = frobElt (eUr K P.wmov.1))
    (hN : (rmov : ℤ) + 1 - chimov * amov ≠ 0) (eW : κ ≃ (Fin 2 ⊕ Fin 2) ⊕ Fin (4 * ω))
    (hlen : v2 (central DW.det) =
      ((2 * ((padicValInt 2 ((rmov : ℤ) + 1 - chimov * amov) : ℕ) : ℤ) + 4 * (ω : ℤ) : ℤ) :
        WithTop ℤ))
    (Pr : LocalPresentations P chimov (localTateMatrix (Ecurve ℓ) P.wmov φ))
    (φ' : Gloc K P.wmov'.1) (hφ' : urRes K P.wmov'.1 φ' = frobElt (eUr K P.wmov'.1)) :
    ∃ Q : (Matrix (Fin 2) (Fin 2) ℤ_[2])ˣ,
      (genuineBlocksQ hT hK P M φ hφ hN eW hlen Pr).FrZ =
        (Q : Matrix (Fin 2) (Fin 2) ℤ_[2]) *
          localTateMatrix (Ecurve ℓ) (genuineBlocksQ hT hK P M φ hφ hN eW hlen Pr).wmov' φ' *
          ((Q⁻¹ : (Matrix (Fin 2) (Fin 2) ℤ_[2])ˣ) : Matrix (Fin 2) (Fin 2) ℤ_[2]) :=
  hFrGal'_of_conj (secondPlaceFrobeniusConj_of_inertia hI ℓ) M P.wmov P.wmov' φ φ' P.hwmov
    P.hwmov' (hres_of_places hK P M.hprime).1 (hres_of_places hK P M.hprime).2 hφ hφ'

end ZInQ.Contrib.OneProof.Ms2Calibration.Blocks
