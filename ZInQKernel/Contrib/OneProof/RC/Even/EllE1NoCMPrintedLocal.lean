import ZInQKernel.Contrib.OneProof.RC.Even.EllE1NoCMPrinted

/-! # Potentially good reduction over an arbitrary field of characteristic zero

`PotGoodAt E p` (`EllE1NoCMPrinted`) asks for good reduction over a number field `K` at a valuation subring
of `K` above `p`. Momose's "potentially good reduction at `q`" is local: good reduction after a finite
extension of the completion at `q`. `PotGoodAt'` drops the global requirement: `K` is any field of
characteristic zero (for instance a finite extension of `ℚ₃`), `A` any valuation subring of `K` in which
`p` is not a unit. This is weaker than `PotGoodAt`, so the leaf `¬ EllNoCMOpen → PotGoodAt' (ellWa 1) 3`
is weaker than `MomoseCMPotGoodE1`, and reading it needs no local-to-global step. Reading "potentially
good reduction" as `PotGoodAt'` remains a TRANSCRIPTION (Momose defines neither term).

PROVED:

* `potGoodAt'_of_potGoodAt`: `PotGoodAt E p → PotGoodAt' E p`;
* **`not_potGoodAt'_ellWa_one_three`**: `E₁` never acquires good reduction above `3`, over any field of
  characteristic zero (the argument of `not_potGoodAt_ellWa_one_three` uses only that `A` is a subring of
  `K`: `208³ Δ(W) = 2304 c₄(W)³` gives `1 = 3 (768 t − 2999637)` in `A`);
* `MomoseCMPotGoodE1'` (the weaker leaf), `momoseCMPotGoodE1'_of` (`MomoseCMPotGoodE1 → MomoseCMPotGoodE1'`)
  and **`ellNoCMOpen_of_printed'`**: `MomoseCMPotGoodE1' → EllNoCMOpen`.

Local instances: none.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even

open WeierstrassCurve ZInQ.Contrib.K16KatoTwist

/-- **Potentially good reduction at `p`, local form** (concrete; reading it as Momose's notion is a
TRANSCRIPTION): over some field `K` of characteristic zero, at some valuation subring `A` of `K` in which
`p` is not a unit, `E ⊗ K` is isomorphic to a Weierstrass curve over `A` with unit discriminant. -/
def PotGoodAt' (E : WeierstrassCurve ℚ) (p : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : CharZero K) (A : ValuationSubring K),
    ¬ IsUnit ((p : ℤ) : A) ∧ ∃ (W : WeierstrassCurve A) (C : VariableChange K),
      C • W.map (algebraMap A K) = E.baseChange K ∧ IsUnit W.Δ

/-- `PotGoodAt → PotGoodAt'` (PROVED). -/
theorem potGoodAt'_of_potGoodAt {E : WeierstrassCurve ℚ} {p : ℕ} (h : PotGoodAt E p) :
    PotGoodAt' E p := by
  obtain ⟨K, hK, hN, A, hp, W, C, hC, hΔ⟩ := h
  exact ⟨K, hK, inferInstance, A, hp, W, C, hC, hΔ⟩

/-- **`E₁` has no potentially good reduction at `3` over any field of characteristic zero**
(PROVED). -/
theorem not_potGoodAt'_ellWa_one_three : ¬ PotGoodAt' (ellWa 1) 3 := by
  rintro ⟨K, _, _, A, h3, W, C, hC, hΔ⟩
  have hinj : Function.Injective (algebraMap A K) := Subtype.val_injective
  have hc := congrArg WeierstrassCurve.c₄ hC
  have hd := congrArg WeierstrassCurve.Δ hC
  rw [variableChange_c₄, map_c₄, baseChange, map_c₄, ellWa_one_c₄] at hc
  rw [variableChange_Δ, map_Δ, baseChange, map_Δ, ellWa_one_Δ] at hd
  set v : K := ((C.u⁻¹ : Kˣ) : K)
  set c : K := algebraMap A K W.c₄
  set d : K := algebraMap A K W.Δ
  have hc' : v ^ 4 * c = 208 := by rw [hc]; norm_num
  have hd' : v ^ 12 * d = 2304 := by rw [hd]; norm_num
  have key : (208 : K) ^ 3 * d = 2304 * c ^ 3 := by
    rw [← hc', ← hd']
    ring
  set δ : Aˣ := hΔ.unit
  have hδ : algebraMap A K (↑δ⁻¹ : A) * d = 1 := by
    have hdδ : d = algebraMap A K (δ : A) := by rw [IsUnit.unit_spec]
    rw [hdδ, ← map_mul, Units.inv_mul, map_one]
  set t : A := W.c₄ ^ 3 * ↑δ⁻¹
  have ht : (8998912 : A) = 2304 * t := by
    apply hinj
    have e : algebraMap A K (2304 * t) = 2304 * c ^ 3 * algebraMap A K (↑δ⁻¹ : A) := by
      simp only [t, map_mul, map_pow, map_ofNat]
      ring
    rw [e, map_ofNat, ← key]
    linear_combination (-(208 : K) ^ 3) * hδ
  apply h3
  refine IsUnit.of_mul_eq_one (768 * t - 2999637) ?_
  push_cast
  linear_combination (-1 : A) * ht

/-- **Momose, Compositio Math. 97 (1995), p. 346, at `E₁` and `3`, local form** (PRINTED leaf, weaker than
`MomoseCMPotGoodE1`; see `EllE1NoCMPrinted` for the verbatim statement and the CM-reading TRANSCRIPTION). -/
def MomoseCMPotGoodE1' : Prop :=
  ¬ EllNoCMOpen → PotGoodAt' (ellWa 1) 3

/-- The global form of the leaf implies the local form (PROVED). -/
theorem momoseCMPotGoodE1'_of (h : MomoseCMPotGoodE1) : MomoseCMPotGoodE1' :=
  fun hn => potGoodAt'_of_potGoodAt (h hn)

/-- **`EllNoCMOpen` from the local form of Momose's theorem** (PROVED). -/
theorem ellNoCMOpen_of_printed' (h : MomoseCMPotGoodE1') : EllNoCMOpen := by
  by_contra hn
  exact not_potGoodAt'_ellWa_one_three (h hn)

end ZInQ.Manuscript.RC.Even
