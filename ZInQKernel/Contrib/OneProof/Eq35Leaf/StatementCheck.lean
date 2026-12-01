import ZInQKernel.Contrib.OneProof.RC.Wiring.GenuineEq35ILP
import ZInQKernel.Contrib.OneProof.RC.Wiring.Central

/-!
**Theorem 5.3: a statement check for the (3.5) leaf (the leaf is conclusion-shaped)**

Proposition `ex:limits-uniform-lower-bound` (tex 4909–5202) at the ring instances `(h, k')` of
Proposition `ex:sec7-genus-lower` (tex 2418–2446).

**What this file certifies.** The (3.5) leaf (`Eq35InputsGenuineABoundedR`, through its minimal
form `Eq35InputsGenuineABoundedRL`) quantifies existentially over the coordinates `u_prim`. Its
regularity conjunct and its (4.6) conjunct are then met by choosing `u_prim(h, k') = 2^e` with
`e = 2 j_rc(h, k') − 4 ω(h) − s(h) − s(hk')`, the exponent of (3.5) itself (with `t = 0`,
`err = 0`, `C₀ = 0`), and its outer conjunct asks for genuine retained outer models whose starting
coordinates have the valuation `e`. The theorem `eq35InputsRL_of_target` proves:

  `Eq35Target W` + `OuterRealizable W` ⟹ `Eq35InputsGenuineABoundedRL W`,

where `OuterRealizable W` is the explicit realizability hypothesis: for every `A`, whenever the
exponent `e` of (3.5) is bounded below on the companion pairs with `ω(k') ≤ A`, a retained outer
family exists over `𝒪` (sizes at most the cap of (5.1), every matrix a genuine two-term model, the
switch input for every sequence of instances) whose starting coordinates have valuation `e`.
The conclusion `Eq35Target W` is used exactly once: it gives the lower bound on `e` that the
realizability hypothesis asks for (and that the outer conjunct forces, by (5.5)).

Together with the converse `eq35Target_of_inputsARL` (minimal form ⟹ (3.5)), this shows that,
modulo the realizability of outer families with prescribed coordinate valuations, the leaf has the
strength of its own conclusion (3.5): it is conclusion-shaped. **This discharges nothing**: it
neither proves `Eq35Target W` nor `OuterRealizable W`, and it does not tie the chosen coordinates
`2^e` or the outer models to the actual arithmetic instance. It is a statement check only.

Non-vacuity of the shape of the realizability hypothesis, at the level of the structures over
`ℤ₂ ⊂ ℚ₂` and with the matrix condition dropped (`Gen := True`): `toyRealizable` realizes every
family of nonnegative target exponents `m i` by the models `exScaled (m i)` (actual classes
`2^(m i)`, coordinate `2^(m i)`).

PROVED: `vO_iotaO_two_zpow`, `lambdaHalfToFrac_two_zpow`, `centralSpecialization_two_zpow`,
`eq35InputsRL_of_target`, `eq35Target_iff_of_realizable`, `exScaled_coord`, `toyRealizable`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Wiring.Eq35Leaf

open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
  ZInQ.Manuscript.RC.Uniform ZInQ.Manuscript.RC.Rings ZInQ.Manuscript.RC.Wiring
  Module CategoryTheory Filter
open ZInQ.Manuscript.RC.Determinant (OO)
open ZInQ.Contrib.RC53Assist.OuterRealization (RetainedOuterModels RetainedOuterSwitchData
  IsGenuineTwoTermModel)

attribute [local instance] Nat.fact_prime_two

/-! ### Powers of `2` -/

/-- `2` is a unit of `Λ[1/2]`. Kind: definition. -/
def twoUnit : (LambdaHalf)ˣ :=
  (IsLocalization.Away.algebraMap_isUnit (2 : Lambda) : IsUnit (algebraMap Lambda LambdaHalf 2)).unit

theorem twoUnit_val : ((twoUnit : (LambdaHalf)ˣ) : LambdaHalf) = 2 := by
  rw [twoUnit, IsUnit.unit_spec, map_ofNat]

/-- The image of `2^e ∈ Λ[1/2]` in `Frac Λ` is `2^e`. Kind: PROVED. -/
theorem lambdaHalfToFrac_two_zpow (e : ℤ) :
    lambdaHalfToFrac (((twoUnit ^ e : (LambdaHalf)ˣ)) : LambdaHalf) =
      (2 : FractionRing Lambda) ^ e := by
  have h := Units.coe_map (lambdaHalfToFrac.toRingHom.toMonoidHom) (twoUnit ^ e)
  rw [map_zpow, Units.val_zpow_eq_zpow_val, Units.coe_map] at h
  simp only [AlgHom.toRingHom_eq_coe, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    RingHom.coe_coe, twoUnit_val, map_ofNat] at h
  exact h.symm

/-- The central specialization of `2^e ∈ Λ[1/2]` is `2^e ∈ ℚ₂`. Kind: PROVED. -/
theorem centralSpecialization_two_zpow (e : ℤ) :
    centralSpecialization (((twoUnit ^ e : (LambdaHalf)ˣ)) : LambdaHalf) =
      (2 : ℚ_[2]) ^ e := by
  have h := Units.coe_map (centralSpecialization.toMonoidHom) (twoUnit ^ e)
  rw [map_zpow, Units.val_zpow_eq_zpow_val, Units.coe_map] at h
  simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, twoUnit_val, map_ofNat] at h
  exact h.symm

/-- `v_𝒪 (ι_𝒪 2^e) = e` (tex 4729, 2747–2748). Kind: PROVED. -/
theorem vO_iotaO_two_zpow (e : ℤ) :
    vO (iotaO ((2 : FractionRing Lambda) ^ e)) = ((e : ℤ) : WithTop ℤ) := by
  rw [map_zpow₀, map_ofNat]
  rcases e with n | n
  · rw [Int.ofNat_eq_natCast, zpow_natCast, AddValuation.map_pow, vO_two]
    rw [← WithTop.coe_one, ← WithTop.coe_nsmul, nsmul_one]
  · rw [zpow_negSucc, AddValuation.map_inv, AddValuation.map_pow, vO_two,
      ← WithTop.coe_one, ← WithTop.coe_nsmul, nsmul_one, Int.negSucc_eq]
    rfl

/-! ### The statement check -/

variable {ℓ : ℕ} (W : WData ℓ)

/-- **The exponent of (3.5)** at a ring instance: `2 j_rc(h, k') − 4 ω(h) − s(h) − s(hk')`
(tex 2441–2446). Kind: definition. -/
def eq35Exponent (h k' : ℤ) : ℤ :=
  2 * W.jrc h k' - 4 * (omega h : ℤ) - sFun ℓ h - sFun ℓ (h * k')

/-- **Realizability of prescribed coordinate valuations at `A`**: the outer conjunct at `A` of
the (3.5) leaf with the target valuations `m i` in place of `v_𝒪 (ι_𝒪 u_prim)` — a retained
outer family over `𝒪` for the companion pairs with `ω(k') ≤ A`, of sizes at most the cap of (5.1),
every matrix a genuine two-term model, starting coordinates of valuation `m i`, and the switch
input for every sequence of instances. Kind: definition (a hypothesis, not proved). -/
def OuterRealizableAt (A : ℕ) (m : CompanionPair W A → ℤ) : Prop :=
  ∃ (Pl : Type) (T : RetainedOuterModels OO (FractionRing OO) (CompanionPair W A) Pl),
    (∀ l, T.nOf l ≤ eq51Cap ℓ A l.length) ∧
    (∀ i l, IsGenuineTwoTermModel (T.model i l).M) ∧
    (∀ i : CompanionPair W A, vO (T.model i []).coord = ((m i : ℤ) : WithTop ℤ)) ∧
    ∀ inst : ℕ → CompanionPair W A,
      RetainedOuterSwitchData (Filter.hyperfilter ℕ) (2 : OO) T inst

/-- **The explicit realizability hypothesis**: for every `A`, if the exponent of (3.5) is bounded
below on the companion pairs with `ω(k') ≤ A`, its values are realized as coordinate valuations
of a genuine retained outer family (`OuterRealizableAt`). Kind: definition (a hypothesis, not
proved). -/
def OuterRealizable : Prop :=
  ∀ A : ℕ, (∃ C : ℤ, ∀ i : CompanionPair W A, -C ≤ eq35Exponent W i.h i.k) →
    OuterRealizableAt W A fun i => eq35Exponent W i.h i.k

/-- **Statement check: (3.5) plus realizability gives the minimal form of the (3.5) leaf.**
With `u_prim(h, k') = 2^e`, `e` the exponent of (3.5): `u_prim ∈ Λ[1/2]`; (4.6) holds with
`t = 0`, `err = 0`, `C₀ = 0` (`v₂` of the central specialization is `e`); and `Eq35Target W`
bounds `e` below at each `A`, so `OuterRealizable W` gives the outer conjunct
(`v_𝒪 (ι_𝒪 2^e) = e`). This discharges nothing (see the module docstring): it certifies that the
leaf is conclusion-shaped. Kind: PROVED (from the two hypotheses). -/
theorem eq35InputsRL_of_target (h35 : Eq35Target W) (hreal : OuterRealizable W) :
    Eq35InputsGenuineABoundedRL W := by
  refine ⟨fun h k' => (2 : FractionRing Lambda) ^ eq35Exponent W h k', 0, ?_, ?_, ?_⟩
  · intro h k' _ _ _
    exact ⟨_, lambdaHalfToFrac_two_zpow (eq35Exponent W h k')⟩
  · intro h k' _ _ _ uh huh
    have huh' : uh = ((twoUnit ^ eq35Exponent W h k' : (LambdaHalf)ˣ) : LambdaHalf) :=
      lambdaHalfToFrac_injective (huh.trans (lambdaHalfToFrac_two_zpow _).symm)
    refine ⟨fun _ => 0, 0, fun _ => Nat.zero_le _, le_refl _, ?_⟩
    rw [huh', centralSpecialization_two_zpow, v2_two_zpow]
    simp only [CharP.cast_eq_zero, Finset.sum_const_zero, sub_zero, add_zero]
    rfl
  · intro A
    obtain ⟨CR, hCR⟩ := h35 A
    have hb : ∃ C : ℤ, ∀ i : CompanionPair W A, -C ≤ eq35Exponent W i.h i.k :=
      ⟨CR, fun i => by
        have := hCR i.h i.k i.prepared i.simpleZero i.rough i.omega_le
        unfold eq35Exponent
        omega⟩
    obtain ⟨Pl, T, hcap, hgen, hcoord, hsw⟩ := hreal A hb
    exact ⟨Pl, T, hcap, hgen, fun i => (hcoord i).trans (vO_iotaO_two_zpow _).symm, hsw⟩

/-- **Under realizability, (3.5) and the minimal form of the leaf are equivalent**
(`eq35InputsRL_of_target` one way, `eq35Target_of_inputsARL` the other). Kind: PROVED. -/
theorem eq35Target_iff_of_realizable (hreal : OuterRealizable W) :
    Eq35Target W ↔ Eq35InputsGenuineABoundedRL W :=
  ⟨fun h35 => eq35InputsRL_of_target W h35 hreal, eq35Target_of_inputsARL W⟩

/-! ### Non-vacuity of the shape of the realizability hypothesis (over `ℤ₂ ⊂ ℚ₂`) -/

section Toy

open Matrix
open ZInQ.Contrib.RC53Assist.OuterRealization (RetainedOuterPart exScaled)
open ZInQ.Manuscript.RC.Central

/-- The actual coordinate of `exScaled j` is `2^j`. Kind: PROVED. -/
theorem exScaled_coord (j : ℕ) : (exScaled j).coord = (2 : ℚ_[2]) ^ j := by
  have hnum : detCols (colsZW (fun _ : Fin 1 => algebraMap ℤ_[2] ℚ_[2] (2 ^ j))
      (Fin.elim0 : Fin 0 → Fin 1 → ℚ_[2])) = 2 ^ j := by
    simp only [detCols, colsMat, colsZW]
    rw [Matrix.det_fin_one]
    simp only [Matrix.of_apply, Fin.cons_zero]
    rw [map_pow, map_ofNat]
  have hden : detCols (colsDWY ((0 : Matrix (Fin 1) (Fin 1) ℤ_[2]).map (algebraMap ℤ_[2] ℚ_[2]))
      (Fin.elim0 : Fin 0 → Fin 1 → ℚ_[2]) fun _ => 1) = 1 := by
    simp only [detCols, colsMat, colsDWY]
    rw [Matrix.det_fin_one]
    simp [Fin.snoc]
  show detCols (colsZW (fun _ : Fin 1 => algebraMap ℤ_[2] ℚ_[2] (2 ^ j)) Fin.elim0) *
      ((fun _ : Fin 1 => algebraMap ℤ_[2] ℚ_[2] 1) ⬝ᵥ fun _ => 1) /
      detCols (colsDWY ((0 : Matrix (Fin 1) (Fin 1) ℤ_[2]).map (algebraMap ℤ_[2] ℚ_[2]))
        Fin.elim0 fun _ => 1) = 2 ^ j
  rw [hnum, hden]
  simp [dotProduct]

/-- **Every family of nonnegative target exponents is realized at the level of the structures**
(over `ℤ₂ ⊂ ℚ₂`, the matrix condition dropped, `Gen := True`): the models `exScaled (m i)` have
coordinates `2^(m i)` and zero matrices, so outer kernel dimension one and no switch is required.
This is the structural shape of `OuterRealizableAt`, not an instance of it (no genuineness, a
different ring). Kind: PROVED. -/
theorem toyRealizable (Inst : Type) (m : Inst → ℕ) :
    RetainedOuterPart (2 : ℤ_[2]) ℚ_[2] Inst (fun _ => 0) (fun _ => True)
      (Padic.addValuation (p := 2)) (fun i => (2 : ℚ_[2]) ^ m i) := by
  refine ⟨Unit, ⟨fun _ => 0, fun i _ => exScaled (m i)⟩, fun _ => le_rfl, fun _ _ => trivial,
    fun i => congrArg _ (exScaled_coord (m i)), fun inst => ⟨fun l hl => ?_⟩⟩
  have h1 := eq35RScaled_outerKerDim (Filter.hyperfilter ℕ) (fun j => m (inst j)) l
  exact absurd (h1 ▸ hl) (lt_irrefl 1)

end Toy

end ZInQ.Manuscript.RC.Wiring.Eq35Leaf
