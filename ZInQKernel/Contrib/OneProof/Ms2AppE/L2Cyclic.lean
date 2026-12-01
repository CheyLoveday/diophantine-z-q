import ZInQKernel.Contrib.OneProof.MsAppELengths.CentralCalibration

/-!
# `L₂` is cyclic, the constant `e₂`, and the valuation of `exp*` on `L₂`

Manuscript App. E, proof of Proposition `ex:app-central-calibration`, tex 7638–7639 and
7657–7660: `L₂ = H¹(ℚ₂, T_h)/H¹_f(ℚ₂, T_h)` is the free rank-one quotient, and `e₂` is the
valuation of `exp*` on a generator of `L₂`.

The composite of `exp*` with the period on the Betti line is, in the tree, one injective
`ℤ₂`-linear functional `ex : L2 E τ → ℚ₂` per local type (clause R2, `KatoRecipCentral`; Kato,
Astérisque 295, §14.13, p. 242). This file proves, for any such injective `ex`:

* `exists_cyclic_of_injective` — a finitely generated `ℤ₂`-module with an injective `ℤ₂`-linear
  map to `ℚ₂` is cyclic (the generator of largest `|ex|` generates). PROVED.
* `card_quot_generator` — if `L = ℤ₂ g` and `w = a • g ≠ 0`, then `L/ℤ₂ w` has `2^{v₂(a)}`
  elements. PROVED.
* `valuation_eq_add_length` — `v₂(ex w) = v₂(ex g) + ℓ_ℤ(L/ℤ₂ w)` for `w ≠ 0`. PROVED.
* `e₂ ex g = v₂(ex g)` and `e₂_indep` — it does not depend on the generator. PROVED.
* At the local types: `l2_cyclic` — `L2 E τ` is cyclic, from the finiteness leaf `LocLimFG`.

## Leaf

* `LocLimFG E τ` — `H¹(ℚ₂, T₂B_τ) = lim_i H¹(ℚ₂, B_τ[2^i])` is a finitely generated
  `ℤ₂`-module (Tate's local finiteness). See its docstring.

Lengths are `Module.length ℤ`, as for `iJ` in the tree; for a finite `2`-group of order `2^n`
it is `n` (`length_int_eq_of_card`).
-/

noncomputable section

namespace ZInQ.Manuscript.Ms2AppE

open CategoryTheory NumberField IsDedekindDomain WeierstrassCurve Module
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.AppEK1
  ZInQ.Manuscript.RC.LambdaCoef ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.RC.Even
  ZInQ.Manuscript.AppEK1 ZInQ.Manuscript.MsAppELengths

/-! ### Lengths of finite `2`-groups -/

/-- **A group of order `2^n` has `ℤ`-length `n`** (for any `ℤ`-module structure, all of which
agree). PROVED. -/
theorem length_int_eq_of_card {A : Type} [AddCommGroup A] [Module ℤ A] {n : ℕ}
    (h : Nat.card A = 2 ^ n) : length ℤ A = n := by
  have : Finite A := Nat.finite_of_card_ne_zero (by rw [h]; positivity)
  obtain rfl : ‹Module ℤ A› = AddCommGroup.toIntModule A := Subsingleton.elim _ _
  rw [length_eq_primeFactors, h, Nat.prime_two.primeFactorsList_pow n,
    List.length_replicate]

/-! ### Cyclicity and the valuation of an injective functional -/

section Generic

variable {L : Type} [AddCommGroup L] [Module ℤ_[2] L]

theorem smul_padic_eq (a : ℤ_[2]) (q : ℚ_[2]) : a • q = (a : ℚ_[2]) * q :=
  rfl

/-- **A finitely generated `ℤ₂`-module with an injective `ℤ₂`-linear map to `ℚ₂` is cyclic**:
among finitely many generators, one with largest `|ex|` generates. PROVED. -/
theorem exists_cyclic_of_injective [Module.Finite ℤ_[2] L] (ex : L →ₗ[ℤ_[2]] ℚ_[2])
    (hex : Function.Injective ex) : ∃ g : L, Submodule.span ℤ_[2] {g} = ⊤ := by
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule ℤ_[2] L).FG)
  rcases s.eq_empty_or_nonempty with rfl | hne
  · refine ⟨0, ?_⟩
    rw [Finset.coe_empty, Submodule.span_empty] at hs
    rw [Submodule.span_singleton_eq_bot.mpr rfl, hs]
  obtain ⟨g, -, hmax⟩ := s.exists_max_image (fun y => ‖ex y‖) hne
  refine ⟨g, eq_top_iff.mpr (hs ▸ Submodule.span_le.mpr fun y hy => ?_)⟩
  have hle : ‖ex y‖ ≤ ‖ex g‖ := hmax y hy
  by_cases h0 : ex g = 0
  · rw [h0, norm_zero] at hle
    have : ex y = 0 := norm_le_zero_iff.mp hle
    have hy0 : y = 0 := hex (by rw [this, map_zero])
    rw [SetLike.mem_coe, hy0]
    exact zero_mem _
  · have hc : ‖ex y / ex g‖ ≤ 1 := by
      rw [norm_div, div_le_one (norm_pos_iff.mpr h0)]
      exact hle
    obtain ⟨c, hc'⟩ : ∃ c : ℤ_[2], (c : ℚ_[2]) = ex y / ex g := ⟨⟨_, hc⟩, rfl⟩
    have hy : y = c • g := by
      apply hex
      rw [map_smul, smul_padic_eq, hc', div_mul_cancel₀ _ h0]
    rw [SetLike.mem_coe, hy]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self g)

/-- **`ℤ₂/(a)` has `2^{v₂(a)}` elements** for `a ≠ 0`. PROVED. -/
theorem card_quot_span_padic {a : ℤ_[2]} (ha : a ≠ 0) :
    Nat.card (ℤ_[2] ⧸ Submodule.span ℤ_[2] {a}) = 2 ^ a.valuation := by
  have hspan : (Submodule.span ℤ_[2] {a} : Ideal ℤ_[2]) =
      RingHom.ker (PadicInt.toZModPow (p := 2) a.valuation) := by
    rw [PadicInt.ker_toZModPow]
    conv_lhs => rw [PadicInt.unitCoeff_spec ha]
    exact Ideal.span_singleton_mul_left_unit (PadicInt.unitCoeff ha).isUnit _
  change Nat.card (ℤ_[2] ⧸ (Submodule.span ℤ_[2] {a} : Ideal ℤ_[2])) = _
  rw [hspan, Nat.card_congr (RingHom.quotientKerEquivOfSurjective
    (ZMod.ringHom_surjective (PadicInt.toZModPow (p := 2) a.valuation))).toEquiv, Nat.card_zmod]

/-- **The quotient by a nonzero element of a cyclic `L ⊆ ℚ₂`**: if `L = ℤ₂ g` and `w ≠ 0`, then
`w = a • g` with `a ≠ 0`, `ex g ≠ 0`, and `L/ℤ₂ w` has `2^{v₂(a)}` elements. PROVED. -/
theorem card_quot_generator {ex : L →ₗ[ℤ_[2]] ℚ_[2]} (hex : Function.Injective ex) {g : L}
    (hg : Submodule.span ℤ_[2] {g} = ⊤) {w : L} (hw : w ≠ 0) :
    ∃ a : ℤ_[2], a ≠ 0 ∧ w = a • g ∧ ex g ≠ 0 ∧
      Nat.card (L ⧸ Submodule.span ℤ_[2] {w}) = 2 ^ a.valuation := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (hg ▸ Submodule.mem_top : w ∈ _)
  have ha : a ≠ 0 := by
    rintro rfl
    exact hw (zero_smul _ _)
  have hg0 : ex g ≠ 0 := by
    intro h
    exact hw (hex (by rw [map_smul, h, smul_zero, map_zero]))
  refine ⟨a, ha, rfl, hg0, ?_⟩
  have hinj : Function.Injective (LinearMap.toSpanSingleton ℤ_[2] L g) := by
    intro b c hbc
    have := congrArg ex hbc
    simp only [LinearMap.toSpanSingleton_apply, map_smul, smul_padic_eq] at this
    exact Subtype.ext (mul_right_cancel₀ hg0 this)
  have hsurj : Function.Surjective (LinearMap.toSpanSingleton ℤ_[2] L g) := by
    intro y
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp (hg ▸ Submodule.mem_top : y ∈ _)
    exact ⟨b, hb⟩
  let e := LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩
  have hmap : (Submodule.span ℤ_[2] {a}).map (e : ℤ_[2] →ₗ[ℤ_[2]] L) =
      Submodule.span ℤ_[2] {a • g} := by
    rw [Submodule.map_span, Set.image_singleton]
    rfl
  rw [← Nat.card_congr (Submodule.Quotient.equiv _ _ e hmap).toEquiv, card_quot_span_padic ha]

/-- **`v₂(ex w) = v₂(ex g) + ℓ(L/ℤ₂ w)`** for a generator `g` of `L` and `w ≠ 0`; the length is
the `ℤ`-length of the (finite) quotient. PROVED. -/
theorem valuation_eq_add_length {ex : L →ₗ[ℤ_[2]] ℚ_[2]} (hex : Function.Injective ex) {g : L}
    (hg : Submodule.span ℤ_[2] {g} = ⊤) {w : L} (hw : w ≠ 0) :
    length ℤ (L ⧸ Submodule.span ℤ_[2] {w}) ≠ ⊤ ∧
      (ex w).valuation =
        (ex g).valuation + ((length ℤ (L ⧸ Submodule.span ℤ_[2] {w})).toNat : ℤ) := by
  obtain ⟨a, ha, rfl, hg0, hcard⟩ := card_quot_generator hex hg hw
  rw [length_int_eq_of_card hcard, ENat.toNat_natCast]
  refine ⟨ENat.natCast_ne_top _, ?_⟩
  rw [map_smul, smul_padic_eq, Padic.valuation_mul (PadicInt.coe_ne_zero.mpr ha) hg0,
    PadicInt.valuation_coe]
  ring

/-- **`e₂`: the valuation of `ex` on a generator of `L`.** -/
def e₂ (ex : L →ₗ[ℤ_[2]] ℚ_[2]) (g : L) : ℤ := (ex g).valuation

/-- **`e₂` does not depend on the generator.** PROVED. -/
theorem e₂_indep {ex : L →ₗ[ℤ_[2]] ℚ_[2]} (hex : Function.Injective ex) {g g' : L}
    (hg : Submodule.span ℤ_[2] {g} = ⊤) (hg' : Submodule.span ℤ_[2] {g'} = ⊤) :
    e₂ ex g = e₂ ex g' := by
  by_cases h0 : g' = 0
  · have hL : (⊤ : Submodule ℤ_[2] L) = ⊥ := by
      rw [← hg', h0, Submodule.span_singleton_eq_bot.mpr rfl]
    have hg0 : g = 0 := by
      have : g ∈ (⊤ : Submodule ℤ_[2] L) := Submodule.mem_top
      rwa [hL, Submodule.mem_bot] at this
    rw [hg0, h0]
  · obtain ⟨-, h⟩ := valuation_eq_add_length hex hg h0
    have hq : length ℤ (L ⧸ Submodule.span ℤ_[2] {g'}) = 0 := by
      rw [hg']
      exact length_int_eq_of_card (by rw [Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,
        inferInstance⟩, pow_zero])
    rw [e₂, e₂, h, hq]
    simp

end Generic

/-! ### The local types at two -/

section Local

variable (E : WeierstrassCurve ℚ) (τ : LocType2)

/-- **Leaf — finite generation of `H¹(ℚ₂, T₂B_τ)` over `ℤ₂`** (`LocLim E τ`, the inverse limit
over `i` of `H¹(G_{ℚ₂}, B_τ(ℚ̄₂)[2^i])`).

Printed source: Tate's local finiteness theorem, `H^r(K, M)` is finite for a finite
`G_K`-module `M` over a `p`-adic field `K` (Milne, *Arithmetic Duality Theorems*, 2nd ed.
(2006), Ch. I, Thm. 2.1; page reading UNREAD for the finiteness clause), together with the
passage to the limit over `i`: the inverse limit of the finite groups `H¹(ℚ₂, B_τ[2^i])` along
`P ↦ 2P` is a finitely generated `ℤ₂`-module (Tate, *Relations between `K₂` and Galois
cohomology*, Invent. Math. 36 (1976), §2; UNREAD). What is missing to prove it here: the
finiteness of `H¹(G_{ℚ₂}, B_τ[2^i])` for the repository's continuous cohomology, and a bound on
the number of generators of these groups uniform in `i` (e.g. from the sequence
`0 → B[2] → B[2^{i+1}] → B[2^i] → 0` and the finiteness of `H^0, H^1` with `B[2]`-coefficients),
which together give finite generation of the limit (a compact `ℤ₂`-module `M` with `M/2M` finite
is finitely generated). -/
def LocLimFG : Prop := Module.Finite ℤ_[2] (LocLim E τ)

variable {E τ} [E.IsElliptic]

/-- **`L₂` is cyclic** (tex 7638–7639, "the free rank-one quotient"): from `LocLimFG` and any
injective `ℤ₂`-linear `ex : L₂ → ℚ₂` (clause R2). PROVED from the leaf. -/
theorem l2_cyclic (hfg : LocLimFG E τ) {ex : L2 E τ →ₗ[ℤ_[2]] ℚ_[2]}
    (hex : Function.Injective ex) : ∃ g : L2 E τ, Submodule.span ℤ_[2] {g} = ⊤ := by
  have : Module.Finite ℤ_[2] (LocLim E τ) := hfg
  exact exists_cyclic_of_injective ex hex

/-- **`L₂` is nonzero as soon as some local class is outside `H¹_f`**, and then a generator has
nonzero image under `ex`. PROVED. -/
theorem ex_generator_ne_zero {ex : L2 E τ →ₗ[ℤ_[2]] ℚ_[2]} (hex : Function.Injective ex)
    {g : L2 E τ} (hg : Submodule.span ℤ_[2] {g} = ⊤) {c : LocLim E τ} (hc : c ∉ H1f E τ) :
    ex g ≠ 0 := by
  have hw : L2.mk E τ c ≠ 0 := fun h => hc ((L2.mk_eq_zero_iff E τ c).mp h)
  obtain ⟨-, -, -, h, -⟩ := card_quot_generator hex hg hw
  exact h

end Local

end ZInQ.Manuscript.Ms2AppE
