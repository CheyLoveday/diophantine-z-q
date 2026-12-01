import ZInQKernel.Contrib.OneProof.MsAppFLocal.Basic
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Unramified and tamely ramified local characters

For a field `E`, this file builds the unramified character `u ↦ c ^ v(u)` and the tamely
ramified character with prescribed residue character on units and prescribed value at the
uniformizer, computes their conductors, and shows that every character of conductor at
most one is of this form.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.MsAppFLocal

open ZInQ.Manuscript.RC.O12Local

variable {p : ℕ} [Fact p.Prime] {E : Type*} [Field E]

/-- Residue of a norm-one element (same body as the tree's `localUnitResidue`, so the two
are definitionally equal). -/
def unitResidue (u : ℚ_[p]ˣ) (hu : ‖(u : ℚ_[p])‖ = 1) : (ZMod p)ˣ :=
  Units.map PadicInt.toZMod.toMonoidHom (PadicInt.mkUnits hu)

/-! ## Helpers on residues and valuations -/

private theorem chars_unitResidue_congr {u v : ℚ_[p]ˣ} (h : u = v)
    (hu : ‖(u : ℚ_[p])‖ = 1) (hv : ‖(v : ℚ_[p])‖ = 1) :
    unitResidue u hu = unitResidue v hv := by
  subst h
  rfl

private theorem chars_unitResidue_mul (u v : ℚ_[p]ˣ) (hu : ‖(u : ℚ_[p])‖ = 1)
    (hv : ‖(v : ℚ_[p])‖ = 1) (huv : ‖((u * v : ℚ_[p]ˣ) : ℚ_[p])‖ = 1) :
    unitResidue (u * v) huv = unitResidue u hu * unitResidue v hv := by
  have e : PadicInt.mkUnits huv = PadicInt.mkUnits hu * PadicInt.mkUnits hv := by
    apply Units.ext
    apply Subtype.ext
    rfl
  unfold unitResidue
  rw [e, map_mul]

private theorem chars_unitResidue_one (h : ‖((1 : ℚ_[p]ˣ) : ℚ_[p])‖ = 1) :
    unitResidue (1 : ℚ_[p]ˣ) h = 1 := by
  have e : PadicInt.mkUnits h = 1 := by
    apply Units.ext
    apply Subtype.ext
    rfl
  unfold unitResidue
  rw [e, map_one]

private theorem chars_valuation_eq_zero {u : ℚ_[p]ˣ} (hu : ‖(u : ℚ_[p])‖ = 1) :
    Padic.valuation (u : ℚ_[p]) = 0 := by
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  have h := (Padic.norm_eq_zpow_neg_valuation u.ne_zero : ‖(u : ℚ_[p])‖ =
    (p : ℝ) ^ (-Padic.valuation (u : ℚ_[p])))
  rw [hu, ← zpow_zero (p : ℝ), zpow_right_inj₀ (by positivity : (0 : ℝ) < p) hp.ne'] at h
  omega

private theorem chars_valuation_uniformizer :
    Padic.valuation ((uniformizer p : ℚ_[p]ˣ) : ℚ_[p]) = 1 := by
  simp [uniformizer]

/-- The unit part `u · p^{-v(u)}`. -/
private def chars_unitPart (u : ℚ_[p]ˣ) : ℚ_[p]ˣ :=
  u * (uniformizer p) ^ (-Padic.valuation (u : ℚ_[p]))

private theorem chars_norm_unitPart (u : ℚ_[p]ˣ) : ‖((chars_unitPart u : ℚ_[p]ˣ) : ℚ_[p])‖ = 1 := by
  have hv : Padic.valuation ((chars_unitPart u : ℚ_[p]ˣ) : ℚ_[p]) = 0 := by
    simp only [chars_unitPart, Units.val_mul, Units.val_zpow_eq_zpow_val]
    rw [Padic.valuation_mul u.ne_zero (zpow_ne_zero _ (uniformizer p).ne_zero),
      Padic.valuation_zpow, chars_valuation_uniformizer]
    ring
  rw [Padic.norm_eq_zpow_neg_valuation (chars_unitPart u).ne_zero, hv, neg_zero, zpow_zero]

private theorem chars_factor (u : ℚ_[p]ˣ) :
    u = chars_unitPart u * (uniformizer p) ^ Padic.valuation (u : ℚ_[p]) := by
  rw [chars_unitPart, mul_assoc, ← _root_.zpow_add, neg_add_cancel, zpow_zero, mul_one]

private theorem chars_unitPart_mul (u v : ℚ_[p]ˣ) :
    chars_unitPart (u * v) = chars_unitPart u * chars_unitPart v := by
  simp only [chars_unitPart]
  rw [Units.val_mul, Padic.valuation_mul u.ne_zero v.ne_zero, neg_add, _root_.zpow_add]
  ac_rfl

private theorem chars_unitPart_of_norm {u : ℚ_[p]ˣ} (hu : ‖(u : ℚ_[p])‖ = 1) :
    chars_unitPart u = u := by
  rw [chars_unitPart, chars_valuation_eq_zero hu, neg_zero, zpow_zero, mul_one]

/-- The residue of the unit part, as a homomorphism. -/
private def chars_res : ℚ_[p]ˣ →* (ZMod p)ˣ where
  toFun u := unitResidue (chars_unitPart u) (chars_norm_unitPart u)
  map_one' := by
    have h1 : chars_unitPart (1 : ℚ_[p]ˣ) = 1 := chars_unitPart_of_norm (by simp)
    rw [chars_unitResidue_congr h1 _ (by simp), chars_unitResidue_one]
  map_mul' u v := by
    rw [chars_unitResidue_congr (chars_unitPart_mul u v) _
      (by rw [← chars_unitPart_mul]; exact chars_norm_unitPart _),
      chars_unitResidue_mul _ _ (chars_norm_unitPart u) (chars_norm_unitPart v)]

private theorem chars_res_of_norm {u : ℚ_[p]ˣ} (hu : ‖(u : ℚ_[p])‖ = 1) :
    chars_res u = unitResidue u hu :=
  chars_unitResidue_congr (chars_unitPart_of_norm hu) _ _

private theorem chars_res_uniformizer : chars_res (uniformizer p) = 1 := by
  have h1 : chars_unitPart (uniformizer p) = 1 := by
    rw [chars_unitPart, chars_valuation_uniformizer, zpow_neg_one, mul_inv_cancel]
  change unitResidue _ _ = 1
  rw [chars_unitResidue_congr h1 _ (by simp), chars_unitResidue_one]

private theorem chars_unitResidue_eq_one {u : ℚ_[p]ˣ} (hu : unitAtLevel p 1 u) :
    unitResidue u hu.1 = 1 := by
  apply Units.ext
  let z := (PadicInt.mkUnits hu.1 : ℤ_[p])
  change PadicInt.toZMod z = 1
  have hz : PadicInt.toZMod (z - 1) = 0 := by
    change z - 1 ∈ RingHom.ker PadicInt.toZMod
    rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
    have h := hu.2.resolve_left (by decide : (1 : ℕ) ≠ 0)
    have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have hlt : ‖(u : ℚ_[p]) - 1‖ < 1 := by
      simpa only [pow_one] using h.trans_lt
        (show ((p : ℝ)⁻¹)^1 < 1 by simpa using inv_lt_one_of_one_lt₀ hp)
    exact hlt
  simpa only [map_sub, map_one, sub_eq_zero] using hz

/-- Conversely, a norm-one element with residue one is congruent to one modulo `p`. -/
private theorem chars_level_of_residue {u : ℚ_[p]ˣ} (hu : ‖(u : ℚ_[p])‖ = 1)
    (h : unitResidue u hu = 1) : unitAtLevel p 1 u := by
  refine ⟨hu, Or.inr ?_⟩
  let z := (PadicInt.mkUnits hu : ℤ_[p])
  have h1 : PadicInt.toZMod z = 1 := congrArg Units.val h
  have hz : z - 1 ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_one, h1, sub_self]
  rw [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits, PadicInt.norm_lt_one_iff_dvd] at hz
  obtain ⟨y, hy⟩ := hz
  have e : ‖(u : ℚ_[p]) - 1‖ = ‖z - 1‖ := rfl
  rw [e, hy, norm_mul, pow_one]
  have hy1 : ‖y‖ ≤ 1 := PadicInt.norm_le_one y
  have hp : ‖(p : ℤ_[p])‖ = (p : ℝ)⁻¹ := PadicInt.norm_p
  rw [hp]
  have : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  nlinarith

private theorem chars_natCast (a : (ZMod p)ˣ) :
    ∃ (u : ℚ_[p]ˣ) (hu : ‖(u : ℚ_[p])‖ = 1), unitResidue u hu = a := by
  let n := (a : ZMod p).val
  have hcop := ZMod.val_coe_unit_coprime a
  have hn : ‖(n : ℚ_[p])‖ = 1 := Padic.norm_natCast_eq_one_iff.mpr hcop.symm
  let u := Units.mk0 (n : ℚ_[p]) (norm_ne_zero_iff.mp (by simp [hn]))
  refine ⟨u, hn, Units.ext ?_⟩
  change PadicInt.toZMod (PadicInt.mkUnits hn : ℤ_[p]) = (a : ZMod p)
  have he : (PadicInt.mkUnits hn : ℤ_[p]) = (n : ℤ_[p]) := by
    apply Subtype.ext
    rfl
  rw [he, map_natCast, ZMod.natCast_zmod_val]

/-! ## Unramified characters -/

/-- The unramified character with value `c` at the uniformizer: `u ↦ c ^ v(u)`. -/
def unramChar (c : Eˣ) : LocalCharacter p E where
  toFun u := c ^ Padic.valuation (u : ℚ_[p])
  map_one' := by simp [Padic.valuation_one]
  map_mul' u v := by
    rw [Units.val_mul, Padic.valuation_mul u.ne_zero v.ne_zero, _root_.zpow_add]

theorem unramChar_uniformizer (c : Eˣ) : unramChar (p := p) c (uniformizer p) = c := by
  change c ^ Padic.valuation ((uniformizer p : ℚ_[p]ˣ) : ℚ_[p]) = c
  rw [chars_valuation_uniformizer, zpow_one]

private theorem chars_unramChar_trivial (c : Eˣ) : charTrivialAt p (unramChar (p := p) c) 0 := by
  intro u hu
  change c ^ Padic.valuation (u : ℚ_[p]) = 1
  rw [chars_valuation_eq_zero hu.1, zpow_zero]

theorem unramChar_conductor (c : Eˣ) : charConductor p (unramChar (p := p) c) 0 :=
  ⟨chars_unramChar_trivial c, fun m hm => absurd hm (Nat.not_lt_zero m)⟩

theorem unramChar_eq_of_unram (μ : LocalCharacter p E) (hμ : charTrivialAt p μ 0) :
    μ = unramChar (μ (uniformizer p)) := by
  apply MonoidHom.ext
  intro u
  have ha : unitAtLevel p 0 (chars_unitPart u) := ⟨chars_norm_unitPart u, Or.inl rfl⟩
  have hν := chars_unramChar_trivial (p := p) (μ (uniformizer p))
  calc
    μ u = μ (chars_unitPart u) * μ (uniformizer p ^ Padic.valuation (u : ℚ_[p])) :=
      (congrArg μ (chars_factor u)).trans (map_mul μ _ _)
    _ = unramChar (μ (uniformizer p)) (chars_unitPart u) *
        unramChar (μ (uniformizer p)) (uniformizer p ^ Padic.valuation (u : ℚ_[p])) := by
      rw [hμ _ ha, hν _ ha, map_zpow, map_zpow, unramChar_uniformizer]
    _ = unramChar (μ (uniformizer p)) u :=
      ((congrArg (unramChar (μ (uniformizer p))) (chars_factor u)).trans (map_mul _ _ _)).symm

/-! ## Tamely ramified characters -/

/-- The tamely ramified character with residue character `ω₀` on units and value `c` at the
uniformizer: `u = p^k · v ↦ c^k · ω₀(res v)`. -/
def tameChar (ω₀ : (ZMod p)ˣ →* Eˣ) (c : Eˣ) : LocalCharacter p E :=
  unramChar c * ω₀.comp chars_res

private theorem chars_tameChar_apply (ω₀ : (ZMod p)ˣ →* Eˣ) (c : Eˣ) (u : ℚ_[p]ˣ) :
    tameChar ω₀ c u = unramChar (p := p) c u * ω₀ (chars_res u) := rfl

theorem tameChar_uniformizer (ω₀ : (ZMod p)ˣ →* Eˣ) (c : Eˣ) :
    tameChar ω₀ c (uniformizer p) = c := by
  rw [chars_tameChar_apply, unramChar_uniformizer, chars_res_uniformizer, map_one, mul_one]

theorem tameChar_unit (ω₀ : (ZMod p)ˣ →* Eˣ) (c : Eˣ) (u : ℚ_[p]ˣ) (hu : ‖(u : ℚ_[p])‖ = 1) :
    tameChar ω₀ c u = ω₀ (unitResidue u hu) := by
  rw [chars_tameChar_apply, chars_unramChar_trivial c u ⟨hu, Or.inl rfl⟩, one_mul,
    chars_res_of_norm hu]

theorem tameChar_trivial_one (ω₀ : (ZMod p)ˣ →* Eˣ) (c : Eˣ) :
    charTrivialAt p (tameChar ω₀ c) 1 := by
  intro u hu
  rw [tameChar_unit ω₀ c u hu.1, chars_unitResidue_eq_one hu, map_one]

theorem tameChar_conductor_one (ω₀ : (ZMod p)ˣ →* Eˣ) (c : Eˣ) (hω : ω₀ ≠ 1) :
    charConductor p (tameChar ω₀ c) 1 := by
  refine ⟨tameChar_trivial_one ω₀ c, fun m hm h => hω ?_⟩
  have hm0 : m = 0 := by omega
  subst hm0
  apply MonoidHom.ext
  intro a
  obtain ⟨u, hu, rfl⟩ := chars_natCast a
  rw [← tameChar_unit ω₀ c u hu, h u ⟨hu, Or.inl rfl⟩, MonoidHom.one_apply]

/-- For a character trivial on `1 + pℤ_p`, two norm-one elements with the same residue have
the same value. -/
private theorem chars_eq_of_residue (μ : LocalCharacter p E) (hμ : charTrivialAt p μ 1)
    {u v : ℚ_[p]ˣ} (hu : ‖(u : ℚ_[p])‖ = 1) (hv : ‖(v : ℚ_[p])‖ = 1)
    (h : unitResidue u hu = unitResidue v hv) : μ u = μ v := by
  have hw : ‖((u * v⁻¹ : ℚ_[p]ˣ) : ℚ_[p])‖ = 1 := by
    simp [norm_mul, norm_inv, hu, hv]
  have hfac : u = (u * v⁻¹) * v := by group
  have hres : unitResidue (u * v⁻¹) hw = 1 := by
    have e := chars_unitResidue_mul (u * v⁻¹) v hw hv (by rw [← hfac]; exact hu)
    rw [← chars_unitResidue_congr hfac hu (by rw [← hfac]; exact hu), h] at e
    exact (mul_eq_right.mp e.symm)
  rw [hfac, map_mul, hμ _ (chars_level_of_residue hw hres), one_mul]

/-- The canonical norm-one lift of a residue class. -/
private def chars_lift (a : (ZMod p)ˣ) : ℚ_[p]ˣ := (chars_natCast a).choose

private theorem chars_lift_norm (a : (ZMod p)ˣ) : ‖((chars_lift a : ℚ_[p]ˣ) : ℚ_[p])‖ = 1 :=
  (chars_natCast a).choose_spec.choose

private theorem chars_lift_res (a : (ZMod p)ˣ) :
    unitResidue (chars_lift a) (chars_lift_norm a) = a :=
  (chars_natCast a).choose_spec.choose_spec

/-- The residue character of a character trivial on `1 + pℤ_p`. -/
private def chars_resChar (μ : LocalCharacter p E) (hμ : charTrivialAt p μ 1) :
    (ZMod p)ˣ →* Eˣ where
  toFun a := μ (chars_lift a)
  map_one' := by
    rw [chars_eq_of_residue μ hμ (chars_lift_norm 1) (by simp)
      ((chars_lift_res 1).trans (chars_unitResidue_one _).symm), map_one]
  map_mul' a b := by
    have hab : ‖((chars_lift a * chars_lift b : ℚ_[p]ˣ) : ℚ_[p])‖ = 1 := by
      simp [norm_mul, chars_lift_norm]
    rw [chars_eq_of_residue μ hμ (chars_lift_norm (a * b)) hab, map_mul]
    rw [chars_lift_res, chars_unitResidue_mul _ _ (chars_lift_norm a) (chars_lift_norm b),
      chars_lift_res, chars_lift_res]

private theorem chars_resChar_spec (μ : LocalCharacter p E) (hμ : charTrivialAt p μ 1)
    (u : ℚ_[p]ˣ) (hu : ‖(u : ℚ_[p])‖ = 1) :
    μ u = chars_resChar μ hμ (unitResidue u hu) :=
  chars_eq_of_residue μ hμ hu (chars_lift_norm _) (chars_lift_res _).symm

/-- A character trivial on `1 + pℤ_p` is the tame character of its residue restriction. -/
theorem eq_tameChar (μ : LocalCharacter p E) (hμ : charTrivialAt p μ 1) :
    ∃ ω₀ : (ZMod p)ˣ →* Eˣ, μ = tameChar ω₀ (μ (uniformizer p)) := by
  refine ⟨chars_resChar μ hμ, MonoidHom.ext fun u => ?_⟩
  rw [chars_tameChar_apply]
  have hn := chars_norm_unitPart u
  have hres : chars_res u = unitResidue (chars_unitPart u) hn := rfl
  have hun : unramChar (p := p) (μ (uniformizer p)) u =
      μ (uniformizer p ^ Padic.valuation (u : ℚ_[p])) := by
    rw [map_zpow]
    rfl
  calc
    μ u = μ (chars_unitPart u) * μ (uniformizer p ^ Padic.valuation (u : ℚ_[p])) :=
      (congrArg μ (chars_factor u)).trans (map_mul μ _ _)
    _ = _ := by rw [chars_resChar_spec μ hμ _ hn, hun, hres, mul_comm]

end ZInQ.Manuscript.RC.MsAppFLocal
