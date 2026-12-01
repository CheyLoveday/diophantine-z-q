import ZInQKernel.Contrib.OneProof.Ms2Final.W8AppE

/-!
# The relative coordinate `u_rel` of the clearing and the coordinate identity

Manuscript `diophantine_zq.tex`, Proposition 9.8 (tex 5487–5617): wherever `Δ_x ≠ 0`, the
corrected coordinate is `ũ_x = η_x κ_x α_x (2^{-a} β_x) T_x` (tex 5603–5611), the coordinate of
the cancelled complex at the transported class and functional, and `f_x ũ_x = d_x` at every
character including `Δ_x = 0` (tex 5619–5627); the universal correction `η` of
Lemma 8.10 (tex 4210–4224).

The clearing data ask for `u_rel` with `ũ = η u_rel` at every address (`hη`) and `u_rel` the
coordinate of the inner limit of the specialised stage family models where `Δ_x ≠ 0` (`hspec`).
Here `u_rel` is DEFINED as the manuscript defines it, the coordinate of the inner limit where
`Δ_x ≠ 0` and `ũ_x / η_x` on the locus `Δ_x = 0`, so that:

* **`ms3Urel_spec`** (PROVED): the field `hspec`, by definition;
* **`ms3_uK_eq_of_rep`** (PROVED): the value `uK (e x) (g x)` of a representation
  `ũ_x = g_x / 2^{e_x}` does not depend on the representation;
* **`ms3Urel_eta`** (PROVED): the field `hη` from the coordinate identity at `Δ_x ≠ 0`
  (`Ms3Gap_coordinate`) and `η_x ≠ 0` on the locus `Δ_x = 0` (`Ms3Gap_etaNonzero`);
* **`ms3_evK_eta_ne_zero`**, **`ms3_etaNonzero`** (PROVED): `η_x ≠ 0` at every character (each
  factor is `1` or `1 + 2v_q(x)`, a unit of `𝒪`), so `Ms3Gap_etaNonzero` holds.

The two statements are stated as definitions:
* `Ms3Gap_coordinate` (NOT proved): Proposition 9.8's identity `ũ_x = η_x · u_x` with `u_x` the
  coordinate of the inner limit of the `x`-specialised stage family models, wherever `Δ_x ≠ 0`
  (tex 5603–5611);
* `Ms3Gap_etaNonzero` (PROVED, `ms3_etaNonzero`): `η_x ≠ 0` wherever `Δ_x = 0`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3Clearing

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Determinant (Lam OO SignGroup evK sgnChar uK isUnit_one_add_two_mul_OO)

section Rep

variable {ℓ : ℕ} {D : RCData ℓ} {F : Family}

/-- **The value of a representation of `ũ` is independent of the representation**: if
`ũ_x = g_x / 2^{e_x} = g'_x / 2^{e'_x}` coefficientwise, then `uK (e x) (g x) = uK (e' x) (g' x)`
in `Frac 𝒪`. Kind: PROVED. -/
theorem ms3_uK_eq_of_rep {e e' : Addr F.b → ℕ} {g g' : Addr F.b → Lam}
    (h : UTildeRep D F e g) (h' : UTildeRep D F e' g') (x : Addr F.b) :
    (uK (O := OO) (e x) (g x)) = uK (e' x) (g' x) := by
  have hc : ∀ j, (((PowerSeries.coeff j (g x) : ℤ_[2]) : ℚ_[2]) / 2 ^ e x) =
      ((PowerSeries.coeff j (g' x) : ℤ_[2]) : ℚ_[2]) / 2 ^ e' x := fun j =>
    (h x j).symm.trans (h' x j)
  have hg : (2 : Lam) ^ e' x * g x = (2 : Lam) ^ e x * g' x := by
    ext j
    have h2 : ∀ n : ℕ, (2 : Lam) ^ n = PowerSeries.C ((2 : ℤ_[2]) ^ n) := fun n => by
      rw [map_pow, map_ofNat]
    rw [h2, h2, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
    have h20 : ∀ n : ℕ, ((2 : ℚ_[2]) ^ n) ≠ 0 := fun n => pow_ne_zero _ two_ne_zero
    have := hc j
    rw [div_eq_div_iff (h20 _) (h20 _)] at this
    have h2c : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by norm_cast
    push_cast
    rw [h2c]
    linear_combination this
  unfold uK
  have h2 : ∀ n : ℕ, ((2 : FractionRing OO) ^ n) ≠ 0 := fun n =>
    pow_ne_zero _ ZInQ.Manuscript.RC.Wiring.two_ne_zero_fracO
  rw [div_eq_div_iff (h2 _) (h2 _)]
  have := congrArg (fun y => algebraMap OO (FractionRing OO) (algebraMap Lam OO y)) hg
  simp only [map_mul, map_pow, map_ofNat] at this
  linear_combination this

end Rep

section Urel

variable {ℓ : ℕ} (D : RCData ℓ) (F : Family)
  (η Δ : MonoidAlgebra OO (SignGroup F.b)) (sc : Addr F.b → FractionRing OO)

open Classical in
/-- **The relative coordinate** (tex 5603–5627): the coordinate `sc x` of the inner limit where
`Δ_x ≠ 0`, and `ũ_x / η_x` (through any representation of `ũ`) where `Δ_x = 0`.
Kind: definition. -/
def ms3Urel (x : Addr F.b) : FractionRing OO :=
  if evK (sgnChar x) Δ ≠ 0 then sc x else
    if h : ∃ (e : Addr F.b → ℕ) (g : Addr F.b → Lam), UTildeRep D F e g then
      uK (O := OO) (h.choose x) (h.choose_spec.choose x) / evK (sgnChar x) η
    else 0

/-- **The field `hspec`**: where `Δ_x ≠ 0`, `u_rel` is the coordinate of the inner limit.
Kind: PROVED (definition). -/
theorem ms3Urel_spec (x : Addr F.b) (hΔ : evK (sgnChar x) Δ ≠ 0) :
    ms3Urel D F η Δ sc x = sc x := by
  unfold ms3Urel
  rw [ite_eq_left_of_eq_true _ _ (eq_true hΔ)]

/-- **Proposition 9.8's coordinate identity, NOT proved** (tex 5603–5611): wherever `Δ_x ≠ 0`,
`ũ_x = η_x · u_x` with `u_x` the coordinate `sc x` of the inner limit of the `x`-specialised stage
family models. Kind: definition (a statement). -/
def Ms3Gap_coordinate : Prop :=
  ∀ (e : Addr F.b → ℕ) (g : Addr F.b → Lam), UTildeRep D F e g → ∀ x : Addr F.b,
    evK (sgnChar x) Δ ≠ 0 → uK (O := OO) (e x) (g x) = evK (sgnChar x) η * sc x

/-- **`η_x ≠ 0` on the locus `Δ_x = 0`** (tex 4210–4224, 5619–5627); PROVED by `ms3_etaNonzero`.
Kind: definition (a statement). -/
def Ms3Gap_etaNonzero : Prop :=
  ∀ x : Addr F.b, evK (sgnChar x) Δ = 0 → evK (sgnChar x) η ≠ 0

/-- **The field `hη`** from the coordinate identity and `η_x ≠ 0` on `Δ_x = 0`.
Kind: PROVED. -/
theorem ms3Urel_eta (hco : Ms3Gap_coordinate D F η Δ sc) (hne : Ms3Gap_etaNonzero F η Δ) :
    ∀ (e : Addr F.b → ℕ) (g : Addr F.b → Lam), UTildeRep D F e g →
      ∀ x, uK (O := OO) (e x) (g x) = evK (sgnChar x) η * ms3Urel D F η Δ sc x := by
  classical
  intro e g hrep x
  by_cases hΔ : evK (sgnChar x) Δ ≠ 0
  · rw [ms3Urel_spec D F η Δ sc x hΔ]
    exact hco e g hrep x hΔ
  · have hΔ0 : evK (sgnChar x) Δ = 0 := not_not.mp hΔ
    have hex : ∃ (e : Addr F.b → ℕ) (g : Addr F.b → Lam), UTildeRep D F e g := ⟨e, g, hrep⟩
    unfold ms3Urel
    rw [ite_eq_right_of_eq_false _ _ (eq_false hΔ), dite_eq_left_of_eq_true (eq_true hex),
      mul_div_cancel₀ _ (hne x hΔ0)]
    exact ms3_uK_eq_of_rep hrep hex.choose_spec.choose_spec x

/-- **`η_x ≠ 0` at every character** (tex 4210–4224): `η = ∏_q (1 + v_q (1 + g_q))` evaluates at a
sign character to a product of factors `1` (where `g_q ↦ −1`) and `1 + 2 v_q(x)` (where `g_q ↦ 1`),
each a unit of `𝒪`, so its image in `Frac 𝒪` is nonzero. Kind: PROVED. -/
theorem ms3_evK_eta_ne_zero (vq : ℕ → MonoidAlgebra OO (SignGroup F.b)) (x : Addr F.b) :
    evK (sgnChar x) (ZInQ.Contrib.OneProof.ClearingLeaf.etaOf F vq) ≠ 0 := by
  have hu : IsUnit (ZInQ.Manuscript.RC.Determinant.signEval (O := OO) (sgnChar x)
      (ZInQ.Contrib.OneProof.ClearingLeaf.etaOf F vq)) := by
    unfold ZInQ.Contrib.OneProof.ClearingLeaf.etaOf ZInQ.Manuscript.RC.Central.eta
    rw [map_prod]
    refine Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one
      (fun q _ => ?_)
    unfold ZInQ.Manuscript.RC.Central.correctionFactor
    simp only [map_add, map_mul, map_one]
    have hof : ZInQ.Manuscript.RC.Determinant.signEval (O := OO) (sgnChar x)
        (MonoidAlgebra.of OO (SignGroup F.b) (ZInQ.Contrib.OneProof.ClearingLeaf.inertiaElt F q)) =
        ((sgnChar x (ZInQ.Contrib.OneProof.ClearingLeaf.inertiaElt F q) : ℤ) : OO) := by
      simp [ZInQ.Manuscript.RC.Determinant.signEval]
    rw [hof]
    rcases Int.units_eq_one_or (sgnChar x (ZInQ.Contrib.OneProof.ClearingLeaf.inertiaElt F q))
      with h | h
    · rw [h]
      have e : ∀ a : OO, (1 : OO) + a * (1 + (((1 : ℤˣ) : ℤ) : OO)) = 1 + 2 * a := fun a => by
        push_cast; ring
      rw [e]
      exact isUnit_one_add_two_mul_OO _
    · rw [h]
      have e : ∀ a : OO, (1 : OO) + a * (1 + (((-1 : ℤˣ) : ℤ) : OO)) = 1 := fun a => by
        push_cast; ring
      rw [e]
      exact isUnit_one
  intro h0
  apply ZInQ.Manuscript.RC.Rings.algebraMap_unit_ne_zero (K := FractionRing OO) hu.unit
  simpa [evK] using h0

/-- **`Ms3Gap_etaNonzero` holds** for the universal correction of any scalars `v_q`.
Kind: PROVED (`ms3_evK_eta_ne_zero`). -/
theorem ms3_etaNonzero (vq : ℕ → MonoidAlgebra OO (SignGroup F.b))
    (Δ : MonoidAlgebra OO (SignGroup F.b)) :
    Ms3Gap_etaNonzero F (ZInQ.Contrib.OneProof.ClearingLeaf.etaOf F vq) Δ :=
  fun x _ => ms3_evK_eta_ne_zero F vq x

end Urel

end ZInQ.Contrib.OneProof.Ms3Clearing
