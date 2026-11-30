import ZInQKernel.Contrib.OneProof.RC.Even.AppEExpStarCore
import ZInQKernel.Contrib.OneProof.RC.Even.AppEBoundsE2

/-!
# App E, lane (d): `e₂` as a function of the twist, and its square-class invariance

Tex 7660: `e₂` is "the valuation of `exp*` on a generator of `L₂`", `L₂ = H¹(ℚ₂,T_h)/H¹_f`.
Tex 7196–7200 (for the reciprocity error, and equally for `e₂`): "odd squarefree `h` belongs to
one of finitely many classes in `ℚ₂^×/ℚ₂^{×2}`, and changing a representative by a unit square
scales the quadratic twist differential by a two-adic unit".

This file:
* `e2Of_congr` (PROVED): `e2Of` is invariant under a linear isomorphism carrying `K` onto `K'`
  and `dexp` to a unit multiple of `dexp'`;
* `LocalExpStarFamily`: the local data at `2` of the twists `E^h`, indexed by `h`: the module
  `H h` (`H¹(ℚ₂, T₂(E^h))`), the Kummer submodule `K h` (`H¹_f`) and the dual exponential `dexp h`
  in a fixed basis; `e2Fam F h := e2Of (K h) (dexp h)`;
* `exists_unit_sq_of_mod8` (PROVED): for odd `h ≡ h' (mod 8)`, `h'/h = c²` with `c ∈ ℤ₂^×`;
* `SquareClassNatural F` — **OPEN (not printed)**: for odd `h ≡ h' (mod 8)`, naturality of `exp*`
  under the `ℚ₂`-isomorphism `E^h ≅ E^{h'}`, `(x, y) ↦ (c²x, c³y)`, `c² = h'/h`, `c ∈ ℤ₂^×`;
* `e2Fam_squareClass` (PROVED from it): `e₂ h = e₂ h'` for odd `h ≡ h' (mod 8)`, exactly the
  hypothesis `he2` of the bounds lemma `e2Bd_of_mod8`;
* `e2Fam_bounded` (PROVED): a uniform bound `|e₂(h)| ≤ C` for odd `h`, in particular for every
  constituent (constituents are odd and squarefree).

The restriction to odd `h` is needed: for `h' = 4h` the scaling `(x, y) ↦ (4x, 8y)` has `c = 2` and
multiplies the differential by `1/2`, so no unit-compatible isomorphism exists.
-/

universe u v

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open Submodule

/-! ## Invariance of `e₂` under compatible isomorphisms -/

section Congr

variable {H : Type u} {H' : Type v} [AddCommGroup H] [Module ℤ_[2] H] [AddCommGroup H']
  [Module ℤ_[2] H']

/-- A generator of `H ⧸ K` on which `dexp` is nonzero is carried by a compatible isomorphism to
one of `H' ⧸ K'` (PROVED). -/
theorem exists_generator_transfer {K : Submodule ℤ_[2] H} {K' : Submodule ℤ_[2] H'}
    {dexp : H →ₗ[ℤ_[2]] ℚ_[2]} {dexp' : H' →ₗ[ℤ_[2]] ℚ_[2]} (Ψ : H ≃ₗ[ℤ_[2]] H')
    (hΨK : K.map (Ψ : H →ₗ[ℤ_[2]] H') = K') (u : ℤ_[2]ˣ)
    (hΨd : ∀ x, dexp' (Ψ x) = (u : ℤ_[2]) • dexp x) {l : H}
    (hl : span ℤ_[2] {K.mkQ l} = ⊤) (hne : dexp l ≠ 0) :
    span ℤ_[2] {K'.mkQ (Ψ l)} = ⊤ ∧ dexp' (Ψ l) ≠ 0 ∧
      (dexp' (Ψ l)).valuation = (dexp l).valuation := by
  set Ψq := Submodule.Quotient.equiv K K' Ψ hΨK
  have hq : Ψq (K.mkQ l) = K'.mkQ (Ψ l) := rfl
  have hu0 : (u : ℤ_[2]) ≠ 0 := u.ne_zero
  refine ⟨?_, ?_, ?_⟩
  · rw [eq_top_iff]
    intro y _
    have hy : Ψq.symm y ∈ span ℤ_[2] {K.mkQ l} := by rw [hl]; exact mem_top
    obtain ⟨c, hc⟩ := mem_span_singleton.mp hy
    refine mem_span_singleton.mpr ⟨c, ?_⟩
    rw [← hq, ← map_smul, hc, LinearEquiv.apply_symm_apply]
  · rw [hΨd]
    exact smul_ne_zero hu0 hne
  · rw [hΨd, valuation_smul hu0 hne, valuation_unit, zero_add]

/-- **`e₂` is invariant under compatible isomorphisms** (PROVED): if `Ψ : H ≃ H'` carries `K`
onto `K'` and `dexp' ∘ Ψ = u • dexp` for a unit `u`, and both `dexp`, `dexp'` kill their `K`,
then `e2Of K dexp = e2Of K' dexp'`. -/
theorem e2Of_congr {K : Submodule ℤ_[2] H} {K' : Submodule ℤ_[2] H'}
    {dexp : H →ₗ[ℤ_[2]] ℚ_[2]} {dexp' : H' →ₗ[ℤ_[2]] ℚ_[2]} (hK : K ≤ LinearMap.ker dexp)
    (hK' : K' ≤ LinearMap.ker dexp') (Ψ : H ≃ₗ[ℤ_[2]] H')
    (hΨK : K.map (Ψ : H →ₗ[ℤ_[2]] H') = K') (u : ℤ_[2]ˣ)
    (hΨd : ∀ x, dexp' (Ψ x) = (u : ℤ_[2]) • dexp x) :
    e2Of K dexp = e2Of K' dexp' := by
  classical
  by_cases h : ∃ l : H, span ℤ_[2] {K.mkQ l} = ⊤ ∧ dexp l ≠ 0
  · obtain ⟨l, hl, hne⟩ := h
    obtain ⟨hl', hne', hv⟩ := exists_generator_transfer Ψ hΨK u hΨd hl hne
    rw [e2Of_eq hK hl hne, e2Of_eq hK' hl' hne', hv]
  · have h' : ¬ ∃ l' : H', span ℤ_[2] {K'.mkQ l'} = ⊤ ∧ dexp' l' ≠ 0 := by
      rintro ⟨l', hl', hne'⟩
      have hΨK' : K'.map (Ψ.symm : H' →ₗ[ℤ_[2]] H) = K := by
        rw [← hΨK]
        ext x
        simp only [Submodule.mem_map]
        constructor
        · rintro ⟨y, ⟨k, hk, rfl⟩, rfl⟩
          simpa using hk
        · intro hx
          exact ⟨Ψ x, ⟨x, hx, rfl⟩, by simp⟩
      have hΨd' : ∀ y, dexp (Ψ.symm y) = ((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) • dexp' y := by
        intro y
        have := hΨd (Ψ.symm y)
        rw [LinearEquiv.apply_symm_apply] at this
        rw [this, smul_smul, Units.inv_mul, one_smul]
      obtain ⟨hl, hne, -⟩ := exists_generator_transfer Ψ.symm hΨK' u⁻¹ hΨd' hl' hne'
      exact h ⟨_, hl, hne⟩
    rw [e2Of, e2Of, dite_eq_right h, dite_eq_right h']

end Congr

/-! ## Odd integers congruent mod `8` differ by a unit square -/

/-- An odd integer has `2`-adic valuation `0` in `ℚ₂`. -/
theorem valuation_intCast_odd {h : ℤ} (hh : Odd h) : ((h : ℚ_[2])).valuation = 0 := by
  have e : ((h : ℚ) : ℚ_[2]) = (h : ℚ_[2]) := by push_cast; rfl
  rw [← e, Padic.valuation_ratCast, padicValRat.of_int]
  have : padicValInt 2 h = 0 := padicValInt.eq_zero_of_not_dvd (fun h2 => by
    obtain ⟨j, rfl⟩ := h2
    exact (Int.not_even_iff_odd.mpr hh) ⟨j, by push_cast; ring⟩)
  rw [this]
  rfl

/-- **For odd `h ≡ h' (mod 8)`, `h'/h = c²` with `c ∈ ℤ₂^×`** (PROVED; the square root exists by
`isSquare_div_of_mod8` and has valuation `0`). -/
theorem exists_unit_sq_of_mod8 {h h' : ℤ} (hh : Odd h) (hh' : Odd h') (hcong : h ≡ h' [ZMOD 8]) :
    ∃ c : ℤ_[2]ˣ, ((c : ℤ_[2]) : ℚ_[2]) ^ 2 = (h' : ℚ_[2]) / h := by
  obtain ⟨x, hx⟩ := isSquare_div_of_mod8 hh hh' hcong
  have hh0 : (h : ℚ_[2]) ≠ 0 := by
    have : h ≠ 0 := by rintro rfl; simp at hh
    exact_mod_cast this
  have hh0' : (h' : ℚ_[2]) ≠ 0 := by
    have : h' ≠ 0 := by rintro rfl; simp at hh'
    exact_mod_cast this
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hx
    exact div_ne_zero hh0' hh0 hx
  have hv : x.valuation = 0 := by
    have h1 := congrArg Padic.valuation hx
    rw [Padic.valuation_mul hx0 hx0, div_eq_mul_inv, Padic.valuation_mul hh0' (inv_ne_zero hh0),
      Padic.valuation_inv, valuation_intCast_odd hh, valuation_intCast_odd hh'] at h1
    omega
  have hnorm : ‖x‖ = 1 := by
    rw [Padic.norm_eq_zpow_neg_valuation hx0, hv, neg_zero, zpow_zero]
  obtain ⟨c, hc⟩ : ∃ c : ℤ_[2], (c : ℚ_[2]) = x := ⟨⟨x, hnorm.le⟩, rfl⟩
  have hcu : IsUnit c := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_def, hc, hnorm]
  refine ⟨hcu.unit, ?_⟩
  rw [IsUnit.unit_spec, hc, sq, hx]

/-! ## The family of local data at `2` -/

/-- **The local data at `2` of the twists `E^h`**, indexed by the twist parameter `h`:
* `H h`: the local cohomology `H¹(ℚ₂, T₂(E^h))`;
* `K h`: the Kummer image, i.e. `H¹_f(ℚ₂, T₂(E^h))`;
* `dexp h`: the dual exponential `exp*` (Kato, Astérisque 295, §9.3, p. 187), written in a fixed
  basis of its one-dimensional target. -/
structure LocalExpStarFamily where
  H : ℤ → Type u
  [acg : ∀ h, AddCommGroup (H h)]
  [mod : ∀ h, Module ℤ_[2] (H h)]
  K : ∀ h, Submodule ℤ_[2] (H h)
  dexp : ∀ h, H h →ₗ[ℤ_[2]] ℚ_[2]

attribute [instance] LocalExpStarFamily.acg LocalExpStarFamily.mod

namespace LocalExpStarFamily

variable (F : LocalExpStarFamily.{u})

/-- **`e₂(h)`** (tex 7660): the valuation of `exp*` on a generator of `L₂(h) = H h ⧸ K h`. -/
def e2Fam (h : ℤ) : ℤ := e2Of (F.K h) (F.dexp h)

/-- `exp*` kills `H¹_f` for every twist (`DexpKillsKummer`, PRINTED: Kato p. 242 with
Bloch–Kato Ex. 3.11). -/
def KillsKummer : Prop := ∀ h, DexpKillsKummer (F.dexp h) (F.K h)

/-- **Square-class naturality of `exp*`** — OPEN: not printed in the sources read. For odd `h, h'`
with `h ≡ h' (mod 8)` (so `h'/h = c²` with `c ∈ ℤ₂^×`, `exists_unit_sq_of_mod8`), the
`ℚ₂`-isomorphism `E^h ≅ E^{h'}`, `(x, y) ↦ (c²x, c³y)`, induces a `ℤ₂`-linear isomorphism of the local
cohomology carrying the Kummer image onto the Kummer image, and `exp*` is natural for it: on the
fixed bases of the de Rham lines it changes by a unit ("changing a representative by a unit square
scales the quadratic twist differential by a two-adic unit", tex 7199–7200). -/
def SquareClassNatural : Prop :=
  ∀ h h' : ℤ, Odd h → Odd h' → h ≡ h' [ZMOD 8] →
    ∃ (Ψ : F.H h ≃ₗ[ℤ_[2]] F.H h') (u : ℤ_[2]ˣ),
      (F.K h).map (Ψ : F.H h →ₗ[ℤ_[2]] F.H h') = F.K h' ∧
        ∀ x, F.dexp h' (Ψ x) = (u : ℤ_[2]) • F.dexp h x

/-- **`e₂` depends only on the class of `h` mod `8`** (PROVED from `SquareClassNatural` and
`KillsKummer`), in the shape of the hypothesis `he2` of `e2Bd_of_mod8`. -/
theorem e2Fam_squareClass (hK : F.KillsKummer) (hN : F.SquareClassNatural) :
    ∀ h h' : ℤ, Odd h → Odd h' → h ≡ h' [ZMOD 8] → F.e2Fam h = F.e2Fam h' := by
  intro h h' hh hh' hcong
  obtain ⟨Ψ, u, hΨK, hΨd⟩ := hN h h' hh hh' hcong
  exact e2Of_congr (hK h) (hK h') Ψ hΨK u hΨd

/-- **`e₂Bd`** (PROVED): `e₂` is uniformly bounded on odd twist parameters. -/
theorem e2Fam_bounded (hK : F.KillsKummer) (hN : F.SquareClassNatural) :
    ∃ C : ℤ, 0 ≤ C ∧ ∀ h : ℤ, Odd h → |F.e2Fam h| ≤ C :=
  e2Bd_of_mod8 F.e2Fam (F.e2Fam_squareClass hK hN)

end LocalExpStarFamily

end ZInQ.Manuscript.RC.Even.ExpStar
