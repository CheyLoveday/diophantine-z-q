import ZInQKernel.Contrib.OneProof.Ms2Constituents.KSplit.Omega
import ZInQKernel.Contrib.OneProof.Ms2Constituents.Leaves

/-!
# Lane N4-KSPLIT: the coefficient field of the `K`-split packet model

Manuscript `diophantine_zq.tex`, App F (tex 9638–9668: "a finite complete coefficient-field
extension containing all constituents", with its valuation ring `𝒪_coef`), App G (tex
10319–10325: congruences modulo `2 𝒪_coef`).

The coefficient field of the packet model is `CoefC`, the field `ℂ` with the topology transported
from `Ω = \bar ℚ_2` (spectral norm) by the field isomorphism `omegaIso : Ω ≃ ℂ` (`KSplit.Omega`).
The coefficient valuation ring is `coefO`, the valuation subring of `ℂ` of the transported
`2`-adic place: `x ∈ coefO ↔ ‖ι⁻¹ x‖ ≤ 1`. Results (all PROVED):

* `coefO_two_nonunit`: `2` is not a unit of `coefO`;
* `coefRingCompletions`: the completion of every number field `F ⊆ ℂ` at a place above `2`, and
  `ℚ₂`, have continuous ring maps into `CoefC` extending the inclusion into `ℂ` (from
  `DSCoeffExt.τhat`, the completion of the embedding `F → Ω` at the place it defines).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Ms2Constituents.KSplit

open NumberField IsDedekindDomain

/-- The coefficient field of the packet model: `ℂ` with the topology transported from `\bar ℚ_2`. -/
def CoefC : Type := ℂ

instance : Field CoefC := inferInstanceAs (Field ℂ)

/-- The identity of `ℂ`, from `ℂ` to `CoefC`. -/
def ofC : ℂ →+* CoefC := RingHom.id ℂ

/-- The identity of `ℂ`, from `CoefC` to `ℂ`. -/
def toC : CoefC →+* ℂ := RingHom.id ℂ

@[simp] theorem toC_ofC (z : ℂ) : toC (ofC z) = z := rfl

@[simp] theorem ofC_toC (z : CoefC) : ofC (toC z) = z := rfl

/-- The coordinate of `CoefC` in `\bar ℚ_2`. -/
def toΩ : CoefC →+* PadicAlgCl 2 := omegaIso.symm.toRingHom

/-- The inverse coordinate. -/
def ofΩ : PadicAlgCl 2 →+* CoefC := omegaIso.toRingHom

@[simp] theorem toΩ_ofΩ (y : PadicAlgCl 2) : toΩ (ofΩ y) = y := omegaIso.symm_apply_apply y

@[simp] theorem ofΩ_toΩ (x : CoefC) : ofΩ (toΩ x) = x := omegaIso.apply_symm_apply x

instance : TopologicalSpace CoefC := TopologicalSpace.induced toΩ inferInstance

theorem continuous_toΩ : Continuous toΩ := continuous_induced_dom

theorem continuous_iff_toΩ {X : Type*} [TopologicalSpace X] {f : X → CoefC} :
    Continuous f ↔ Continuous fun x => toΩ (f x) := continuous_induced_rng

theorem continuous_ofΩ : Continuous ofΩ :=
  continuous_iff_toΩ.2 (by simp only [toΩ_ofΩ]; exact continuous_id)

instance : ContinuousAdd CoefC :=
  ⟨continuous_iff_toΩ.2 (by
    simp only [map_add]
    exact (continuous_toΩ.comp continuous_fst).add (continuous_toΩ.comp continuous_snd))⟩

instance : ContinuousMul CoefC :=
  ⟨continuous_iff_toΩ.2 (by
    simp only [map_mul]
    exact (continuous_toΩ.comp continuous_fst).mul (continuous_toΩ.comp continuous_snd))⟩

instance : ContinuousNeg CoefC :=
  ⟨continuous_iff_toΩ.2 (by
    simp only [map_neg]
    exact continuous_toΩ.neg)⟩

instance : IsTopologicalRing CoefC where

instance : T2Space CoefC := T2Space.of_injective_continuous toΩ.injective continuous_toΩ

/-! ## The coefficient valuation ring -/

/-- The valuation of the transported `2`-adic place on `ℂ`. -/
def coefValO : Valuation ℂ NNReal :=
  (Valued.v : Valuation (PadicAlgCl 2) NNReal).comap omegaIso.symm.toRingHom

/-- **The coefficient valuation ring** `𝒪_coef`: the valuation subring of `ℂ` of the transported
`2`-adic place. -/
def coefO : ValuationSubring ℂ := coefValO.valuationSubring

theorem mem_coefO {x : ℂ} : x ∈ coefO ↔ ‖omegaIso.symm x‖ ≤ 1 := by
  rw [coefO, Valuation.mem_valuationSubring_iff, coefValO, Valuation.comap_apply]
  change Valued.v (omegaIso.symm x) ≤ 1 ↔ _
  rw [PadicAlgCl.valuation_def, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]

theorem norm_two_omega : ‖(2 : PadicAlgCl 2)‖ = 2⁻¹ := by
  have h := PadicAlgCl.norm_extends 2 ((2 : ℕ) : ℚ_[2])
  rw [map_natCast, Padic.norm_p] at h
  simpa using h

/-- **`2` is not a unit of `coefO`** (PROVED: `‖2⁻¹‖ = 2` in `\bar ℚ_2`). -/
theorem coefO_two_nonunit : ((2 : ℕ) : ℂ) ∈ coefO.nonunits := by
  have h2 : ((2 : ℕ) : ℂ) ∈ coefO :=
    mem_coefO.2 (by rw [map_natCast, Nat.cast_ofNat, norm_two_omega]; norm_num)
  rw [ValuationSubring.mem_nonunits_iff]
  refine (ValuationSubring.valuation_lt_one_iff coefO ⟨_, h2⟩).1 ?_
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have hv := (ValuationSubring.valuation_eq_one_iff coefO _).1 hu
  have hinv : (((2 : ℕ) : ℂ))⁻¹ ∈ coefO := by
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀]
    change (coefO.valuation ((2 : ℕ) : ℂ))⁻¹ ≤ 1
    rw [hv, inv_one]
  rw [mem_coefO, map_inv₀, map_natCast, Nat.cast_ofNat, norm_inv, norm_two_omega, inv_inv] at hinv
  norm_num at hinv

/-! ## The completions -/

/-- **The completions at the coefficient place** (used by the packet model): a
continuous ring map from `ℚ₂`, and, for every number field `F ⊆ ℂ`, a place `λ ∣ 2` and a
continuous ring map from `F_λ`, into `CoefC`, extending the inclusion into `ℂ`. -/
def CoefRingCompletions : Prop :=
  (∃ j : ℚ_[2] →+* CoefC, Continuous j ∧ ∀ q : ℚ, j q = ofC (q : ℂ)) ∧
  ∀ (F : IntermediateField ℚ ℂ) [NumberField F], ∃ lam : HeightOneSpectrum (𝓞 F),
    ((2 : ℕ) : 𝓞 F) ∈ lam.asIdeal ∧ ∃ φ : lam.adicCompletion F →+* CoefC, Continuous φ ∧
      ∀ x : F, φ (algebraMap F (lam.adicCompletion F) x) = ofC (x : ℂ)

/-- **The completions at the coefficient place exist** (PROVED from `DSCoeffExt.τhat`). -/
theorem coefRingCompletions : CoefRingCompletions := by
  refine ⟨⟨ofΩ.comp (algebraMap ℚ_[2] (PadicAlgCl 2)),
    continuous_ofΩ.comp (continuous_algebraMap ℚ_[2] (PadicAlgCl 2)), fun q => ?_⟩, ?_⟩
  · rw [RingHom.comp_apply, map_ratCast, map_ratCast, map_ratCast]
  · intro F _
    let τ : F →+* PadicAlgCl 2 := omegaIso.symm.toRingHom.comp (algebraMap F ℂ)
    refine ⟨DSCoeffExt.place τ, DSCoeffExt.natCast_mem_placeIdeal τ,
      ofΩ.comp (DSCoeffExt.τhat τ), continuous_ofΩ.comp (DSCoeffExt.continuous_τhat τ),
      fun x => ?_⟩
    rw [RingHom.comp_apply, DSCoeffExt.τhat_algebraMap]
    change omegaIso (omegaIso.symm (algebraMap F ℂ x)) = _
    rw [RingEquiv.apply_symm_apply]
    rfl

end ZInQ.Manuscript.RC.Ms2Constituents.KSplit
