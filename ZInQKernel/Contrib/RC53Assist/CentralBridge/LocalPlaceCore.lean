import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import ZInQKernel.Contrib.TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.Basic

/-!
# The place of a number field cut out by a `p`-adic embedding

Let `F` be a number field and `p` a prime. For a finite place `w` of `F` above `p`, the
completion `F_w` is a finite-dimensional `ℚ_[p]`-algebra (`padicAlgebra`), through the
completion of `ℚ` at `p`. Conversely, every field embedding `j : F → ℚ_[p]ˢ` into a separable
closure of `ℚ_[p]` extends to a `ℚ_[p]`-embedding `F_w → ℚ_[p]ˢ` for exactly one place `w`
above `p`, and the extension is unique.

The proof reads `j` through the semi-local decomposition `ℚ_p ⊗_ℚ F ≅ ∏_{w ∣ p} F_w`: the
homomorphism `ℚ_p ⊗_ℚ F → ℚ_[p]ˢ` induced by `j` is a ring homomorphism from a finite product
of rings to a field, so it factors through exactly one projection.

## Main definitions

* `padicAlgebra`: the `ℚ_[p]`-algebra structure on `F_w` for a place `w` above `p`.
* `placeOfHom`, `embOfHom`: the place and the local embedding determined by `j`.
* `placeOfEmb`, `embOfEmb`: the same for `j = τ ∘ ι`, with `ι : F → ℚˢ` and `τ : ℚˢ → ℚ_[p]ˢ`.

## Main results

* `padicAlgebra_finiteDimensional`, `padicAlgebra_isScalarTower`,
  `padicAlgebra_continuousSMul`.
* `embOfHom_algebraMap`, `embOfHom_fieldRange`, `eq_placeOfHom`, `eq_embOfHom`.
* `embOfEmb_algebraMap`, `embOfEmb_fieldRange`, `eq_placeOfEmb`, `exists_placeOfEmb_eq`.
-/

noncomputable section

open IsDedekindDomain NumberField
open scoped TensorProduct AdicCompletionExtension

namespace ZInQ.Manuscript.RC53Assist.CentralBridge

/-- `p` is prime, as an instance for `ℚ_[p]`. -/
local instance factPrime (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

section FactorThroughFactor

variable {I : Type*} {R : I → Type*} [∀ i, CommRing (R i)] {Ω : Type*} [CommRing Ω]

/-- A ring homomorphism from a finite product of rings to a domain factors through one of the
projections. -/
theorem exists_eq_comp_evalRingHom [Finite I] [IsDomain Ω] (φ : (∀ i, R i) →+* Ω) :
    ∃ i, ∃ ψ : R i →+* Ω, φ = ψ.comp (Pi.evalRingHom R i) := by
  classical
  have := Fintype.ofFinite I
  have hone : ∑ i, (Pi.single i (1 : R i) : ∀ i, R i) = 1 := by
    simpa using Finset.univ_sum_single (1 : ∀ i, R i)
  have hsum : ∑ i, φ (Pi.single i 1) = 1 := by rw [← map_sum, hone, map_one]
  obtain ⟨i, hi⟩ : ∃ i, φ (Pi.single i 1) ≠ 0 := by
    by_contra h
    simp only [not_exists, ne_eq, not_not] at h
    simp [h] at hsum
  have hi1 : φ (Pi.single i 1) = 1 := by
    have hid : IsIdempotentElem (φ (Pi.single i 1)) := by
      rw [IsIdempotentElem, ← map_mul, ← Pi.single_mul, mul_one]
    exact (IsIdempotentElem.iff_eq_zero_or_one.1 hid).resolve_left hi
  refine ⟨i,
    { toFun := fun r => φ (Pi.single i r)
      map_one' := hi1
      map_mul' := fun r s => by simp only [Pi.single_mul, map_mul]
      map_zero' := by simp only [Pi.single_zero, map_zero]
      map_add' := fun r s => by simp only [Pi.single_add, map_add] }, ?_⟩
  refine RingHom.ext fun x => ?_
  have hx : x * Pi.single i 1 = Pi.single i (x i) := by
    ext i'
    rcases eq_or_ne i' i with rfl | h
    · simp
    · simp [Pi.single_eq_of_ne h]
  show φ x = φ (Pi.single i (x i))
  rw [← hx, map_mul, hi1, mul_one]

end FactorThroughFactor

section ProjectionUnique

variable {I : Type*} {R : I → Type*} [∀ i, Zero (R i)] {Ω : Type*}

/-- The projection through which a map on a product factors is unique, as soon as the map
separates `1` and `0`. -/
theorem eq_of_forall_apply_eq [∀ i, One (R i)] {i i' : I} (f : R i → Ω) (f' : R i' → Ω)
    (h₀ : f 1 ≠ f' 0) (h : ∀ z : ∀ i, R i, f (z i) = f' (z i')) : i = i' := by
  classical
  by_contra hne
  apply h₀
  simpa [Pi.single_eq_of_ne (Ne.symm hne)] using h (Pi.single i 1)

/-- So is the factor map. -/
theorem eq_of_forall_apply_eq' {i : I} (f f' : R i → Ω)
    (h : ∀ z : ∀ i, R i, f (z i) = f' (z i)) : f = f' := by
  classical
  funext r
  simpa using h (Pi.single i r)

end ProjectionUnique

variable (p : Nat.Primes)

/-- The place of `ℚ` at `p`. -/
def ratPlace : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm p

theorem ratPlace_asIdeal : (ratPlace p).asIdeal = Ideal.span {((p : ℕ) : 𝓞 ℚ)} := by
  change Ideal.map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm (Ideal.span {((p : ℕ) : ℤ)}) = _
  rw [Ideal.map_span, Set.image_singleton, map_natCast]

section Completion

attribute [local instance high] HeightOneSpectrum.instAlgebraAdicCompletion

/-- `ℚ_[p]` as the completion of `ℚ` at `p`. -/
def padicRingEquiv : ℚ_[p] ≃+* (ratPlace p).adicCompletion ℚ :=
  (Padic.adicCompletionEquiv (𝓞 ℚ) p).toAlgEquiv.toRingEquiv

theorem continuous_padicRingEquiv : Continuous (padicRingEquiv p) :=
  (Padic.adicCompletionEquiv (𝓞 ℚ) p).continuous

end Completion

variable {F : Type*} [Field F] [NumberField F]

/-- A place of `F` lies over the place of `ℚ` at `p` exactly when it contains `p`. -/
theorem liesOver_ratPlace_iff (w : HeightOneSpectrum (𝓞 F)) :
    w.asIdeal.LiesOver (ratPlace p).asIdeal ↔ ((p : ℕ) : 𝓞 F) ∈ w.asIdeal := by
  have hp : ((p : ℕ) : 𝓞 ℚ) ∈ (ratPlace p).asIdeal := by
    rw [ratPlace_asIdeal]
    exact Ideal.mem_span_singleton_self _
  rw [Ideal.liesOver_iff]
  constructor
  · intro h
    rw [h, Ideal.under, Ideal.mem_comap, map_natCast] at hp
    exact hp
  · intro hw
    have := w.isPrime
    refine (ratPlace p).isMaximal.eq_of_le (Ideal.IsPrime.ne_top inferInstance) ?_
    rw [ratPlace_asIdeal, Ideal.span_singleton_le_iff_mem, Ideal.under, Ideal.mem_comap,
      map_natCast]
    exact hw

/-- The structure map `ℚ_[p] → F_w` at a place `w` above `p`: the canonical map from the
completion of `ℚ` at `p`, after `ℚ_[p] ≅ ℚ_p`. -/
def padicAlgebraMap (w : HeightOneSpectrum (𝓞 F)) (hw : ((p : ℕ) : 𝓞 F) ∈ w.asIdeal) :
    ℚ_[p] →+* w.adicCompletion F :=
  letI := (liesOver_ratPlace_iff p w).2 hw
  (algebraMap ((ratPlace p).adicCompletion ℚ) (w.adicCompletion F)).comp
    (padicRingEquiv p).toRingHom

/-- The `ℚ_[p]`-algebra structure on the completion of `F` at a place above `p`. -/
@[instance_reducible]
def padicAlgebra (w : HeightOneSpectrum (𝓞 F)) (hw : ((p : ℕ) : 𝓞 F) ∈ w.asIdeal) :
    Algebra ℚ_[p] (w.adicCompletion F) :=
  (padicAlgebraMap p w hw).toAlgebra

theorem padicAlgebra_algebraMap (w : HeightOneSpectrum (𝓞 F))
    (hw : ((p : ℕ) : 𝓞 F) ∈ w.asIdeal) :
    letI := padicAlgebra p w hw
    algebraMap ℚ_[p] (w.adicCompletion F) = padicAlgebraMap p w hw :=
  rfl

theorem padicAlgebraMap_apply (w : HeightOneSpectrum (𝓞 F))
    (hw : ((p : ℕ) : 𝓞 F) ∈ w.asIdeal) (b : ℚ_[p]) :
    letI := (liesOver_ratPlace_iff p w).2 hw
    padicAlgebraMap p w hw b =
      algebraMap ((ratPlace p).adicCompletion ℚ) (w.adicCompletion F) (padicRingEquiv p b) :=
  rfl

/-- The completion at a place above `p` is finite-dimensional over `ℚ_[p]`. -/
theorem padicAlgebra_finiteDimensional (w : HeightOneSpectrum (𝓞 F))
    (hw : ((p : ℕ) : 𝓞 F) ∈ w.asIdeal) :
    letI := padicAlgebra p w hw
    FiniteDimensional ℚ_[p] (w.adicCompletion F) := by
  have := (liesOver_ratPlace_iff p w).2 hw
  exact (RingHom.finite_algebraMap.2 inferInstance).comp
    (RingHom.Finite.of_surjective _ (padicRingEquiv p).surjective)

/-- The `ℚ_[p]`-structure restricts to the `ℚ`-structure. -/
theorem padicAlgebra_isScalarTower (w : HeightOneSpectrum (𝓞 F))
    (hw : ((p : ℕ) : 𝓞 F) ∈ w.asIdeal) :
    letI := padicAlgebra p w hw
    IsScalarTower ℚ ℚ_[p] (w.adicCompletion F) := by
  let _ : Algebra ℚ_[p] (w.adicCompletion F) := padicAlgebra p w hw
  exact IsScalarTower.rat

theorem continuous_padicAlgebraMap (w : HeightOneSpectrum (𝓞 F))
    (hw : ((p : ℕ) : 𝓞 F) ∈ w.asIdeal) : Continuous (padicAlgebraMap p w hw) := by
  have := (liesOver_ratPlace_iff p w).2 hw
  have h : Continuous (algebraMap ((ratPlace p).adicCompletion ℚ) (w.adicCompletion F)) := by
    rw [HeightOneSpectrum.algebraMap_eq_completionAlgHom]
    exact HeightOneSpectrum.continuous_completionAlgHom _ _
  exact h.comp (continuous_padicRingEquiv p)

/-- Scalar multiplication by `ℚ_[p]` on the completion is continuous. -/
theorem padicAlgebra_continuousSMul (w : HeightOneSpectrum (𝓞 F))
    (hw : ((p : ℕ) : 𝓞 F) ∈ w.asIdeal) :
    letI := padicAlgebra p w hw
    ContinuousSMul ℚ_[p] (w.adicCompletion F) := by
  let _ : Algebra ℚ_[p] (w.adicCompletion F) := padicAlgebra p w hw
  exact continuousSMul_of_algebraMap _ _ (continuous_padicAlgebraMap p w hw)

variable (F) in
/-- The places of `F` above `p`, indexing the semi-local decomposition. -/
abbrev PlacesOver : Type _ :=
  {w : HeightOneSpectrum (𝓞 F) // w.asIdeal.LiesOver (ratPlace p).asIdeal}

/-- The map from the completion of `ℚ` at `p` to `ℚ_[p]ˢ`. -/
def toOmega : (ratPlace p).adicCompletion ℚ →+* SeparableClosure ℚ_[p] :=
  (algebraMap ℚ_[p] (SeparableClosure ℚ_[p])).comp (padicRingEquiv p).symm.toRingHom

theorem toOmega_apply (a : (ratPlace p).adicCompletion ℚ) :
    toOmega p a = algebraMap ℚ_[p] (SeparableClosure ℚ_[p]) ((padicRingEquiv p).symm a) :=
  rfl

/-- The family `(a · x)_{w ∣ p}` in the product of the completions above `p`. -/
def diag (a : (ratPlace p).adicCompletion ℚ) (x : F) :
    (u : PlacesOver p F) → u.1.adicCompletion F :=
  fun u => algebraMap _ (u.1.adicCompletion F) a * algebraMap F (u.1.adicCompletion F) x

section Semilocal

attribute [local instance high] HeightOneSpectrum.instAlgebraAdicCompletion

variable (j : F →+* SeparableClosure ℚ_[p])

theorem semilocalEquiv_tmul_eq (a : (ratPlace p).adicCompletion ℚ) (x : F) :
    TauCeti.semilocalEquiv F (ratPlace p) (a ⊗ₜ x) = diag p a x :=
  funext fun u => TauCeti.semilocalEquiv_tmul a x u

/-- The homomorphism `∏_{w ∣ p} F_w → ℚ_[p]ˢ` induced by `j`, through the semi-local
decomposition `ℚ_p ⊗_ℚ F ≅ ∏_{w ∣ p} F_w`. -/
def semilocalLift : ((u : PlacesOver p F) → u.1.adicCompletion F) →+* SeparableClosure ℚ_[p] :=
  letI : Algebra ((ratPlace p).adicCompletion ℚ) (SeparableClosure ℚ_[p]) := (toOmega p).toAlgebra
  ((Algebra.TensorProduct.lift (Algebra.ofId _ _) j.toRatAlgHom (fun _ _ => .all _ _)).comp
    (TauCeti.semilocalEquiv F (ratPlace p)).symm.toAlgHom).toRingHom

theorem semilocalLift_diag (a : (ratPlace p).adicCompletion ℚ) (x : F) :
    semilocalLift p j (diag p a x) = toOmega p a * j x := by
  rw [← semilocalEquiv_tmul_eq]
  simp [semilocalLift, RingHom.algebraMap_toAlgebra]

/-- `semilocalLift j` is the only homomorphism with these values on the families `diag`. -/
theorem eq_semilocalLift
    (φ : ((u : PlacesOver p F) → u.1.adicCompletion F) →+* SeparableClosure ℚ_[p])
    (h : ∀ a x, φ (diag p a x) = toOmega p a * j x) : φ = semilocalLift p j := by
  refine RingHom.ext fun z => ?_
  obtain ⟨t, rfl⟩ := (TauCeti.semilocalEquiv F (ratPlace p)).surjective z
  induction t using TensorProduct.inductionOn with
  | tmul a x => rw [semilocalEquiv_tmul_eq, h, semilocalLift_diag]
  | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]

/-- The values of `semilocalLift j` lie in the field generated over `ℚ_[p]` by `j F`. -/
theorem semilocalLift_mem (z : (u : PlacesOver p F) → u.1.adicCompletion F) :
    semilocalLift p j z ∈ IntermediateField.adjoin ℚ_[p] (Set.range j) := by
  obtain ⟨t, rfl⟩ := (TauCeti.semilocalEquiv F (ratPlace p)).surjective z
  induction t using TensorProduct.inductionOn with
  | tmul a x =>
    rw [semilocalEquiv_tmul_eq, semilocalLift_diag, toOmega_apply]
    exact mul_mem (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.subset_adjoin _ _ ⟨x, rfl⟩)
  | add t₁ t₂ h₁ h₂ =>
    rw [map_add, map_add]
    exact add_mem h₁ h₂

end Semilocal

/-- A homomorphism `σ : F_w → ℚ_[p]ˢ` compatible with `ℚ_[p]` and with `j` on `F` gives
`semilocalLift j` after the projection to `F_w`. -/
theorem comp_eval_eq_semilocalLift (j : F →+* SeparableClosure ℚ_[p])
    (w : HeightOneSpectrum (𝓞 F)) (hw : ((p : ℕ) : 𝓞 F) ∈ w.asIdeal)
    (σ : w.adicCompletion F →+* SeparableClosure ℚ_[p])
    (h₁ : ∀ b, σ (padicAlgebraMap p w hw b) = algebraMap ℚ_[p] (SeparableClosure ℚ_[p]) b)
    (h₂ : ∀ x, σ (algebraMap F (w.adicCompletion F) x) = j x) :
    σ.comp (Pi.evalRingHom (fun u : PlacesOver p F => u.1.adicCompletion F)
      ⟨w, (liesOver_ratPlace_iff p w).2 hw⟩) = semilocalLift p j := by
  refine eq_semilocalLift p j _ fun a x => ?_
  have h₃ := h₁ ((padicRingEquiv p).symm a)
  rw [padicAlgebraMap_apply, RingEquiv.apply_symm_apply] at h₃
  simp only [RingHom.comp_apply, Pi.evalRingHom_apply, diag, map_mul, h₂, toOmega_apply]
  rw [h₃]

/-- Every embedding `j : F → ℚ_[p]ˢ` extends to the completion of `F` at some place above `p`,
compatibly with `ℚ_[p]`. -/
theorem exists_localEmb (j : F →+* SeparableClosure ℚ_[p]) :
    ∃ w : HeightOneSpectrum (𝓞 F), ∃ hw : ((p : ℕ) : 𝓞 F) ∈ w.asIdeal,
      ∃ σ : w.adicCompletion F →+* SeparableClosure ℚ_[p],
        (∀ b, σ (padicAlgebraMap p w hw b) = algebraMap ℚ_[p] (SeparableClosure ℚ_[p]) b) ∧
          ∀ x, σ (algebraMap F (w.adicCompletion F) x) = j x := by
  obtain ⟨u, ψ, hψ⟩ := exists_eq_comp_evalRingHom (semilocalLift p j)
  have key (a : (ratPlace p).adicCompletion ℚ) (x : F) :
      ψ (diag p a x u) = toOmega p a * j x := by
    rw [← semilocalLift_diag p j a x, hψ]
    rfl
  refine ⟨u.1, (liesOver_ratPlace_iff p u.1).1 u.2, ψ, fun b => ?_, fun x => ?_⟩
  · have h := key (padicRingEquiv p b) 1
    simpa [diag, toOmega_apply, padicAlgebraMap_apply] using h
  · have h := key 1 x
    simpa [diag, toOmega_apply] using h

/-- The place of `F` above `p` through whose completion `j` factors. -/
def placeOfHom (j : F →+* SeparableClosure ℚ_[p]) : HeightOneSpectrum (𝓞 F) :=
  (exists_localEmb p j).choose

theorem placeOfHom_mem (j : F →+* SeparableClosure ℚ_[p]) :
    ((p : ℕ) : 𝓞 F) ∈ (placeOfHom p j).asIdeal :=
  (exists_localEmb p j).choose_spec.choose

/-- The `ℚ_[p]`-embedding of the completion at `placeOfHom j` that extends `j`. -/
def embOfHom (j : F →+* SeparableClosure ℚ_[p]) :
    letI := padicAlgebra p (placeOfHom p j) (placeOfHom_mem p j)
    (placeOfHom p j).adicCompletion F →ₐ[ℚ_[p]] SeparableClosure ℚ_[p] :=
  letI := padicAlgebra p (placeOfHom p j) (placeOfHom_mem p j)
  { toRingHom := (exists_localEmb p j).choose_spec.choose_spec.choose
    commutes' := (exists_localEmb p j).choose_spec.choose_spec.choose_spec.1 }

theorem embOfHom_algebraMap (j : F →+* SeparableClosure ℚ_[p]) (x : F) :
    embOfHom p j (algebraMap F ((placeOfHom p j).adicCompletion F) x) = j x :=
  (exists_localEmb p j).choose_spec.choose_spec.choose_spec.2 x

/-- Only one place above `p` carries a `ℚ_[p]`-embedding extending `j`. -/
theorem eq_placeOfHom (j : F →+* SeparableClosure ℚ_[p]) (w : HeightOneSpectrum (𝓞 F))
    (hw : ((p : ℕ) : 𝓞 F) ∈ w.asIdeal)
    (σ : letI := padicAlgebra p w hw
      w.adicCompletion F →ₐ[ℚ_[p]] SeparableClosure ℚ_[p])
    (hσ : ∀ x, σ (algebraMap F (w.adicCompletion F) x) = j x) : w = placeOfHom p j := by
  let _ : Algebra ℚ_[p] (w.adicCompletion F) := padicAlgebra p w hw
  let _ : Algebra ℚ_[p] ((placeOfHom p j).adicCompletion F) :=
    padicAlgebra p (placeOfHom p j) (placeOfHom_mem p j)
  have e₁ := comp_eval_eq_semilocalLift p j w hw σ.toRingHom σ.commutes hσ
  have e₂ := comp_eval_eq_semilocalLift p j _ (placeOfHom_mem p j) (embOfHom p j).toRingHom
    (embOfHom p j).commutes (embOfHom_algebraMap p j)
  have hall (z : (u : PlacesOver p F) → u.1.adicCompletion F) :
      σ (z ⟨w, (liesOver_ratPlace_iff p w).2 hw⟩) =
        embOfHom p j (z ⟨placeOfHom p j, (liesOver_ratPlace_iff p _).2 (placeOfHom_mem p j)⟩) :=
    (RingHom.congr_fun e₁ z).trans (RingHom.congr_fun e₂ z).symm
  exact congrArg Subtype.val (eq_of_forall_apply_eq
    (R := fun u : PlacesOver p F => u.1.adicCompletion F) _ _ (by simp) hall)

/-- The `ℚ_[p]`-embedding of the completion at `placeOfHom j` extending `j` is unique. -/
theorem eq_embOfHom (j : F →+* SeparableClosure ℚ_[p])
    (σ : letI := padicAlgebra p (placeOfHom p j) (placeOfHom_mem p j)
      (placeOfHom p j).adicCompletion F →ₐ[ℚ_[p]] SeparableClosure ℚ_[p])
    (hσ : ∀ x, σ (algebraMap F ((placeOfHom p j).adicCompletion F) x) = j x) :
    σ = embOfHom p j := by
  let _ : Algebra ℚ_[p] ((placeOfHom p j).adicCompletion F) :=
    padicAlgebra p (placeOfHom p j) (placeOfHom_mem p j)
  have e₁ := comp_eval_eq_semilocalLift p j _ (placeOfHom_mem p j) σ.toRingHom σ.commutes hσ
  have e₂ := comp_eval_eq_semilocalLift p j _ (placeOfHom_mem p j) (embOfHom p j).toRingHom
    (embOfHom p j).commutes (embOfHom_algebraMap p j)
  have hall (z : (u : PlacesOver p F) → u.1.adicCompletion F) :
      σ (z ⟨placeOfHom p j, (liesOver_ratPlace_iff p _).2 (placeOfHom_mem p j)⟩) =
        embOfHom p j (z ⟨placeOfHom p j, (liesOver_ratPlace_iff p _).2 (placeOfHom_mem p j)⟩) :=
    (RingHom.congr_fun e₁ z).trans (RingHom.congr_fun e₂ z).symm
  exact DFunLike.coe_injective (eq_of_forall_apply_eq'
    (R := fun u : PlacesOver p F => u.1.adicCompletion F)
    (i := ⟨placeOfHom p j, (liesOver_ratPlace_iff p _).2 (placeOfHom_mem p j)⟩) _ _ hall)

/-- The image of the local embedding is the field generated over `ℚ_[p]` by `j F`. -/
theorem embOfHom_fieldRange (j : F →+* SeparableClosure ℚ_[p]) :
    letI := padicAlgebra p (placeOfHom p j) (placeOfHom_mem p j)
    (embOfHom p j).fieldRange = IntermediateField.adjoin ℚ_[p] (Set.range j) := by
  classical
  let _ : Algebra ℚ_[p] ((placeOfHom p j).adicCompletion F) :=
    padicAlgebra p (placeOfHom p j) (placeOfHom_mem p j)
  apply le_antisymm
  · intro y hy
    obtain ⟨z, rfl⟩ := AlgHom.mem_fieldRange.1 hy
    have e := comp_eval_eq_semilocalLift p j _ (placeOfHom_mem p j) (embOfHom p j).toRingHom
      (embOfHom p j).commutes (embOfHom_algebraMap p j)
    have hz := RingHom.congr_fun e
      (Pi.single ⟨placeOfHom p j, (liesOver_ratPlace_iff p _).2 (placeOfHom_mem p j)⟩ z)
    simp only [RingHom.comp_apply, Pi.evalRingHom_apply, Pi.single_eq_same] at hz
    have hmem := semilocalLift_mem p j
      (Pi.single ⟨placeOfHom p j, (liesOver_ratPlace_iff p _).2 (placeOfHom_mem p j)⟩ z)
    rw [← hz] at hmem
    exact hmem
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨x, rfl⟩
    exact AlgHom.mem_fieldRange.2 ⟨_, embOfHom_algebraMap p j x⟩

section Embedding

variable (ι : F →ₐ[ℚ] SeparableClosure ℚ) (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℚ_[p])

/-- The place of `F` above `p` determined by `τ ∘ ι`. -/
def placeOfEmb : HeightOneSpectrum (𝓞 F) :=
  placeOfHom p (τ.toRingHom.comp ι.toRingHom)

theorem placeOfEmb_mem : ((p : ℕ) : 𝓞 F) ∈ (placeOfEmb p ι τ).asIdeal :=
  placeOfHom_mem p _

/-- The `ℚ_[p]`-embedding of the completion at `placeOfEmb ι τ` that extends `τ ∘ ι`. -/
def embOfEmb :
    letI := padicAlgebra p (placeOfEmb p ι τ) (placeOfEmb_mem p ι τ)
    (placeOfEmb p ι τ).adicCompletion F →ₐ[ℚ_[p]] SeparableClosure ℚ_[p] :=
  embOfHom p (τ.toRingHom.comp ι.toRingHom)

theorem embOfEmb_algebraMap (x : F) :
    embOfEmb p ι τ (algebraMap F ((placeOfEmb p ι τ).adicCompletion F) x) = τ (ι x) :=
  embOfHom_algebraMap p _ x

theorem eq_placeOfEmb (w : HeightOneSpectrum (𝓞 F)) (hw : ((p : ℕ) : 𝓞 F) ∈ w.asIdeal)
    (σ : letI := padicAlgebra p w hw
      w.adicCompletion F →ₐ[ℚ_[p]] SeparableClosure ℚ_[p])
    (hσ : ∀ x, σ (algebraMap F (w.adicCompletion F) x) = τ (ι x)) : w = placeOfEmb p ι τ :=
  eq_placeOfHom p _ w hw σ hσ

theorem eq_embOfEmb
    (σ : letI := padicAlgebra p (placeOfEmb p ι τ) (placeOfEmb_mem p ι τ)
      (placeOfEmb p ι τ).adicCompletion F →ₐ[ℚ_[p]] SeparableClosure ℚ_[p])
    (hσ : ∀ x, σ (algebraMap F ((placeOfEmb p ι τ).adicCompletion F) x) = τ (ι x)) :
    σ = embOfEmb p ι τ :=
  eq_embOfHom p _ σ hσ

/-- If `ι F = ℚ(r)`, the image of the local embedding is `ℚ_[p](τ r)`. -/
theorem embOfEmb_fieldRange {r : SeparableClosure ℚ}
    (hι : ι.fieldRange = IntermediateField.adjoin ℚ {r}) :
    letI := padicAlgebra p (placeOfEmb p ι τ) (placeOfEmb_mem p ι τ)
    (embOfEmb p ι τ).fieldRange = IntermediateField.adjoin ℚ_[p] {τ r} := by
  refine (embOfHom_fieldRange p (τ.toRingHom.comp ι.toRingHom)).trans ?_
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨x, rfl⟩
    have hx : ι x ∈ IntermediateField.adjoin ℚ {r} := hι ▸ AlgHom.mem_fieldRange.2 ⟨x, rfl⟩
    have h1 : τ (ι x) ∈ IntermediateField.adjoin ℚ {τ r} := by
      rw [← Set.image_singleton, ← IntermediateField.adjoin_map]
      exact (IntermediateField.mem_map _).2 ⟨ι x, hx, rfl⟩
    have h2 : IntermediateField.adjoin ℚ {τ r} ≤
        (IntermediateField.adjoin ℚ_[p] {τ r}).restrictScalars ℚ := by
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact IntermediateField.mem_adjoin_simple_self ℚ_[p] (τ r)
    exact h2 h1
  · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    have hr : r ∈ ι.fieldRange := hι ▸ IntermediateField.mem_adjoin_simple_self ℚ r
    obtain ⟨x, hx⟩ := AlgHom.mem_fieldRange.1 hr
    exact IntermediateField.subset_adjoin _ _ ⟨x, by simp [hx]⟩

/-- Every place of `F` above `p` is `placeOfEmb ι τ` for some `τ`. -/
theorem exists_placeOfEmb_eq (w : HeightOneSpectrum (𝓞 F)) (hw : ((p : ℕ) : 𝓞 F) ∈ w.asIdeal) :
    ∃ τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℚ_[p], placeOfEmb p ι τ = w := by
  let _ : Algebra ℚ_[p] (w.adicCompletion F) := padicAlgebra p w hw
  have := padicAlgebra_finiteDimensional p w hw
  have := Algebra.IsIntegral.of_finite ℚ_[p] (w.adicCompletion F)
  have : Algebra.IsSeparable ℚ_[p] (w.adicCompletion F) := Algebra.IsSeparable.of_integral _ _
  let σ : w.adicCompletion F →ₐ[ℚ_[p]] SeparableClosure ℚ_[p] := IsSepClosed.lift
  let j : F →+* SeparableClosure ℚ_[p] := σ.toRingHom.comp (algebraMap F (w.adicCompletion F))
  obtain ⟨τ, hτ⟩ := IsSepClosed.surjective_domRestrict_of_isSeparable (K := ℚ) ι.fieldRange
    (E := SeparableClosure ℚ) (M := SeparableClosure ℚ_[p])
    (j.toRatAlgHom.comp (ι.equivFieldRange.symm : ι.fieldRange →ₐ[ℚ] F))
  have hτι (x : F) : τ (ι x) = j x :=
    (congrArg (fun φ : ι.fieldRange →ₐ[ℚ] _ ↦ φ (ι.equivFieldRange x)) hτ).trans
      (congrArg j.toRatAlgHom (ι.equivFieldRange.symm_apply_apply x))
  exact ⟨τ, (eq_placeOfEmb p ι τ w hw σ fun x => (hτι x).symm).symm⟩

end Embedding

end ZInQ.Manuscript.RC53Assist.CentralBridge
