import ZInQKernel.Contrib.RC53Assist.CentralBridge.LocalPlace
import ZInQKernel.Contrib.RC53Assist.CentralBridge.LocalGalois

/-!
# Decomposition groups as local absolute Galois groups

Let `F` be a number field embedded in `ℚˢ` by `ι`, with image `ℚ(r)`, and let `τ : ℚˢ → ℚ_[p]ˢ`
be an embedding of separable closures. The decomposition group `decomp r τ ≤ Gal(ℚ_[p]ˢ/ℚ_[p])`
of the place cut out by `τ` is isomorphic, as a topological group, to the absolute Galois group
of the completion of `F` at the place `placeOfEmb p ι τ`, and every place of `F` above `p` arises
in this way. For `F = ℚ(√k)` this compares the local conditions of the quadratic Selmer group,
taken along decomposition groups, with the local Galois groups of the compact Kummer complex.

## Main definitions

* `decompGlocEquivEmb p ι hι τ : decomp r τ ≃ₜ* Gloc F (placeOfEmb p ι τ)`.
* `decompGlocEquiv k p τ : decomp (sqrtK k) τ ≃ₜ* Gloc (QuadraticField k) (placeOf k p τ)`.

## Main results

* `decompGlocEquivEmb_symm_apply`, `decompGlocEquiv_symm_apply`: the isomorphism conjugates by
  the identification of separable closures extending the local embedding.
* `exists_decompGlocEquivEmb`, `exists_decompGlocEquiv`: every place above `p` is cut out by some
  `τ`, and its local absolute Galois group is isomorphic to the decomposition group of `τ`.
-/

noncomputable section

open IsDedekindDomain NumberField TauCeti
open ZInQ.Manuscript.RC53Assist.QuadraticDescent ZInQ.Manuscript.RC53Assist.CentralUniversal
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Manuscript.RC.SelmerComplex

namespace ZInQ.Manuscript.RC53Assist.CentralBridge

attribute [local instance] factPrime

section Embedded

variable (p : Nat.Primes) {F : Type} [Field F] [NumberField F] (ι : F →ₐ[ℚ] SeparableClosure ℚ)
  {r : SeparableClosure ℚ} (hι : ι.fieldRange = IntermediateField.adjoin ℚ {r})

/-- **The decomposition group at the place cut out by `τ` is the local absolute Galois group** of
the completion of `F` at that place. -/
def decompGlocEquivEmb (τ : SepEmb ℚ (QpCompletion p)) :
    decomp r τ ≃ₜ* Gloc F (placeOfEmb p ι τ) :=
  letI := padicAlgebra p (placeOfEmb p ι τ) (placeOfEmb_mem p ι τ)
  decompEquiv r τ (embOfEmb p ι τ) (embOfEmb_fieldRange p ι τ hι)

/-- The element of `decomp r τ` attached to `g` acts on `e x` as `g` acts on `x`, where
`e : F_wˢ ≃ ℚ_[p]ˢ` is the identification of separable closures extending the local embedding. -/
theorem decompGlocEquivEmb_symm_apply (τ : SepEmb ℚ (QpCompletion p))
    (g : Gloc F (placeOfEmb p ι τ))
    (x : SeparableClosure ((placeOfEmb p ι τ).adicCompletion F)) :
    letI := padicAlgebra p (placeOfEmb p ι τ) (placeOfEmb_mem p ι τ)
    ((decompGlocEquivEmb p ι hι τ).symm g : AbsoluteGaloisGroup (QpCompletion p))
        (separableClosureRingEquiv (QpCompletion p) _ (embOfEmb p ι τ) x) =
      separableClosureRingEquiv (QpCompletion p) _ (embOfEmb p ι τ)
        (absoluteGaloisGroupRestrictEquiv _ g x) :=
  letI := padicAlgebra p (placeOfEmb p ι τ) (placeOfEmb_mem p ι τ)
  decompEquiv_symm_apply_separableClosureRingEquiv r τ (embOfEmb p ι τ)
    (embOfEmb_fieldRange p ι τ hι) g x

include hι in
/-- Every place of `F` above `p` is cut out by some `τ`, and its local absolute Galois group is
isomorphic to the decomposition group of `τ`. -/
theorem exists_decompGlocEquivEmb (w : HeightOneSpectrum (𝓞 F))
    (hw : ((p : ℕ) : 𝓞 F) ∈ w.asIdeal) :
    ∃ τ : SepEmb ℚ (QpCompletion p), placeOfEmb p ι τ = w ∧
      Nonempty (decomp r τ ≃ₜ* Gloc F w) := by
  obtain ⟨τ, rfl⟩ := exists_placeOfEmb_eq p ι w hw
  exact ⟨τ, rfl, ⟨decompGlocEquivEmb p ι hι τ⟩⟩

end Embedded

section Quadratic

variable (k : ℤ) (p : Nat.Primes)

/-- **For `K = ℚ(√k)`, the decomposition group at the place cut out by `τ` is the local absolute
Galois group** `G_{K_w}` of the completion at `w = placeOf k p τ`. -/
def decompGlocEquiv (τ : SepEmb ℚ (QpCompletion p)) :
    decomp (sqrtK k) τ ≃ₜ* Gloc (QuadraticField k) (placeOf k p τ) :=
  letI := padicAlgebra p (placeOf k p τ) (placeOf_mem k p τ)
  decompEquiv (sqrtK k) τ (embOf k p τ) (embOf_fieldRange k p τ)

/-- The element of `decomp (sqrtK k) τ` attached to `g` acts on `e x` as `g` acts on `x`, where
`e : K_wˢ ≃ ℚ_[p]ˢ` is the identification of separable closures extending `embOf k p τ`. -/
theorem decompGlocEquiv_symm_apply (τ : SepEmb ℚ (QpCompletion p))
    (g : Gloc (QuadraticField k) (placeOf k p τ))
    (x : SeparableClosure ((placeOf k p τ).adicCompletion (QuadraticField k))) :
    letI := padicAlgebra p (placeOf k p τ) (placeOf_mem k p τ)
    ((decompGlocEquiv k p τ).symm g : AbsoluteGaloisGroup (QpCompletion p))
        (separableClosureRingEquiv (QpCompletion p) _ (embOf k p τ) x) =
      separableClosureRingEquiv (QpCompletion p) _ (embOf k p τ)
        (absoluteGaloisGroupRestrictEquiv _ g x) :=
  letI := padicAlgebra p (placeOf k p τ) (placeOf_mem k p τ)
  decompEquiv_symm_apply_separableClosureRingEquiv (sqrtK k) τ (embOf k p τ)
    (embOf_fieldRange k p τ) g x

/-- Every place of `ℚ(√k)` above `p` is cut out by some `τ`, and its local absolute Galois group
is isomorphic to the decomposition group of `τ`. -/
theorem exists_decompGlocEquiv (v : HeightOneSpectrum (𝓞 (QuadraticField k)))
    (hv : ((p : ℕ) : 𝓞 (QuadraticField k)) ∈ v.asIdeal) :
    ∃ τ : SepEmb ℚ (QpCompletion p), placeOf k p τ = v ∧
      Nonempty (decomp (sqrtK k) τ ≃ₜ* Gloc (QuadraticField k) v) := by
  obtain ⟨τ, rfl⟩ := exists_placeOf_eq k p v hv
  exact ⟨τ, rfl, ⟨decompGlocEquiv k p τ⟩⟩

end Quadratic

end ZInQ.Manuscript.RC53Assist.CentralBridge
