import ZInQKernel.Contrib.OneProof.Ms2Constituents.Even.System
import ZInQKernel.Contrib.OneProof.Ms2Constituents.ThetaExpansion

/-!
# The actual weight-two forms `θ B_U`, `θ Θ_J` in global constituent coordinates

Lane N4-EVEN. For a form `f` of weight `3/2`, level `4N` and character `ψ` in Shimura's sense
(`ThreeHalvesForm`) with an absolutely convergent `q`-expansion `∑ b_n qⁿ` whose theta product
has algebraic coefficients, `exists_globalDecomp` (PROVED from the leaves) writes the positive
coefficients of `θ f` as a finite `ℚ̄`-combination of the global constituent sequences, each of
which is an index of the Atkin–Lehner–Li or Eisenstein basis at level `4N` and character `ψ`:

`ShimuraThetaProduct` gives the weight-two form `F = θ f` with character `ψ`,
`fourierCoeff_theta_mul` its coefficients `θ·b`, `exists_decomposition` (Atkin–Lehner–Li and the
Eisenstein basis) the finite decomposition, `forget` the global data, and `descend_coeffs` (with
`linearIndependent_global`) the algebraicity of the coordinates.

The level conditions used at the added primes are packaged in `LevelChar`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Ms2Constituents.Even

open ZInQ.Manuscript.RC.AddressGenuine ZInQ.Manuscript.RC.PrintsArith
open ZInQ.Manuscript.RC.Ms2Constituents ZInQ.Manuscript.RC.Ms2Constituents.Global
open ZInQ.Manuscript.RC.EvenDensity ZInQ.Manuscript.RC.EvenDensity.MsEvenModel
open ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
open ZInQ.Contrib.G9.PkgI4 (CF coeff)
open UpperHalfPlane

/-- **Level and character conditions** of a form of level `4N` and character `ψ` relative to a set
`P` of good primes: the good primes of the level lie in `P`; every `p ∈ P` divides the level
exactly once; and on the units congruent to one away from `p` the character is the quadratic
character `(·/p)` (tex 9506–9511, 9622–9625: the added character `(p/·)`). -/
structure LevelChar {L : Type*} [AddCommGroup L] {ε : L →+ ZMod 2} (T : TypeData L ε)
    (P : Finset ℕ) (N : ℕ) (ψ : DirichletCharacter ℂ (4 * N)) : Prop where
  good : ∀ q, q.Prime → q ∣ 4 * N → T.Good q → q ∈ P
  prime : ∀ p ∈ P, p.Prime ∧ T.Good p
  exact : ∀ p ∈ P, p ∣ 4 * N ∧ ¬ p ^ 2 ∣ 4 * N
  quad : ∀ p ∈ P, ∀ u : (ZMod (4 * N))ˣ, ((u : ZMod (4 * N)).cast : ZMod (4 * N / p)) = 1 →
    ψ u = (jacobiSym ((u : ZMod (4 * N)).val : ℤ) p : ℂ)

variable (h : ModularGaloisLeaves)

/-- **The global decomposition of a theta product** (PROVED from the leaves). -/
theorem exists_globalDecomp {N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ (4 * N))
    (f : ThreeHalvesForm N ψ) (b : ℕ → ℂ) (hf : HasQExp f.toFun b)
    (hb : ∀ n, ThetaCoeff.timesTheta b n ∈ QbarC) :
    ∃ c : GDatum →₀ QbarC,
      (∀ n : {n : ℕ // n ≠ 0},
        (c.sum fun k a => a * seqQ (hnf h) k n) = ⟨ThetaCoeff.timesTheta b n, hb n⟩) ∧
      ∀ k ∈ c.support, ∃ x : ALLIndex (4 * N) ψ ⊕ EisKey (4 * N) ψ, GDatum.forget x = k := by
  classical
  obtain ⟨F, hFz, hFχ⟩ := h.thetaProduct N ψ f
  have hcoef := fourierCoeff_theta_mul F hf hFz
  obtain ⟨c, hc⟩ := h.exists_decomposition ψ F hFχ
  set cG : GDatum →₀ ℂ := c.mapDomain GDatum.forget with hcGdef
  have hcG : (cG.sum fun k a => a • fun x => (algebraMap QbarC ℂ) (seqQ (hnf h) k x)) =
      fun x : {n : ℕ // n ≠ 0} =>
        (algebraMap QbarC ℂ) (⟨ThetaCoeff.timesTheta b x, hb x⟩ : QbarC) := by
    rw [hcGdef, Finsupp.sum_mapDomain_index
      (h := fun k a => a • fun x : {n : ℕ // n ≠ 0} => (algebraMap QbarC ℂ) (seqQ (hnf h) k x))
      (fun _ => zero_smul ℂ _) (fun _ _ _ => add_smul _ _ _)]
    have e1 : (fun x : {n : ℕ // n ≠ 0} =>
        (algebraMap QbarC ℂ) (⟨ThetaCoeff.timesTheta b x, hb x⟩ : QbarC)) =
        pos (fourierCoeff F) := funext fun n => (hcoef n).symm
    rw [e1, ← hc]
    refine Finsupp.sum_congr fun x _ => ?_
    have := GDatum.basisFam_eq_forget (χ := ψ) x
    simp only [GDatum.basisFam] at this
    rw [this]
    rfl
  obtain ⟨c', hc'⟩ := descend_coeffs (algebraMap QbarC ℂ) (seqQ (hnf h))
    (fun n : {n : ℕ // n ≠ 0} => (⟨ThetaCoeff.timesTheta b n, hb n⟩ : QbarC)) (linearIndependent_global h) cG hcG
  have hsupp : c'.support = cG.support := by
    ext k
    simp only [Finsupp.mem_support_iff, ← hc' k, ne_eq, map_eq_zero]
  refine ⟨c', fun n => ?_, fun k hk => ?_⟩
  · apply (algebraMap QbarC ℂ).injective
    have := congrFun hcG n
    rw [Finsupp.sum, map_sum, hsupp]
    rw [Finsupp.sum, Finset.sum_apply] at this
    rw [← this]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, hc' k]
    rfl
  · rw [hsupp] at hk
    obtain ⟨x, -, hx⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hk)
    exact ⟨x, hx⟩

end ZInQ.Manuscript.RC.Ms2Constituents.Even
