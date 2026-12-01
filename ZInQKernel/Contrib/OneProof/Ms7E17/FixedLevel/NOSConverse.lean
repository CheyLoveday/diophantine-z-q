import ZInQKernel.Contrib.OneProof.CalibrationLeaf.RankOneAddress

/-!
# The converse Néron–Ogg–Shafarevich criterion (Serre–Tate 1968, Theorem 1) in printed form

Partial work toward the row `MilneADT_I_6_5_FixedLevelReading`. Milne, *Arithmetic Duality
Theorems*, 2nd ed., Ch. I, Proposition 6.5 (p. 75) assumes that `S` contains the primes where `A`
has bad reduction; the Lean reading assumes instead `E[2^∞] ⊂ E(K_S)` (`FullTorsion` for every
`2^n`). Passing from the second to the first is the converse Néron–Ogg–Shafarevich criterion,
which is outside the book. This file

* states it as a printed leaf, `SerreTate1968_Thm1_converse`: Serre–Tate, "Good reduction of
  abelian varieties", Ann. of Math. 88 (1968), Theorem 1 (the implication "unramified `ℓ`-adic
  Tate module ⇒ good reduction"), for `ℓ = 2` and an elliptic curve over the completion `K_v` of a
  number field at a finite place `v` not above `2`;
* proves that `E[2^∞] ⊂ E(K_S)` makes the inertia group at every `v ∉ S` act trivially on
  `E(K̄_v)[2^n]` for all `n` (`inertia_fixes_twoPowerTorsion`), from the bijection
  `E(K_S)[N] ≅ E(K̄_v)[N]` and the vanishing of `locMap` on inertia outside `S`;
* derives good reduction over `K_v` at every `v ∉ S` from the leaf
  (`hasGoodReductionOverCompletion_of_fullTorsion`);
* isolates the passage from a good model over `K_v` to one over `K` (approximation of the change of
  variables) as the statement `GoodReductionDescent`, and derives `HasGoodReductionAt` from it
  (`hasGoodReductionAt_of_fullTorsion`); `GoodReductionDescent` is proved in
  `GoodModelDescent.lean`.

"Good reduction" of an elliptic curve over `K_v` is the existence of a Weierstrass model over the
valuation ring with unit discriminant (`HasGoodReductionOverCompletion`), the usual reading of
Serre–Tate's condition (Néron model an abelian scheme) for elliptic curves.

Kinds: `HasGoodReductionOverCompletion`: definition. `SerreTate1968_Thm1_converse`: printed leaf.
`GoodReductionDescent`: statement (proved in `GoodModelDescent.lean`). Everything else: proved.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E17

open NumberField IsDedekindDomain WeierstrassCurve
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.KummerMaps
open ZInQ.Manuscript.RC.DivisionPoints

/-- **Good reduction over `K_v`**: some change of variables over `K_v` gives `W_{K_v}` integral
coefficients and a unit discriminant (for the valuation of the completion). -/
def HasGoodReductionOverCompletion (K : Type) [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (W : WeierstrassCurve K) : Prop :=
  ∃ C : WeierstrassCurve.VariableChange (v.adicCompletion K),
    Valued.v (C • W.baseChange (v.adicCompletion K)).a₁ ≤ 1 ∧
    Valued.v (C • W.baseChange (v.adicCompletion K)).a₂ ≤ 1 ∧
    Valued.v (C • W.baseChange (v.adicCompletion K)).a₃ ≤ 1 ∧
    Valued.v (C • W.baseChange (v.adicCompletion K)).a₄ ≤ 1 ∧
    Valued.v (C • W.baseChange (v.adicCompletion K)).a₆ ≤ 1 ∧
    Valued.v (C • W.baseChange (v.adicCompletion K)).Δ = 1

/-- **PRINT — Serre–Tate, "Good reduction of abelian varieties", Ann. of Math. 88 (1968),
Theorem 1, the implication "`T_ℓ(A)` unramified ⇒ good reduction" (the converse
Néron–Ogg–Shafarevich criterion)**, for `ℓ = 2` and `A = W_{K_v}` an elliptic curve over the
completion `K_v` of a number field at a finite place `v` whose residue characteristic is not `2`:
if the inertia group `I = ker(urRes)` of `Gal(K̄_v/K_v)` acts trivially on `A(K̄_v)[2^n]` for every
`n`, then `A` has good reduction over `K_v`. -/
def SerreTate1968_Thm1_converse : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    (W : WeierstrassCurve K) [W.IsElliptic], (2 : 𝓞 K) ∉ v.asIdeal →
    (∀ (n : ℕ) (P : PtAlg (v.adicCompletion K) (W.baseChange (v.adicCompletion K))),
      (2 ^ n) • P = 0 → ∀ ι : Gloc K v, urRes K v ι = 1 → ι • P = P) →
    HasGoodReductionOverCompletion K v W

/-- **Descent of a good model from `K_v` to `K`**: a Weierstrass model of `W_{K_v}` over the
valuation ring with unit discriminant can be reached by a change of variables over `K`
(approximate the change of variables over `K_v` by one over `K`, `K` being dense in `K_v`).
Proved as `goodReductionDescent_proof`. -/
def GoodReductionDescent : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (W : WeierstrassCurve K),
    HasGoodReductionOverCompletion K v W → HasGoodReductionAt W v

/-- **`E[2^∞] ⊂ E(K_S)` makes inertia at `v ∉ S` act trivially on `E(K̄_v)[2^n]`.** Every point of
`E(K̄_v)[2^n]` comes from `E(K_S)[2^n]` (the comparison is bijective under `FullTorsion`), and an
inertia element acts there through `locMap`, which is trivial on inertia outside `S`. -/
theorem inertia_fixes_twoPowerTorsion (K : Type) [Field K] [NumberField K]
    (S : Set (HeightOneSpectrum (𝓞 K))) (W : WeierstrassCurve K) [W.IsElliptic]
    (hF : ∀ n : ℕ, FullTorsion K S W (2 ^ n)) (v : HeightOneSpectrum (𝓞 K)) (hv : v ∉ S) :
    ∀ (n : ℕ) (P : PtAlg (v.adicCompletion K) (W.baseChange (v.adicCompletion K))),
      (2 ^ n) • P = 0 → ∀ ι : Gloc K v, urRes K v ι = 1 → ι • P = P := by
  intro n P hP ι hι
  have : NeZero (2 ^ n) := ⟨pow_ne_zero _ two_ne_zero⟩
  let t : TorsAlg (v.adicCompletion K) (W.baseChange (v.adicCompletion K)) (2 ^ n) :=
    ⟨P, by rw [AddSubgroup.torsionBy.nsmul_iff]; exact hP⟩
  obtain ⟨Q, hQ⟩ := (compTors_bijective (S := S) W (2 ^ n) (hF n) v).2 t
  have e : ι • t = t := by
    rw [← hQ, ← compTors_smul, locMap_eq_one_of_urRes_eq_one K S v hv ι hι, one_smul]
  exact congrArg Subtype.val e

/-- **Good reduction over `K_v` outside `S`, from the printed converse criterion**, when `S`
contains the primes above `2` and `E[2^∞] ⊂ E(K_S)`. -/
theorem hasGoodReductionOverCompletion_of_fullTorsion (h : SerreTate1968_Thm1_converse)
    (K : Type) [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K)))
    (W : WeierstrassCurve K) [W.IsElliptic]
    (hS2 : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S)
    (hF : ∀ n : ℕ, FullTorsion K S W (2 ^ n)) :
    ∀ v ∉ S, HasGoodReductionOverCompletion K v W := fun v hv =>
  h K v W (fun h2 => hv (hS2 v h2)) (inertia_fixes_twoPowerTorsion K S W hF v hv)

/-- **Good reduction at every `v ∉ S`** (Milne's hypothesis on `S` in Proposition 6.5), from
`E[2^∞] ⊂ E(K_S)`, the printed converse criterion and the named descent step. -/
theorem hasGoodReductionAt_of_fullTorsion (h : SerreTate1968_Thm1_converse)
    (hD : GoodReductionDescent)
    (K : Type) [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K)))
    (W : WeierstrassCurve K) [W.IsElliptic]
    (hS2 : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S)
    (hF : ∀ n : ℕ, FullTorsion K S W (2 ^ n)) :
    ∀ v ∉ S, HasGoodReductionAt W v := fun v hv =>
  hD K v W (hasGoodReductionOverCompletion_of_fullTorsion h K S W hS2 hF v hv)

end ZInQ.Contrib.OneProof.Ms7E17
