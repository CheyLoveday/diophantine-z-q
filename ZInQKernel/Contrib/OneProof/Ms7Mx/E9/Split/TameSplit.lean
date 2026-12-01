import ZInQKernel.Contrib.OneProof.Ms7Mx.E9.Split.Cohom
import ZInQKernel.Contrib.OneProof.RC.Local.TameLocalPlace
import ZInQKernel.Contrib.OneProof.Ms2Switches.DerivativeLocal

/-!
# The split local model at a tame place with trivial local action

Manuscript `diophantine_zq.tex`, Lemma `ex:limits-derivative-switch` (tex 4834–4933), the split
local model at the new place (tex 4857–4863).

At a finite place `w ∤ 2` of a number field `K`, let `M` be a finite discrete projective module
over a commutative ring `R` with `2^e = 0`, with an action of a group `G_S` through which the
local Galois group `G_{K_w}` acts by `loc`. If `G_{K_w}` acts trivially on `M` and the residue
cardinality `q` of `K_w` acts on `M` as `1`, the local cohomology is `M, M², M, 0, …` in degrees
`0, 1, 2, ≥ 3` (`LocalCohomTrivialQ1`, derived from rows in `LocalRows`); since the split local
model `L_w = M ⊕ (M ⊕ M)[-1] ⊕ M[-2]` has zero differentials and projective terms, cocycle sections
give a chain map `L_w → C^•_cont(G_{K_w}, M)` which is a quasi-isomorphism:

* `trivH R M k` (definition): `M, M × M, M, 0, …`;
* **`LocalCohomTrivialQ1`** (definition; the statement consumed by part B, derived from the rows
  in `LocalRows`): the continuous cohomology of `G_{K_w}` with coefficients in such an `M` is
  `trivH R M k` in every degree `k`;
* `trivHEquiv`, `splitL_projective`, `splitL_d_eq_zero`, `resModEquiv` (definitions, PROVED);
* **`exists_splitTame`** (PROVED from `LocalCohomTrivialQ1`): the comparison chain map exists and
  is a quasi-isomorphism.

Kinds: definitions and PROVED (from `LocalCohomTrivialQ1`).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E9

open CategoryTheory NumberField IsDedekindDomain TauCeti ValuativeRel
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.Local
open ZInQ.Contrib.OneProof.Ms2Switches (splitL)

section Model

variable (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M]

/-- **The cohomology of a trivial local module with `q = 1`**: `M, M × M, M` in degrees `0, 1, 2`
and `0` above. Kind: definition. -/
def trivH : ℕ → ModuleCat R
  | 0 => ModuleCat.of R M
  | 1 => ModuleCat.of R (M × M)
  | 2 => ModuleCat.of R M
  | _ + 3 => ModuleCat.of R PUnit

variable {R M}

/-- **`trivH` and the split local model have the same terms**, along a linear equivalence
`f : M' ≃ M`. Kind: definition. -/
def trivHEquiv {M' : Type} [AddCommGroup M'] [Module R M'] (f : M' ≃ₗ[R] M) :
    ∀ k : ℕ, trivH R M' k ≃ₗ[R] (splitL R M M M M).X (k : ℤ)
  | 0 => f
  | 1 => f.prodCongr f
  | 2 => f
  | _ + 3 => LinearEquiv.refl R PUnit

/-- The terms of the split local model are projective when `M` is. Kind: PROVED. -/
theorem splitL_projective [Module.Projective R M] :
    ∀ n : ℤ, Module.Projective R ((splitL R M M M M).X n)
  | .ofNat 0 => inferInstanceAs (Module.Projective R M)
  | .ofNat 1 => inferInstanceAs (Module.Projective R (M × M))
  | .ofNat 2 => inferInstanceAs (Module.Projective R M)
  | .ofNat (_ + 3) => inferInstanceAs (Module.Projective R PUnit)
  | .negSucc _ => inferInstanceAs (Module.Projective R PUnit)

/-- The split local model has zero differentials. Kind: PROVED. -/
theorem splitL_d_eq_zero (i j : ℤ) (h : i + 1 = j) (z : (splitL R M M M M).X i) :
    (splitL R M M M M).d i j h z = 0 :=
  rfl

/-- The cohomology of a complex vanishes in a degree where its term is zero. Kind: PROVED. -/
theorem cohomAt_subsingleton (A : GCx R) (n : ℤ) [Subsingleton (A.X n)] :
    Subsingleton (cohomAt A n) := by
  have : Subsingleton (LinearMap.ker (A.d n (n + 1) rfl)) :=
    ⟨fun x y => Subtype.ext (Subsingleton.elim _ _)⟩
  exact ⟨fun a b => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    rw [Subsingleton.elim x y]⟩

end Model

section Place

/-- The identity of `M` as a linear equivalence onto its restriction `ResMod loc M`.
Kind: definition. -/
def resModEquiv {R : Type} [CommRing R] {H G : Type} [Group H] [Group G] [TopologicalSpace H]
    [TopologicalSpace G] (loc : H →ₜ* G) (M : Type) [AddCommGroup M] [Module R M] :
    M ≃ₗ[R] ResMod loc M where
  toFun m := m
  invFun m := m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The local cohomology of a trivial module with `q = 1`** (tex 4857–4863): at a finite place
`w ∤ 2` of a number field `K`, for a finite discrete projective module `M` over a commutative ring
`R` with `2^e = 0`, on which `G_{K_w}` acts trivially and the residue cardinality `q` of `K_w`
acts as `1`, the continuous cohomology `H^k(G_{K_w}, M)` is `M`, `M²`, `M` in degrees `0, 1, 2`
and `0` in degrees `≥ 3`, as `R`-modules. Only `q ≡ 1` modulo the exponent of `M` is used. In
Neukirch–Schmidt–Wingberg, *Cohomology of number fields*: degree `0` is the invariants (p. 15);
degree `1` is `Hom_cont(G_{K_w}, M)` (p. 15), computed from the maximal abelian pro-`2` quotient
`G_{K_w}(2)^{ab} ≅ ℤ/2^s ⊕ ℤ₂` (7.5.9, p. 415) by evaluation; degree `2` is local duality (7.2.6,
with `D′ = μ`, 7.2.4, and its functoriality, p. 379, for the `R`-action), where `μ_{exp M} ⊂ K_w`
since `q ≡ 1` mod `exp M` (p. 410); degrees `≥ 3` vanish (7.1.8). Derived in `LocalRows`
(`localCohomTrivialQ1_of_rows`) from `LocalCohomVanishGe3`, `LocalH1HomTrivialQ1` and
`LocalH2TrivialQ1`, with degrees `0`, `1` proved there; `LocalH1HomTrivialQ1` is derived in
`AbTwo` from the print-form row `LocalAbTwoQuotient` (7.5.9).
Kind: definition (statement). -/
def LocalCohomTrivialQ1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K)), (2 : 𝓞 K) ∉ w.asIdeal →
    ∀ (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M]
      [DistribMulAction (Gloc K w) M] [SMulCommClass (Gloc K w) R M] [TopologicalSpace M]
      [DiscreteTopology M] [ContinuousSMul (Gloc K w) M] [Finite M] [Module.Projective R M],
      (∀ (g : Gloc K w) (m : M), g • m = m) →
      (∀ m : M, (Nat.card 𝓀[w.adicCompletion K] : R) • m = m) →
      (∃ e : ℕ, (2 : R) ^ e = 0) →
      ∀ k : ℕ, Nonempty (cohomAt (natCx (contCochains R (Gloc K w) M)) (k : ℤ) ≃ₗ[R] trivH R M k)

variable {K : Type} [Field K] [NumberField K] {w : HeightOneSpectrum (𝓞 K)}
  {R : Type} [CommRing R] {GS : Type} [Group GS] [TopologicalSpace GS]
  (loc : Gloc K w →ₜ* GS) (M : Type) [AddCommGroup M] [Module R M] [DistribMulAction GS M]
  [SMulCommClass GS R M] [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul R M]
  [ContinuousSMul GS M] [DiscreteTopology M] [Finite M] [Module.Projective R M]

/-- **The split local model at a tame place with trivial local action** (tex 4857–4863): at
`w ∤ 2`, if `G_{K_w}` acts trivially on `M` (through `loc`), the residue cardinality acts on `M`
as `1`, and `2^e = 0` in `R`, there is a chain map from the split local model
`M ⊕ (M ⊕ M)[-1] ⊕ M[-2]` to `C^•_cont(G_{K_w}, M)` which is a quasi-isomorphism. Kind: PROVED
(from `LocalCohomTrivialQ1`). -/
theorem exists_splitTame (hL : LocalCohomTrivialQ1)
    (h2 : (2 : 𝓞 K) ∉ w.asIdeal) (htriv : ∀ (g : Gloc K w) (m : M), loc g • m = m)
    (hq1 : ∀ m : M, (Nat.card 𝓀[w.adicCompletion K] : R) • m = m) (e : ℕ)
    (h2R : (2 : R) ^ e = 0) :
    ∃ iL : GHom (splitL R M M M M) (natCx (contCochains R (Gloc K w) (ResMod loc M))),
      QuasiIso (GHom.toCC iL) := by
  have : Finite (ResMod loc M) := inferInstanceAs (Finite M)
  have : Module.Projective R (ResMod loc M) := inferInstanceAs (Module.Projective R M)
  have htr : ∀ (g : Gloc K w) (m : ResMod loc M), g • m = m := fun g m => htriv g m
  have hq1' : ∀ m : ResMod loc M, (Nat.card 𝓀[w.adicCompletion K] : R) • m = m := hq1
  have hH := hL K w h2 R (ResMod loc M) htr hq1' ⟨e, h2R⟩
  have := splitL_projective (R := R) (M := M)
  have E : ∀ n : ℤ, Nonempty (cohomAt (natCx (contCochains R (Gloc K w) (ResMod loc M))) n ≃ₗ[R]
      (splitL R M M M M).X n) := by
    intro n
    cases n with
    | ofNat k => exact ⟨(Classical.choice (hH k)).trans (trivHEquiv (resModEquiv loc M).symm k)⟩
    | negSucc j =>
      have : Subsingleton ((natCx (contCochains R (Gloc K w) (ResMod loc M))).X
          (Int.negSucc j)) := inferInstanceAs (Subsingleton PUnit)
      have := cohomAt_subsingleton (natCx (contCochains R (Gloc K w) (ResMod loc M)))
        (Int.negSucc j)
      have : Subsingleton ((splitL R M M M M).X (Int.negSucc j)) :=
        inferInstanceAs (Subsingleton PUnit)
      exact ⟨linearEquivOfSubsingleton _ _⟩
  exact exists_quasiIso_of_cohomEquiv (fun n => Classical.choice (E n)) (splitL_d_eq_zero (M := M))

end Place

end ZInQ.Contrib.OneProof.Ms7Mx.E9
