import ZInQKernel.Contrib.CloudB3RC53.RankCounts.GlobalPrints
import ZInQKernel.Contrib.OneProof.Ms7E14.CochainComparison
import ZInQKernel.Contrib.OneProof.Ms7E17.Global.FinitenessBridge

/-!
# Milne ADT I.5.1 (Tate's global Euler–Poincaré characteristic) in printed form

The leaf `MilneADT_I_5_1_totallyComplex` (`RankCounts/GlobalPrints.lean`) is stated with Mathlib's
`continuousCohomology` (homogeneous cochains) and in an evaluated form, `h⁰ − h¹ + h² = −r₂·dim M`
for totally complex `K`. This file states the printed theorem and derives the evaluated form.

* `MilneADT_I_5_1_std` (printed leaf): Milne, *Arithmetic Duality Theorems*, 2nd ed., Ch. I,
  Theorem 5.1 (p. 67): `χ(G_S, M) = ∏_{v arch} [H⁰(G_v, M)] / |[M]|_v`, with
  `χ(G_S, M) = [H⁰][H²]/[H¹]`.
* The finiteness of `H⁰, H¹, H²` (Milne ADT I, Corollary 4.15, p. 62) is the existing leaf
  `MilneGlobalFiniteness`, read off in `FinitenessBridge.lean`.
* `milneADT_I_5_1_totallyComplex_of_printed`: the adapter to the original leaf.

Conventions, as in Milne Ch. I:
* `H^r(G_S, M)` is the cohomology of continuous inhomogeneous cochains (`contCohomology`), Milne's
  definition for a profinite group and a discrete module.
* Milne's `S` contains the archimedean places `S_∞`. Here `S` is a set of finite primes and the
  field `unramifiedOutside K S` imposes no condition at the infinite places, so `GaloisGroupS K S`
  is Milne's `G_{S ∪ S_∞}`: this is the reading of the definition of `GaloisGroupS` (its docstring
  says the same), and `S ∪ S_∞` is again finite.
* `G_v` for an archimedean place `v` is the decomposition group in `G_S` of a place `w` of `K_S`
  above `v`. A place `w` is given by an embedding `ψ : K_S → ℂ` (up to complex conjugation), and
  its decomposition group is `decompGroup K S ψ = {σ | ψ ∘ σ = ψ or ψ ∘ σ = conj ∘ ψ}`. The order
  `[H⁰(G_v, M)]` does not depend on the choice of `w`; the leaf is stated for every choice of a
  family `ψ_v` of embeddings above the places `v`.
* `|·|_v` is the normalized absolute value at `v`: `|x|_v = v(x)` for real `v` and `v(x)²` for
  complex `v`, i.e. `v(x) ^ mult v`.

Domain (narrower than the print, never broader): `M` is a finite discrete `𝔽₂`-module (so its
order is a power of `2`), and `S` contains the primes above `2`, which makes `[M]` a unit in
`R_{K,S}`. The cohomology is taken with its `𝔽₂`-structure; the underlying groups are those of the
integral complex.

The derivation for totally complex `K`: every archimedean `v` is complex, so `G_v = 1`
(`decompGroup_eq_bot_of_isComplex`), `[H⁰(G_v, M)] = [M]` and `|[M]|_v = [M]²`; hence
`χ = [M]^{-r₂}`, and with `[H^r] = 2^{h^r}` and `[M] = 2^{dim M}`, taking `log₂` gives
`h⁰ − h¹ + h² = −r₂·dim M`. The comparison `contCohomologyLinearEquiv` passes to
`continuousCohomology`.

All declarations other than the `Prop` definition are proved.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E17

open NumberField IsDedekindDomain CategoryTheory ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.CloudB3RC53.RankCounts

section Galois

variable (K : Type) [Field K] [NumberField K]

omit [NumberField K] in
/-- `K_S/K` is normal: it is a supremum of normal subextensions. -/
theorem normal_unramifiedOutside (S : Set (HeightOneSpectrum (𝓞 K))) :
    Normal K (unramifiedOutside K S) := by
  have e : unramifiedOutside K S = ⨆ (L : {L : IntermediateField K (AlgebraicClosure K) //
      FiniteDimensional K L ∧ Normal K L ∧ IsUnramifiedOutside K S L}),
      (L : IntermediateField K (AlgebraicClosure K)) := by
    rw [unramifiedOutside, iSup_subtype']
  rw [e]
  have : ∀ L : {L : IntermediateField K (AlgebraicClosure K) //
      FiniteDimensional K L ∧ Normal K L ∧ IsUnramifiedOutside K S L},
      Normal K ((L : IntermediateField K (AlgebraicClosure K))) := fun L => L.2.2.1
  exact IntermediateField.normal_iSup K _ _

/-- `K_S/K` is Galois (normal, and separable in characteristic zero). -/
theorem isGalois_unramifiedOutside (S : Set (HeightOneSpectrum (𝓞 K))) :
    IsGalois K (unramifiedOutside K S) := by
  have := normal_unramifiedOutside K S
  exact { }

/-- `G_S` is compact (a profinite group). -/
theorem compactSpace_galoisGroupS (S : Set (HeightOneSpectrum (𝓞 K))) :
    CompactSpace (GaloisGroupS K S) := by
  have := isGalois_unramifiedOutside K S
  exact InfiniteGalois.instCompactSpaceAlgEquivOfIsGalois K (unramifiedOutside K S)

end Galois

section Decomp

variable (K : Type) [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K)))

/-- **The decomposition group in `G_S` of the archimedean place of `K_S` given by an embedding
`ψ : K_S → ℂ`**: the `σ` with `ψ ∘ σ = ψ` or `ψ ∘ σ = conj ∘ ψ`. -/
def decompGroup (ψ : unramifiedOutside K S →+* ℂ) : Subgroup (GaloisGroupS K S) where
  carrier := {σ | (∀ x, ψ (σ x) = ψ x) ∨ (∀ x, ψ (σ x) = starRingEnd ℂ (ψ x))}
  one_mem' := Or.inl fun _ => rfl
  mul_mem' := by
    intro σ τ hσ hτ
    simp only [Set.mem_ofPred_eq, AlgEquiv.mul_apply] at hσ hτ ⊢
    rcases hσ with hσ | hσ <;> rcases hτ with hτ | hτ
    · exact Or.inl fun x => by rw [hσ, hτ]
    · exact Or.inr fun x => by rw [hσ, hτ]
    · exact Or.inr fun x => by rw [hσ, hτ]
    · exact Or.inl fun x => by rw [hσ, hτ, Complex.conj_conj]
  inv_mem' := by
    intro σ hσ
    simp only [Set.mem_ofPred_eq] at hσ ⊢
    rcases hσ with hσ | hσ
    · refine Or.inl fun x => ?_
      have := hσ (σ⁻¹ x)
      rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at this
      exact this.symm
    · refine Or.inr fun x => ?_
      have := hσ (σ⁻¹ x)
      rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at this
      rw [this, Complex.conj_conj]

omit [NumberField K] in
/-- Every archimedean place of `K` extends to `K_S`: an embedding `K_S → ℂ` above it. -/
theorem exists_embedding_above (v : InfinitePlace K) :
    ∃ ψ : unramifiedOutside K S →+* ℂ,
      InfinitePlace.mk (ψ.comp (algebraMap K (unramifiedOutside K S))) = v := by
  let _ : Algebra K ℂ := v.embedding.toAlgebra
  refine ⟨(IsAlgClosed.lift (R := K) (S := unramifiedOutside K S) (M := ℂ) :
    unramifiedOutside K S →+* ℂ), ?_⟩
  rw [AlgHom.comp_algebraMap]
  exact v.mk_embedding

omit [NumberField K] in
/-- A family of embeddings above all archimedean places exists. -/
theorem exists_embeddings_above :
    ∃ ψ : InfinitePlace K → (unramifiedOutside K S →+* ℂ),
      ∀ v, InfinitePlace.mk ((ψ v).comp (algebraMap K (unramifiedOutside K S))) = v :=
  ⟨fun v => Classical.choose (exists_embedding_above K S v),
    fun v => Classical.choose_spec (exists_embedding_above K S v)⟩

omit [NumberField K] in
/-- **At a complex place the decomposition group is trivial.** -/
theorem decompGroup_eq_bot_of_isComplex (v : InfinitePlace K) (hv : v.IsComplex)
    (ψ : unramifiedOutside K S →+* ℂ)
    (hψ : InfinitePlace.mk (ψ.comp (algebraMap K (unramifiedOutside K S))) = v) :
    decompGroup K S ψ = ⊥ := by
  rw [eq_bot_iff]
  intro σ hσ
  rw [Subgroup.mem_bot]
  rcases hσ with hσ | hσ
  · exact AlgEquiv.ext fun x => ψ.injective (hσ x)
  · exfalso
    rw [← InfinitePlace.not_isReal_iff_isComplex] at hv
    apply hv
    rw [← hψ, InfinitePlace.isReal_mk_iff]
    ext a
    have h := hσ (algebraMap K (unramifiedOutside K S) a)
    rw [AlgEquiv.commutes] at h
    change starRingEnd ℂ (ψ (algebraMap K (unramifiedOutside K S) a)) =
      ψ (algebraMap K (unramifiedOutside K S) a)
    exact h.symm

end Decomp

/-! ### The printed leaf -/

/-- **PRINT — Milne, *Arithmetic Duality Theorems*, 2nd ed., Ch. I, Theorem 5.1 (p. 67)**: for `S`
finite containing `S_∞` and `M` a finite `G_S`-module whose order `[M]` is a unit in `R_S`,
`χ(G_S, M) = ∏_{v arch} [H⁰(G_v, M)] / |[M]|_v`, where `χ(G_S, M) = [H⁰(G_S, M)][H²(G_S, M)] /
[H¹(G_S, M)]`.

Here `H^r` is the cohomology of continuous inhomogeneous cochains (Milne's definition);
`G_S = GaloisGroupS K S` is Milne's `G_{S ∪ S_∞}`; for each archimedean place `v`, `ψ v` is an
embedding `K_S → ℂ` above `v` and `G_v = decompGroup K S (ψ v)` is the decomposition group of the
place it defines (every choice is allowed); `|x|_v = v(x) ^ mult v` is the normalized absolute value.
The domain is narrowed to finite discrete `𝔽₂`-modules with `S` containing the primes above `2`. -/
def MilneADT_I_5_1_std : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K))), S.Finite →
    (∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S) →
    ∀ (M : Type) [AddCommGroup M] [Module (ZMod 2) M] [DistribMulAction (GaloisGroupS K S) M]
      [SMulCommClass (GaloisGroupS K S) (ZMod 2) M] [TopologicalSpace M]
      [IsTopologicalAddGroup M] [DiscreteTopology M] [ContinuousSMul (GaloisGroupS K S) M],
      Finite M →
      ∀ ψ : InfinitePlace K → (unramifiedOutside K S →+* ℂ),
        (∀ v, InfinitePlace.mk ((ψ v).comp (algebraMap K (unramifiedOutside K S))) = v) →
        (Nat.card (contCohomology (ZMod 2) (GaloisGroupS K S) M 0) *
            Nat.card (contCohomology (ZMod 2) (GaloisGroupS K S) M 2) : ℝ) /
          Nat.card (contCohomology (ZMod 2) (GaloisGroupS K S) M 1) =
        ∏ v : InfinitePlace K,
          (Nat.card {m : M // ∀ σ ∈ decompGroup K S (ψ v), σ • m = m} : ℝ) /
            v (Nat.card M : K) ^ v.mult

/-! ### The evaluation for totally complex `K` -/

/-- A finite `𝔽₂`-vector space has `2 ^ dim` elements. -/
theorem natCard_eq_two_pow (V : Type) [AddCommGroup V] [Module (ZMod 2) V] [Finite V] :
    Nat.card V = 2 ^ Module.finrank (ZMod 2) V := by
  have := Module.Finite.of_finite (R := ZMod 2) (M := V)
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]

/-- `log₂` of the evaluated formula: `2^a 2^c / 2^b = (2^n / (2^n)²)^r` gives
`a − b + c = −r n`. -/
theorem log2_eulerChar (a b c n r : ℕ)
    (H : ((2 : ℝ) ^ a * 2 ^ c) / 2 ^ b = ((2 : ℝ) ^ n / ((2 : ℝ) ^ n) ^ 2) ^ r) :
    (a : ℤ) - b + c = -((r : ℤ) * n) := by
  have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
  have L : ((2 : ℝ) ^ a * 2 ^ c) / 2 ^ b = (2 : ℝ) ^ ((a : ℤ) - b + c) := by
    rw [zpow_add₀ h2, zpow_sub₀ h2]
    simp only [zpow_natCast]
    ring
  have R : ((2 : ℝ) ^ n / ((2 : ℝ) ^ n) ^ 2) ^ r = (2 : ℝ) ^ (-((r : ℤ) * n)) := by
    rw [zpow_neg, zpow_mul, zpow_natCast, zpow_natCast]
    have hn : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ h2
    rw [pow_two, div_mul_cancel_left₀ hn, inv_pow, ← pow_mul, ← pow_mul, mul_comm]
  rw [L, R] at H
  exact zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num) H

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

/-- **Adapter: the original `MilneADT_I_5_1_totallyComplex` from the printed Theorem 5.1 and the
existing leaf `MilneGlobalFiniteness` (Corollary 4.15).** For totally complex `K` every
archimedean place is complex, so `G_v = 1`, `[H⁰(G_v, M)] = [M]` and `|[M]|_v = [M]²`; the product
is `[M]^{-r₂}`; taking `log₂` gives `h⁰ − h¹ + h² = −r₂·dim M`, and `contCohomologyLinearEquiv`
passes to `continuousCohomology`. -/
theorem milneADT_I_5_1_totallyComplex_of_printed
    (hF : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneGlobalFiniteness)
    (h : MilneADT_I_5_1_std) : MilneADT_I_5_1_totallyComplex := by
  intro K _ _ hK S hS hS2 M hfin hdisc hcont
  have := compactSpace_galoisGroupS K S
  have : ContinuousSMul (GaloisGroupS K S) M.V := ⟨hcont⟩
  obtain ⟨ψ, hψ⟩ := exists_embeddings_above K S
  have hχ := h K S hS hS2 M.V hfin ψ hψ
  obtain ⟨f0, f1, f2⟩ := finite_contCohomology_of_globalFiniteness hF K S hS hS2 M.V hfin
  let e := fun n => Ms7E14.contCohomologyLinearEquiv M n
  have m0 : Module.Finite (ZMod 2) (contCohomology (ZMod 2) (GaloisGroupS K S) M.V 0) :=
    Module.Finite.of_finite
  have m1 : Module.Finite (ZMod 2) (contCohomology (ZMod 2) (GaloisGroupS K S) M.V 1) :=
    Module.Finite.of_finite
  have m2 : Module.Finite (ZMod 2) (contCohomology (ZMod 2) (GaloisGroupS K S) M.V 2) :=
    Module.Finite.of_finite
  refine ⟨Module.Finite.equiv (e 0), Module.Finite.equiv (e 1), Module.Finite.equiv (e 2), ?_⟩
  rw [← (e 0).finrank_eq, ← (e 1).finrank_eq, ← (e 2).finrank_eq]
  have hfinV : Finite M.V := hfin
  rw [natCard_eq_two_pow, natCard_eq_two_pow, natCard_eq_two_pow] at hχ
  have hfac : ∀ v : InfinitePlace K,
      (Nat.card {m : M.V // ∀ σ ∈ decompGroup K S (ψ v), σ • m = m} : ℝ) /
        v (Nat.card M.V : K) ^ v.mult =
      (2 : ℝ) ^ Module.finrank (ZMod 2) M.V / ((2 : ℝ) ^ Module.finrank (ZMod 2) M.V) ^ 2 := by
    intro v
    have hv : v.IsComplex := hK.isComplex v
    have hbot := decompGroup_eq_bot_of_isComplex K S v hv (ψ v) (hψ v)
    have hcard : Nat.card {m : M.V // ∀ σ ∈ decompGroup K S (ψ v), σ • m = m} = Nat.card M.V := by
      apply Nat.card_congr
      refine Equiv.subtypeUnivEquiv fun m σ hσ => ?_
      rw [hbot, Subgroup.mem_bot] at hσ
      rw [hσ, one_smul]
    have hval : v (Nat.card M.V : K) = (Nat.card M.V : ℝ) := by
      rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]
    rw [hcard, hval, InfinitePlace.mult_isComplex ⟨v, hv⟩, natCard_eq_two_pow]
    push_cast
    rfl
  rw [Finset.prod_congr rfl fun v _ => hfac v, Finset.prod_const, Finset.card_univ,
    InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, nrRealPlaces_eq_zero_iff.mpr hK,
    zero_add] at hχ
  push_cast at hχ
  exact log2_eulerChar _ _ _ _ _ hχ

end ZInQ.Contrib.OneProof.Ms7E17
