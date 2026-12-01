import ZInQKernel.Contrib.OneProof.Ms7E17.Global.GlobalEulerSat

/-!
# Milne ADT I.5.1 narrowed to totally complex fields (lane E20)

The consumer `MilneADT_I_5_1_totallyComplex` (`RankCounts/GlobalPrints.lean`) only concerns totally
complex number fields. This file narrows E17's printed leaf `MilneADT_I_5_1_std` (Milne,
*Arithmetic Duality Theorems*, 2nd ed., Ch. I, Theorem 5.1, p. 67) to that case.

* `MilneADT_I_5_1_tc` (printed leaf, narrowed): `MilneADT_I_5_1_std` with the extra hypothesis
  `IsTotallyComplex K`. The printed shape `∏_{v arch} [H⁰(G_v, M)] / |[M]|_v` is kept verbatim.
* `MilneADT_I_5_1_tc_of_std`: the narrowed leaf is a special case of E17's leaf.
* `milneADT_I_5_1_totallyComplex_of_tc`: the adapter to the original leaf (with the existing leaf
  `MilneGlobalFiniteness`, Milne ADT I, Corollary 4.15), by E17's argument.
* `archFactor_eq_of_isTotallyComplex`: the evaluated archimedean factor. For totally complex `K`
  every archimedean place `v` is complex, so the decomposition group `G_v` (the decomposition group
  of a place of `K_S` above `v`) is trivial in `G_S`, `[H⁰(G_v, M)] = [M]` and `|[M]|_v = [M]²`;
  the product is `[M]^{-r₂}`. In particular the identification of `decompGroup` with Milne's `G_v`
  at real places is not needed for this leaf: at complex places both are trivial.
* Satisfiability at `K = ℚ(i)`, `S = {(1+i)}`, `M = 𝔽₂`: `hyps_QI_tc` (all hypotheses of the
  narrowed leaf hold) and `h1_eq_h2_add_two_QI_tc` (its consequence there, `h¹ = h² + 2`, which
  agrees with the known values `h¹ = 2`, `h² = 0`).

All declarations other than the `Prop` definition are proved.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E20

open NumberField IsDedekindDomain CategoryTheory ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.CloudB3RC53.RankCounts ZInQ.Contrib.OneProof.Ms7E17

/-- **PRINT — Milne, *Arithmetic Duality Theorems*, 2nd ed., Ch. I, Theorem 5.1 (p. 67), for
totally complex `K`**: for `S` finite containing `S_∞` and `M` a finite `G_S`-module whose order
`[M]` is a unit in `R_S`, `χ(G_S, M) = ∏_{v arch} [H⁰(G_v, M)] / |[M]|_v`, where
`χ(G_S, M) = [H⁰(G_S, M)][H²(G_S, M)] / [H¹(G_S, M)]`.

This is E17's `MilneADT_I_5_1_std` with the extra hypothesis that `K` is totally complex; the same
conventions apply: `H^r` is the cohomology of continuous inhomogeneous cochains,
`G_S = GaloisGroupS K S` is Milne's `G_{S ∪ S_∞}`, for each archimedean place `v`, `ψ v` is an
embedding `K_S → ℂ` above `v` and `G_v = decompGroup K S (ψ v)`, and `|x|_v = v(x) ^ mult v` is the
normalized absolute value. The domain is narrowed to finite discrete `𝔽₂`-modules with `S`
containing the primes above `2`. -/
def MilneADT_I_5_1_tc : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], IsTotallyComplex K →
    ∀ (S : Set (HeightOneSpectrum (𝓞 K))), S.Finite →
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

/-- The narrowed leaf is a special case of E17's printed leaf. -/
theorem MilneADT_I_5_1_tc_of_std (h : MilneADT_I_5_1_std) : MilneADT_I_5_1_tc := by
  intro K _ _ _ S hS hS2 M _ _ _ _ _ _ _ _ hfin ψ hψ
  exact h K S hS hS2 M hfin ψ hψ

/-- **The archimedean factor for totally complex `K`, evaluated**: every factor is
`[M] / [M]² = [M]⁻¹`, so the product is `[M]^{-r₂}`. -/
theorem archFactor_eq_of_isTotallyComplex (K : Type) [Field K] [NumberField K]
    (hK : IsTotallyComplex K) (S : Set (HeightOneSpectrum (𝓞 K)))
    (M : Type) [AddCommGroup M] [DistribMulAction (GaloisGroupS K S) M] [Finite M]
    (ψ : InfinitePlace K → (unramifiedOutside K S →+* ℂ))
    (hψ : ∀ v, InfinitePlace.mk ((ψ v).comp (algebraMap K (unramifiedOutside K S))) = v) :
    ∏ v : InfinitePlace K,
        (Nat.card {m : M // ∀ σ ∈ decompGroup K S (ψ v), σ • m = m} : ℝ) /
          v (Nat.card M : K) ^ v.mult =
      ((Nat.card M : ℝ)⁻¹) ^ InfinitePlace.nrComplexPlaces K := by
  have hfac : ∀ v : InfinitePlace K,
      (Nat.card {m : M // ∀ σ ∈ decompGroup K S (ψ v), σ • m = m} : ℝ) /
        v (Nat.card M : K) ^ v.mult = (Nat.card M : ℝ)⁻¹ := by
    intro v
    have hv : v.IsComplex := hK.isComplex v
    have hbot := decompGroup_eq_bot_of_isComplex K S v hv (ψ v) (hψ v)
    have hcard : Nat.card {m : M // ∀ σ ∈ decompGroup K S (ψ v), σ • m = m} = Nat.card M := by
      apply Nat.card_congr
      refine Equiv.subtypeUnivEquiv fun m σ hσ => ?_
      rw [hbot, Subgroup.mem_bot] at hσ
      rw [hσ, one_smul]
    have hval : v (Nat.card M : K) = (Nat.card M : ℝ) := by
      rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]
    have hpos : (Nat.card M : ℝ) ≠ 0 := by
      have := Nat.card_pos (α := M)
      positivity
    rw [hcard, hval, InfinitePlace.mult_isComplex ⟨v, hv⟩, pow_two, div_mul_cancel_left₀ hpos]
  rw [Finset.prod_congr rfl fun v _ => hfac v, Finset.prod_const, Finset.card_univ,
    InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, nrRealPlaces_eq_zero_iff.mpr hK,
    zero_add]

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

/-- **Adapter: the original `MilneADT_I_5_1_totallyComplex` from the narrowed printed Theorem 5.1
and the existing leaf `MilneGlobalFiniteness` (Corollary 4.15).** E17's argument: for totally
complex `K`, `G_v = 1`, `[H⁰(G_v, M)] = [M]` and `|[M]|_v = [M]²`; the product is `[M]^{-r₂}`;
taking `log₂` gives `h⁰ − h¹ + h² = −r₂·dim M`, and `contCohomologyLinearEquiv` passes to
`continuousCohomology`. -/
theorem milneADT_I_5_1_totallyComplex_of_tc
    (hF : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneGlobalFiniteness)
    (h : MilneADT_I_5_1_tc) : MilneADT_I_5_1_totallyComplex := by
  intro K _ _ hK S hS hS2 M hfin hdisc hcont
  have := compactSpace_galoisGroupS K S
  have : ContinuousSMul (GaloisGroupS K S) M.V := ⟨hcont⟩
  obtain ⟨ψ, hψ⟩ := exists_embeddings_above K S
  have hχ := h K hK S hS hS2 M.V hfin ψ hψ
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

/-! ### Satisfiability at `ℚ(i)`, `S = {(1+i)}`, `M = 𝔽₂` -/

/-- **The hypotheses of the narrowed leaf hold at `ℚ(i)`, `S = {𝔭₂}`, `M = 𝔽₂`**: `ℚ(i)` is
totally complex, and E17's `hyps_QI` gives the remaining hypotheses. -/
theorem hyps_QI_tc :
    IsTotallyComplex QI ∧ S2.Finite ∧
      (∀ v : HeightOneSpectrum (𝓞 QI), (2 : 𝓞 QI) ∈ v.asIdeal → v ∈ S2) ∧
      Finite (trivialRepS (GaloisGroupS QI S2) (ZMod 2)) ∧
      DiscreteTopology (trivialRepS (GaloisGroupS QI S2) (ZMod 2)) ∧
      Continuous (fun x : GaloisGroupS QI S2 × trivialRepS (GaloisGroupS QI S2) (ZMod 2) =>
        (trivialRepS (GaloisGroupS QI S2) (ZMod 2)).ρ x.1 x.2) ∧
      ∃ ψ : InfinitePlace QI → (unramifiedOutside QI S2 →+* ℂ),
        ∀ v, InfinitePlace.mk ((ψ v).comp (algebraMap QI (unramifiedOutside QI S2))) = v :=
  ⟨isTotallyComplex_QI, hyps_QI⟩

/-- **The consequence of the narrowed leaf at `ℚ(i)`, `S = {𝔭₂}`, `M = 𝔽₂`: `h¹ = h² + 2`.** -/
theorem h1_eq_h2_add_two_QI_tc
    (hF : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneGlobalFiniteness)
    (h : MilneADT_I_5_1_tc) :
    Module.finrank (ZMod 2)
        (continuousCohomology 1 (trivialRepS (GaloisGroupS QI S2) (ZMod 2))) =
      Module.finrank (ZMod 2)
        (continuousCohomology 2 (trivialRepS (GaloisGroupS QI S2) (ZMod 2))) + 2 := by
  obtain ⟨-, hS, hS2, hfin, hdisc, hcont, -⟩ := hyps_QI_tc
  obtain ⟨-, -, -, he⟩ := milneADT_I_5_1_totallyComplex_of_tc hF h QI isTotallyComplex_QI
    S2 hS hS2 (trivialRepS (GaloisGroupS QI S2) (ZMod 2)) hfin hdisc hcont
  rw [finrank_H0_trivialRepS, nrComplexPlaces_QI] at he
  have h1 : Module.finrank (ZMod 2) (trivialRepS (GaloisGroupS QI S2) (ZMod 2)) = 1 :=
    Module.finrank_self (ZMod 2)
  rw [h1] at he
  omega

end ZInQ.Contrib.OneProof.Ms7E20
