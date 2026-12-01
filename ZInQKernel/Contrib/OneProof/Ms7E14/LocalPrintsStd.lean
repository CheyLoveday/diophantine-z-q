import ZInQKernel.Contrib.OneProof.Ms7E14.CochainComparison
import ZInQKernel.Contrib.OneProof.RC.Limits.LocalPrints

/-!
# Milne ADT I.2.8 and I.2.3 in the standard continuous cochains

The local prints `MilneADT_I_2_8` and `MilneADT_I_2_3_trivial` are stated with Mathlib's
`continuousCohomology` (homogeneous cochains). Milne, *Arithmetic Duality Theorems*, 2nd ed.,
Ch. I, defines `H^r(G, M)` for a profinite group and a discrete module by the standard continuous
(inhomogeneous) cochains, the repository's `contCohomology`. This file restates the two prints in
that complex, so that they are direct instances of Milne's statements, and proves the original
forms from the restated ones through the all-degree comparison
`contCohomologyLinearEquiv` (`CochainComparison.lean`).

* `MilneADT_I_2_8_std`: Milne ADT I, §2, p. 31 (the finiteness sentence before Theorem 2.8, read
  with the vanishing bound `r ≥ 3`: the printed `r ≥ 2` is a misprint, since `H²` enters `χ` and
  `H²(G, M) ≅ H⁰(G, M^D)^*` is in general nonzero by Corollary 2.3, p. 28), and Theorem 2.8,
  evaluated for finite `𝔽₂`-modules over a finite extension `F` of `ℚ_p`:
  `χ(G, M) = (R : mR)^{-1}` with `m = 2^{dim M}`.
* `MilneADT_I_2_3_trivial_std`: Milne ADT I, Corollary 2.3 (p. 28) for a finite trivial
  `𝔽₂`-module `V`: `H²(G, V) ≅ H⁰(G, V^D)^*` with `V^D = Hom(V, μ₂)` trivial of dimension
  `dim V` (as `μ₂ ⊂ F`).
* `milneADT_I_2_8_of_std`, `milneADT_I_2_3_trivial_of_std`: the adapters to the original leaves.

All declarations other than the two `Prop` definitions are proved.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E14

open CategoryTheory ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.Limits

/-- The absolute Galois group of a field of characteristic zero is compact (Krull topology). -/
theorem compactSpace_absoluteGaloisGroup (F : Type) [Field F] [CharZero F] :
    CompactSpace (Field.absoluteGaloisGroup F) :=
  inferInstanceAs (CompactSpace (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))

/-- A finite extension of `ℚ_p` has characteristic zero. -/
theorem charZero_of_padic (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra ℚ_[p] F] :
    CharZero F :=
  charZero_of_injective_algebraMap (algebraMap ℚ_[p] F).injective

/-- **Milne ADT I §2, p. 31 (finiteness and vanishing for `r ≥ 3`) and Theorem 2.8, in the
standard continuous cochains**, for finite discrete `𝔽₂`-modules over a finite extension `F` of
`ℚ_p`: the groups `H^r(G_F, M)` are finite, zero for `r > 2`, and
`h⁰ − h¹ + h² = −[F : ℚ₂]·dim M` if `p = 2`, `0` otherwise (`χ = (R : mR)^{-1}`, `m = 2^{dim M}`).
Here `H^r = contCohomology`, the cohomology of continuous inhomogeneous cochains, Milne's
definition. -/
def MilneADT_I_2_8_std : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F]
    (M : Type) [AddCommGroup M] [Module (ZMod 2) M]
    [DistribMulAction (Field.absoluteGaloisGroup F) M]
    [SMulCommClass (Field.absoluteGaloisGroup F) (ZMod 2) M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [DiscreteTopology M]
    [ContinuousSMul (Field.absoluteGaloisGroup F) M],
    Finite M →
    (∀ n, Module.Finite (ZMod 2) (contCohomology (ZMod 2) (Field.absoluteGaloisGroup F) M n)) ∧
    (∀ n, 2 < n →
      Subsingleton (contCohomology (ZMod 2) (Field.absoluteGaloisGroup F) M n)) ∧
    ((Module.finrank (ZMod 2) (contCohomology (ZMod 2) (Field.absoluteGaloisGroup F) M 0) : ℤ) -
        Module.finrank (ZMod 2) (contCohomology (ZMod 2) (Field.absoluteGaloisGroup F) M 1) +
        Module.finrank (ZMod 2) (contCohomology (ZMod 2) (Field.absoluteGaloisGroup F) M 2) =
      -(if p = 2 then (Module.finrank ℚ_[p] F : ℤ) * Module.finrank (ZMod 2) M else 0))

/-- **Milne ADT I, Corollary 2.3 (p. 28), in the standard continuous cochains**, for a finite
discrete `𝔽₂`-module `V` with trivial action of `G_F`, `F` finite over `ℚ_p`:
`dim H²(G_F, V) = dim V`. -/
def MilneADT_I_2_3_trivial_std : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F]
    (V : Type) [AddCommGroup V] [Module (ZMod 2) V]
    [DistribMulAction (Field.absoluteGaloisGroup F) V]
    [SMulCommClass (Field.absoluteGaloisGroup F) (ZMod 2) V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [DiscreteTopology V]
    [ContinuousSMul (Field.absoluteGaloisGroup F) V],
    Finite V → (∀ (g : Field.absoluteGaloisGroup F) (v : V), g • v = v) →
    Module.finrank (ZMod 2) (contCohomology (ZMod 2) (Field.absoluteGaloisGroup F) V 2) =
      Module.finrank (ZMod 2) V

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

/-- **Adapter: the original `MilneADT_I_2_8` from the standard-cochain form.** -/
theorem milneADT_I_2_8_of_std (h : MilneADT_I_2_8_std) : MilneADT_I_2_8 := by
  intro p _ F _ _ _ M hfin hdisc hcont
  have := charZero_of_padic p F
  have := compactSpace_absoluteGaloisGroup F
  have : ContinuousSMul (Field.absoluteGaloisGroup F) M.V := ⟨hcont⟩
  obtain ⟨h1, h2, h3⟩ := h p F M.V hfin
  let e := fun n => contCohomologyLinearEquiv M n
  refine ⟨fun n => Module.Finite.equiv (e n), fun n hn => ?_, ?_⟩
  · have := h2 n hn
    exact (e n).symm.toEquiv.subsingleton
  · rw [← (e 0).finrank_eq, ← (e 1).finrank_eq, ← (e 2).finrank_eq]
    exact h3

/-- **Adapter: the original `MilneADT_I_2_3_trivial` from the standard-cochain form.** -/
theorem milneADT_I_2_3_trivial_of_std (h : MilneADT_I_2_3_trivial_std) :
    MilneADT_I_2_3_trivial := by
  intro p _ F _ _ _ V _ _ _ _ _ hfin hdisc
  have := charZero_of_padic p F
  have := compactSpace_absoluteGaloisGroup F
  have : DiscreteTopology (trivialGaloisRep F V).V := hdisc
  let : DistribMulAction (Field.absoluteGaloisGroup F) (trivialGaloisRep F V).V :=
    TopRep.distribMulAction (trivialGaloisRep F V)
  have : SMulCommClass (Field.absoluteGaloisGroup F) (ZMod 2) (trivialGaloisRep F V).V :=
    TopRep.smulCommClass (trivialGaloisRep F V)
  have : ContinuousSMul (Field.absoluteGaloisGroup F) (trivialGaloisRep F V).V :=
    ⟨continuous_trivialGaloisRep_action F V⟩
  rw [← (contCohomologyLinearEquiv (trivialGaloisRep F V) 2).finrank_eq]
  exact h p F (trivialGaloisRep F V).V hfin (fun _ _ => rfl)

/-- **Converse adapter: the standard-cochain form from the original `MilneADT_I_2_8`**, through
`TauCeti.ofDiscreteModule`. With `milneADT_I_2_8_of_std`, the two leaves are equivalent: the
restatement is not stronger than the original. -/
theorem milneADT_I_2_8_std_of_orig (h : MilneADT_I_2_8) : MilneADT_I_2_8_std := by
  intro p _ F _ _ _ M _ _ _ _ _ _ _ _ hfin
  have := charZero_of_padic p F
  have := compactSpace_absoluteGaloisGroup F
  have : ContinuousSMul (ZMod 2) M := ⟨continuous_of_discreteTopology⟩
  let X := TauCeti.ofDiscreteModule (ZMod 2) (Field.absoluteGaloisGroup F) M
  have hcont : Continuous (fun x : Field.absoluteGaloisGroup F × X.V => X.ρ x.1 x.2) :=
    continuous_smul (M := Field.absoluteGaloisGroup F) (X := M)
  obtain ⟨h1, h2, h3⟩ := h p F X hfin inferInstance hcont
  have : ContinuousSMul (Field.absoluteGaloisGroup F) X.V := ⟨hcont⟩
  let e := fun n => (contCohomologyLinearEquiv X n).symm
  refine ⟨fun n => Module.Finite.equiv (e n), fun n hn => ?_, ?_⟩
  · have := h2 n hn
    exact (e n).symm.toEquiv.subsingleton
  · rw [(e 0).finrank_eq, (e 1).finrank_eq, (e 2).finrank_eq] at h3
    exact h3

/-- **Converse adapter for Corollary 2.3**: the standard-cochain form from the original
`MilneADT_I_2_3_trivial`. -/
theorem milneADT_I_2_3_trivial_std_of_orig (h : MilneADT_I_2_3_trivial) :
    MilneADT_I_2_3_trivial_std := by
  intro p _ F _ _ _ V _ _ instA _ _ _ _ _ hfin htriv
  have : ContinuousSMul (ZMod 2) V := ⟨continuous_of_discreteTopology⟩
  have heq : instA = TopRep.distribMulAction (trivialGaloisRep F V) := by
    apply DistribMulAction.ext
    funext g v
    exact htriv g v
  subst heq
  have := charZero_of_padic p F
  have := compactSpace_absoluteGaloisGroup F
  have e0 := h p F V hfin inferInstance
  have : DiscreteTopology (trivialGaloisRep F V).V := inferInstanceAs (DiscreteTopology V)
  let : DistribMulAction (Field.absoluteGaloisGroup F) (trivialGaloisRep F V).V :=
    TopRep.distribMulAction (trivialGaloisRep F V)
  have : SMulCommClass (Field.absoluteGaloisGroup F) (ZMod 2) (trivialGaloisRep F V).V :=
    TopRep.smulCommClass (trivialGaloisRep F V)
  have : ContinuousSMul (Field.absoluteGaloisGroup F) (trivialGaloisRep F V).V :=
    ⟨continuous_trivialGaloisRep_action F V⟩
  rw [← (contCohomologyLinearEquiv (trivialGaloisRep F V) 2).finrank_eq] at e0
  exact e0

end ZInQ.Contrib.OneProof.Ms7E14
