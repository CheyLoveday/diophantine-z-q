import ZInQKernel.Contrib.OneProof.Ms7E17.Local.Prints
import ZInQKernel.Contrib.OneProof.Ms7E17.Local.RingChange
import ZInQKernel.Contrib.OneProof.Ms7E14.LocalPrintsStd
import ZInQKernel.Contrib.OneProof.RC.SelmerComplex.TauCetiComparison
import ZInQKernel.Contrib.RC53Assist.ResidualBounds.StageBounds
import ZInQKernel.Contrib.RC53Assist.CalibrationShape.CalibrationDischarge
import ZInQKernel.Contrib.CloudB3RC53.RankCounts.LocalCounts

/-!
# Rows `MilneADT_I_2_3_trivial` and `MilneLocalDimensionTwo` from Milne's printed Corollary I.2.3

* `cohomology_subsingleton_of_three_le` (PROVED from `MilneADT_I_2_3_printed`): for a finite
  extension `F` of `ℚ_p` and a finite discrete `G_F`-module `M`, `H^r(G_F, M) = 0` for `r ≥ 3`.
  Apply Corollary 2.3 at `r ≥ 3` to `M^D`: `H^r(G, M^{DD}) ≅ H^{2−r}(G, M^D)^* = 0`, and
  `M ≅ M^{DD}` (finite biduality, `CDual.bidual`).
* `milneLocalDimensionTwo_residualBounds_of_printed`, `milneLocalDimensionTwo_calibrationShape_of_printed`:
  the two consumed forms, at a completion `K_v` of a number field (a finite extension of `ℚ_p`
  for the prime `p` below `v`), over any coefficient ring.
* `milneADT_I_2_3_trivial_of_printed` (PROVED from `MilneADT_I_2_3_printed`): for a finite
  trivial `𝔽₂`-module `V`, Corollary 2.3 at `r = 0` gives `H⁰(G, V^D) ≅ H²(G, V)^*`; `V^D` is a
  trivial module (`μ₂ ⊂ F`), so `#H²(G, V) = #V^D = #V`.

The recorded locator of `ResidualBounds.MilneLocalDimensionTwo` (Rem. I.1.12) is replaced here by
Corollary I.2.3, which proves it.

All declarations are proved statements or definitions.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E17

open CategoryTheory NumberField IsDedekindDomain ZInQ.Manuscript.RC.SelmerComplex

/-- A finite extension of `ℚ_p` has characteristic zero. -/
theorem charZero_of_padicAlgebra (p : ℕ) [Fact p.Prime] (F : Type) [Field F]
    [Algebra ℚ_[p] F] : CharZero F :=
  charZero_of_injective_algebraMap (algebraMap ℚ_[p] F).injective

/-- **`H^r(G_F, M) = 0` for `r ≥ 3`** (cohomological dimension two), from Milne ADT Corollary
I.2.3 (`r ≥ 3`, applied to `M^D`, with `H^{<0} = 0`) and finite biduality `M ≅ M^{DD}`. -/
theorem cohomology_subsingleton_of_three_le (h23 : MilneADT_I_2_3_printed)
    (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F]
    (M : Type) [AddCommGroup M] [DistribMulAction (Field.absoluteGaloisGroup F) M]
    [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul (Field.absoluteGaloisGroup F) M]
    [Finite M] (r : ℕ) (hr : 3 ≤ r) :
    Subsingleton (contCohomology ℤ (Field.absoluteGaloisGroup F) M r) := by
  have := charZero_of_padicAlgebra p F
  have : Finite (CDual F M) := CDual.finite
  have := CDual.continuousSMul (F := F) (M := M)
  have := CDual.continuousSMul (F := F) (M := CDual F M)
  obtain ⟨h1, -⟩ := h23 p F (CDual F M)
  obtain ⟨e⟩ := h1 r (by omega)
  have : Subsingleton (Hz F (CDual F M) (2 - (r : ℤ))) :=
    subsingleton_Hz_neg F (CDual F M) _ (by omega)
  have : Subsingleton (PDual (Hz F (CDual F M) (2 - (r : ℤ)))) :=
    subsingleton_pdual_of_subsingleton _
  have hD : Subsingleton (contCohomology ℤ (Field.absoluteGaloisGroup F)
      (CDual F (CDual F M)) r) := e.toEquiv.subsingleton
  exact (contCohomologyAddEquivOfEquiv (G := Field.absoluteGaloisGroup F)
    (CDual.bidual (F := F) (M := M)) CDual.bidual_smul r).toEquiv.subsingleton

/-- Every height-one prime `v` of `𝓞_K` lies over a rational prime `p`. -/
theorem exists_liesOver_vP (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    ∃ p : Nat.Primes, v.asIdeal.LiesOver (ZInQ.Contrib.CloudB3RC53.RankCounts.vP p).asIdeal := by
  let u : HeightOneSpectrum ℤ :=
    ⟨v.asIdeal.under ℤ, Ideal.IsPrime.under ℤ v.asIdeal, Ideal.under_ne_bot ℤ v.ne_bot⟩
  refine ⟨Rat.HeightOneSpectrum.primesEquiv u, ⟨?_⟩⟩
  change (Rat.HeightOneSpectrum.primesEquiv.symm (Rat.HeightOneSpectrum.primesEquiv u)).asIdeal = _
  rw [Equiv.symm_apply_apply]

/-- The completion `K_v` of a number field, with the `ℚ_p`-algebra structure for the prime `p`
below `v`, is a finite extension of `ℚ_p`. -/
theorem finiteDimensional_adicCompletion (K : Type) [Field K] [NumberField K] (p : Nat.Primes)
    (v : HeightOneSpectrum (𝓞 K))
    [v.asIdeal.LiesOver (ZInQ.Contrib.CloudB3RC53.RankCounts.vP p).asIdeal] :
    letI := ZInQ.Contrib.CloudB3RC53.RankCounts.qpAlg K p v
    FiniteDimensional ℚ_[p] (v.adicCompletion K) := by
  have hP : v.asIdeal ∈ ZInQ.Contrib.CloudB3RC53.RankCounts.primesAbove K p := by
    refine ⟨v.isPrime, ⟨?_⟩⟩
    rw [← ZInQ.Contrib.CloudB3RC53.RankCounts.vP_asIdeal p]
    exact Ideal.LiesOver.over
  exact ZInQ.Contrib.CloudB3RC53.RankCounts.qp_finiteDimensional K p v.asIdeal hP

/-- **Row `ResidualBounds.MilneLocalDimensionTwo` from Milne ADT Corollary I.2.3** (with finite
biduality): `H^n(G_{K_v}, M) = 0` for `n > 2`, any coefficient ring `R`. -/
theorem milneLocalDimensionTwo_residualBounds_of_printed (h23 : MilneADT_I_2_3_printed) :
    ZInQ.Contrib.RC53Assist.ResidualBounds.MilneLocalDimensionTwo := by
  intro K _ _ v R _ M _ _ _ _ _ _ _ hfin n hn
  obtain ⟨p, hp⟩ := exists_liesOver_vP K v
  let _ := ZInQ.Contrib.CloudB3RC53.RankCounts.qpAlg K p v
  have := finiteDimensional_adicCompletion K p v
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = ((m + 1 : ℕ) : ℤ) := ⟨n.toNat - 1, by omega⟩
  have e₁ := (ZInQ.Contrib.RC53Assist.ResidualBounds.natPositiveHomologyIso
    (contCochains R (Gloc K v) M) m).toLinearEquiv.toAddEquiv
  have e₂ := contCohomologyRingChange R (Gloc K v) M (m + 1)
  have := cohomology_subsingleton_of_three_le h23 p (v.adicCompletion K) M (m + 1) (by omega)
  exact (e₁.trans e₂).toEquiv.subsingleton

/-- **Row `CalibrationShape.MilneLocalDimensionTwo` from Milne ADT Corollary I.2.3** (with finite
biduality): `H^n(G_{K_v}, M) = 0` for `n > 2`, integral coefficients. -/
theorem milneLocalDimensionTwo_calibrationShape_of_printed (h23 : MilneADT_I_2_3_printed) :
    ZInQ.Contrib.RC53Assist.CalibrationShape.MilneLocalDimensionTwo := by
  intro K _ _ v M _ _ _ _ _ hfin n hn
  obtain ⟨p, hp⟩ := exists_liesOver_vP K v
  let _ := ZInQ.Contrib.CloudB3RC53.RankCounts.qpAlg K p v
  have := finiteDimensional_adicCompletion K p v
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = ((m + 1 : ℕ) : ℤ) := ⟨n.toNat - 1, by omega⟩
  have e₁ := (ZInQ.Contrib.RC53Assist.ResidualBounds.natPositiveHomologyIso
    (contCochains ℤ (Gloc K v) M) m).toLinearEquiv.toAddEquiv
  have := cohomology_subsingleton_of_three_le h23 p (v.adicCompletion K) M (m + 1) (by omega)
  exact e₁.toEquiv.subsingleton

/-! ### `MilneADT_I_2_3_trivial` -/

/-- For `V` killed by `2` with trivial action, `G_F` acts trivially on `V^D` (its values are
`±1 ∈ F`). -/
theorem cdual_smul_eq_of_trivial (F : Type) [Field F] (V : Type) [AddCommGroup V]
    [DistribMulAction (Field.absoluteGaloisGroup F) V] (h2 : ∀ v : V, 2 • v = 0)
    (htriv : ∀ (g : Field.absoluteGaloisGroup F) (v : V), g • v = v)
    (σ : Field.absoluteGaloisGroup F) (φ : CDual F V) : σ • φ = φ := by
  ext m
  rw [CDual.smul_apply, htriv σ⁻¹ m]
  set x : AlgebraicClosure F := (CDual.toHom V φ (Multiplicative.ofAdd m) : AlgebraicClosure F)
  have hx : x * x = 1 := by
    have : CDual.toHom V φ (Multiplicative.ofAdd m) * CDual.toHom V φ (Multiplicative.ofAdd m) =
        1 := by
      rw [← map_mul, ← ofAdd_add, ← two_nsmul, h2, ofAdd_zero, map_one]
    simpa [x] using congrArg Units.val this
  rcases mul_self_eq_one_iff.mp hx with h | h <;> rw [h] <;> simp

/-- For a trivial `𝔽₂`-module `V`, `#H⁰(G_F, V^D) = #V`. -/
theorem natCard_H0_cdual_of_trivial (p : ℕ) [Fact p.Prime] (F : Type) [Field F]
    [Algebra ℚ_[p] F] (V : Type) [AddCommGroup V] [DistribMulAction (Field.absoluteGaloisGroup F) V]
    [TopologicalSpace V] [DiscreteTopology V] [ContinuousSMul (Field.absoluteGaloisGroup F) V]
    [Finite V] (h2 : ∀ v : V, 2 • v = 0)
    (htriv : ∀ (g : Field.absoluteGaloisGroup F) (v : V), g • v = v) :
    letI := CDual.continuousSMul (F := F) (M := V)
    Nat.card (contCohomology ℤ (Field.absoluteGaloisGroup F) (CDual F V) 0) = Nat.card V := by
  have := charZero_of_padicAlgebra p F
  let _ := CDual.continuousSMul (F := F) (M := V)
  rw [Nat.card_congr (contH0AddEquiv ℤ (Field.absoluteGaloisGroup F) (CDual F V)).toEquiv]
  have htop : TauCeti.ContCohomology.H0 (Field.absoluteGaloisGroup F) (CDual F V) = ⊤ := by
    ext φ
    simp only [AddSubgroup.mem_top, iff_true]
    exact fun σ => cdual_smul_eq_of_trivial F V h2 htriv σ φ
  rw [htop, Nat.card_congr AddSubgroup.topEquiv.toEquiv, CDual.natCard]

/-- **Milne ADT Corollary I.2.3 at `r = 0`, in the standard cochains, for a finite trivial
`𝔽₂`-module** (E14's `MilneADT_I_2_3_trivial_std`), PROVED from the printed corollary. -/
theorem milneADT_I_2_3_trivial_std_of_printed (h23 : MilneADT_I_2_3_printed) :
    Ms7E14.MilneADT_I_2_3_trivial_std := by
  intro p _ F _ _ _ V _ _ _ _ _ _ _ _ hfin htriv
  have := charZero_of_padicAlgebra p F
  have h2 : ∀ v : V, 2 • v = 0 := fun v => by
    rw [← Nat.cast_smul_eq_nsmul (ZMod 2) 2 v, ZMod.natCast_self, zero_smul]
  let _ := CDual.continuousSMul (F := F) (M := V)
  obtain ⟨-, ⟨e₀⟩⟩ := h23 p F V
  -- `#H⁰(G, V^D) = #V`, and `H⁰(G, V^D) ≅ H²(G, V)^*`
  have hH0 := natCard_H0_cdual_of_trivial p F V h2 htriv
  have : Finite (CDual F V) := CDual.finite
  let H := contCohomology ℤ (Field.absoluteGaloisGroup F) V 2
  let eZ := contCohomologyRingChange (ZMod 2) (Field.absoluteGaloisGroup F) V 2
  have hH2 : ∀ x : H, 2 • x = 0 := fun x => by
    rw [← eZ.apply_symm_apply x, ← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod 2) 2 (eZ.symm x),
      ZMod.natCast_self, zero_smul, map_zero]
  have hfinH0 : Finite (contCohomology ℤ (Field.absoluteGaloisGroup F) (CDual F V) 0) :=
    Nat.finite_of_card_ne_zero (by rw [hH0]; exact Nat.card_pos.ne')
  have : Finite (Hz F (CDual F V) 0) := hfinH0
  have : Finite (PDual H) := Finite.of_equiv _ e₀.toEquiv
  obtain ⟨hfinH, hcard⟩ := finite_and_natCard_pdual_of_two_torsion H hH2
  have hcardH : Nat.card H = Nat.card V := by
    have h1 : Nat.card (PDual H) = Nat.card (Hz F (CDual F V) 0) :=
      (Nat.card_congr e₀.toEquiv).symm
    rw [← hcard, h1]
    exact hH0
  -- pass to `𝔽₂`-dimensions
  have : Finite (contCohomology (ZMod 2) (Field.absoluteGaloisGroup F) V 2) :=
    Finite.of_equiv _ eZ.toEquiv.symm
  have : Fintype (contCohomology (ZMod 2) (Field.absoluteGaloisGroup F) V 2) := Fintype.ofFinite _
  have : Fintype V := Fintype.ofFinite V
  have hc := Module.card_eq_pow_finrank (K := ZMod 2)
    (V := contCohomology (ZMod 2) (Field.absoluteGaloisGroup F) V 2)
  have hv := Module.card_eq_pow_finrank (K := ZMod 2) (V := V)
  have heq : Fintype.card (contCohomology (ZMod 2) (Field.absoluteGaloisGroup F) V 2) =
      Fintype.card V := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_congr eZ.toEquiv]
    exact hcardH
  rw [hc, hv, ZMod.card] at heq
  exact Nat.pow_right_injective le_rfl heq

/-- **Row `MilneADT_I_2_3_trivial` from Milne ADT Corollary I.2.3** (printed form), through
E14's standard-cochain comparison. -/
theorem milneADT_I_2_3_trivial_of_printed (h23 : MilneADT_I_2_3_printed) :
    ZInQ.Manuscript.RC.Limits.MilneADT_I_2_3_trivial :=
  Ms7E14.milneADT_I_2_3_trivial_of_std (milneADT_I_2_3_trivial_std_of_printed h23)

end ZInQ.Contrib.OneProof.Ms7E17
