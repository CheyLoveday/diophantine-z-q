import ZInQKernel.Contrib.OneProof.Ms76Final.All

/-!
# Edition MS7.6: the hypotheses of Waldspurger's Théorème 5 are met at `E_ℓ`

The theorem of edition MS7.6 takes an automorphic side `𝒜 : Ms7E21.AutomorphicGL2`, Waldspurger's
Théorème 5 `h5 : 𝒜.WaldspurgerThm5` and the representation of a newform `hπ : 𝒜.PiOfNewform`.
The print `h5` is a statement about the representations `π` with trivial central character, of
archimedean type `π[2]` and with `ε(π, 1/2) = 1`. This file shows that for every `𝒜` satisfying
`hπ` such representations exist, uniformly over every admissible `ℓ`: `π` is the representation of
the newform of `E_ℓ` (root number `+1`) or of the newform of a quadratic twist `E_ℓ^{(d)}` by a
negative fundamental discriminant `d ≡ 1 (mod 8)` split at every prime of the level of `E_ℓ` and
at any prescribed finite set of primes (root number `-1`, so that `E_ℓ^{(d)}` has root number
`(-1) χ_d(-N) = +1`).

Inputs: `ModularNewform`, `HasseConvergence` (proved in the tree), and the proved rows
`Ms7Mx.E26.AutomorphicGL2Curve.epsHalf_mul_newformSign_curve` (`ε(π_f, 1/2) w(f) = 1`),
`Ms7E19.liTwistNewformSign_proved` (the twisted newform and its sign),
`Ms7E19.exists_splitting_character`, `Ms7E19.kroneckerNegOne_mul_kronecker_eq_neg_one`,
`PrintsAnalytic.rootNumber_eq_one_or_neg_one`.

* `epsW_eq_one_of_newformSign`: `epsW π (1/2) = 1` at the representation of a curve's newform of
  sign `+1`;
* `h5_nonvacuous_newform`: the strong form, naming the newform `f` of `E_ℓ`, the twist
  discriminant `D` (`D = 1` or a negative fundamental discriminant), the newform `g` of
  `E_ℓ^{(D)}` at level `D² N`, and its representation;
* `h5_nonvacuous`: the short form;
* `h5_applies`: with `h5`, its conclusion at that representation.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms76Sat

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Ms7E21 (AutomorphicGL2)
open ZInQ.Contrib.OneProof.Ms7Mx.E26.AutomorphicGL2Curve (epsHalf_mul_newformSign_curve)

/-- **`ε(π, 1/2) = 1` at the representation of a newform of sign `+1`** (PROVED): for the newform
`g` of an elliptic curve with `w(g) = 1` and `π` its representation, `epsW π (1/2) = 1`, from R2
`ε(π_g, 1/2) w(g) = 1`. -/
theorem epsW_eq_one_of_newformSign {𝒜 : AutomorphicGL2} (hH : PrintsAnalytic.HasseConvergence)
    {A : WeierstrassCurve ℚ} (hA : A.IsElliptic) {M : ℕ} [NeZero M]
    {g : HeckeRing.GL2.Newform M 2} (hg : PrintsAnalytic.IsNewformOf A g)
    (hs : PrintsAnalytic.newformSign g hg.1 = 1) {π : 𝒜.Rep} (hπ : 𝒜.NewformRep g π) :
    𝒜.epsW π (1 / 2) = 1 := by
  have h := epsHalf_mul_newformSign_curve hH hA hg hπ
  rw [hs, mul_one] at h
  rw [AutomorphicGL2.epsW_half]
  exact h

/-- **The hypotheses of Théorème 5 are met at `E_ℓ`, strong form** (PROVED). For every
admissible `ℓ` and every finite set `S` of primes, with `f` the newform of `E_ℓ` at level `N`,
there is `D` with either `D = 1` and `E_ℓ` of root number `+1`, or `E_ℓ` of root number `-1` and
`D` a negative fundamental discriminant, `D ≡ 1 (mod 8)`, split at every prime of `S` and of `N`;
in both cases `E_ℓ^{(D)}` has root number `+1` and a newform `g` of level `D² N` and sign `+1`
whose representation `π` has trivial central character, type `π[2]` and `epsW π (1/2) = 1`. -/
theorem h5_nonvacuous_newform (𝒜 : AutomorphicGL2) (hπ : 𝒜.PiOfNewform)
    (hM : PrintsAnalytic.ModularNewform) (hH : PrintsAnalytic.HasseConvergence)
    {ℓ : ℕ} (hadm : Adm ℓ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∃ (N : ℕ) (_ : NeZero N) (f : HeckeRing.GL2.Newform N 2),
      PrintsAnalytic.IsNewformOf (Ecurve ℓ) f ∧
      ∃ D : ℤ,
        ((D = 1 ∧ RootNumber (Ecurve ℓ) 1) ∨
          (RootNumber (Ecurve ℓ) (-1) ∧ Nonvanishing.IsFundamentalDiscriminant D ∧ D < 0 ∧
            D % 8 = 1 ∧ (∀ p ∈ S, Nonvanishing.SplitsIn D p) ∧
            ∀ p : ℕ, p.Prime → p ∣ N → Nonvanishing.SplitsIn D p)) ∧
        RootNumber (qtwist (Ecurve ℓ) D) 1 ∧
        ∃ (M : ℕ) (_ : NeZero M) (g : HeckeRing.GL2.Newform M 2)
          (hg : PrintsAnalytic.IsNewformOf (qtwist (Ecurve ℓ) D) g),
          M = D.natAbs ^ 2 * N ∧ PrintsAnalytic.newformSign g hg.1 = 1 ∧
          ∃ π : 𝒜.Rep, 𝒜.NewformRep g π ∧ 𝒜.CentralTrivial π ∧ 𝒜.ArchType π 2 ∧
            𝒜.epsW π (1 / 2) = 1 := by
  have hE : (Ecurve ℓ).IsElliptic := Wiring.isElliptic_Ecurve hadm.1
  obtain ⟨N, hN, f, hf⟩ := hM _ hE
  obtain ⟨w, hwf, hwN⟩ := PrintsAnalytic.rootNumberAt_of_isNewformOf hH hf
  have hwR : RootNumber (Ecurve ℓ) w :=
    PrintsAnalytic.rootNumber_iff_exists_rootNumberAt.mpr ⟨N, hwN⟩
  refine ⟨N, hN, f, hf, ?_⟩
  rcases PrintsAnalytic.rootNumber_eq_one_or_neg_one hM hE hwR with rfl | rfl
  · -- root number `+1`: the newform of `E_ℓ` itself
    have hq : qtwist (Ecurve ℓ) ((1 : ℤ) : ℚ) = Ecurve ℓ := by
      rw [Int.cast_one]
      exact qtwist_one_curve (ℓ : ℚ)
    obtain ⟨π, hπf⟩ := hπ N f hf.1
    have hs : PrintsAnalytic.newformSign f hf.1 = 1 := by
      rw [← hwf]
      norm_num
    have hf' : PrintsAnalytic.IsNewformOf (qtwist (Ecurve ℓ) ((1 : ℤ) : ℚ)) f := by
      rw [hq]
      exact hf
    have hR' : RootNumber (qtwist (Ecurve ℓ) ((1 : ℤ) : ℚ)) 1 := by
      rw [hq]
      exact hwR
    exact ⟨1, Or.inl ⟨rfl, hwR⟩, hR', N, hN, f, hf', by simp, hs, π, hπf, hπf.central,
      hπf.arch, epsW_eq_one_of_newformSign hH hE hf hs hπf⟩
  · -- root number `-1`: the newform of the twist by a negative splitting discriminant
    have hN0 : N ≠ 0 := NeZero.ne N
    have hT : ∀ p ∈ S ∪ N.primeFactors, p.Prime := by
      intro p hp
      rcases Finset.mem_union.mp hp with hp | hp
      · exact hS p hp
      · exact Nat.prime_of_mem_primeFactors hp
    obtain ⟨d, hd0, hd8, hdsf, hdsplit⟩ :=
      Ms7E19.exists_splitting_character (S ∪ N.primeFactors) hT
    have hsplitN : ∀ p : ℕ, p.Prime → p ∣ N → Nonvanishing.SplitsIn d p := fun p hp hpN =>
      hdsplit p (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp, hpN, hN0⟩))
    have hdfund : PrintsAnalytic.IsFundamentalDiscriminant d :=
      ⟨by omega, Or.inl ⟨by omega, hdsf⟩⟩
    have hdN : IsCoprime d (N : ℤ) := PrintsAnalytic.isCoprime_of_forall_kronecker_eq_one
      fun p hp hpN => Ms7E19.kronecker_eq_one_of_splitsIn hp (hsplitN p hp hpN)
    obtain ⟨⟨hM', g, hg⟩, hroot⟩ := Ms7E19.liTwistNewformSign_proved hM hH _ hE
      (PrintsAnalytic.isModular_of_isNewformOf hf) N (-1) hwN d hdfund hdN
    rw [Ms7E19.kroneckerNegOne_mul_kronecker_eq_neg_one hd0 hN0 hsplitN,
      show (-1 : ℤ) * -1 = 1 by norm_num] at hroot
    have hs : PrintsAnalytic.newformSign g hg.1 = 1 := by
      rw [← (PrintsAnalytic.eq_level_and_sign_of_rootNumberAt hg hroot).2]
      norm_num
    have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    have hA' : (qtwist (Ecurve ℓ) d).IsElliptic := PrintsAnalytic.qtwist_isElliptic hdQ
    obtain ⟨π, hπg⟩ := hπ _ g hg.1
    exact ⟨d, Or.inr ⟨hwR, hdfund, hd0, hd8, fun p hp => hdsplit p (Finset.mem_union_left _ hp),
      hsplitN⟩, PrintsAnalytic.rootNumber_iff_exists_rootNumberAt.mpr ⟨_, hroot⟩, _, hM', g, hg,
      rfl, hs, π, hπg, hπg.central, hπg.arch, epsW_eq_one_of_newformSign hH hA' hg hs hπg⟩

/-- **The hypotheses of Théorème 5 are met at `E_ℓ`** (PROVED): for every admissible `ℓ`, some
representation has trivial central character, type `π[2]` and `epsW π (1/2) = 1`. -/
theorem h5_nonvacuous (𝒜 : AutomorphicGL2) (hπ : 𝒜.PiOfNewform)
    (hM : PrintsAnalytic.ModularNewform) (hH : PrintsAnalytic.HasseConvergence)
    {ℓ : ℕ} (hadm : Adm ℓ) :
    ∃ π : 𝒜.Rep, 𝒜.CentralTrivial π ∧ 𝒜.ArchType π 2 ∧ 𝒜.epsW π (1 / 2) = 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, π, _, hc, ha, he⟩ :=
    h5_nonvacuous_newform 𝒜 hπ hM hH hadm ∅ (fun p hp => absurd hp (Finset.notMem_empty p))
  exact ⟨π, hc, ha, he⟩

/-- **Théorème 5 applies at `E_ℓ`** (PROVED): with `h5`, for every admissible `ℓ` and every finite
set `S` of primes, the representation of `h5_nonvacuous_newform` satisfies the hypotheses of `h5`,
hence its conclusion at `S`. -/
theorem h5_applies (𝒜 : AutomorphicGL2) (h5 : 𝒜.WaldspurgerThm5) (hπ : 𝒜.PiOfNewform)
    (hM : PrintsAnalytic.ModularNewform) (hH : PrintsAnalytic.HasseConvergence)
    {ℓ : ℕ} (hadm : Adm ℓ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∃ π : 𝒜.Rep, 𝒜.CentralTrivial π ∧ 𝒜.ArchType π 2 ∧ 𝒜.epsW π (1 / 2) = 1 ∧
      (𝒜.L π (1 / 2) ≠ 0 ∨
        ∃ D : ℤ, Nonvanishing.IsFundamentalDiscriminant D ∧ 0 < D ∧
          (∀ p ∈ S, Nonvanishing.SplitsIn D p) ∧ 𝒜.L (𝒜.twist π D) (1 / 2) ≠ 0) := by
  obtain ⟨π, hc, ha, he⟩ := h5_nonvacuous 𝒜 hπ hM hH hadm
  exact ⟨π, hc, ha, he, h5 π hc ha he S hS⟩

end ZInQ.Contrib.OneProof.Ms76Sat
