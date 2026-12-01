import ZInQKernel.Contrib.OneProof.Ms7E21.Adapter
import ZInQKernel.Contrib.TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Eigenvector
import ZInQKernel.Contrib.TauCeti.NumberTheory.ModularForms.HeckeSlash.BadPrime.Eigenvector
import ZInQKernel.Contrib.TauCeti.NumberTheory.ModularForms.HeckeSlash.Operators

/-!
# The weight-`2` dictionary for Waldspurger's theorem, as isolated named statements

Waldspurger's Théorème 5 (Compositio Math. 54 (1985), p. 236) is a statement about cuspidal
automorphic representations of `GL₂(𝐀_ℚ)`. The tree has no vocabulary for these, so the
automorphic side is an abstract interface `AutomorphicGL2`: a type of representations with the
operations the print uses (twist by `χ_D ∘ det`, central character, archimedean type, the complete
`L`-function, the local `L`-factors at the primes, the global `ε`-factor of Jacquet–Langlands). The
dictionary is written against J. Nekovář, *Selmer complexes*, Astérisque 310 (2006), §12.3
(pp. 427–436), Jacquet–Langlands, and W.-C. W. Li, Math. Ann. 212 (1975), at `F = ℚ`, `k = 2`.

* `WaldspurgerThm5` (PRINT): Théorème 5 for `π_∞ ≃ π[2]`, with Waldspurger's `ε` read as
  `epsW π s = ε(π, 1 - s)` (so `epsW π (1/2)` is his `ε(π, 1/2)`, p. 224), `V = S ∪ {∞}`; the
  characters are `χ = 1` or `χ = χ_D` with `D` a fundamental discriminant, `χ_∞ = 1` is `D > 0`
  and `χ_p = 1` is `SplitsIn D p`.
* `PiOfNewform` (R1b): a newform `f` of level `N`, weight `2`, trivial character has a
  representation `π` with `NewformRep f π`. Its rows concern this one `π` and its twists
  `π ⊗ χ_D` for fundamental `D > 0` prime to `N`: `central`, `arch`, `localMatch` ((12.3.8.1)),
  `localTwist` (Jacquet–Langlands §3), `twistCentral` (`χ_D² = 1`), and `rows`, `twistRows D`
  (`RepRows`: `entire`, `fe`, `epsCont`, `localPoly`, `euler`, `regular`).
* `IsLiNewform`: Li's hypotheses on a cusp form, in the tree's Hecke vocabulary (trivial
  character, in the new subspace, normalized, eigen for `T_p` at `p ∤ N` and for `U_p` at
  `p ∣ N` with eigenvalue its `p`-th coefficient). `isLiNewform_of_newform` (PROVED): every tree
  newform of weight `2` with trivial character satisfies it.
* `liHecke_dictionary` (PROVED, the Hecke dictionary T2): at weight `2` and trivial character, the
  tree's `T_p` (`p ∤ N`) and `U_p` (`p ∣ N`) eigen-relations are equivalent to Li's coefficient
  formulas (Math. Ann. 212 (1975), p. 287): `a(pn) + p a(n/p) = λ a(n)` and `a(pn) = λ a(n)`.
* `liEulerProduct` (PROVED; Li Theorem 3 (i)): the Euler product of an `IsLiNewform`, from the
  Hecke recurrences, multiplicativity, and Mathlib's Euler product.
* `AtkinLehnerLi` (PRINT, Li Theorem 3 (iii)), stated for `IsLiNewform`.

PROVED from these:

* `classical_split`, `newform_euler_split`, `twist_euler_split`: multipliability of the classical
  Euler products on `Re s > 2` (from `HasseConvergence`) and their split at the bad primes; the
  twisted product is derived from the untwisted one applied to the newform of the twisted curve
  (`liTwistNewformSign_proved`).
* `partialMatch_of_rows`, `twist_localMatch`: the partial matches, by multiplying local identities.
* `epsHalf_mul_eq_one` (the `ε(1/2)` bridge), `epsHalf_mul_newformSign` (R2),
  `epsHalf_twist_mul` (twisted R2), `centralNonzero_of_partialMatch` (R4b at the centre),
  `waldspurgerW_of_dictionary`, `bfhNonvanishingPos_of_dictionary`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Ms7E21

open ZInQ.Manuscript ZInQ.Manuscript.PoleS12 ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.Nonvanishing
  ZInQ.Manuscript.RC.Ms7E19 HeckeRing.GL2 Filter Topology
open scoped ModularForm MatrixGroups

/-- `Γ_ℂ(s) = 2 (2π)^{-s} Γ(s)` (Astérisque 310, 12.3.7). -/
def gammaC (s : ℂ) : ℂ := 2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s

/-- The classical local factor `(1 - a_p p^{-s} + d_p p^{1-2s})⁻¹`. -/
def classicalFactor (a d : ℕ → ℂ) (p : ℕ) (s : ℂ) : ℂ :=
  (1 - a p * (p : ℂ) ^ (-s) + d p * (p : ℂ) ^ (1 - 2 * s))⁻¹

/-- The quadratic coefficient of the local factor of a newform of level `N`: `1` at `p ∤ N`. -/
def levelSq (N : ℕ) (p : ℕ) : ℂ := if p ∣ N then 0 else 1

/-- The quadratic coefficient of the local factor of `f ⊗ χ_D`: `χ_D(p)²` at `p ∤ N D`. -/
def twistSq (N : ℕ) (D : ℤ) (p : ℕ) : ℂ :=
  if p ∣ N * D.natAbs then 0 else ((PrintsAnalytic.kronecker D p : ℤ) : ℂ) ^ 2

/-- `∏_{p ∈ B} (1 - a_p p^{-s})`: the inverse classical Euler factors at the bad primes `B`. -/
def badEuler (a : ℕ → ℂ) (B : Finset ℕ) (s : ℂ) : ℂ :=
  ∏ p ∈ B, (1 - a p * (p : ℂ) ^ (-s))

/-- The `n`-th coefficient of the `q`-expansion of a cusp form. -/
def liCoeff {N : ℕ} (F : CuspForm (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ)
    (CongruenceSubgroup.Gamma1 N)) 2) (n : ℕ) : ℂ :=
  (PowerSeries.coeff n) (UpperHalfPlane.qExpansion 1 F)

/-- **Li's newform hypotheses, in the tree's Hecke vocabulary**: `F` lies in the space of trivial
character, in the new subspace, has `a_1 = 1`, and is an eigenform of `T_p` for every prime
`p ∤ N` and of `U_p` for every prime `p ∣ N`, with eigenvalue `a_p`. (The identification of the
tree's `T_p`, `U_p` and new subspace with those of Li, Math. Ann. 212 (1975), §1, is a reading of
the definitions.) -/
def IsLiNewform (N : ℕ) [NeZero N] (F : CuspForm (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ)
    (CongruenceSubgroup.Gamma1 N)) 2) : Prop :=
  F ∈ cuspFormCharSpace 2 (1 : (ZMod N)ˣ →* ℂˣ) ∧ F ∈ TauCeti.cuspFormsNew N 2 ∧
    liCoeff F 1 = 1 ∧
    (∀ (p : ℕ) [NeZero p], p.Prime → ¬ p ∣ N → heckeTCuspNat 2 p F = liCoeff F p • F) ∧
    ∀ (p : ℕ) (hp : p.Prime) (hpN : p ∣ N), heckeUCuspNat 2 p hp hpN F = liCoeff F p • F

/-- **The coefficients of a newform at the primes of its level** (PRINT; Li, Math. Ann. 212
(1975), Theorem 3 (iii), at weight `2` and trivial character): for a prime `p ∣ N`, `a_p = 0` if
`p² ∣ N`, and `a_p² = p^{k-2} = 1` if `p ∥ N`. -/
def AtkinLehnerLi : Prop :=
  ∀ (N : ℕ) [NeZero N] (F : CuspForm (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ)
    (CongruenceSubgroup.Gamma1 N)) 2), IsLiNewform N F → ∀ p : ℕ, p.Prime → p ∣ N →
      (p ^ 2 ∣ N → liCoeff F p = 0) ∧ (¬ p ^ 2 ∣ N → liCoeff F p ^ 2 = 1)

/-- `a_p ∈ {0, ±1}` at `p ∣ N` for a weight-`2` newform of trivial character. -/
def NewformBadCoefficient : Prop :=
  ∀ (N : ℕ) [NeZero N] (f : Newform N 2), f.χ = 1 → ∀ p ∈ N.primeFactors,
    PrintsAnalytic.nfCoeff f p = 0 ∨ PrintsAnalytic.nfCoeff f p = 1 ∨
      PrintsAnalytic.nfCoeff f p = -1

/-- **The automorphic side over `ℚ`**: a type of cuspidal automorphic representations of
`GL₂(𝐀_ℚ)` with the operations the print uses. -/
structure AutomorphicGL2 where
  /-- The cuspidal automorphic representations `π ∈ A₀(GL₂)`. -/
  Rep : Type
  /-- `twist π D` is `π ⊗ (χ_D ∘ det)`. For a fundamental discriminant `D`, `χ_D` is the
  primitive quadratic character of `𝐀^×/ℚ^×` attached to `ℚ(√D)/ℚ` by class field theory, so that
  `(χ_D)_∞ = 1` exactly when `D > 0`, `(χ_D)_p = 1` exactly when `p` splits in `ℚ(√D)`, and
  `χ_{D,p}(ϖ_p) = (D/p)` at `p ∤ D`. Only fundamental discriminants `D` are used (no convention is
  needed for squares or for `D = 0`); the value at other integers is not constrained. -/
  twist : Rep → ℤ → Rep
  /-- `π` has trivial central character. -/
  CentralTrivial : Rep → Prop
  /-- `ArchType π h`: `π_∞ ≃ π[h]`, the discrete series of weight `h` (Jacquet–Langlands §5);
  only `h = 2` is used. -/
  ArchType : Rep → ℕ → Prop
  /-- The complete `L`-function `L(π, s)` of Jacquet–Langlands, the archimedean factor included
  (`L_∞(π_∞, s) = Γ_ℂ(s + (h - 1)/2)` for `π_∞ ≃ π[h]`, Astérisque 310, 12.3.7): the analytic
  continuation of the complete Euler product, in the normalization with centre `s = 1/2`. -/
  L : Rep → ℂ → ℂ
  /-- The local factor `L_p(π_p, s)` at a prime `p` (with Lean's `1/0 = 0` at a pole). -/
  localL : Rep → ℕ → ℂ → ℂ
  /-- The global `ε`-factor `ε(π, s) = ∏_v ε_v(π_v, s, ψ_v)` of Jacquet–Langlands. -/
  eps : Rep → ℂ → ℂ

namespace AutomorphicGL2

variable (𝒜 : AutomorphicGL2)

/-- **Waldspurger's `ε`**: `epsW π s = ε(π, 1 - s)`. Waldspurger's global functional equation
(Compositio Math. 54, p. 234) has the opposite orientation to Astérisque 310, (12.3.12); its value
at `1/2` is his `ε(π, 1/2)`, the product of the local `ε(π_v, 1/2)` (p. 224). -/
def epsW (π : 𝒜.Rep) (s : ℂ) : ℂ := 𝒜.eps π (1 - s)

/-- `∏_{p ∈ B} L_p(π_p, s - 1/2)⁻¹`. -/
def badLocal (π : 𝒜.Rep) (B : Finset ℕ) (s : ℂ) : ℂ :=
  ∏ p ∈ B, (𝒜.localL π p (s - 1 / 2))⁻¹

/-- **The partial match** of `π` with `∑ a_n n^{-s}` away from `B` on `Re s > 2` (derived, not
assumed). -/
def PartialMatch (π : 𝒜.Rep) (a : ℕ → ℂ) (B : Finset ℕ) : Prop :=
  ∀ s : ℂ, 2 < s.re →
    𝒜.L π (s - 1 / 2) * 𝒜.badLocal π B s = gammaC s * badEuler a B s * LSeries a s

/-- **Waldspurger, Théorème 5** (PRINT; Compositio Math. 54 (1985), p. 236, citing the paper's
[W2] théorème 4): "Soient `π ∈ A₀(GL₂)`, `V` un ensemble fini de places de `F`. Supposons `π` de
caractère central trivial, `ε(π, 1/2) = 1`. Alors il existe un caractère quadratique `χ` de
`𝐀^×/F^×` tel que (1) pour toute place `v ∈ V`, `χ_v = 1`, (2) `L(π ⊗ χ, 1/2) ≠ 0`", with the
paper's `ε(π, 1/2)` (`epsW π (1/2)`), for `π_∞ ≃ π[2]` (the standing condition of §IV.7 at
`h = 2`), at `F = ℚ` and `V = S ∪ {∞}`. -/
def WaldspurgerThm5 : Prop :=
  ∀ π : 𝒜.Rep, 𝒜.CentralTrivial π → 𝒜.ArchType π 2 → 𝒜.epsW π (1 / 2) = 1 →
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      𝒜.L π (1 / 2) ≠ 0 ∨
        ∃ D : ℤ, IsFundamentalDiscriminant D ∧ 0 < D ∧ (∀ p ∈ S, SplitsIn D p) ∧
          𝒜.L (𝒜.twist π D) (1 / 2) ≠ 0

/-- **The rows for one selected representation `ρ` with bad primes `B`** (`ρ = π` with `B` the
primes of `N`, or `ρ = π ⊗ χ_D` with `B` the primes of `N D`); each has trivial central
character. -/
structure RepRows (ρ : 𝒜.Rep) (B : Finset ℕ) : Prop where
  /-- `L(ρ, s)` is entire (Jacquet–Langlands, Thm. 11.1). -/
  entire : Differentiable ℂ (𝒜.L ρ)
  /-- The functional equation `L(ρ, s) = ε(ρ, s) L(ρ, 1 - s)` (Astérisque 310, 12.3.12, with
  `ρ̃ ≅ ρ`: Jacquet–Langlands Thm. 2.18 (i) at the finite places, Cor. 5.14 with 5.11 (vi) at
  `∞`). -/
  fe : ∀ s : ℂ, 𝒜.L ρ s = 𝒜.eps ρ s * 𝒜.L ρ (1 - s)
  /-- `ε(ρ, s)` is continuous at the centre. -/
  epsCont : ContinuousAt (𝒜.eps ρ) (1 / 2)
  /-- The local factors are inverse polynomials in `p^{-s}`: `L_p(ρ_p, s)⁻¹ =
  (1 - α p^{-s})(1 - β p^{-s})`, with `α` or `β` zero when the degree is `< 2` (the types of
  Astérisque 310, 12.3.6, with the table of 12.3.7; Jacquet–Langlands, Props. 3.5, 3.6). -/
  localPoly : ∀ p : ℕ, p.Prime →
    ∃ α β : ℂ, ∀ s : ℂ, (𝒜.localL ρ p s)⁻¹ = (1 - α * (p : ℂ) ^ (-s)) * (1 - β * (p : ℂ) ^ (-s))
  /-- The Euler product, on `Re s > 3/2`, split at `B`: the product over `p ∉ B` converges and
  `L(ρ, s) ∏_{p ∈ B} L_p(ρ_p, s)⁻¹ = Γ_ℂ(s + 1/2) ∏_{p ∉ B} L_p(ρ_p, s)` (the definition of
  `L(ρ, s)`, with `L_∞ = Γ_ℂ(s + 1/2)` for the weight-`2` discrete series, Astérisque 310, 12.3.7;
  absolute convergence by Jacquet–Langlands, the bound after Prop. 11.1.1). -/
  euler : ∀ s : ℂ, 3 / 2 < s.re →
    Multipliable (fun p : {p : ℕ // p.Prime ∧ p ∉ B} => 𝒜.localL ρ p s) ∧
      𝒜.L ρ s * ∏ p ∈ B, (𝒜.localL ρ p s)⁻¹ =
        gammaC (s + 1 / 2) * ∏' p : {p : ℕ // p.Prime ∧ p ∉ B}, 𝒜.localL ρ p s
  /-- No bad local factor has a pole at the centre: `L_p(ρ_p, 1/2)⁻¹ ≠ 0` for `p ∈ B`
  (Jacquet–Langlands, Thm. 3.3, pp. 49–50, summary p. 52; Prop. 3.6, p. 54; the supercuspidal
  case, p. 42). -/
  regular : ∀ p ∈ B, (𝒜.localL ρ p (1 / 2))⁻¹ ≠ 0

/-- **The representation of a newform and its fundamental twists**: the rows for one `π`
attached to the newform `f` of level `N`, weight `2`, trivial character. -/
structure NewformRep {N : ℕ} [NeZero N] (f : Newform N 2) (π : 𝒜.Rep) : Prop where
  /-- `π` has trivial central character (Astérisque 310, 12.3.5, central character `φ = 1`). -/
  central : 𝒜.CentralTrivial π
  /-- `π_∞` is the weight-`2` discrete series (Jacquet–Langlands §5; Astérisque 310, 12.3.6.4). -/
  arch : 𝒜.ArchType π 2
  /-- `L_p(π_p, s - 1/2) = L_p(f, s)` at every prime `p ∤ N` (Astérisque 310, (12.3.8.1)). -/
  localMatch : ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ s : ℂ,
    𝒜.localL π p (s - 1 / 2) = classicalFactor (PrintsAnalytic.nfCoeff f) (levelSq N) p s
  /-- **The local twist formula** `π(μ₁, μ₂) ⊗ χ = π(μ₁χ, μ₂χ)` (Jacquet–Langlands §3) on the
  local factors at `p ∤ N D`, where `χ_{D,p}` is unramified with `χ_{D,p}(ϖ) = (D/p)`. -/
  localTwist : ∀ D : ℤ, IsFundamentalDiscriminant D → 0 < D → IsCoprime D (N : ℤ) →
    ∀ p : ℕ, p.Prime → ¬ p ∣ N * D.natAbs → ∀ c d : ℂ,
      (∀ s : ℂ, (𝒜.localL π p s)⁻¹ = 1 - c * (p : ℂ) ^ (-s) + d * (p : ℂ) ^ (-2 * s)) →
        ∀ s : ℂ, (𝒜.localL (𝒜.twist π D) p s)⁻¹ =
          1 - ((PrintsAnalytic.kronecker D p : ℤ) : ℂ) * c * (p : ℂ) ^ (-s) +
            ((PrintsAnalytic.kronecker D p : ℤ) : ℂ) ^ 2 * d * (p : ℂ) ^ (-2 * s)
  /-- `π ⊗ χ_D` has trivial central character `φ χ_D² = 1` (Astérisque 310, 12.3.5). -/
  twistCentral : ∀ D : ℤ, IsFundamentalDiscriminant D → 0 < D → IsCoprime D (N : ℤ) →
    𝒜.CentralTrivial (𝒜.twist π D)
  /-- The rows for `π`, with bad primes those of `N`. -/
  rows : 𝒜.RepRows π N.primeFactors
  /-- The rows for `π ⊗ χ_D`, with bad primes those of `N D`. -/
  twistRows : ∀ D : ℤ, IsFundamentalDiscriminant D → 0 < D → IsCoprime D (N : ℤ) →
    𝒜.RepRows (𝒜.twist π D) (N * D.natAbs).primeFactors

/-- **R1b: the representation of a newform** (Astérisque 310: p. 429, [Sh §2], [Oh2 Prop. 5.1.2];
12.3.5; Casselman, Math. Ann. 201, Thms. 2–4). -/
def PiOfNewform : Prop :=
  ∀ (N : ℕ) [NeZero N] (f : Newform N 2), f.χ = 1 → ∃ π : 𝒜.Rep, 𝒜.NewformRep f π

end AutomorphicGL2

/-! ### The newform transport (PROVED) -/

/-- **Every tree newform of weight `2` with trivial character satisfies Li's hypotheses**
(PROVED): trivial character from `f.χ = 1`, newness from `isNew`, `a_1 = 1` from `isNorm`, and the
`T_p`, `U_p` eigenvalues `a_p` from the tree's Hecke lemmas. -/
theorem isLiNewform_of_newform {N : ℕ} [NeZero N] (f : Newform N 2) (hχ : f.χ = 1) :
    IsLiNewform N f.toCuspForm := by
  refine ⟨?_, f.isNew, f.isNorm, fun p _ hp _ => f.heckeTCuspNat_eq_qExpansion_coeff_smul hp,
    fun p hp hpN => f.heckeUCuspNat_eq_qExpansion_coeff_smul hp hpN⟩
  rw [← hχ]
  exact f.mem_charSpace

/-- **`a_p ∈ {0, ±1}` at `p ∣ N` for a tree newform, from Li's Theorem 3 (iii)** (PROVED). -/
theorem newformBadCoefficient_of_atkinLehnerLi (h : AtkinLehnerLi) : NewformBadCoefficient := by
  intro N _ f hχ p hp
  obtain ⟨hpr, hpN, -⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨h0, h1⟩ := h N f.toCuspForm (isLiNewform_of_newform f hχ) p hpr hpN
  by_cases hsq : p ^ 2 ∣ N
  · exact Or.inl (h0 hsq)
  · have h2 : PrintsAnalytic.nfCoeff f p ^ 2 = 1 := h1 hsq
    have h3 : (PrintsAnalytic.nfCoeff f p - 1) * (PrintsAnalytic.nfCoeff f p + 1) = 0 := by
      linear_combination h2
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact Or.inr (Or.inl (by linear_combination h4))
    · exact Or.inr (Or.inr (by linear_combination h4))

/-! ### The Hecke dictionary (T2) and the Euler product (PROVED) -/

/-- **`T_p` at `p ∤ N` as Li's coefficient formula** (PROVED): for `F` of weight `2` and trivial
character and a prime `p ∤ N`, `T_p F = λ F` iff `a(pn) + p a(n/p) = λ a(n)` for all `n`
(the second term only for `p ∣ n`; Li, Math. Ann. 212 (1975), p. 287). -/
theorem heckeT_eigen_iff_li {N : ℕ} [NeZero N] {p : ℕ} [NeZero p] (hp : p.Prime) (hpN : ¬ p ∣ N)
    {F : CuspForm (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ)
      (CongruenceSubgroup.Gamma1 N)) 2} (hF : F ∈ cuspFormCharSpace 2 (1 : (ZMod N)ˣ →* ℂˣ))
    (c : ℂ) :
    heckeTCuspNat 2 p F = c • F ↔ ∀ n : ℕ,
      liCoeff F (p * n) + (if p ∣ n then (p : ℂ) * liCoeff F (n / p) else 0) = c * liCoeff F n := by
  rw [heckeTCuspNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul hp
    ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpN) hF c]
  refine forall_congr' fun n => ?_
  unfold liCoeff
  split_ifs with h
  · have hχ : (((1 : (ZMod N)ˣ →* ℂˣ) (ZMod.unitOfCoprime p
        ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpN)) : ℂˣ) : ℂ) * (p : ℂ) ^ ((2 : ℤ) - 1) = p := by
      simp
    rw [hχ]
    constructor <;> intro h' <;> linear_combination h'
  · constructor <;> intro h' <;> linear_combination h'

/-- **`U_p` at `p ∣ N` as Li's coefficient formula** (PROVED): `U_p F = λ F` iff
`a(pn) = λ a(n)` for all `n` (Li, Math. Ann. 212 (1975), p. 287). -/
theorem heckeU_eigen_iff_li {N : ℕ} [NeZero N] {p : ℕ} (hp : p.Prime) (hpN : p ∣ N)
    {F : CuspForm (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ)
      (CongruenceSubgroup.Gamma1 N)) 2} (c : ℂ) :
    heckeUCuspNat 2 p hp hpN F = c • F ↔ ∀ n : ℕ, liCoeff F (p * n) = c * liCoeff F n :=
  heckeUCuspNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul 2 hp hpN c

/-- **The Hecke dictionary T2** (PROVED): at weight `2` and trivial character, for a prime `p`,
* at `p ∤ N`: the tree's `T_p` is `f ↦ ∑_b f|(1 b; 0 p) + f|⟨p⟩|(p 0; 0 1)`
  (`coe_heckeTCuspNat_prime`), Li's `T_p` (p. 287), and `T_p F = λ F` is equivalent to
  `a(pn) + p a(n/p) = λ a(n)`;
* at `p ∣ N`: the tree's `T_p` is the upper-triangular sum `U_p` (`heckeTCuspNat_eq_upperTri`),
  and `U_p F = λ F` is equivalent to `a(pn) = λ a(n)`. -/
theorem liHecke_dictionary {N : ℕ} [NeZero N] {p : ℕ} [NeZero p] (hp : p.Prime)
    {F : CuspForm (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ)
      (CongruenceSubgroup.Gamma1 N)) 2} (hF : F ∈ cuspFormCharSpace 2 (1 : (ZMod N)ˣ →* ℂˣ)) :
    (¬ p ∣ N →
      (⇑(heckeTCuspNat 2 p F) =
          heckeSlashUpperTri 2 p ⇑F + SlashAction.map (2 : ℤ) (scaleRep p) ⇑(diamondOpCuspNat 2 p F)) ∧
        ∀ c : ℂ, (heckeTCuspNat 2 p F = c • F ↔ ∀ n : ℕ,
          liCoeff F (p * n) + (if p ∣ n then (p : ℂ) * liCoeff F (n / p) else 0) =
            c * liCoeff F n)) ∧
    ∀ hpN : p ∣ N,
      heckeTCuspNat 2 p = heckeSlashUpperTriCuspFormEnd 2 hpN ∧
        ∀ c : ℂ, (heckeUCuspNat 2 p hp hpN F = c • F ↔
          ∀ n : ℕ, liCoeff F (p * n) = c * liCoeff F n) :=
  ⟨fun hpN => ⟨coe_heckeTCuspNat_prime 2 hp F, fun c => heckeT_eigen_iff_li hp hpN hF c⟩,
    fun hpN => ⟨heckeTCuspNat_eq_upperTri 2 hpN, fun c => heckeU_eigen_iff_li hp hpN c⟩⟩

section HeckeRecurrence

variable {a : ℕ → ℂ} {N : ℕ}

/-- Hecke recurrences at a prime power, `p ∤ N`. -/
theorem heckeRec_pow (hT : ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ n : ℕ, 0 < n →
      a (p * n) + (if p ∣ n then (p : ℂ) * a (n / p) else 0) = a p * a n)
    {p : ℕ} (hp : p.Prime) (hpN : ¬ p ∣ N) (r : ℕ) :
    a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) - p * a (p ^ r) := by
  have h := hT p hp hpN (p ^ (r + 1)) (pow_pos hp.pos _)
  rw [ite_eq_left (dvd_pow_self p (Nat.succ_ne_zero r)),
    show p ^ (r + 1) / p = p ^ r by rw [pow_succ, Nat.mul_div_cancel _ hp.pos],
    show p * p ^ (r + 1) = p ^ (r + 2) by ring] at h
  linear_combination h

/-- `a(p^r m) = a(p^r) a(m)` for `p ∤ m`. -/
theorem heckeMul_prime_pow (h1 : a 1 = 1)
    (hT : ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ n : ℕ, 0 < n →
      a (p * n) + (if p ∣ n then (p : ℂ) * a (n / p) else 0) = a p * a n)
    (hU : ∀ p : ℕ, p.Prime → p ∣ N → ∀ n : ℕ, 0 < n → a (p * n) = a p * a n)
    {p : ℕ} (hp : p.Prime) {m : ℕ} (hm : 0 < m) (hpm : ¬ p ∣ m) :
    ∀ r : ℕ, a (p ^ r * m) = a (p ^ r) * a m := by
  by_cases hpN : p ∣ N
  · intro r
    induction r with
    | zero => simp [h1]
    | succ r ih =>
      rw [pow_succ, mul_comm (p ^ r) p, mul_assoc, hU p hp hpN _ (Nat.mul_pos (pow_pos hp.pos _) hm),
        ih, hU p hp hpN _ (pow_pos hp.pos _)]
      ring
  · intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      match r, ih with
      | 0, _ => simp [h1]
      | 1, _ =>
        have h := hT p hp hpN m hm
        rw [ite_eq_right hpm, add_zero] at h
        simpa using h
      | r + 2, ih =>
        have h := hT p hp hpN (p ^ (r + 1) * m) (Nat.mul_pos (pow_pos hp.pos _) hm)
        rw [ite_eq_left (Dvd.dvd.mul_right (dvd_pow_self p (Nat.succ_ne_zero r)) m),
          show p ^ (r + 1) * m / p = p ^ r * m by
            rw [pow_succ, mul_comm (p ^ r) p, mul_assoc, Nat.mul_div_cancel_left _ hp.pos],
          show p * (p ^ (r + 1) * m) = p ^ (r + 2) * m by ring,
          ih (r + 1) (by omega), ih r (by omega)] at h
        rw [heckeRec_pow hT hp hpN r]
        linear_combination h

/-- Multiplicativity on coprime positive integers. -/
theorem heckeMul_coprime (h1 : a 1 = 1)
    (hT : ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ n : ℕ, 0 < n →
      a (p * n) + (if p ∣ n then (p : ℂ) * a (n / p) else 0) = a p * a n)
    (hU : ∀ p : ℕ, p.Prime → p ∣ N → ∀ n : ℕ, 0 < n → a (p * n) = a p * a n) :
    ∀ n : ℕ, 0 < n → ∀ m : ℕ, 0 < m → Nat.Coprime m n → a (m * n) = a m * a n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn m hm hmn
    by_cases hn1 : n = 1
    · subst hn1; simp [h1]
    have hp := Nat.minFac_prime hn1
    obtain ⟨k, n', hpn', hnk⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' n.minFac hp.ne_one
    have hdv : n.minFac ∣ n := Nat.minFac_dvd n
    generalize n.minFac = p at hp hpn' hnk hdv
    subst hnk
    have hn' : 0 < n' := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
    have hk : k ≠ 0 := by
      rintro rfl
      exact hpn' (by simpa using hdv)
    have hlt : n' < p ^ k * n' := by
      have : 1 < p ^ k := Nat.one_lt_pow hk hp.one_lt
      nlinarith
    have hpm : ¬ p ∣ m := by
      intro h
      have := Nat.Coprime.coprime_dvd_left h hmn
      have hdvd : p ∣ p ^ k * n' := Dvd.dvd.mul_right (dvd_pow_self p hk) n'
      exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd this hdvd)
    have hmn' : Nat.Coprime m n' := Nat.Coprime.coprime_dvd_right (dvd_mul_left n' _) hmn
    have hpmn : ¬ p ∣ m * n' := fun h => ((Nat.Prime.dvd_mul hp).mp h).elim hpm hpn'
    rw [show m * (p ^ k * n') = p ^ k * (m * n') by ring,
      heckeMul_prime_pow h1 hT hU hp (Nat.mul_pos hm hn') hpmn k, ih n' hlt hn' m hm hmn',
      heckeMul_prime_pow h1 hT hU hp hn' hpn' k]
    ring

/-- `term a s (p^e) = a(p^e) (p^{-s})^e`. -/
theorem lterm_prime_pow (s : ℂ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    LSeries.term a s (p ^ e) = a (p ^ e) * ((p : ℂ) ^ (-s)) ^ e := by
  rw [LSeries.term_of_ne_zero (pow_ne_zero e hp.ne_zero), Nat.cast_pow,
    ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul, Complex.cpow_neg, inv_pow,
    div_eq_mul_inv]

theorem heckePow_bad (h1 : a 1 = 1)
    (hU : ∀ p : ℕ, p.Prime → p ∣ N → ∀ n : ℕ, 0 < n → a (p * n) = a p * a n)
    {p : ℕ} (hp : p.Prime) (hpN : p ∣ N) : ∀ e : ℕ, a (p ^ e) = a p ^ e := by
  intro e
  induction e with
  | zero => simp [h1]
  | succ e ih => rw [pow_succ, mul_comm, hU p hp hpN _ (pow_pos hp.pos _), ih, pow_succ, mul_comm]

/-- **The Euler product from the Hecke recurrences** (PROVED). -/
theorem lseries_eq_tprod_of_hecke (h1 : a 1 = 1)
    (hT : ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ n : ℕ, 0 < n →
      a (p * n) + (if p ∣ n then (p : ℂ) * a (n / p) else 0) = a p * a n)
    (hU : ∀ p : ℕ, p.Prime → p ∣ N → ∀ n : ℕ, 0 < n → a (p * n) = a p * a n)
    {s : ℂ} (hsum : LSeriesSummable a s) :
    LSeries a s = ∏' p : {p : ℕ // p.Prime}, classicalFactor a (levelSq N) p s := by
  set f := LSeries.term a s with hfdef
  have hf1 : f 1 = 1 := by
    rw [hfdef, LSeries.term_of_ne_zero one_ne_zero, h1, Nat.cast_one, Complex.one_cpow, div_one]
  have hf0 : f 0 = 0 := LSeries.term_zero a s
  have hmul : ∀ {m n : ℕ}, m.Coprime n → f (m * n) = f m * f n := by
    intro m n hmn
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [Nat.coprime_zero_left] at hmn; subst hmn; simp [hf0]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Nat.coprime_zero_right] at hmn; subst hmn; simp [hf0]
    rw [hfdef, LSeries.term_of_ne_zero (Nat.mul_pos hm hn).ne', LSeries.term_of_ne_zero hm.ne',
      LSeries.term_of_ne_zero hn.ne', heckeMul_coprime h1 hT hU n hn m hm hmn, Nat.cast_mul,
      Complex.natCast_mul_natCast_cpow, mul_div_mul_comm]
  have hsn : Summable fun n => ‖f n‖ := hsum.norm
  have E := EulerProduct.eulerProduct_tprod hf1 hmul hsn hf0
  show (∑' n, f n) = _
  rw [← E]
  refine tprod_congr fun p => ?_
  have hp : (p : ℕ).Prime := p.2
  set X : ℂ := ((p : ℕ) : ℂ) ^ (-s) with hX
  have hc : ∀ e, f ((p : ℕ) ^ e) = a ((p : ℕ) ^ e) * X ^ e := lterm_prime_pow s hp
  have hcs : Summable fun e => f ((p : ℕ) ^ e) :=
    hsum.comp_injective (Nat.pow_right_injective hp.two_le)
  have hp0 : ((p : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  by_cases hpN : (p : ℕ) ∣ N
  · have hg : ∀ e, f ((p : ℕ) ^ e) = (a p * X) ^ e := fun e => by
      rw [hc, heckePow_bad h1 hU hp hpN, mul_pow]
    simp only [hg] at hcs ⊢
    rw [tsum_geometric_of_norm_lt_one (summable_geometric_iff_norm_lt_one.mp hcs), classicalFactor,
      levelSq, ite_eq_left hpN, zero_mul, add_zero]
  · obtain ⟨S, hS⟩ : ∃ S, S = ∑' e, f ((p : ℕ) ^ e) := ⟨_, rfl⟩
    have hsh1 : Summable fun e => f ((p : ℕ) ^ (e + 1)) := (summable_nat_add_iff (f := fun e => f ((p : ℕ) ^ e)) 1).mpr hcs
    have hsh2 : Summable fun e => f ((p : ℕ) ^ (e + 2)) := (summable_nat_add_iff (f := fun e => f ((p : ℕ) ^ e)) 2).mpr hcs
    have hS1 : S = 1 + ∑' e, f ((p : ℕ) ^ (e + 1)) := by
      rw [hS, hcs.tsum_eq_zero_add, pow_zero, hf1]
    have hS2 : (∑' e, f ((p : ℕ) ^ (e + 1))) = a p * X + ∑' e, f ((p : ℕ) ^ (e + 2)) := by
      rw [hsh1.tsum_eq_zero_add]
      have h1' : f ((p : ℕ) ^ (0 + 1)) = a p * X := by rw [hc]; simp
      rw [h1']
    have hrec : ∀ e, f ((p : ℕ) ^ (e + 2)) =
        a p * X * f ((p : ℕ) ^ (e + 1)) - (p : ℂ) * X ^ 2 * f ((p : ℕ) ^ e) := by
      intro e
      rw [hc, hc, hc, heckeRec_pow hT hp hpN e]
      ring
    have hS3 : (∑' e, f ((p : ℕ) ^ (e + 2))) =
        a p * X * (∑' e, f ((p : ℕ) ^ (e + 1))) - (p : ℂ) * X ^ 2 * S := by
      rw [tsum_congr hrec, (hsh1.mul_left _).tsum_sub (hcs.mul_left _), tsum_mul_left,
        tsum_mul_left, ← hS]
    have hkey : S * (1 - a p * X + (p : ℂ) * X ^ 2) = 1 := by
      linear_combination (1 - a p * X) * hS1 + hS2 + hS3
    have hpow : ((p : ℕ) : ℂ) ^ (1 - 2 * s) = (p : ℂ) * X ^ 2 := by
      rw [hX, show (1 : ℂ) - 2 * s = 1 + (-s) + (-s) by ring, Complex.cpow_add _ _ hp0,
        Complex.cpow_add _ _ hp0, Complex.cpow_one]
      ring
    rw [← hS, classicalFactor, levelSq, ite_eq_right hpN, one_mul, hpow]
    exact eq_inv_of_mul_eq_one_left hkey

end HeckeRecurrence


/-- **The Euler product of a newform** (PROVED; Li, Math. Ann. 212 (1975), Theorem 3 (i), at
weight `2` and trivial character): for `F` with `IsLiNewform N F` and `s` in the half-plane where
`∑ a_n n^{-s}` converges absolutely,
`L(F, s) = ∏_{p ∣ N} (1 - a_p p^{-s})⁻¹ ∏_{p ∤ N} (1 - a_p p^{-s} + p^{1-2s})⁻¹`. The Hecke
recurrences come from `liHecke_dictionary` with `a_1 = 1`; they give multiplicativity, and the
product is Mathlib's `EulerProduct.eulerProduct_tprod`. -/
theorem liEulerProduct (N : ℕ) [NeZero N] (F : CuspForm (Subgroup.map
    (Matrix.SpecialLinearGroup.mapGL ℝ) (CongruenceSubgroup.Gamma1 N)) 2) (hF : IsLiNewform N F)
    (s : ℂ) (hsum : LSeriesSummable (liCoeff F) s) :
    LSeries (liCoeff F) s =
      ∏' p : {p : ℕ // p.Prime}, classicalFactor (liCoeff F) (levelSq N) p s := by
  obtain ⟨hχ, -, h1, hTp, hUp⟩ := hF
  refine lseries_eq_tprod_of_hecke h1 ?_ ?_ hsum
  · intro p hp hpN n _
    have : NeZero p := ⟨hp.ne_zero⟩
    exact (heckeT_eigen_iff_li hp hpN hχ _).mp (hTp p hp hpN) n
  · intro p hp hpN n _
    exact (heckeU_eigen_iff_li hp hpN _).mp (hUp p hp hpN) n

/-! ### Classical Euler products: multipliability and split (PROVED) -/

theorem multipliable_one_sub_inv {ι : Type*} {x : ι → ℂ} (hx : Summable fun i => ‖x i‖) :
    Multipliable fun i => (1 - x i)⁻¹ := by
  have hy : Summable fun i => ‖(1 - x i)⁻¹ - 1‖ := by
    refine Summable.of_norm_bounded_eventually (hx.mul_left 2) ?_
    have ht : Tendsto (fun i => ‖x i‖) cofinite (𝓝 0) := hx.tendsto_cofinite_zero
    filter_upwards [ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with i hi
    have h1 : (1 : ℝ) / 2 ≤ ‖1 - x i‖ := by
      have := norm_sub_norm_le (1 : ℂ) (x i)
      rw [norm_one] at this
      linarith
    have hne : (1 - x i) ≠ 0 := by
      intro h
      rw [h, norm_zero] at h1
      linarith
    rw [norm_norm, show (1 - x i)⁻¹ - 1 = x i / (1 - x i) by field_simp; ring, norm_div,
      div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg (x i)]
  have := multipliable_one_add_of_summable hy
  simpa using this

theorem summable_prime_term {a : ℕ → ℂ} {s : ℂ} (ha : LSeriesSummable a s) (S : Set ℕ)
    (hS : ∀ p ∈ S, p.Prime) :
    Summable fun p : S => ‖a p * ((p : ℕ) : ℂ) ^ (-s)‖ := by
  have h1 : Summable fun n : ℕ => ‖LSeries.term a s n‖ := ha.norm
  refine (h1.subtype S).congr fun p => ?_
  have hp0 : p.1 ≠ 0 := (hS p.1 p.2).ne_zero
  simp only [Function.comp_apply]
  rw [LSeries.term_of_ne_zero hp0, Complex.cpow_neg, div_eq_mul_inv]

theorem summable_prime_sq {s : ℂ} (hs : 1 < s.re) (S : Set ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Summable fun p : S => ‖((p : ℕ) : ℂ) ^ (1 - 2 * s)‖ := by
  have h1 : Summable fun n : ℕ => (n : ℝ) ^ (1 - 2 * s.re) :=
    Real.summable_nat_rpow.mpr (by linarith)
  refine (h1.subtype S).congr fun p => ?_
  simp only [Function.comp_apply]
  rw [Complex.norm_natCast_cpow_of_pos (hS p.1 p.2).pos]
  simp

theorem multipliable_classicalFactor {a d : ℕ → ℂ} {s : ℂ} (ha : LSeriesSummable a s)
    (hs : 1 < s.re) (hd : ∀ p, ‖d p‖ ≤ 1) (S : Set ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Multipliable fun p : S => classicalFactor a d p s := by
  have h1 := summable_prime_term ha S hS
  have h2 := summable_prime_sq hs S hS
  have hx : Summable fun p : S =>
      ‖a p * ((p : ℕ) : ℂ) ^ (-s) - d p * ((p : ℕ) : ℂ) ^ (1 - 2 * s)‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) (h1.add h2)
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hd p)
  refine (multipliable_one_sub_inv hx).congr fun p => ?_
  simp only [classicalFactor]
  congr 1
  ring

theorem one_sub_ne_zero_of_norm_le_one {a : ℂ} {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re)
    (ha : ‖a‖ ≤ 1) : 1 - a * (p : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have h1 : a * (p : ℂ) ^ (-s) = 1 := by linear_combination -h
  have h2 : ‖(p : ℂ) ^ (-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos]
    simp only [Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  have h3 := congrArg norm h1
  rw [norm_mul, norm_one] at h3
  have : ‖a‖ * ‖(p : ℂ) ^ (-s)‖ < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ha) h2
  linarith

theorem tprod_primes_split (f : ℕ → ℂ) {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime)
    (hm : Multipliable fun p : {p : ℕ // p.Prime ∧ p ∉ B} => f p) :
    (∏' p : {p : ℕ // p.Prime}, f p) =
      (∏ p ∈ B, f p) * ∏' p : {p : ℕ // p.Prime ∧ p ∉ B}, f p := by
  set s : Set {p : ℕ // p.Prime} := {q | q.1 ∈ B} with hsdef
  let e1 : s ≃ {x : ℕ // x ∈ B} :=
    ⟨fun q => ⟨q.1.1, q.2⟩, fun x => ⟨⟨x.1, hB x.1 x.2⟩, x.2⟩, fun _ => rfl, fun _ => rfl⟩
  let e2 : ↥sᶜ ≃ {p : ℕ // p.Prime ∧ p ∉ B} :=
    ⟨fun q => ⟨q.1.1, q.1.2, q.2⟩, fun p => ⟨⟨p.1, p.2.1⟩, p.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  have hfin : s.Finite := (B.finite_toSet.preimage Subtype.val_injective.injOn)
  have := hfin.to_subtype
  have hs : Multipliable fun q : s => f q.1.1 := Multipliable.of_finite
  have hsc : Multipliable fun q : ↥sᶜ => f q.1.1 :=
    (e2.multipliable_iff (f := fun p : {p : ℕ // p.Prime ∧ p ∉ B} => f p)).mpr hm
  have h := Multipliable.tprod_mul_tprod_compl (f := fun q : {p : ℕ // p.Prime} => f q.1) hs hsc
  have h1 : (∏' q : s, f q.1.1) = ∏ p ∈ B, f p := by
    rw [← Finset.tprod_subtype B f]
    exact e1.tprod_eq (fun x : {x : ℕ // x ∈ B} => f x.1)
  have h2 : (∏' q : ↥sᶜ, f q.1.1) = ∏' p : {p : ℕ // p.Prime ∧ p ∉ B}, f p :=
    e2.tprod_eq (fun p : {p : ℕ // p.Prime ∧ p ∉ B} => f p)
  rw [← h, h1, h2]

/-- **The split of a classical Euler product at a finite set `B` of primes** (PROVED): from the
Euler product over all primes, its convergence (`LSeriesSummable` at `s`, `Re s > 2`), `d = 0`
and `|a_p| ≤ 1` on `B`. -/
theorem classical_split {a d : ℕ → ℂ} {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime) {s : ℂ}
    (hs : 2 < s.re) (ha : LSeriesSummable a s) (hd : ∀ p, ‖d p‖ ≤ 1) (hdB : ∀ p ∈ B, d p = 0)
    (haB : ∀ p ∈ B, ‖a p‖ ≤ 1)
    (hrow : Multipliable (fun p : {p : ℕ // p.Prime} => classicalFactor a d p s) →
      LSeries a s = ∏' p : {p : ℕ // p.Prime}, classicalFactor a d p s) :
    LSeries a s * badEuler a B s =
      ∏' p : {p : ℕ // p.Prime ∧ p ∉ B}, classicalFactor a d p s := by
  have hall := multipliable_classicalFactor ha (by linarith) hd {p | p.Prime} (fun p hp => hp)
  have hcomp := multipliable_classicalFactor ha (by linarith) hd {p | p.Prime ∧ p ∉ B}
    (fun p hp => hp.1)
  rw [hrow hall, tprod_primes_split (fun p => classicalFactor a d p s) hB hcomp]
  have hB1 : (∏ p ∈ B, classicalFactor a d p s) * badEuler a B s = 1 := by
    unfold badEuler
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun p hp => ?_
    simp only [classicalFactor, hdB p hp, zero_mul, add_zero]
    exact inv_mul_cancel₀ (one_sub_ne_zero_of_norm_le_one (hB p hp) (by linarith) (haB p hp))
  calc (∏ p ∈ B, classicalFactor a d p s) *
          (∏' p : {p : ℕ // p.Prime ∧ p ∉ B}, classicalFactor a d p s) * badEuler a B s
        = ((∏ p ∈ B, classicalFactor a d p s) * badEuler a B s) *
          ∏' p : {p : ℕ // p.Prime ∧ p ∉ B}, classicalFactor a d p s := by ring
    _ = _ := by rw [hB1, one_mul]

/-- `χ_D(p)² = 1` at a prime `p ∤ D` (PROVED). -/
theorem kronecker_sq_eq_one {D : ℤ} {p : ℕ} (hp : p.Prime) (hpD : ¬ (p : ℤ) ∣ D) :
    PrintsAnalytic.kronecker D p ^ 2 = 1 := by
  by_cases hp2 : p = 2
  · subst hp2
    have h2 : D % 2 ≠ 0 := fun h => hpD (by exact_mod_cast Int.dvd_of_emod_eq_zero h)
    simp only [PrintsAnalytic.kronecker, Nat.Prime.factorization_self Nat.prime_two, pow_one,
      Nat.div_self (show 0 < 2 by norm_num), jacobiSym.one_right, mul_one,
      PrintsAnalytic.kroneckerTwo, h2, ite_false]
    split_ifs <;> norm_num
  · rw [kronecker_odd_prime hp hp2]
    have : Fact p.Prime := ⟨hp⟩
    rw [← jacobiSym.legendreSym.to_jacobiSym]
    exact legendreSym.sq_one p fun h0 => hpD ((ZMod.intCast_zmod_eq_zero_iff_dvd D p).mp h0)

theorem norm_le_one_of_bad {a : ℂ} (h : a = 0 ∨ a = 1 ∨ a = -1) : ‖a‖ ≤ 1 := by
  rcases h with rfl | rfl | rfl <;> simp

theorem norm_levelSq_le (N p : ℕ) : ‖levelSq N p‖ ≤ 1 := by
  unfold levelSq; split_ifs <;> simp

/-- **The split Euler product of a newform** (PROVED, from `liEulerProduct`): for the newform `f`
of an elliptic curve `A`, on `Re s > 2`, `L(f, s) ∏_{p ∣ N} (1 - a_p p^{-s}) =
∏_{p ∤ N} (1 - a_p p^{-s} + p^{1-2s})⁻¹`. Convergence comes from `HasseConvergence` through the
coefficients of `A`. -/
theorem newform_euler_split (hH : PrintsAnalytic.HasseConvergence)
    (hAL : NewformBadCoefficient) {A : WeierstrassCurve ℚ} (hA : A.IsElliptic) {N : ℕ} [NeZero N]
    {f : Newform N 2} (hf : PrintsAnalytic.IsNewformOf A f) :
    ∀ s : ℂ, 2 < s.re →
      LSeries (PrintsAnalytic.nfCoeff f) s * badEuler (PrintsAnalytic.nfCoeff f) N.primeFactors s =
        ∏' p : {p : ℕ // p.Prime ∧ p ∉ N.primeFactors},
          classicalFactor (PrintsAnalytic.nfCoeff f) (levelSq N) p s := by
  intro s hs
  have hsum : LSeriesSummable (PrintsAnalytic.nfCoeff f) s :=
    (LSeriesSummable_congr s fun {n} hn => hf.2 n (Nat.pos_of_ne_zero hn)).mpr
      (hH A hA s (by linarith))
  refine classical_split (fun p hp => Nat.prime_of_mem_primeFactors hp) hs hsum (norm_levelSq_le N)
    (fun p hp => by simp [levelSq, Nat.dvd_of_mem_primeFactors hp])
    (fun p hp => norm_le_one_of_bad (hAL N f hf.1 p hp)) ?_
  exact fun _ => liEulerProduct N f.toCuspForm (isLiNewform_of_newform f hf.1) s hsum

/-- **The split Euler product of the twist** (PROVED): on `Re s > 2`,
`L(s, f, χ_D) ∏_{p ∣ N D} (1 - χ_D(p) a_p p^{-s}) =
∏_{p ∤ N D} (1 - χ_D(p) a_p p^{-s} + χ_D(p)² p^{1-2s})⁻¹`, from `newform_euler_split` applied to
the newform of `A^{(D)}`, of level `D² N` (`liTwistNewformSign_proved`). -/
theorem twist_euler_split (hH : PrintsAnalytic.HasseConvergence)
    (hAL : NewformBadCoefficient) (hM : PrintsAnalytic.ModularNewform)
    {A : WeierstrassCurve ℚ} (hA : A.IsElliptic) {N : ℕ} [NeZero N] {f : Newform N 2}
    (hf : PrintsAnalytic.IsNewformOf A f) {w : ℤ} (hAw : PrintsAnalytic.RootNumberAt A N w)
    {D : ℤ} (hD : IsFundamentalDiscriminant D) (hDN : IsCoprime D (N : ℤ)) :
    ∀ s : ℂ, 2 < s.re →
      LSeries (PrintsAnalytic.twistCoeff (PrintsAnalytic.nfCoeff f) D) s *
          badEuler (PrintsAnalytic.twistCoeff (PrintsAnalytic.nfCoeff f) D)
            (N * D.natAbs).primeFactors s =
        ∏' p : {p : ℕ // p.Prime ∧ p ∉ (N * D.natAbs).primeFactors},
          classicalFactor (PrintsAnalytic.twistCoeff (PrintsAnalytic.nfCoeff f) D)
            (twistSq N D) p s := by
  intro s hs
  have hD' : PrintsAnalytic.IsFundamentalDiscriminant D := hD
  obtain ⟨⟨_, g, hg⟩, -⟩ := liTwistNewformSign_proved hM hH A hA
    (PrintsAnalytic.isModular_of_isNewformOf hf) N w hAw D hD' hDN
  have hAD : (qtwist A D).IsElliptic := qtwist_isElliptic hA (by exact_mod_cast hD'.ne_zero)
  have h := newform_euler_split hH hAL hAD hg s hs
  have hcoef : ∀ n : ℕ, 0 < n →
      PrintsAnalytic.nfCoeff g n = PrintsAnalytic.twistCoeff (PrintsAnalytic.nfCoeff f) D n := by
    intro n hn
    rw [hg.2 n hn, TwistDictionary.twistDictionary A hA N f hf D hD' hDN n hn]
    simp only [PrintsAnalytic.twistCoeff, hf.2 n hn]
  have hD0 : D.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hD'.ne_zero
  have hBeq : (D.natAbs ^ 2 * N).primeFactors = (N * D.natAbs).primeFactors := by
    rw [Nat.primeFactors_mul (pow_ne_zero 2 hD0) (NeZero.ne N),
      Nat.primeFactors_pow _ two_ne_zero, Nat.primeFactors_mul (NeZero.ne N) hD0,
      Finset.union_comm]
  rw [hBeq] at h
  have hL : LSeries (PrintsAnalytic.nfCoeff g) s =
      LSeries (PrintsAnalytic.twistCoeff (PrintsAnalytic.nfCoeff f) D) s :=
    LSeries_congr (fun {n} hn => hcoef n (Nat.pos_of_ne_zero hn)) s
  have hE : badEuler (PrintsAnalytic.nfCoeff g) (N * D.natAbs).primeFactors s =
      badEuler (PrintsAnalytic.twistCoeff (PrintsAnalytic.nfCoeff f) D)
        (N * D.natAbs).primeFactors s :=
    Finset.prod_congr rfl fun p hp => by rw [hcoef p (Nat.prime_of_mem_primeFactors hp).pos]
  have hP : (∏' p : {p : ℕ // p.Prime ∧ p ∉ (N * D.natAbs).primeFactors},
        classicalFactor (PrintsAnalytic.nfCoeff g) (levelSq (D.natAbs ^ 2 * N)) p s) =
      ∏' p : {p : ℕ // p.Prime ∧ p ∉ (N * D.natAbs).primeFactors},
        classicalFactor (PrintsAnalytic.twistCoeff (PrintsAnalytic.nfCoeff f) D)
          (twistSq N D) p s := by
    refine tprod_congr fun p => ?_
    have hpr := p.2.1
    have hpND : ¬ p.1 ∣ N * D.natAbs := fun h =>
      p.2.2 (Nat.mem_primeFactors.mpr ⟨hpr, h, mul_ne_zero (NeZero.ne N) hD0⟩)
    have hpM : ¬ p.1 ∣ D.natAbs ^ 2 * N := by
      intro h
      rcases (Nat.Prime.dvd_mul hpr).mp h with h1 | h1
      · exact hpND (Dvd.dvd.mul_left (hpr.dvd_of_dvd_pow h1) N)
      · exact hpND (Dvd.dvd.mul_right h1 _)
    have hpD : ¬ (p.1 : ℤ) ∣ D := fun h => hpND (Dvd.dvd.mul_left (Int.natCast_dvd.mp h) N)
    have hd : levelSq (D.natAbs ^ 2 * N) p.1 = twistSq N D p.1 := by
      simp only [levelSq, twistSq, hpM, hpND, ite_false]
      rw [← Int.cast_pow, kronecker_sq_eq_one hpr hpD, Int.cast_one]
    simp only [classicalFactor]
    rw [hcoef p.1 hpr.pos, hd]
  rw [← hL, ← hE, ← hP]
  exact h

namespace AutomorphicGL2

variable {𝒜 : AutomorphicGL2}

/-! ### The partial match, by multiplying the local identities -/

/-- **The partial match from the rows** (PROVED): the split Euler product of `ρ`, the local
identities `L_p(ρ_p, s - 1/2) = L_p(a, s)` at the primes `p ∉ B`, and the split classical Euler
product give the partial match. -/
theorem partialMatch_of_rows {ρ : 𝒜.Rep} {B : Finset ℕ} (hρ : 𝒜.RepRows ρ B) {a d : ℕ → ℂ}
    (hloc : ∀ p : ℕ, p.Prime → p ∉ B → ∀ s : ℂ, 𝒜.localL ρ p (s - 1 / 2) = classicalFactor a d p s)
    (hcl : ∀ s : ℂ, 2 < s.re →
      LSeries a s * badEuler a B s = ∏' p : {p : ℕ // p.Prime ∧ p ∉ B}, classicalFactor a d p s) :
    𝒜.PartialMatch ρ a B := by
  intro s hs
  have hs' : 3 / 2 < (s - 1 / 2).re := by
    simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.one_re]
    linarith
  have he := (hρ.euler (s - 1 / 2) hs').2
  rw [show s - 1 / 2 + 1 / 2 = s by ring] at he
  have hprod : (∏' p : {p : ℕ // p.Prime ∧ p ∉ B}, 𝒜.localL ρ p (s - 1 / 2)) =
      ∏' p : {p : ℕ // p.Prime ∧ p ∉ B}, classicalFactor a d p s :=
    tprod_congr fun p => hloc p.1 p.2.1 p.2.2 s
  unfold badLocal
  rw [he, hprod, ← hcl s hs]
  ring

/-- `p^{-(t + 1/2)} = p^{-1/2} p^{-t}` and `p^{1 - 2(t + 1/2)} = p^{-2t}`. -/
theorem cpow_shift {p : ℕ} (hp : p.Prime) (t : ℂ) :
    (p : ℂ) ^ (-(t + 1 / 2)) = (p : ℂ) ^ (-(1 / 2 : ℂ)) * (p : ℂ) ^ (-t) ∧
      (p : ℂ) ^ (1 - 2 * (t + 1 / 2)) = (p : ℂ) ^ (-2 * t) := by
  have h0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  refine ⟨?_, by congr 1; ring⟩
  rw [← Complex.cpow_add _ _ h0]
  congr 1
  ring

/-- **The twisted local identities** (PROVED): from `L_p(π_p, s - 1/2) = L_p(f, s)` at `p ∤ N`
and the local twist formula, `L_p((π ⊗ χ_D)_p, s - 1/2) = L_p(f ⊗ χ_D, s)` at `p ∤ N D`. -/
theorem twist_localMatch {N : ℕ} [NeZero N] {f : Newform N 2} {π : 𝒜.Rep} (hπ : 𝒜.NewformRep f π)
    {D : ℤ} (hD : IsFundamentalDiscriminant D) (hDpos : 0 < D) (hDN : IsCoprime D (N : ℤ)) :
    ∀ p : ℕ, p.Prime → p ∉ (N * D.natAbs).primeFactors → ∀ s : ℂ,
      𝒜.localL (𝒜.twist π D) p (s - 1 / 2) =
        classicalFactor (PrintsAnalytic.twistCoeff (PrintsAnalytic.nfCoeff f) D)
          (twistSq N D) p s := by
  intro p hp hpB s
  have hND : N * D.natAbs ≠ 0 :=
    mul_ne_zero (NeZero.ne N) (Int.natAbs_ne_zero.mpr (by omega))
  have hpND : ¬ p ∣ N * D.natAbs := fun h => hpB (Nat.mem_primeFactors.mpr ⟨hp, h, hND⟩)
  have hpN : ¬ p ∣ N := fun h => hpND (h.mul_right _)
  set a := PrintsAnalytic.nfCoeff f p with ha
  set χ : ℂ := ((PrintsAnalytic.kronecker D p : ℤ) : ℂ) with hχ
  -- the untwisted local factor as a polynomial in `p^{-t}`
  have hpoly : ∀ t : ℂ, (𝒜.localL π p t)⁻¹ =
      1 - (a * (p : ℂ) ^ (-(1 / 2 : ℂ))) * (p : ℂ) ^ (-t) + 1 * (p : ℂ) ^ (-2 * t) := by
    intro t
    have h := hπ.localMatch p hp hpN (t + 1 / 2)
    rw [show t + 1 / 2 - 1 / 2 = t by ring] at h
    have hlev : levelSq N p = 1 := by simp [levelSq, hpN]
    rw [h, classicalFactor, inv_inv, hlev, (cpow_shift hp t).1, (cpow_shift hp t).2]
    ring
  have htw := hπ.localTwist D hD hDpos hDN p hp hpND _ _ hpoly (s - 1 / 2)
  have hsh := cpow_shift hp (s - 1 / 2)
  rw [show s - 1 / 2 + 1 / 2 = s by ring] at hsh
  have hsq : twistSq N D p = ((PrintsAnalytic.kronecker D p : ℤ) : ℂ) ^ 2 := by
    simp [twistSq, hpND]
  rw [← inv_inv (𝒜.localL (𝒜.twist π D) p (s - 1 / 2)), htw, classicalFactor, hsq,
    PrintsAnalytic.twistCoeff, hsh.1, hsh.2]
  congr 1
  ring

/-! ### Analytic lemmas -/

theorem natCast_ne_zero_of_prime {p : ℕ} (hp : p.Prime) : (p : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr hp.ne_zero

theorem differentiable_badEuler (a : ℕ → ℂ) {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime) :
    Differentiable ℂ (badEuler a B) := by
  unfold badEuler
  refine Differentiable.fun_finsetProd (f := fun p s => 1 - a p * (p : ℂ) ^ (-s)) fun p hp => ?_
  have h0 : (p : ℂ) ≠ 0 := natCast_ne_zero_of_prime (hB p hp)
  exact (differentiable_const _).sub
    ((differentiable_const _).mul ((differentiable_id.neg).const_cpow (Or.inl h0)))

theorem differentiable_badLocal {ρ : 𝒜.Rep}
    (hPoly : ∀ p : ℕ, p.Prime → ∃ α β : ℂ, ∀ s : ℂ,
      (𝒜.localL ρ p s)⁻¹ = (1 - α * (p : ℂ) ^ (-s)) * (1 - β * (p : ℂ) ^ (-s)))
    {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime) : Differentiable ℂ (𝒜.badLocal ρ B) := by
  unfold badLocal
  refine Differentiable.fun_finsetProd (f := fun p s => (𝒜.localL ρ p (s - 1 / 2))⁻¹)
    fun p hp => ?_
  obtain ⟨α, β, h⟩ := hPoly p (hB p hp)
  have h0 : (p : ℂ) ≠ 0 := natCast_ne_zero_of_prime (hB p hp)
  have hfun : (fun s : ℂ => (𝒜.localL ρ p (s - 1 / 2))⁻¹) =
      fun s => (1 - α * (p : ℂ) ^ (-(s - 1 / 2))) * (1 - β * (p : ℂ) ^ (-(s - 1 / 2))) :=
    funext fun s => h _
  rw [hfun]
  have hc : Differentiable ℂ fun s : ℂ => (p : ℂ) ^ (-(s - 1 / 2)) :=
    ((differentiable_id.sub (differentiable_const _)).neg).const_cpow (Or.inl h0)
  exact ((differentiable_const _).sub ((differentiable_const _).mul hc)).mul
    ((differentiable_const _).sub ((differentiable_const _).mul hc))

theorem gammaC_ne_zero {s : ℂ} (hs : 0 < s.re) : gammaC s ≠ 0 := by
  unfold gammaC
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Complex.Gamma_ne_zero_of_re_pos hs)
  exact (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by
    intro h
    have := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.zero_re] at this
    linarith)).mpr hpi

theorem differentiableAt_gammaC {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ gammaC s := by
  unfold gammaC
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  have hG : DifferentiableAt ℂ Complex.Gamma s := by
    refine Complex.differentiableAt_Gamma s fun m hm => ?_
    have := congrArg Complex.re hm
    simp only [Complex.neg_re, Complex.natCast_re] at this
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  exact ((differentiableAt_const _).mul
    ((differentiableAt_id.neg).const_cpow (Or.inl hpi))).mul hG

/-- **The partial match continues to `Re s > 0`** (PROVED): if `F` is entire and equals
`∑ a_n n^{-s}` on `Re s > 2`, the identity of `PartialMatch` holds on `Re s > 0` with `F` in place
of the Dirichlet series (identity theorem). -/
theorem PartialMatch.continue {ρ : 𝒜.Rep} {a : ℕ → ℂ} {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime)
    (hρ : 𝒜.RepRows ρ B) (hm : 𝒜.PartialMatch ρ a B)
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) (hFa : ∀ s : ℂ, 2 < s.re → F s = LSeries a s) :
    ∀ s : ℂ, 0 < s.re →
      𝒜.L ρ (s - 1 / 2) * 𝒜.badLocal ρ B s = gammaC s * badEuler a B s * F s := by
  set U : Set ℂ := {s | 0 < s.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have h1 : AnalyticOnNhd ℂ (fun s => 𝒜.L ρ (s - 1 / 2) * 𝒜.badLocal ρ B s) U := by
    refine DifferentiableOn.analyticOnNhd ?_ hUo
    refine ((hρ.entire.comp (differentiable_id.sub (differentiable_const _))).mul
      (differentiable_badLocal hρ.localPoly hB)).differentiableOn
  have h2 : AnalyticOnNhd ℂ (fun s => gammaC s * badEuler a B s * F s) U := by
    refine DifferentiableOn.analyticOnNhd ?_ hUo
    intro s hs
    exact (((differentiableAt_gammaC hs).mul ((differentiable_badEuler a hB) s)).mul
      (hF s)).differentiableWithinAt
  have hev : (fun s => 𝒜.L ρ (s - 1 / 2) * 𝒜.badLocal ρ B s) =ᶠ[𝓝 (3 : ℂ)]
      fun s => gammaC s * badEuler a B s * F s := by
    have hV : {s : ℂ | 2 < s.re} ∈ 𝓝 (3 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    refine Filter.mem_of_superset hV fun s hs => ?_
    show 𝒜.L ρ (s - 1 / 2) * 𝒜.badLocal ρ B s = gammaC s * badEuler a B s * F s
    rw [hm s hs, hFa s hs]
  intro s hs
  exact h1.eqOn_of_preconnected_of_eventuallyEq h2 (convex_halfSpace_re_gt 0).isPreconnected
    (show (3 : ℂ) ∈ U by simp [hU]) hev hs

theorem badLocal_one_ne_zero {ρ : 𝒜.Rep} {B : Finset ℕ}
    (hReg : ∀ p ∈ B, (𝒜.localL ρ p (1 / 2))⁻¹ ≠ 0) : 𝒜.badLocal ρ B 1 ≠ 0 := by
  unfold badLocal
  rw [show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num]
  exact Finset.prod_ne_zero_iff.mpr hReg

/-- **The central value transfers** (PROVED; R4b at the centre): under the partial match,
`L(ρ, 1/2) ≠ 0` gives `L(E, 1) ≠ 0` for an elliptic curve `E` whose coefficients are `a_n`. -/
theorem centralNonzero_of_partialMatch {ρ : 𝒜.Rep} {a : ℕ → ℂ} {B : Finset ℕ}
    (hB : ∀ p ∈ B, p.Prime) (hρ : 𝒜.RepRows ρ B) (hm : 𝒜.PartialMatch ρ a B)
    (hL : 𝒜.L ρ (1 / 2) ≠ 0)
    {E : WeierstrassCurve ℚ} (hcoef : ∀ n : ℕ, 0 < n → PrintsAnalytic.lcoeff E n = a n)
    {F : ℂ → ℂ} (hE : IsLContinuation E F) : CentralNonzero E := by
  have hFa : ∀ s : ℂ, 2 < s.re → F s = LSeries a s := fun s hs =>
    (hE.2 s (by linarith)).trans
      (LSeries_congr (fun {n} hn => hcoef n (Nat.pos_of_ne_zero hn)) s)
  have h1 := hm.continue hB hρ hE.1 hFa 1 (by norm_num)
  rw [show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num] at h1
  have hlhs : 𝒜.L ρ (1 / 2) * 𝒜.badLocal ρ B 1 ≠ 0 :=
    mul_ne_zero hL (badLocal_one_ne_zero hρ.regular)
  rw [h1] at hlhs
  exact (centralNonzero_iff E).mpr ⟨F, hE, right_ne_zero_of_mul hlhs⟩

/-! ### The signs (R2) -/

theorem completedL_eq_gammaC (N : ℕ) (F : ℂ → ℂ) (s : ℂ) :
    completedL N F s = (N : ℂ) ^ (s / 2) * (gammaC s * F s) / 2 := by
  unfold completedL gammaC
  ring

/-- An entire function that is not identically zero is nonzero on a punctured neighbourhood of
any point (PROVED). -/
theorem eventually_ne_zero_of_ne_zero {G : ℂ → ℂ} (hG : Differentiable ℂ G) (hG0 : G ≠ 0)
    (z₀ : ℂ) : ∀ᶠ z in 𝓝[≠] z₀, G z ≠ 0 := by
  have hGa := Complex.analyticOnNhd_univ_iff_differentiable.mpr hG
  rcases (hGa z₀ (Set.mem_univ _)).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exfalso
    apply hG0
    have h0a : AnalyticOnNhd ℂ (0 : ℂ → ℂ) Set.univ := fun _ _ => analyticAt_const
    funext z
    exact hGa.eqOn_of_preconnected_of_eventuallyEq h0a isPreconnected_univ
      (Set.mem_univ z₀) h (Set.mem_univ z)
  · exact h

/-- **The `ε(1/2)` bridge: comparison of the two functional equations** (PROVED). Let `ρ` match
`∑ a_n n^{-s}` away from `B`, and let `F` be an entire function, not identically zero, equal to
`∑ a_n n^{-s}` on `Re s > 2`, with the classical functional equation `Λ_N(F, 2 - s) = w Λ_N(F, s)`
on the strip. If the classical bad factors are nonzero at `s = 1`, then `ε(ρ, 1/2) w = 1`. -/
theorem epsHalf_mul_eq_one {ρ : 𝒜.Rep} {a : ℕ → ℂ} {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime)
    (hρ : 𝒜.RepRows ρ B) (hm : 𝒜.PartialMatch ρ a B) (hcl : badEuler a B 1 ≠ 0)
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) (hF0 : F ≠ 0)
    (hFa : ∀ s : ℂ, 2 < s.re → F s = LSeries a s) {N : ℕ} (hN : 0 < N) {w : ℂ}
    (hcFE : ∀ s : ℂ, 0 < s.re → s.re < 2 → completedL N F (2 - s) = w * completedL N F s) :
    𝒜.eps ρ (1 / 2) * w = 1 := by
  have hT := hm.continue hB hρ hF hFa
  set Qa := badEuler a B with hQa
  set Qρ := 𝒜.badLocal ρ B with hQρ
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  set Φ : ℂ → ℂ := fun s => (N : ℂ) ^ ((2 - s) / 2) * Qa s * Qρ (2 - s) -
    𝒜.eps ρ (s - 1 / 2) * w * (N : ℂ) ^ (s / 2) * Qa (2 - s) * Qρ s with hΦ
  set K : ℂ → ℂ := fun s => gammaC s * F s with hK
  have hKΦ : ∀ s : ℂ, 0 < s.re → s.re < 2 → K s * Φ s = 0 := by
    intro s hs0 hs2
    have hs' : 0 < (2 - s).re := by simp only [Complex.sub_re, Complex.re_ofNat]; linarith
    have hFEρ := hρ.fe (s - 1 / 2)
    rw [show (1 : ℂ) - (s - 1 / 2) = (2 - s) - 1 / 2 by ring] at hFEρ
    have hTs := hT s hs0
    have hT2 := hT (2 - s) hs'
    have hc := hcFE s hs0 hs2
    rw [completedL_eq_gammaC, completedL_eq_gammaC] at hc
    have e1 : gammaC s * Qa s * F s * Qρ (2 - s) =
        𝒜.eps ρ (s - 1 / 2) * (gammaC (2 - s) * Qa (2 - s) * F (2 - s)) * Qρ s := by
      rw [← hTs, ← hT2, hFEρ]
      ring
    have e2 : (N : ℂ) ^ ((2 - s) / 2) * (gammaC (2 - s) * F (2 - s)) =
        w * ((N : ℂ) ^ (s / 2) * (gammaC s * F s)) := by
      linear_combination 2 * hc
    simp only [hΦ, hK]
    linear_combination (N : ℂ) ^ ((2 - s) / 2) * e1 +
      𝒜.eps ρ (s - 1 / 2) * Qa (2 - s) * Qρ s * e2
  have hKne : ∀ᶠ z in 𝓝[≠] (1 : ℂ), K z ≠ 0 := by
    have hpos : ∀ᶠ z in 𝓝 (1 : ℂ), 0 < z.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [eventually_ne_zero_of_ne_zero hF hF0 1, nhdsWithin_le_nhds hpos] with z hz hzp
    exact mul_ne_zero (gammaC_ne_zero hzp) hz
  have hstrip : ∀ᶠ z in 𝓝[≠] (1 : ℂ), 0 < z.re ∧ z.re < 2 := by
    apply eventually_nhdsWithin_of_eventually_nhds
    have h1 : ∀ᶠ z in 𝓝 (1 : ℂ), 0 < z.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    have h2 : ∀ᶠ z in 𝓝 (1 : ℂ), z.re < 2 :=
      (isOpen_lt Complex.continuous_re continuous_const).mem_nhds (by simp)
    exact h1.and h2
  have hΦev : ∀ᶠ z in 𝓝[≠] (1 : ℂ), Φ z = 0 := by
    filter_upwards [hKne, hstrip] with z hz hzs
    exact (mul_eq_zero.mp (hKΦ z hzs.1 hzs.2)).resolve_left hz
  have hepsC : ContinuousAt (fun s : ℂ => 𝒜.eps ρ (s - 1 / 2)) 1 :=
    ContinuousAt.comp_of_eq hρ.epsCont (continuous_id.sub continuous_const).continuousAt
      (by norm_num)
  have hQaC := (differentiable_badEuler a hB).continuous
  have hQρC := (differentiable_badLocal hρ.localPoly hB).continuous
  have hNC : ∀ g : ℂ → ℂ, Continuous g → Continuous fun s => (N : ℂ) ^ g s :=
    fun g hg => hg.const_cpow (Or.inl hN0)
  have hΦC : ContinuousAt Φ 1 := by
    simp only [hΦ]
    refine (((hNC _ ((continuous_const.sub continuous_id).div_const 2)).mul hQaC).mul
      (hQρC.comp (continuous_const.sub continuous_id))).continuousAt.sub ?_
    exact (((hepsC.mul continuousAt_const).mul (hNC _ (continuous_id.div_const 2)).continuousAt).mul
      (hQaC.comp (continuous_const.sub continuous_id)).continuousAt).mul hQρC.continuousAt
  have hΦ1 : Φ 1 = 0 := by
    have ht1 : Tendsto Φ (𝓝[≠] (1 : ℂ)) (𝓝 (Φ 1)) := hΦC.tendsto.mono_left nhdsWithin_le_nhds
    have ht0 : Tendsto Φ (𝓝[≠] (1 : ℂ)) (𝓝 0) :=
      tendsto_const_nhds.congr' (hΦev.mono fun z hz => hz.symm)
    exact tendsto_nhds_unique ht1 ht0
  have hQρ1 : Qρ 1 ≠ 0 := badLocal_one_ne_zero hρ.regular
  have hN12 : (N : ℂ) ^ ((1 : ℂ) / 2) ≠ 0 :=
    (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).mpr hN0
  simp only [hΦ] at hΦ1
  rw [show (2 : ℂ) - 1 = 1 by norm_num, show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num] at hΦ1
  have hfac : (N : ℂ) ^ ((1 : ℂ) / 2) * Qa 1 * Qρ 1 * (1 - 𝒜.eps ρ (1 / 2) * w) = 0 := by
    linear_combination hΦ1
  have hne : (N : ℂ) ^ ((1 : ℂ) / 2) * Qa 1 * Qρ 1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hN12 hcl) hQρ1
  have := (mul_eq_zero.mp hfac).resolve_left hne
  linear_combination -this

/-- `1 - a p^{-1} ≠ 0` for `a ∈ {0, ±1}` and `p ≥ 2` (PROVED). -/
theorem one_sub_coeff_ne_zero {p : ℕ} (hp : p.Prime) {a : ℂ} (ha : a = 0 ∨ a = 1 ∨ a = -1) :
    1 - a * (p : ℂ) ^ (-(1 : ℂ)) ≠ 0 := by
  rw [Complex.cpow_neg_one]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  rcases ha with rfl | rfl | rfl
  · simp
  · intro h
    have h' : ((p : ℂ))⁻¹ = 1 := by linear_combination -h
    rw [inv_eq_one] at h'
    exact hp.one_lt.ne' (by exact_mod_cast h')
  · intro h
    have h' : ((p : ℂ))⁻¹ = -1 := by linear_combination h
    have h'' : (p : ℂ) = -1 := by rw [← inv_inv (p : ℂ), h']; norm_num
    have := congrArg Complex.re h''
    simp at this
    linarith

/-- An entire function equal to `L(g, s)` on `Re s > 2` is `L(g, s)`, hence not identically zero
(PROVED). -/
theorem ne_zero_of_eq_newform_L {M : ℕ} [NeZero M] (g : Newform M 2) {F : ℂ → ℂ}
    (hF : Differentiable ℂ F)
    (hFa : ∀ s : ℂ, 2 < s.re → F s = LSeries (PrintsAnalytic.nfCoeff g) s) : F ≠ 0 := by
  have hL := PrintsAnalytic.isEntireContinuation_L (two_pos : (0 : ℤ) < 2) g
  have hσ : (((2 : ℤ) : ℝ) / 2 + 1) = 2 := by norm_num
  have hEq : F = ModularForm.L two_pos g.toCuspForm := by
    have hU : {s : ℂ | 2 < s.re} ∈ 𝓝 (3 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    have hev : F =ᶠ[𝓝 (3 : ℂ)] ModularForm.L two_pos g.toCuspForm := by
      refine Filter.mem_of_superset hU fun s hs => ?_
      show F s = ModularForm.L two_pos g.toCuspForm s
      rw [hFa s hs, hL.2 s (by rw [hσ]; exact hs)]
    funext z
    have hFa' := Complex.analyticOnNhd_univ_iff_differentiable.mpr hF
    have hGa := Complex.analyticOnNhd_univ_iff_differentiable.mpr hL.1
    exact hFa'.eqOn_of_preconnected_of_eventuallyEq hGa isPreconnected_univ (Set.mem_univ 3) hev
      (Set.mem_univ z)
  rw [hEq]
  exact g.L_ne_zero two_pos


/-- `epsW π (1/2) = ε(π, 1/2)` (PROVED). -/
theorem epsW_half (π : 𝒜.Rep) : 𝒜.epsW π (1 / 2) = 𝒜.eps π (1 / 2) := by
  unfold epsW
  norm_num

/-- **The partial match of the representation of a newform** (PROVED). -/
theorem NewformRep.partialMatch (hH : PrintsAnalytic.HasseConvergence)
    (hAL : NewformBadCoefficient) {A : WeierstrassCurve ℚ} (hA : A.IsElliptic) {N : ℕ} [NeZero N]
    {f : Newform N 2} (hf : PrintsAnalytic.IsNewformOf A f) {π : 𝒜.Rep} (hπ : 𝒜.NewformRep f π) :
    𝒜.PartialMatch π (PrintsAnalytic.nfCoeff f) N.primeFactors :=
  partialMatch_of_rows hπ.rows
    (fun p hp hpB s => hπ.localMatch p hp
      (fun h => hpB (Nat.mem_primeFactors.mpr ⟨hp, h, NeZero.ne N⟩)) s)
    (newform_euler_split hH hAL hA hf)

/-- **The partial match of its fundamental twists** (PROVED). -/
theorem NewformRep.twistPartialMatch (hH : PrintsAnalytic.HasseConvergence)
    (hAL : NewformBadCoefficient) (hM : PrintsAnalytic.ModularNewform)
    {A : WeierstrassCurve ℚ} (hA : A.IsElliptic) {N : ℕ} [NeZero N] {f : Newform N 2}
    (hf : PrintsAnalytic.IsNewformOf A f) {w : ℤ} (hAw : PrintsAnalytic.RootNumberAt A N w)
    {π : 𝒜.Rep} (hπ : 𝒜.NewformRep f π) {D : ℤ}
    (hD : IsFundamentalDiscriminant D) (hDpos : 0 < D) (hDN : IsCoprime D (N : ℤ)) :
    𝒜.PartialMatch (𝒜.twist π D) (PrintsAnalytic.twistCoeff (PrintsAnalytic.nfCoeff f) D)
      (N * D.natAbs).primeFactors :=
  partialMatch_of_rows (hπ.twistRows D hD hDpos hDN) (twist_localMatch hπ hD hDpos hDN)
    (twist_euler_split hH hAL hM hA hf hAw hD hDN)

/-- **R2: `ε(π_f, 1/2) = w(f)`** (PROVED from the rows): for the representation `π` of the
newform `f` of an elliptic curve `A`, `ε(π, 1/2) w(f) = 1`; as `w(f) = ±1` this is
`ε(π, 1/2) = w(f)`. -/
theorem epsHalf_mul_newformSign (hH : PrintsAnalytic.HasseConvergence)
    (hAL : NewformBadCoefficient) {A : WeierstrassCurve ℚ} (hA : A.IsElliptic) {N : ℕ} [NeZero N]
    {f : Newform N 2} (hf : PrintsAnalytic.IsNewformOf A f) {π : 𝒜.Rep} (hπ : 𝒜.NewformRep f π) :
    𝒜.eps π (1 / 2) * PrintsAnalytic.newformSign f hf.1 = 1 := by
  have hB : ∀ p ∈ N.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hL := PrintsAnalytic.isEntireContinuation_L (two_pos : (0 : ℤ) < 2) f
  have hσ : (((2 : ℤ) : ℝ) / 2 + 1) = 2 := by norm_num
  have hcl : badEuler (PrintsAnalytic.nfCoeff f) N.primeFactors 1 ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => one_sub_coeff_ne_zero (hB p hp) (hAL N f hf.1 p hp)
  exact epsHalf_mul_eq_one hB hπ.rows (hπ.partialMatch hH hAL hA hf) hcl hL.1
    (f.L_ne_zero two_pos) (fun s hs => hL.2 s (by rw [hσ]; exact hs)) (NeZero.pos N)
    (fun s hs0 hs2 => PrintsAnalytic.newform_functional_equation_two f hf.1 s hs0 hs2)

/-- **The twisted sign: `ε(1/2, π_f ⊗ χ_D) = w(f ⊗ χ_D)`** (PROVED from the rows):
`ε(π ⊗ χ_D, 1/2) · w χ_D(-N) = 1`, where `w χ_D(-N)` is the sign of the functional equation of
`L(A^{(D)}, s) = L(s, f, χ_D)` (main's twisted functional equation, through
`liTwistNewformSign_proved`). -/
theorem epsHalf_twist_mul (hH : PrintsAnalytic.HasseConvergence)
    (hAL : NewformBadCoefficient) (hM : PrintsAnalytic.ModularNewform)
    {A : WeierstrassCurve ℚ} (hA : A.IsElliptic) {N : ℕ} [NeZero N] {f : Newform N 2}
    (hf : PrintsAnalytic.IsNewformOf A f) {w : ℤ} (hAw : PrintsAnalytic.RootNumberAt A N w)
    {π : 𝒜.Rep} (hπ : 𝒜.NewformRep f π)
    {D : ℤ} (hD : IsFundamentalDiscriminant D) (hDpos : 0 < D) (hDN : IsCoprime D (N : ℤ)) :
    𝒜.eps (𝒜.twist π D) (1 / 2) *
      (((w * (PrintsAnalytic.kroneckerNegOne D * PrintsAnalytic.kronecker D N) : ℤ)) : ℂ) = 1 := by
  have hD' : PrintsAnalytic.IsFundamentalDiscriminant D := hD
  obtain ⟨⟨_, g, hg⟩, hroot⟩ := liTwistNewformSign_proved hM hH A hA
    (PrintsAnalytic.isModular_of_isNewformOf hf) N w hAw D hD' hDN
  obtain ⟨hpos, F, hF, hFFE⟩ := hroot
  have hρ := hπ.twistRows D hD hDpos hDN
  have hm := hπ.twistPartialMatch hH hAL hM hA hf hAw hD hDpos hDN
  have hcoef : ∀ n : ℕ, 0 < n → PrintsAnalytic.lcoeff (qtwist A D) n =
      PrintsAnalytic.twistCoeff (PrintsAnalytic.nfCoeff f) D n := by
    intro n hn
    rw [TwistDictionary.twistDictionary A hA N f hf D hD' hDN n hn]
    simp only [PrintsAnalytic.twistCoeff, hf.2 n hn]
  have hFa : ∀ s : ℂ, 2 < s.re →
      F s = LSeries (PrintsAnalytic.twistCoeff (PrintsAnalytic.nfCoeff f) D) s := fun s hs =>
    (hF.2 s (by linarith)).trans
      (LSeries_congr (fun {n} hn => hcoef n (Nat.pos_of_ne_zero hn)) s)
  have hF0 : F ≠ 0 := ne_zero_of_eq_newform_L g hF.1 fun s hs =>
    (hF.2 s (by linarith)).trans
      (LSeries_congr (fun {n} hn => (hg.2 n (Nat.pos_of_ne_zero hn)).symm) s)
  have hB : ∀ p ∈ (N * D.natAbs).primeFactors, p.Prime :=
    fun p hp => Nat.prime_of_mem_primeFactors hp
  have hD0 : D.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (by omega)
  have hcl : badEuler (PrintsAnalytic.twistCoeff (PrintsAnalytic.nfCoeff f) D)
      (N * D.natAbs).primeFactors 1 ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
    have hpr := hB p hp
    have hpd : p ∣ N * D.natAbs := Nat.dvd_of_mem_primeFactors hp
    have hp' : p ∈ (D.natAbs ^ 2 * N).primeFactors := by
      refine Nat.mem_primeFactors.mpr ⟨hpr, hpd.trans ⟨D.natAbs, by ring⟩, ?_⟩
      exact mul_ne_zero (pow_ne_zero 2 hD0) (NeZero.ne N)
    have hval := hAL _ g hg.1 p hp'
    rw [hg.2 p hpr.pos, hcoef p hpr.pos] at hval
    exact one_sub_coeff_ne_zero hpr hval
  exact epsHalf_mul_eq_one hB hρ hm hcl hF.1 hF0 hFa hpos hFFE

end AutomorphicGL2

open AutomorphicGL2

/-- **Waldspurger's theorem in the curve form, from the print and the dictionary** (PROVED). -/
theorem waldspurgerW_of_dictionary (𝒜 : AutomorphicGL2) (h5 : 𝒜.WaldspurgerThm5)
    (hπ : 𝒜.PiOfNewform) (hAL : NewformBadCoefficient)
    (hM : PrintsAnalytic.ModularNewform) (hH : PrintsAnalytic.HasseConvergence) :
    WaldspurgerW := by
  intro A hA hMod hw S hS
  obtain ⟨N, hAN⟩ := PrintsAnalytic.rootNumber_iff_exists_rootNumberAt.mp hw
  obtain ⟨M, _, f, hf⟩ := hM A hA
  obtain ⟨hNM, hw1⟩ := PrintsAnalytic.eq_level_and_sign_of_rootNumberAt hf hAN
  subst hNM
  obtain ⟨π, hπf⟩ := hπ N f hf.1
  have hepsW : 𝒜.epsW π (1 / 2) = 1 := by
    have h := epsHalf_mul_newformSign hH hAL hA hf hπf
    rw [← hw1] at h
    rw [epsW_half]
    simpa using h
  have hN0 : N ≠ 0 := NeZero.ne N
  have hBN : ∀ p ∈ N.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hT : ∀ p ∈ S ∪ N.primeFactors, p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact hS p hp
    · exact hBN p hp
  have hAN' := hAN
  obtain ⟨_, F, hF, -⟩ := hAN'
  rcases h5 π hπf.central hπf.arch hepsW (S ∪ N.primeFactors) hT with
    h0 | ⟨D, hD, hDpos, hsplit, hLD⟩
  · left
    exact centralNonzero_of_partialMatch hBN hπf.rows (hπf.partialMatch hH hAL hA hf) h0
      (fun n hn => (hf.2 n hn).symm) hF
  · right
    have hsplitN : ∀ p : ℕ, p.Prime → p ∣ N → SplitsIn D p := fun p hp hpN =>
      hsplit p (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp, hpN, hN0⟩))
    have hDN : IsCoprime D (N : ℤ) := PrintsAnalytic.isCoprime_of_forall_kronecker_eq_one
      fun p hp hpN => kronecker_eq_one_of_splitsIn hp (hsplitN p hp hpN)
    have hD' : PrintsAnalytic.IsFundamentalDiscriminant D := hD
    obtain ⟨-, hroot⟩ := liTwistNewformSign_proved hM hH A hA hMod N 1 hAN D hD' hDN
    obtain ⟨_, FD, hFD, -⟩ := hroot
    have hBD : ∀ p ∈ (N * D.natAbs).primeFactors, p.Prime :=
      fun p hp => Nat.prime_of_mem_primeFactors hp
    refine ⟨D, hD, hDpos, fun p hp => hsplit p (Finset.mem_union_left _ hp), ?_⟩
    refine centralNonzero_of_partialMatch hBD (hπf.twistRows D hD hDpos hDN)
      (hπf.twistPartialMatch hH hAL hM hA hf hAN hD hDpos hDN) hLD (fun n hn => ?_) hFD
    rw [TwistDictionary.twistDictionary A hA N f hf D hD' hDN n hn]
    simp only [PrintsAnalytic.twistCoeff, hf.2 n hn]

/-- **BFH clause (ii) at sign `+1` from Waldspurger's Théorème 5 and the dictionary** (PROVED),
through step R5. -/
theorem bfhNonvanishingPos_of_dictionary (𝒜 : AutomorphicGL2) (h5 : 𝒜.WaldspurgerThm5)
    (hπ : 𝒜.PiOfNewform) (hAL : AtkinLehnerLi)
    (hM : PrintsAnalytic.ModularNewform) (hH : PrintsAnalytic.HasseConvergence) :
    BFHNonvanishingPos :=
  bfhNonvanishingPos_of_W hM hH
    (waldspurgerW_of_dictionary 𝒜 h5 hπ (newformBadCoefficient_of_atkinLehnerLi hAL) hM hH)

end ZInQ.Manuscript.RC.Ms7E21
