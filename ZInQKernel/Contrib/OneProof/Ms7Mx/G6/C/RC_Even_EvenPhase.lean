import ZInQKernel.Contrib.OneProof.RC.Even.EvenPhase
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_EvenSource
import ZInQKernel.Contrib.OneProof.BirchManin.TwistModel

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.Even.EvenPhase` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

noncomputable section
namespace ZInQ.Manuscript.RC.Even

open ZInQ.Manuscript ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.PrintsAnalytic
/-- **(E.10)** (tex 7968–8028; PROVED from lane RC8's PRINT `WaldspurgerCor2` and the anchor of
`L_*`). Let `g` lie in the good-Hecke eigenspace of `E` and `η = ψχ_{−σ}` at a level `N`
(`4 ∣ N`), and let `D₀, D` be positive squarefree, prime to `N`, in one unit squareclass at every
prime of `N`, with `a(D₀) ≠ 0` and `L_*(σD₀) ≠ 0`. Then
`(a(D)/a(D₀))² = ψ(D) ψ(D₀)⁻¹ · L_*(σD)/L_*(σD₀)`. -/
theorem E10_of_waldspurgerCor2NC (hW : WaldspurgerCor2) {E : WeierstrassCurve ℚ} (hE : E.IsElliptic)
    (L : CentralNormalizationNC E) (hTM : ZInQ.Manuscript.RC.BirchManin.TwistOddModel E)
    {N : ℕ} (hN : 4 ∣ N) (ψ η : DirichletCharacter ℂ N) {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) (hψη : ∀ n : ℕ, n.Coprime N → η n = ψ n * (kronecker (-σ) n : ℂ))
    {g : UpperHalfPlane → ℂ} (hg : IsInWaldspurgerEigenspace E N ψ η g) {D₀ D : ℕ}
    (hD₀ : 0 < D₀) (hD : 0 < D) (hsq₀ : Squarefree D₀) (hsq : Squarefree D)
    (hc₀ : D₀.Coprime N) (hc : D.Coprime N) (hcl : SameUnitClassesAtLevel N D D₀)
    {F₀ F : ℂ → ℂ} (hF₀ : IsLContinuation (qtwist E ((σ * D₀ : ℤ) : ℚ)) F₀)
    (hF : IsLContinuation (qtwist E ((σ * D : ℤ) : ℚ)) F) (ha₀ : hiwCoeff g D₀ ≠ 0)
    (hL₀ : L.Lstar (σ * D₀) ≠ 0) :
    (hiwCoeff g D / hiwCoeff g D₀) ^ 2 =
      ψ D * (ψ D₀)⁻¹ * (((L.Lstar (σ * D) / L.Lstar (σ * D₀) : ℚ) : ℝ) : ℂ) := by
  -- Corollaire 2 in its printed order
  have hW' := hW E hE N hN ψ η σ hσ hψη g hg D₀ D hD₀ hD hsq₀ hsq hc₀ hc hcl F₀ F hF₀ hF
  -- the anchors `L_*(σD) = √D F(1)/Ω`, `L_*(σD₀) = √D₀ F₀(1)/Ω` with one period `Ω`
  have hA := L.anchor _ (sigma_mul_ne_zero hσ hD)
    (hTM _ (ZInQ.Manuscript.RC.BirchManin.odd_sigma_mul_of_coprime hσ hN hc)) F hF
  have hA₀ := L.anchor _ (sigma_mul_ne_zero hσ hD₀)
    (hTM _ (ZInQ.Manuscript.RC.BirchManin.odd_sigma_mul_of_coprime hσ hN hc₀)) F₀ hF₀
  rw [abs_sigma_mul hσ] at hA hA₀
  simp only [period_same_sign hσ hD hD₀] at hA
  set Ω : ℝ := if 0 < σ * (D₀ : ℤ) then L.Ωp else L.Ωm with hΩdef
  have hΩ : (Ω : ℂ) ≠ 0 := by
    have : Ω ≠ 0 := by
      rw [hΩdef]
      split_ifs
      · exact L.Ωp_pos.ne'
      · exact L.Ωm_pos.ne'
    exact_mod_cast this
  have hs₀ : (Real.sqrt (D₀ : ℝ) : ℂ) ≠ 0 := by
    have : 0 < Real.sqrt (D₀ : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hD₀)
    exact_mod_cast this.ne'
  -- the reference value is nonzero
  have hF₀1 : F₀ 1 ≠ 0 := by
    intro h0
    apply hL₀
    have : (((L.Lstar (σ * D₀) : ℚ) : ℝ) : ℂ) = 0 := by rw [hA₀, h0, mul_zero, zero_div]
    exact_mod_cast this
  have hcast : (((L.Lstar (σ * D) / L.Lstar (σ * D₀) : ℚ) : ℝ) : ℂ) =
      (((L.Lstar (σ * D) : ℚ) : ℝ) : ℂ) / (((L.Lstar (σ * D₀) : ℚ) : ℝ) : ℂ) := by
    rw [Rat.cast_div, Complex.ofReal_div]
  -- divide only by the nonzero reference value; the period cancels
  rw [hcast, hA, hA₀, div_pow]
  field_simp
  linear_combination -hW'

/-- **The actual even form and its phase** (Proposition `ex:app-even-phase`, tex 7792–7811;
ELLIOT inputs). For the fixed sign `σ = ±1`, the fixed finite support `S₀` (a set of primes,
`hS₀`; it contains `2`, `EvenPhaseDataNC.two_mem`) and the positive squarefree reference `D₀` prime
to `S₀` (`hD₀S`), with `L_*(σD₀) ≠ 0` (tex 7793–7795, 7812–7815):
* `N, ψ, η, g` — the nonzero reference form: a weight-`3/2` cusp form in the full good-Hecke
  eigenspace of `E` and `η = ψχ_{−σ}`, at a level `N` (`4 ∣ N`) with prime support in `S₀`
  (`hNS`; tex 7963, 7989), with `a(D₀) ≠ 0` (Waldspurger's theta theorem and Elliot's local scalar
  type, tex 7821–7940; RC8's `WaldspurgerNonvanishing`);
* `retained` — the retained positive squarefree `D` (prime to `N`, in the unit squareclasses of
  `D₀` at every prime of the level, `retained_spec`), containing `D₀` and **the whole `S₀`
  filter** (`filter_mem`): "For every retained positive squarefree `D` in the original `S₀`
  filter" (tex 7800–7801); "In (E.10)–(E.11), `D` ranges over positive squarefree parameters in
  these same unit squareclasses at every prime of `S₀`" (tex 7816–7817); "This supplies the
  valuation and nonvanishing comparison on the whole filter. ... The comparison is proved at the
  original support `S₀` before any extra coprimality sieve `B`" (tex 2562–2566). The minimum on
  the filter after a sieve `B` (tex 8148–8155, 8193–8199) is `EvenPhaseDataNC.minimum_sieved`;
* `z` — the phase `z_D = ∏_{p ∣ cond η} η_p(u_p)` with `u_p² = D/D₀` (tex 8116–8128): a two-power
  root of unity with `z_D² = η(D/D₀) = ψ(D/D₀)` (`ψ/η = χ_{−σ}` is trivial on the local square
  `D/D₀`, tex 8136–8138);
* `rational` — the Galois comparison (tex 8086–8134, on Ramsey's algebraic model,
  tex 8041–8083): `a(D)/(a(D₀) z_D)` is fixed by every automorphism of `ℚ̄`, hence rational
  (PROVED algebra: `galois_fixed_div`, `pow_half_eq`, `mem_bot_of_fixed`).

**Non-vacuity.** (1) The retained set is not a token set: by `filter_mem` every instance retains
the whole `S₀` filter, which is infinite (`S0Filter.infinite`), so `retained` is infinite
(`EvenPhaseDataNC.retained_infinite`) and `retained = {D₀}` is impossible
(`EvenPhaseDataNC.retained_ne_singleton`); `EvenPhaseDataNC.minimum` is a minimum over a set
containing the whole `S₀` filter, and `EvenPhaseDataNC.minimum_sieved` a minimum over exactly the
filter (prime to a sieve `B`). (2) The structure is inhabited from the prints: Appendix E's
`evenPhaseData_of_prints` and `evenPhaseData_Ecurve` (PROVED from the PRINTs
`WaldspurgerNonvanishing`, `WaldspurgerCor2`, `RamseyAlgebraicModel`, BCDT, the GLUE
`HasseConvergence` and `HalfIntegralTwist`, PROVED in `RC/HalfIntegral`) build an instance whose
retained set is exactly the `S₀` filter. -/
structure EvenPhaseDataNC (E : WeierstrassCurve ℚ) (L : CentralNormalizationNC E) (σ : ℤ)
    (S₀ : Finset ℕ) (D₀ : ℕ) where
  hS₀ : ∀ p ∈ S₀, p.Prime
  hD₀S : ∀ p ∈ S₀, ¬ p ∣ D₀
  N : ℕ
  hN : 4 ∣ N
  hNS : ∀ p : ℕ, p.Prime → p ∣ N → p ∈ S₀
  ψ : DirichletCharacter ℂ N
  η : DirichletCharacter ℂ N
  hψη : ∀ n : ℕ, n.Coprime N → η n = ψ n * (kronecker (-σ) n : ℂ)
  g : UpperHalfPlane → ℂ
  hg : IsInWaldspurgerEigenspace E N ψ η g
  ha₀ : hiwCoeff g D₀ ≠ 0
  retained : Set ℕ
  retained_spec : ∀ D ∈ retained,
    0 < D ∧ Squarefree D ∧ D.Coprime N ∧ SameUnitClassesAtLevel N D D₀
  filter_mem : ∀ D, S0Filter S₀ D₀ D → D ∈ retained
  D₀_mem : D₀ ∈ retained
  z : ℕ → ℂ
  z_root : ∀ D ∈ retained, ∃ k : ℕ, z D ^ (2 ^ k) = 1
  z_sq : ∀ D ∈ retained, z D ^ 2 = ψ D * (ψ D₀)⁻¹
  rational : ∀ D ∈ retained, ∃ r : ℚ, hiwCoeff g D / hiwCoeff g D₀ = z D * (r : ℂ)

/-- `2 ∈ S₀` (PROVED): `2 ∣ 4 ∣ N` and the level has prime support in `S₀`. -/
theorem EvenPhaseDataNC.two_mem {E : WeierstrassCurve ℚ} {L : CentralNormalizationNC E} {σ : ℤ}
    {S₀ : Finset ℕ} {D₀ : ℕ} (P : EvenPhaseDataNC E L σ S₀ D₀) : 2 ∈ S₀ :=
  P.hNS 2 Nat.prime_two (dvd_trans (by norm_num) P.hN)

/-- `D₀` lies in its own `S₀` filter (PROVED; tex 7794–7795). -/
theorem EvenPhaseDataNC.D₀_filter {E : WeierstrassCurve ℚ} {L : CentralNormalizationNC E} {σ : ℤ}
    {S₀ : Finset ℕ} {D₀ : ℕ} (P : EvenPhaseDataNC E L σ S₀ D₀) : S0Filter S₀ D₀ D₀ :=
  S0Filter.self P.two_mem (P.retained_spec D₀ P.D₀_mem).1 (P.retained_spec D₀ P.D₀_mem).2.1 P.hD₀S

end ZInQ.Manuscript.RC.Even
