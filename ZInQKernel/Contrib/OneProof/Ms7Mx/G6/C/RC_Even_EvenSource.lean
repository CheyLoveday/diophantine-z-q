import ZInQKernel.Contrib.OneProof.RC.Even.EvenSource

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.Even.EvenSource` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

noncomputable section
namespace ZInQ.Manuscript.RC.Even

open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53 Module Submodule
attribute [local instance] Nat.fact_prime_two
/-- **The normalized central values `L_*(h)`** (tex 1826–1828, 7175–7177): fixed real and
imaginary periods `Ω⁺ = |Ω⁺|`, `|Ω⁻|` (chosen once, by `π` and the integral lattice) and rational
numbers `L_*(h)` with `L_*(h) = √|h| L(E^{(h)}, 1)/|Ω^ε|`, `ε = sign h`, for the value at `1` of
every entire continuation of `L(E^{(h)}, s)`. Its existence is GLUE: the rationality of
`√|h| L(E^{(h)},1)/Ω^ε` is the theorem of Birch and Manin on modular symbols. The anchor ties
`L_*` to the genuine `L`-series of the twists; the periods are the only free data. -/
structure CentralNormalizationNC (E : WeierstrassCurve ℚ) where
  /-- `|Ω⁺|` -/
  Ωp : ℝ
  /-- `|Ω⁻|` -/
  Ωm : ℝ
  Ωp_pos : 0 < Ωp
  Ωm_pos : 0 < Ωm
  /-- `L_*(h) ∈ ℚ` -/
  Lstar : ℤ → ℚ
  /-- `L_*(h) = √|h| F(1)/|Ω^{sign h}|` for every entire continuation `F` of `L(E^{(h)}, s)`, at
  every `h` with `E^{(h)}` the twist of `E₁` by an odd integer. -/
  anchor : ∀ h : ℤ, h ≠ 0 → (∃ c : ℤ, Odd c ∧ qtwist E (h : ℚ) = qtwist (Ecurve 1) (c : ℚ)) →
    ∀ F : ℂ → ℂ, IsLContinuation (qtwist E h) F →
    (((Lstar h : ℚ) : ℝ) : ℂ) =
      (Real.sqrt |(h : ℝ)| : ℂ) * F 1 / (((if 0 < h then Ωp else Ωm : ℝ)) : ℂ)

/-- **`L_*(h) ≠ 0` exactly when `L(E^{(h)}, 1) ≠ 0`** (tex 1825–1830, 1841–1843; PROVED from the
anchor, given one entire continuation — modularity, BCDT with Hecke's theory). This is the
`lstar_ne_zero_iff` input of the deduction skeleton. -/
theorem CentralNormalizationNC.lstar_ne_zero_iff {E : WeierstrassCurve ℚ}
    (N : CentralNormalizationNC E) {h : ℤ} (hh : h ≠ 0)
    (hT : ∃ c : ℤ, Odd c ∧ qtwist E (h : ℚ) = qtwist (Ecurve 1) (c : ℚ)) {F : ℂ → ℂ}
    (hF : IsLContinuation (qtwist E h) F) :
    N.Lstar h ≠ 0 ↔ AnalyticRank (qtwist E h) 0 := by
  have hval : (((N.Lstar h : ℚ) : ℝ) : ℂ) ≠ 0 ↔ F 1 ≠ 0 := by
    rw [N.anchor h hh hT F hF]
    have hsq : (Real.sqrt |(h : ℝ)| : ℂ) ≠ 0 := by
      have : 0 < Real.sqrt |(h : ℝ)| :=
        Real.sqrt_pos.mpr (abs_pos.mpr (Int.cast_ne_zero.mpr hh))
      exact_mod_cast this.ne'
    have hΩ : (((if 0 < h then N.Ωp else N.Ωm : ℝ)) : ℂ) ≠ 0 := by
      have : (if 0 < h then N.Ωp else N.Ωm) ≠ 0 := by
        split_ifs
        · exact N.Ωp_pos.ne'
        · exact N.Ωm_pos.ne'
      exact_mod_cast this
    constructor
    · intro h1 h0
      exact h1 (by rw [h0, mul_zero, zero_div])
    · intro h1
      exact div_ne_zero (mul_ne_zero hsq h1) hΩ
  have hcast : N.Lstar h ≠ 0 ↔ (((N.Lstar h : ℚ) : ℝ) : ℂ) ≠ 0 := by
    simp
  rw [hcast, hval]
  constructor
  · intro h1
    refine ⟨F, hF.1, hF.2, ?_⟩
    have := (hF.1.analyticAt (1 : ℂ)).analyticOrderAt_eq_zero.mpr h1
    exact_mod_cast this
  · rintro ⟨G, hGd, hGe, hGo⟩
    have hG : IsLContinuation (qtwist E h) G := ⟨hGd, hGe⟩
    rw [IsLContinuation.unique hF hG]
    have : analyticOrderAt G 1 = 0 := by exact_mod_cast hGo
    exact (hGd.analyticAt (1 : ℂ)).analyticOrderAt_eq_zero.mp this

/-- **(3.2), Proposition `ex:sec7-even-scalar`** (tex 1832–1844, 1945–1946, 1956–1957): there are
a clearing exponent `C_ev` and a bound `C`, fixed before the binary group and the support, such
that for every admissible family there is one scalar `u^{ev} ∈ Λ[1/2][G]` (its group-basis
coefficients `u g ∈ ℚ₂[[t]]`) with
* `2^{C_ev} u^{ev} ∈ Λ[G]`;
* at a corank-zero constituent, `u_h(0) = 0 ↔ L_*(h) = 0`;
* at a corank-zero constituent with `L_*(h) ≠ 0`,
  `v₂ u_h(0) = v₂ L_*(h) − 2ω(h) − s(h) + O(1)`, `|O(1)| ≤ C`.

Non-vacuity: the integrality is uniform in `b` while `u_x = Σ_g x(g) u_g`, so (3.2) is a genuine
constraint; at `b = 0` it already gives the lower bound (E.9) (`evenLowerBound_of_evenScalar32`). -/
def EvenScalar32NC (E : WeierstrassCurve ℚ) (N : ℕ) (L : CentralNormalizationNC E) : Prop :=
  ∃ Cev C : ℕ, ∀ fam : BinaryFamily N, ∃ u : (Fin fam.b → ZMod 2) → PowerSeries ℚ_[2],
    (∀ g, InLam ((2 : ℚ_[2]) ^ Cev • u g)) ∧
    (∀ x, CorankZero E (fam.h x) → (central (charEval u x) = 0 ↔ L.Lstar (fam.h x) = 0)) ∧
    (∀ x, CorankZero E (fam.h x) → L.Lstar (fam.h x) ≠ 0 →
      |(central (charEval u x)).valuation -
        (padicValRat 2 (L.Lstar (fam.h x)) - 2 * (omega (fam.h x) : ℤ) -
          (shaLen E (fam.h x) : ℤ))| ≤ C)

/-- **What Appendix E provides for one admissible family** (ELLIOT; tex 6846–7787), with the
constants `c_E, C_E, C_fix, C_g, C_r, C_e` fixed before the family:
* `u` — the single scalar `u^{ev}` of (E.4), by its group-basis coefficients (tex 7519–7526);
* `charEval_mem` — every constituent `u_x` lies in `A = Λ[1/2]`: (E.4a) from (K2) at every
  height-one prime, then the intersection of the height-one valuation rings of the normal domain
  `A` (tex 7545–7592; GLUE: Krull);
* `outer` — `2^{c_E} u^{ev} ∈ 𝒪[G]`: the free rank-two model (E.3) and the integral wedge
  (tex 7596–7599; `det_integral`);
* `const` — at a corank-zero constituent with `L_*(h) ≠ 0`, the central data of (E.6)–(E.8) with
  `v₂ u_h(0)` the central valuation of `u_x`, `v₂ L_*(h)`, `s(h)`, the active primes of `h` and the
  fixed places `prime(2N)`, the unused primes being those of the family's support `F` not dividing
  `h` (tex 7613–7787);
* `zero_iff` — at a corank-zero constituent, `u_h(0) = 0 ↔ L_*(h) = 0` (corank-zero duality,
  tex 7777–7779, 1956–1957).

The PRINT inputs behind (K1)–(K3) are Kato's (Astérisque 295): Prop. 8.12 (p. 186) with (13.1.1)
(p. 225), Thm. 13.4(1)(2) (p. 226) with 13.5(2) (p. 227), Thms. 6.6 (p. 163) and 9.7 (p. 189),
(4.2.4) (p. 143) and (12.2.1)–(12.2.3) (p. 220), stated by lane RC9 (`KatoZetaLeaf`,
`KatoThm13_5_2`); the smoothing valuation `v₂ s_F = 2e` is `padicValNat_sF_smoothing`. -/
structure EvenFamilyOutputNC (E : WeierstrassCurve ℚ) (N : ℕ) (L : CentralNormalizationNC E)
    (cE : ℕ) (CE Cfix Cg Cr Ce : ℤ) (fam : BinaryFamily N) where
  u : (Fin fam.b → ZMod 2) → PowerSeries ℚ_[2]
  charEval_mem : ∀ x, InLamHalf (charEval u x)
  outer : ∀ g, ∃ f : ℤ → ℤ_[2], ∀ n : ℕ,
    ((f n : ℤ_[2]) : ℚ_[2]) = PowerSeries.coeff n ((2 : ℚ_[2]) ^ cE • u g)
  const : ∀ x, CorankZero E (fam.h x) → L.Lstar (fam.h x) ≠ 0 →
    ∃ O : ConstituentOutput (activePrimes (fam.h x) N) (unusedPrimes fam.support (fam.h x))
      (2 * N).primeFactors CE Cfix Cg Cr Ce,
      O.len.v2u = (central (charEval u x)).valuation ∧
      O.v2L = padicValRat 2 (L.Lstar (fam.h x)) ∧ O.len.s = shaLen E (fam.h x)
  zero_iff : ∀ x, CorankZero E (fam.h x) → (central (charEval u x) = 0 ↔ L.Lstar (fam.h x) = 0)

/-- **Appendix E** (Propositions `ex:app-kato-system`, `ex:app-even-scalar`,
`ex:app-central-calibration`; ELLIOT): one choice of the constants for the fixed curve and local
types, and for every admissible family the outputs of `EvenFamilyOutputNC`. -/
def AppEOutputsNC (E : WeierstrassCurve ℚ) (N : ℕ) (L : CentralNormalizationNC E) : Prop :=
  ∃ (cE : ℕ) (CE Cfix Cg Cr Ce : ℤ), 0 ≤ CE ∧ 0 ≤ Cfix ∧ 0 ≤ Cg ∧ 0 ≤ Cr ∧ 0 ≤ Ce ∧
    ∀ fam : BinaryFamily N, Nonempty (EvenFamilyOutputNC E N L cE CE Cfix Cg Cr Ce fam)

/-- **(3.2) from Appendix E** (Proposition `ex:sec7-even-scalar`, tex 1845–1966; PROVED).
Membership in `Λ[G]`: characterwise membership and Fourier inversion give `u^{ev} ∈ Λ[1/2][G]`
without estimating the Fourier denominator; intersecting coefficientwise with the integral
`𝒪[G]` result gives `2^{c_E} u^{ev} ∈ Λ[G]` (tex 1950–1954; `inLamHalf_of_charEval`,
`E5_coefficientwise`). The central identity: (E.8) at each constituent, with the active-prime
count replaced by `ω(h)` at the cost of `2ω(N)` (`ConstituentOutput.E8`, `E8_omega`). -/
theorem evenScalar32_of_appENC {E : WeierstrassCurve ℚ} {N : ℕ} (hN : N ≠ 0)
    {L : CentralNormalizationNC E} (h : AppEOutputsNC E N L) : EvenScalar32NC E N L := by
  obtain ⟨cE, CE, Cfix, Cg, Cr, Ce, hCE, hCfix, hCg, hCr, hCe, hfam⟩ := h
  set B : ℤ := CE + ((2 * N).primeFactors.card : ℤ) * Cfix + 2 * Cg + 1 + Cr + Ce +
    2 * (N.primeFactors.card : ℤ) with hB
  refine ⟨cE, B.toNat, fun fam => ?_⟩
  obtain ⟨O⟩ := hfam fam
  refine ⟨O.u, ?_, O.zero_iff, ?_⟩
  · -- membership in `Λ[G]`: Fourier inversion, then the coefficientwise intersection (E.5)
    have hA : ∀ g, InLamHalf (O.u g) := inLamHalf_of_charEval O.u O.charEval_mem
    choose f hf using O.outer
    exact E5_coefficientwise O.u cE hA f hf
  · intro x hcz hL
    obtain ⟨CO, hv2u, hv2L, hs⟩ := O.const x hcz hL
    have h8 := CO.E8 (active_unused_disjoint N fam.support (fam.h x))
      (active_fixed_disjoint N (fam.odd x)) (unused_disjoint_fixed fam x)
    have h8' := E8_omega h8 (card_active_le_omega (fam.h x) N)
      (omega_le_card_active_add (fam.h x) hN)
    rw [hv2u, hv2L, hs] at h8'
    calc _ ≤ _ := h8'
      _ = B := by rw [hB]
      _ ≤ (B.toNat : ℤ) := Int.self_le_toNat B

/-- **(E.9)** (tex 7624–7627, 7782–7785): one constant `C` such that every odd squarefree `h`
with `L_*(h) ≠ 0` has `v₂ L_*(h) ≥ 2ω(h) + s(h) − C`. -/
def EvenLowerBoundNC (E : WeierstrassCurve ℚ) (L : CentralNormalizationNC E) : Prop :=
  ∃ C : ℤ, ∀ h : ℤ, Odd h → Squarefree h → L.Lstar h ≠ 0 →
    2 * (omega h : ℤ) + shaLen E h - C ≤ padicValRat 2 (L.Lstar h)

end ZInQ.Manuscript.RC.Even
