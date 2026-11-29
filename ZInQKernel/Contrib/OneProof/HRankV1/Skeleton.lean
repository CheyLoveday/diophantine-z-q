import ZInQKernel.Contrib.OneProof.HRankV1.Interfaces
import ZInQKernel.Contrib.TauCeti.NumberTheory.ModularForms.Newforms.NumberField

/-!
# hRank V1, Phase 1: the skeleton (P-If)

`hRankV1Target_of_interfaces` proves `HRankV1Target` from the print rows R1–R5, R6S′, R6a, the
live-row abstractions and the package statements of `Interfaces.lean`. It is the
check that the package contract composes; nothing here proves a package, except
`NewformCoeffAlgebraic`, which follows from Tau Ceti (`newformCoeffAlgebraic`).

Route, for `E = E_l` and a newform `g` of trivial character with `a_p(g) = a_p(E)` outside a
finite set (`NewformOfBCDT`), at every prime `p`, with an auxiliary prime `ℓ ≠ p`:

* `ρ_C` (Carayol, over `K' = ℚ_ℓ(ιL(α_n))`), `ρ_E` (Tate module) and `ρ_4` (R4 with `K = ℚ_ℓ`)
  are conjugate (`TraceConjOfIrreducible` over `K'`, twice, with `ρ_C` irreducible over `K'`);
* `p ∤ 6l`: `ρ_E` unramified (`GoodTraceOfSerre`, from R6S′, R6a and G1), so `v_p(M) = 0`
  (conductor clauses) and the traces at a Frobenius give `a_p(g) = a_p(E)`;
* `p = 2` or `p ∣ l` (additive): `SerreToTate` gives finite order on local inertia and a
  nontrivial element of Mathlib's inertia at every place above `p`; `v_p(M) = 0` contradicts the
  latter through `ρ_C` (unramified); `v_p(M) = 1` makes `ρ_4`, hence `ρ_E`, unipotent on local
  inertia (R4 (e), `CyclotomicLocal` (i)), so trivial there (`FiniteUnipotentTrivial`), so
  `localCond = 0 ≠ 1` (`LocalTrivialCondZero`); so `v_p(M) ≥ 2` and R5 gives
  `a_p(g) = 0 = a_p(E)`;
* `p = 3` (split multiplicative): `v₃(M) = 1` (`LocalMult`, conductor clauses), R4 (e) and
  `LocalMult` give `a₃(g) = 1 = a₃(E)`; `E` is not good at 3 (else `localCond = 0`);
* so `p ∣ M` exactly at the bad primes, and `CoefOfPrimeAgreement` (with R5) and R1 finish.

No determinant statement is used anywhere.
-/

noncomputable section

namespace ZInQ.Manuscript.PoleS12.HRankV1

open PkgI4 LadicCond HeckeRing.GL2 UpperHalfPlane ZInQ.Manuscript.PoleS12.HRankTwist.Local

/-! ## Helpers -/

/-- `AnalyticRankOne` gives R1's analytic hypotheses: an entire `F` equal to `L(E, s)` on
`Re s > 3/2` with `F(1) = 0` and `F'(1) ≠ 0`. -/
theorem value_deriv_of_analyticRankOne {E : WeierstrassCurve ℚ} (h : AnalyticRankOne E) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ s : ℂ, 3 / 2 < s.re → F s = E.LSeries s) ∧
      F 1 = 0 ∧ deriv F 1 ≠ 0 := by
  obtain ⟨F, hF, hL, ho⟩ := h
  have ha := hF.analyticAt 1
  have hz : F 1 = 0 := by
    by_contra hne
    have hzero := ha.analyticOrderAt_eq_zero.mpr hne
    rw [ho] at hzero
    exact one_ne_zero hzero
  have hd : analyticOrderAt (deriv F) 1 = 0 := by
    exact_mod_cast analyticOrderAt_deriv_of_pos ha (n := 0) (by simpa using ho)
  exact ⟨F, hF, hL, hz, ha.deriv.analyticOrderAt_eq_zero.mp hd⟩

/-- An algebraic complex number is the image of an element of `ℚ̄` under any embedding. -/
theorem exists_preimage_of_isAlgebraic (ι : Qbar →ₐ[ℚ] ℂ) {x : ℂ} (hx : IsAlgebraic ℚ x) :
    ∃ y : Qbar, ι y = x := by
  have hi : IsIntegral ℚ x := hx.isIntegral
  have hf0 : (minpoly ℚ x).map (algebraMap ℚ Qbar) ≠ 0 :=
    Polynomial.map_ne_zero (minpoly.ne_zero hi)
  have hroot : (((minpoly ℚ x).map (algebraMap ℚ Qbar)).map ι.toRingHom).IsRoot x := by
    rw [Polynomial.map_map, show ι.toRingHom.comp (algebraMap ℚ Qbar) = algebraMap ℚ ℂ from
      ι.comp_algebraMap]
    simpa [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.aeval_def] using
      minpoly.aeval ℚ x
  obtain ⟨y, hy⟩ := (IsAlgClosed.splits _).mem_range_of_isRoot hf0 hroot
  exact ⟨y, hy⟩

theorem trace_conj {K : Type*} [Field K] (h A : GL (Fin 2) K) :
    ((h * A * h⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).trace =
      (A : Matrix (Fin 2) (Fin 2) K).trace := by
  rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]

theorem unramifiedAt_of_conj {ℓ : ℕ} [Fact ℓ.Prime] {ρ₁ ρ₂ : GaloisRep ℓ 2}
    {h : GL (Fin 2) (PadicAlgCl ℓ)} (hc : ∀ σ, ρ₂.toHom σ = h * ρ₁.toHom σ * h⁻¹) {p : ℕ}
    (hu : ρ₁.UnramifiedAt p) : ρ₂.UnramifiedAt p := by
  intro v hv σ hσ
  rw [hc, hu v hv σ hσ, mul_one, mul_inv_cancel]

theorem trace_of_charpoly {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) (a b : R)
    (h : A.charpoly = Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + Polynomial.C b) :
    A.trace = a := by
  rw [Matrix.trace_eq_neg_charpoly_coeff, h]
  simp [Polynomial.coeff_X_pow, Polynomial.coeff_C]

theorem eq_intCast_of_map {K : Type*} [Field K] [CharZero K] (ι : Qbar →ₐ[ℚ] K) {a : Qbar}
    {z : ℤ} (h : ι a = (z : K)) : a = (z : Qbar) :=
  ι.toRingHom.injective (by simpa using h)

/-- **`NewformCoeffAlgebraic` holds**: Tau Ceti's coefficients of a newform of weight `≥ 2` are
algebraic integers (`HeckeRing.GL2.Newform.isIntegral_qExpansion_coeff`). -/
theorem newformCoeffAlgebraic : NewformCoeffAlgebraic := by
  intro M _ g _ n
  exact ((g.isIntegral_qExpansion_coeff (by norm_num) n).tower_top (A := ℚ)).isAlgebraic

/-! ## The two conjugacies -/

/-- `ρ_E` is conjugate to the Carayol representation `ρ_C` over `K'` (P-BN with `F = K'`). -/
theorem conj_tate (hTr : GoodTraceDictionary) (hBN : TraceConjOfIrreducible)
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (a₁ a₂ a₃ a₄ a₆ : ℤ)
    (hcoef : E.a₁ = a₁ ∧ E.a₂ = a₂ ∧ E.a₃ = a₃ ∧ E.a₄ = a₄ ∧ E.a₆ = a₆)
    (hmin : ∀ (q : ℕ) (_ : Fact q.Prime), (E.baseChange ℚ_[q]).IsMinimal ℤ_[q])
    (B : ℕ) (hB : B ≠ 0)
    (hgood : ∀ (q : ℕ) (_ : Fact q.Prime), ¬ q ∣ B →
      (E.baseChange ℚ_[q]).HasGoodReduction ℤ_[q])
    {M : ℕ} [NeZero M] (S : Finset ℕ) (ℓ : ℕ) [Fact ℓ.Prime]
    (ιL : Qbar →ₐ[ℚ] PadicAlgCl ℓ) (α β : ℕ → Qbar)
    (hαS : ∀ p : ℕ, p.Prime → p ∉ S → α p = ((E.LFunction p : ℤ) : Qbar))
    (ρC ρE : GaloisRep ℓ 2) (hC : IsCarayolRep (M := M) ℓ ιL α β ⊥ ρC)
    (hρE : IsTateRep E ℓ ρE)
    (hent : ∀ (σ : GQ) (i j : Fin 2),
      ρE.mat σ i j ∈ (⊥ : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))) :
    ∃ h : GL (Fin 2) (PadicAlgCl ℓ), ∀ σ, ρE.toHom σ = h * ρC.toHom σ * h⁻¹ := by
  have hne : B * M * ℓ ≠ 0 :=
    mul_ne_zero (mul_ne_zero hB (NeZero.ne M)) (Fact.out : ℓ.Prime).ne_zero
  refine Exists.imp (fun h hh => hh.2) (hBN ℓ (Kprime ⊥ ιL α) ρC ρE
    (S ∪ (B * M * ℓ).primeFactors) hC.1
    (fun σ i j => (bot_le : (⊥ : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) ≤ Kprime ⊥ ιL α)
      (hent σ i j)) hC.2.1 ?_)
  intro p hp hpS
  rw [Finset.mem_union, not_or] at hpS
  obtain ⟨hpS, hpB⟩ := hpS
  have hndvd : ¬ p ∣ B * M * ℓ := fun hd => hpB (Nat.mem_primeFactors.mpr ⟨hp, hd, hne⟩)
  have hpB' : ¬ p ∣ B := fun hd => hndvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _)
  have hpMℓ : ¬ p ∣ M * ℓ := fun hd => hndvd (by rw [mul_assoc]; exact dvd_mul_of_dvd_right hd _)
  have hℓp : ℓ ≠ p := fun he => hndvd (by rw [← he]; exact dvd_mul_left _ _)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hCu, hCt⟩ := hC.2.2.1 p hp hpMℓ
  obtain ⟨hEu, hEt⟩ := hTr E a₁ a₂ a₃ a₄ a₆ hcoef hmin p (hgood p ‹_› hpB') ℓ hℓp ρE hρE
  refine ⟨hCu, hEu, fun v σ hv hσ => ?_⟩
  rw [hCt v σ hv hσ, hEt v σ hv hσ, hαS p hp hpS, map_intCast]

/-- R4's `ρ_4` is conjugate to `ρ_C` over `K'` (P-BN with `F = K'`; traces from R4 (a)). -/
theorem conj_r4 (hBN : TraceConjOfIrreducible) {M : ℕ} [NeZero M] (ℓ : ℕ) [Fact ℓ.Prime]
    (ιL : Qbar →ₐ[ℚ] PadicAlgCl ℓ) (α β : ℕ → Qbar)
    (ρC ρ4 : GaloisRep ℓ 2) (hC : IsCarayolRep (M := M) ℓ ιL α β ⊥ ρC)
    (hent : ∀ (σ : GQ) (i j : Fin 2), ρ4.mat σ i j ∈ Kprime ⊥ ιL α)
    (ha : ∀ p : ℕ, p.Prime → ¬ p ∣ M * ℓ → ρ4.UnramifiedAt p ∧
      ∀ (v : ValuationSubring Qbar) (σ : GQ), LiesOver v p → IsArithFrob σ v p →
        (ρ4.mat σ).charpoly = Polynomial.X ^ 2 - Polynomial.C (ιL (α p)) * Polynomial.X +
          Polynomial.C ((p : PadicAlgCl ℓ) * ιL (β p))) :
    ∃ h : GL (Fin 2) (PadicAlgCl ℓ), ∀ σ, ρ4.toHom σ = h * ρC.toHom σ * h⁻¹ := by
  have hne : M * ℓ ≠ 0 := mul_ne_zero (NeZero.ne M) (Fact.out : ℓ.Prime).ne_zero
  refine Exists.imp (fun h hh => hh.2)
    (hBN ℓ (Kprime ⊥ ιL α) ρC ρ4 (M * ℓ).primeFactors hC.1 hent hC.2.1 ?_)
  intro p hp hpS
  have hpMℓ : ¬ p ∣ M * ℓ := fun hd => hpS (Nat.mem_primeFactors.mpr ⟨hp, hd, hne⟩)
  obtain ⟨hCu, hCt⟩ := hC.2.2.1 p hp hpMℓ
  obtain ⟨h4u, h4t⟩ := ha p hp hpMℓ
  refine ⟨hCu, h4u, fun v σ hv hσ => ?_⟩
  rw [hCt v σ hv hσ, trace_of_charpoly _ _ _ (h4t v σ hv hσ)]

/-! ## The skeleton -/

/-- **The skeleton.** `HRankV1Target` from R1 (`GZThm73NonTorsionAtLevel`), R2–R5, R6S′ and
R6a (`LocalPrints`), the hosted live-row abstractions (`NewformOfBCDT`, `CarayolAbstract`) and the
package statements of `Interfaces.lean`. -/
theorem hRankV1Target_of_interfaces
    (hR1 : HRankTwist.GZThm73NonTorsionAtLevel) (hR2 : DDTProp212a) (hR3 : Serre1972Sec56a)
    (hR4 : DDTThm31ae) (hR5 : ALThm3) (hR6 : Serre1972Sec41Rem2) (hR6a : TateThm2)
    (hNew : NewformOfBCDT) (hCar : CarayolAbstract)
    (hE : CurveLFacts) (hG1 : G1LocalGood)
    (hTate : TateRepExists) (hFrob : FrobeniusExists) (hLFrob : LocalFrobeniusExists)
    (hLIM : LocalInertiaMaps) (hST : SerreToTate)
    (hTrS : GoodTraceOfSerre) (hBN : TraceConjOfIrreducible)
    (hCC : CondConjInvariant) (hCZ : UnramifiedCondZero) (hLTC : LocalTrivialCondZero)
    (hCyc : CyclotomicLocal) (hFU : FiniteUnipotentTrivial) (hMult : LocalMult)
    (hCoef : CoefOfPrimeAgreement) : HRankV1Target := by
  have hTr : GoodTraceDictionary := hTrS hR6 hR6a hG1
  intro l hl hsf h12 hA
  obtain ⟨F, hF, hL, h1, hd⟩ := value_deriv_of_analyticRankOne hA
  obtain ⟨-, -, hunit, hrest⟩ := hE l hl hsf h12
  have hEll : (curve (l : ℚ)).IsElliptic := ⟨hunit⟩
  obtain ⟨-, ⟨a₁, a₂, a₃, a₄, a₆, e₁, e₂, e₃, e₄, e₆⟩, hmin, hgood, -, hsplit3, ha3, hadd,
    ha0, hjint⟩ := hrest
  have hcoef : (curve (l : ℚ)).a₁ = a₁ ∧ (curve (l : ℚ)).a₂ = a₂ ∧ (curve (l : ℚ)).a₃ = a₃ ∧
      (curve (l : ℚ)).a₄ = a₄ ∧ (curve (l : ℚ)).a₆ = a₆ := ⟨e₁, e₂, e₃, e₄, e₆⟩
  obtain ⟨M, hM, g, hχ, S, hS⟩ := hNew _ hEll
  let ιC : Qbar →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have hαex : ∀ n, ∃ y : Qbar, ιC y = coeffN g n :=
    fun n => exists_preimage_of_isAlgebraic ιC (newformCoeffAlgebraic M g hχ n)
  choose α hα using hαex
  have hlift : g.dirichletLift = 1 := by
    rw [Newform.dirichletLift_def, hχ]; rfl
  have hcond : g.dirichletLift.conductor = 1 :=
    DirichletCharacter.eq_one_iff_conductor_eq_one.mp hlift
  let β : ℕ → Qbar := fun n => if n.Coprime M then 1 else 0
  have hβ : ∀ n, ιC (β n) = g.dirichletLift n := by
    intro n
    rw [hlift]
    by_cases hn : n.Coprime M
    · have hu : IsUnit (n : ZMod M) := (ZMod.isUnit_iff_coprime n M).mpr hn
      have hb : β n = 1 := ite_eq_left_of_eq_true _ _ (eq_true hn)
      rw [hb, map_one, MulChar.one_apply hu]
    · have hu : ¬ IsUnit (n : ZMod M) := fun h => hn ((ZMod.isUnit_iff_coprime n M).mp h)
      have hb : β n = 0 := ite_eq_right_of_eq_false _ _ (eq_false hn)
      rw [hb, map_zero, MulChar.map_nonunit _ hu]
  have hαS : ∀ p : ℕ, p.Prime → p ∉ S → α p = (((curve (l : ℚ)).LFunction p : ℤ) : Qbar) :=
    fun p hp hpS => eq_intCast_of_map ιC (by rw [hα p, hS p hp hpS])
  have h6l : 6 * l ≠ 0 := by omega
  have hprime : ∀ (p : ℕ) [Fact p.Prime],
      coeffN g p = (((curve (l : ℚ)).LFunction p : ℤ) : ℂ) ∧
        (p ∣ M ↔ ¬ ((curve (l : ℚ)).baseChange ℚ_[p]).HasGoodReduction ℤ_[p]) := by
    intro p hpF
    have hp : p.Prime := hpF.out
    obtain ⟨ℓ, hℓ, hℓp⟩ : ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≠ p := by
      by_cases h2 : p = 2
      · exact ⟨3, Nat.prime_three, by omega⟩
      · exact ⟨2, Nat.prime_two, fun h => h2 h.symm⟩
    have : Fact ℓ.Prime := ⟨hℓ⟩
    let ιL : Qbar →ₐ[ℚ] PadicAlgCl ℓ := IsAlgClosed.lift
    obtain ⟨ρC, hC⟩ := hCar M g ℓ ιC ιL α β hχ hα hβ
    obtain ⟨ρE, hρE⟩ := (hTate (curve (l : ℚ)) ℓ).1
    have hentE := (hTate (curve (l : ℚ)) ℓ).2.1 ρE hρE
    obtain ⟨hE', hconjE⟩ := conj_tate hTr hBN (curve (l : ℚ)) a₁ a₂ a₃ a₄ a₆ hcoef hmin (6 * l) h6l
      hgood S ℓ ιL α β hαS ρC ρE hC hρE hentE
    obtain ⟨ρ4, hent4, h4a, h4e⟩ := hR4 M g ℓ ιC ιL α β hα hβ ⊥ inferInstance
    obtain ⟨h4, hconj4⟩ := conj_r4 hBN ℓ ιL α β ρC ρ4 hC hent4 h4a
    have hconj4E : ∀ σ, ρ4.toHom σ = (h4 * hE'⁻¹) * ρE.toHom σ * (h4 * hE'⁻¹)⁻¹ := by
      intro σ
      rw [hconj4, hconjE]
      group
    have hcondEq : localCond (ρE.restrictLocal p) = localCond (ρC.restrictLocal p) :=
      hCC ℓ ρC ρE hE' hconjE p
    have hcondC : localCond (ρC.restrictLocal p) = (M.factorization p : ℝ) :=
      hC.2.2.2 p (Ne.symm hℓp)
    have hM0 : M ≠ 0 := NeZero.ne M
    by_cases h6 : p ∣ 6 * l
    · have hcases : p = 3 ∨ (p = 2 ∨ p ∣ l) := by
        rcases (Nat.Prime.dvd_mul hp).mp h6 with h | h
        · have h23 : p ∣ 2 * 3 := by norm_num; exact h
          rcases (Nat.Prime.dvd_mul hp).mp h23 with h2 | h3
          · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2))
          · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3)
        · exact Or.inr (Or.inr h)
      rcases hcases with rfl | hpadd
      · -- `p = 3`: split multiplicative reduction
        obtain ⟨hcE, hcomp⟩ := hMult hR2 hCyc hLFrob hTate (curve (l : ℚ)) 3 (hsplit3 ‹_›) ℓ hℓp ρE
          hρE
        have hfac : M.factorization 3 = 1 := by
          have h' : ((M.factorization 3 : ℕ) : ℝ) = 1 := by rw [← hcondC, ← hcondEq, hcE]
          exact_mod_cast h'
        have h3M : 3 ∣ M := (Nat.Prime.dvd_iff_one_le_factorization hp hM0).mpr (by omega)
        have h9M : ¬ 3 ^ 2 ∣ M := fun h => by
          have := (Nat.Prime.pow_dvd_iff_le_factorization hp hM0).mp h
          omega
        obtain ⟨⟨χ, hχc, hχI, hχF⟩, hform⟩ := h4e 3 (Ne.symm hℓp) h3M h9M
        obtain ⟨g', -, hg'⟩ := (hform χ hχc hχI hχF).1 (by rw [hcond]; norm_num)
        have hc1 := hcomp ρ4 (h4 * hE'⁻¹) hconj4E (ιL (α 3)) χ hχc hχI hχF ⟨g', hg'⟩
        have hα3 : α 3 = ((1 : ℤ) : Qbar) := eq_intCast_of_map ιL (by rw [hc1]; simp)
        refine ⟨by rw [← hα 3, hα3, ha3]; simp, ⟨fun _ hg3 => ?_, fun _ => h3M⟩⟩
        obtain ⟨hEu, -⟩ := hTr (curve (l : ℚ)) a₁ a₂ a₃ a₄ a₆ hcoef hmin 3 hg3 ℓ hℓp ρE hρE
        have h0 := hCZ ℓ ρE 3 (Ne.symm hℓp) hEu
        rw [hcE] at h0
        norm_num at h0
      · -- `p = 2` or `p ∣ l`: additive reduction with `j` integral
        have hp3 : p ≠ 3 := by
          rintro rfl
          rcases hpadd with h | h
          · omega
          · omega
        obtain ⟨hfin, hnontriv⟩ := hST hLIM hR3 (curve (l : ℚ))
          ⟨a₁, a₂, a₃, a₄, a₆, e₁, e₂, e₃, e₄, e₆⟩ hmin p (hadd p ‹_› hpadd) (hjint p ‹_› hp3)
          ℓ hℓp ρE hρE
        have h2 : 2 ≤ M.factorization p := by
          by_contra hlt
          obtain hv | hv : M.factorization p = 0 ∨ M.factorization p = 1 := by omega
          · -- `v_p(M) = 0`: `ρ_C`, hence `ρ_E`, is unramified at `p`
            have hpM : ¬ p ∣ M := fun hdvd => by
              have := (Nat.Prime.dvd_iff_one_le_factorization hp hM0).mp hdvd
              omega
            have hpMℓ : ¬ p ∣ M * ℓ := by
              intro hdvd
              rcases (Nat.Prime.dvd_mul hp).mp hdvd with h | h
              · exact hpM h
              · exact hℓp ((Nat.prime_dvd_prime_iff_eq hp hℓ).mp h).symm
            have hEu := unramifiedAt_of_conj hconjE (hC.2.2.1 p hp hpMℓ).1
            obtain ⟨v, hv, -⟩ := hLIM p
            obtain ⟨τ, hτ, hne⟩ := hnontriv v hv
            exact hne (hEu v hv τ hτ)
          · -- `v_p(M) = 1`: R4 (e) makes `ρ_E` trivial on local inertia, so `localCond = 0`
            have hpM : p ∣ M := (Nat.Prime.dvd_iff_one_le_factorization hp hM0).mpr (by omega)
            have hp2M : ¬ p ^ 2 ∣ M := fun h => by
              have := (Nat.Prime.pow_dvd_iff_le_factorization hp hM0).mp h
              omega
            obtain ⟨⟨χ, hχc, hχI, hχF⟩, hform⟩ := h4e p (Ne.symm hℓp) hpM hp2M
            obtain ⟨g', -, hg'⟩ := (hform χ hχc hχI hχF).1 (by rw [hcond]; exact hp.one_lt.ne' ∘
              Nat.dvd_one.mp)
            have htriv : ∀ σ ∈ (inertiaSet : Set (GQp p)), ρE.restrictLocal p σ = 1 := by
              intro σ hσI
              obtain ⟨c', hc'⟩ := hg' σ
              have hε := (hCyc p ℓ (Ne.symm hℓp)).1 σ hσI
              have h4σ : ρ4.restrictLocal p σ =
                  (h4 * hE'⁻¹) * ρE.restrictLocal p σ * (h4 * hE'⁻¹)⁻¹ := hconj4E _
              rw [hχI σ hσI, hε, map_one, Units.val_one, one_mul, h4σ] at hc'
              refine hFU (PadicAlgCl ℓ) _ (g' * (h4 * hE'⁻¹)) (hfin σ hσI) ⟨c', ?_⟩
              have hgrp : g' * ((h4 * hE'⁻¹) * ρE.restrictLocal p σ * (h4 * hE'⁻¹)⁻¹) * g'⁻¹ =
                  (g' * (h4 * hE'⁻¹)) * ρE.restrictLocal p σ * (g' * (h4 * hE'⁻¹))⁻¹ := by
                group
              rw [← hgrp]
              exact hc'
            have h0 := hLTC ℓ ρE p htriv
            have h' : ((M.factorization p : ℕ) : ℝ) = 0 := by rw [← hcondC, ← hcondEq, h0]
            have h'' : M.factorization p = 0 := by exact_mod_cast h'
            omega
        have hpM : p ∣ M := (Nat.Prime.dvd_iff_one_le_factorization hp hM0).mpr (by omega)
        have h0 := ((hR5 1 le_rfl M g hχ).2 p hp hpM).2.2.1 h2
        refine ⟨?_, ⟨fun _ hgp => hadd p ‹_› hpadd (Or.inl hgp), fun _ => hpM⟩⟩
        rw [ha0 p hp hpadd]
        simpa using h0
    · -- `p ∤ 6l`: good reduction
      have hgp := hgood p ‹_› h6
      obtain ⟨hEu, hEtr⟩ := hTr (curve (l : ℚ)) a₁ a₂ a₃ a₄ a₆ hcoef hmin p hgp ℓ hℓp ρE hρE
      have hc0 : localCond (ρE.restrictLocal p) = 0 := hCZ ℓ ρE p (Ne.symm hℓp) hEu
      have hfac : M.factorization p = 0 := by
        have h' : ((M.factorization p : ℕ) : ℝ) = 0 := by rw [← hcondC, ← hcondEq, hc0]
        exact_mod_cast h'
      have hpM : ¬ p ∣ M := fun hdvd => by
        have := (Nat.Prime.dvd_iff_one_le_factorization hp hM0).mp hdvd
        omega
      have hpMℓ : ¬ p ∣ M * ℓ := by
        intro hdvd
        rcases (Nat.Prime.dvd_mul hp).mp hdvd with h | h
        · exact hpM h
        · exact hℓp ((Nat.prime_dvd_prime_iff_eq hp hℓ).mp h).symm
      obtain ⟨v, σ, hv, hσ⟩ := hFrob p hp
      have htC := (hC.2.2.1 p hp hpMℓ).2 v σ hv hσ
      have htE := hEtr v σ hv hσ
      have hιL : ιL (α p) = (((curve (l : ℚ)).LFunction p : ℤ) : PadicAlgCl ℓ) := by
        rw [← htC, ← htE]
        simp only [GaloisRep.mat, hconjE σ]
        exact (trace_conj _ _).symm
      refine ⟨by rw [← hα p, eq_intCast_of_map ιL hιL, map_intCast], ⟨fun h => absurd h hpM,
        fun h => absurd hgp h⟩⟩
  have hall := hCoef hR5 M g hχ (curve (l : ℚ)) hmin (fun q hq => (@hprime q hq).2)
    (fun p hp => (@hprime p ⟨hp⟩).1)
  exact hR1 _ hEll M g hχ hall F hF hL h1 hd

/-! ## Inhabitant checks at `l = 11` -/

/-- `l = 11` satisfies the target's (and `CurveLFacts`') hypotheses on `l`. -/
example : 0 < 11 ∧ Squarefree 11 ∧ 11 % 12 = 11 :=
  ⟨by norm_num, Irreducible.squarefree (by norm_num : Nat.Prime 11), by norm_num⟩

/-- `E_11` is an elliptic curve (`Δ ≠ 0`), so the instance-guarded clauses of `CurveLFacts` are
not vacuous at `l = 11`. -/
example : (curve (11 : ℚ)).Δ ≠ 0 := by
  simp only [ZInQ.Manuscript.curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

end ZInQ.Manuscript.PoleS12.HRankV1
