import ZInQKernel.Contrib.OneProof.HRankV1.Skeleton
import ZInQKernel.Contrib.OneProof.RC.Even.EllNewformOfBCDT
import ZInQKernel.Contrib.OneProof.RC.Even.EllCarayolAbstract
import ZInQKernel.Contrib.OneProof.HRankV1.Curve
import ZInQKernel.Contrib.OneProof.HRankV1.LFunctionEuler
import ZInQKernel.Contrib.OneProof.HRankV1.LocAlg
import ZInQKernel.Contrib.OneProof.HRankV1.LocalInertia
import ZInQKernel.Contrib.OneProof.HRankV1.Frobenius
import ZInQKernel.Contrib.OneProof.HRankV1.TateRep
import ZInQKernel.Contrib.OneProof.HRankV1.TraceConj
import ZInQKernel.Contrib.OneProof.HRankV1.Coef
import ZInQKernel.Contrib.OneProof.HRankV1.LocalMult
import ZInQKernel.Contrib.OneProof.RC.Even.EllCurveFactsMod6
import ZInQKernel.Contrib.CloudB3RC53.Basic

/-!
# The newform of `E_l`, with every coefficient

`strongNewform_of_rows`: for `l > 0` squarefree, odd, with `l ≡ 2 (mod 3)`, there is a newform
`g` of weight `2`, level `M` and trivial character with `q ∣ M` exactly at the primes of bad
reduction of `E_l` and `a_n(g) = a_n(E_l)` (the Dirichlet coefficients of `L(E_l, s)`) for every
`n > 0`. `strongNewform_of_rows_adm` is the case of admissible `l` (`l ≡ 11 (mod 12)`).

The proof is the first part of the hRank skeleton (`HRankV1.hRankV1Target_of_interfaces`), up to
the coefficient agreement it feeds to Gross–Zagier; Gross–Zagier itself is not used. The inputs
are the same print rows (Theorem A of Breuil–Conrad–Diamond–Taylor, R2–R5, R6S′, R6a and
`carayolThmAFrob`) and the proved packages of `HRankV1.hRankV1Target_of_rows`, except that
`NewformOfBCDT` and `CarayolAbstract` are proved here (`newform_of_bcdt`, `carayolAbstract_holds`),
so that the row `carayolThmAFrob` enters through its statement module only. The facts
on `E_l` (`curve_facts`) are re-proved under the conditions their proofs use: the skeleton's
`l ≡ 11 (mod 12)` enters only through `l` odd and `l ≡ 2 (mod 3)` (split multiplicative
reduction at `3`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.StrongNewform

open PkgI4 LadicCond HeckeRing.GL2 UpperHalfPlane ZInQ.Manuscript.PoleS12.HRankTwist.Local
open ZInQ.Manuscript.PoleS12.HRankV1 ZInQ.Manuscript.RC.Even.CurveMod6

/-- **The newform of `E_l` from the package statements.** The skeleton's argument, stopped at the
coefficient agreement for all `n > 0` (`CoefOfPrimeAgreement`), with the conductor clause. -/
theorem strongNewform_of_interfaces
    (hR2 : DDTProp212a) (hR3 : Serre1972Sec56a)
    (hR4 : DDTThm31ae) (hR5 : ALThm3) (hR6 : Serre1972Sec41Rem2) (hR6a : TateThm2)
    (hCar : CarayolAbstract) (hG1 : G1LocalGood)
    (hTate : TateRepExists) (hFrob : FrobeniusExists) (hLFrob : LocalFrobeniusExists)
    (hLIM : LocalInertiaMaps) (hST : SerreToTate)
    (hTrS : GoodTraceOfSerre) (hBN : TraceConjOfIrreducible)
    (hCC : CondConjInvariant) (hCZ : UnramifiedCondZero) (hLTC : LocalTrivialCondZero)
    (hCyc : CyclotomicLocal) (hFU : FiniteUnipotentTrivial) (hMult : LocalMult)
    (hCoef : CoefOfPrimeAgreement) (l : ℕ) (hl : 0 < l) (hsf : Squarefree l)
    (h2l : ¬ 2 ∣ l) (hl3 : l % 3 = 2)
    (hNew : ∃ (M : ℕ) (_ : NeZero M) (g : Newform M 2), g.χ = 1 ∧
      ∃ S : Finset ℕ, ∀ p : ℕ, p.Prime → p ∉ S →
        coeffN g p = (((curve (l : ℚ)).LFunction p : ℤ) : ℂ)) :
    ∃ (M : ℕ) (_ : NeZero M) (g : Newform M 2), g.χ = 1 ∧
      (∀ (q : ℕ) (_ : Fact q.Prime),
        ¬ ((curve (l : ℚ)).baseChange ℚ_[q]).HasGoodReduction ℤ_[q] → q ∣ M) ∧
      (∀ (q : ℕ) (_ : Fact q.Prime),
        q ∣ M ↔ ¬ ((curve (l : ℚ)).baseChange ℚ_[q]).HasGoodReduction ℤ_[q]) ∧
      ∀ n : ℕ, 0 < n → coeffN g n = (((curve (l : ℚ)).LFunction n : ℤ) : ℂ) := by
  have hTr : GoodTraceDictionary := hTrS hR6 hR6a hG1
  obtain ⟨-, -, hunit, hrest⟩ := curve_facts_of_mod6 l hl hsf h2l hl3
  have hEll : (curve (l : ℚ)).IsElliptic := ⟨hunit⟩
  obtain ⟨-, ⟨a₁, a₂, a₃, a₄, a₆, e₁, e₂, e₃, e₄, e₆⟩, hmin, hgood, -, hsplit3, ha3, hadd,
    ha0, hjint⟩ := hrest
  have hcoef : (curve (l : ℚ)).a₁ = a₁ ∧ (curve (l : ℚ)).a₂ = a₂ ∧ (curve (l : ℚ)).a₃ = a₃ ∧
      (curve (l : ℚ)).a₄ = a₄ ∧ (curve (l : ℚ)).a₆ = a₆ := ⟨e₁, e₂, e₃, e₄, e₆⟩
  obtain ⟨M, hM, g, hχ, S, hS⟩ := hNew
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
        -- `3 ∣ M` again, from the unramified clause alone: otherwise `ρ_C`, hence `ρ_E`, is
        -- unramified at `3`, and `localCond (ρ_E) = 0`, against `LocalMult`'s `1`
        have h3M' : 3 ∣ M := by
          by_contra h3
          have hpMℓ : ¬ 3 ∣ M * ℓ := by
            intro hdvd
            rcases (Nat.Prime.dvd_mul hp).mp hdvd with h | h
            · exact h3 h
            · exact hℓp ((Nat.prime_dvd_prime_iff_eq hp hℓ).mp h).symm
          have hEu := unramifiedAt_of_conj hconjE (hC.2.2.1 3 hp hpMℓ).1
          have h0 := hCZ ℓ ρE 3 (Ne.symm hℓp) hEu
          rw [hcE] at h0
          norm_num at h0
        have h9M : ¬ 3 ^ 2 ∣ M := fun h => by
          have := (Nat.Prime.pow_dvd_iff_le_factorization hp hM0).mp h
          omega
        obtain ⟨⟨χ, hχc, hχI, hχF⟩, hform⟩ := h4e 3 (Ne.symm hℓp) h3M h9M
        obtain ⟨g', -, hg'⟩ := (hform χ hχc hχI hχF).1 (by rw [hcond]; norm_num)
        have hc1 := hcomp ρ4 (h4 * hE'⁻¹) hconj4E (ιL (α 3)) χ hχc hχI hχF ⟨g', hg'⟩
        have hα3 : α 3 = ((1 : ℤ) : Qbar) := eq_intCast_of_map ιL (by rw [hc1]; simp)
        refine ⟨by rw [← hα 3, hα3, ha3]; simp, ⟨fun _ hg3 => ?_, fun _ => h3M'⟩⟩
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
  exact ⟨M, hM, g, hχ, fun q hq => (@hprime q hq).2.2, fun q hq => (@hprime q hq).2, hall⟩

/-- **The newform of `E_l`, from the rows.** For `l > 0` squarefree, odd, with `l ≡ 2 (mod 3)`:
a newform of weight `2`, level `M` and trivial character, with `q ∣ M` exactly at the bad primes
of `E_l` (the direction "bad at `q` implies `q ∣ M`" stated separately) and `a_n(g) = a_n(E_l)`
for every `n > 0`. The inputs are Theorem A of Breuil–Conrad–Diamond–Taylor, R2–R5, R6S′, R6a
and `carayolThmAFrob`; the packages are those of `HRankV1.hRankV1Target_of_rows`, with
`newform_of_bcdt` and `carayolAbstract_holds` for `NewformOfBCDT` and `CarayolAbstract`. -/
theorem strongNewform_of_rows
    (bcdtThmAPrinted : ZInQ.Manuscript.PoleS12.HRankTwist.BCDT.BCDTThmAPrinted)
    (ddtProp212a : DDTProp212a) (serre1972Sec56a : Serre1972Sec56a)
    (ddtThm31ae : DDTThm31ae) (alThm3 : ALThm3)
    (serre1972Sec41Rem2Trace : Serre1972Sec41Rem2) (tate1974Thm2 : TateThm2)
    (carayolThmAFrob : CarayolRefold.CarayolThmAFrob) (l : ℕ) (hl : 0 < l)
    (hsf : Squarefree l) (h2l : ¬ 2 ∣ l) (hl3 : l % 3 = 2) :
    ∃ (M : ℕ) (_ : NeZero M) (g : Newform M 2), g.χ = 1 ∧
      (∀ (q : ℕ) (_ : Fact q.Prime),
        ¬ ((ZInQ.Contrib.CloudB3RC53.Ecurve l).baseChange ℚ_[q]).HasGoodReduction ℤ_[q] →
          q ∣ M) ∧
      (∀ (q : ℕ) (_ : Fact q.Prime),
        q ∣ M ↔ ¬ ((ZInQ.Contrib.CloudB3RC53.Ecurve l).baseChange ℚ_[q]).HasGoodReduction ℤ_[q]) ∧
      ∀ n : ℕ, 0 < n →
        coeffN g n = (((ZInQ.Contrib.CloudB3RC53.Ecurve l).LFunction n : ℤ) : ℂ) := by
  have hfacts := curve_facts_of_mod6 l hl hsf h2l hl3
  have hEll : (curve (l : ℚ)).IsElliptic := ⟨hfacts.2.2.1⟩
  obtain ⟨-, -, hmin, hgood, -⟩ := hfacts.2.2.2
  have hB : ∀ (p : ℕ) (_ : Fact p.Prime), p ∉ (6 * l).primeFactors →
      ((curve (l : ℚ)).baseChange ℚ_[p]).HasGoodReduction ℤ_[p] := fun p hp hpB =>
    hgood p hp (fun h => hpB (Nat.mem_primeFactors.mpr ⟨hp.out, h, by omega⟩))
  exact strongNewform_of_interfaces ddtProp212a serre1972Sec56a ddtThm31ae alThm3
    serre1972Sec41Rem2Trace tate1974Thm2
    (carayolAbstract_holds carayolThmAFrob) g1LocalGood_holds tateRepExists_holds
    frobeniusExists_holds localFrobeniusExists_holds localInertiaMaps_holds serreToTate_holds
    goodTraceOfSerre_holds traceConjOfIrreducible_holds condConjInvariant_holds
    unramifiedCondZero_holds localTrivialCondZero_holds cyclotomicLocal_holds
    finiteUnipotentTrivial_holds localMult_holds
    (coefOfPrimeAgreement_holds lFunctionEulerQ_holds) l hl hsf h2l hl3
    (newform_of_bcdt bcdtThmAPrinted (curve (l : ℚ)) hmin (6 * l).primeFactors hB)

/-- `strongNewform_of_rows` for admissible `l` (`l > 0` squarefree with `l ≡ 11 (mod 12)`). -/
theorem strongNewform_of_rows_adm
    (bcdtThmAPrinted : ZInQ.Manuscript.PoleS12.HRankTwist.BCDT.BCDTThmAPrinted)
    (ddtProp212a : DDTProp212a) (serre1972Sec56a : Serre1972Sec56a)
    (ddtThm31ae : DDTThm31ae) (alThm3 : ALThm3)
    (serre1972Sec41Rem2Trace : Serre1972Sec41Rem2) (tate1974Thm2 : TateThm2)
    (carayolThmAFrob : CarayolRefold.CarayolThmAFrob) (l : ℕ)
    (hAdm : ZInQ.Contrib.CloudB3RC53.Adm l) :
    ∃ (M : ℕ) (_ : NeZero M) (g : Newform M 2), g.χ = 1 ∧
      (∀ (q : ℕ) (_ : Fact q.Prime),
        ¬ ((ZInQ.Contrib.CloudB3RC53.Ecurve l).baseChange ℚ_[q]).HasGoodReduction ℤ_[q] →
          q ∣ M) ∧
      (∀ (q : ℕ) (_ : Fact q.Prime),
        q ∣ M ↔ ¬ ((ZInQ.Contrib.CloudB3RC53.Ecurve l).baseChange ℚ_[q]).HasGoodReduction ℤ_[q]) ∧
      ∀ n : ℕ, 0 < n →
        coeffN g n = (((ZInQ.Contrib.CloudB3RC53.Ecurve l).LFunction n : ℤ) : ℂ) := by
  obtain ⟨hl, hsf, h12⟩ := hAdm
  exact strongNewform_of_rows bcdtThmAPrinted ddtProp212a serre1972Sec56a ddtThm31ae alThm3
    serre1972Sec41Rem2Trace tate1974Thm2 carayolThmAFrob l hl hsf (by omega) (by omega)

/-- The cusp form underlying the newform of `strongNewform_of_rows` (Tau Ceti's `Newform M 2`
extends the cusp forms on `Γ₁(M)`): same level `M`, same `q`-expansion coefficients. -/
theorem strongNewform_cuspForm
    (bcdtThmAPrinted : ZInQ.Manuscript.PoleS12.HRankTwist.BCDT.BCDTThmAPrinted)
    (ddtProp212a : DDTProp212a) (serre1972Sec56a : Serre1972Sec56a)
    (ddtThm31ae : DDTThm31ae) (alThm3 : ALThm3)
    (serre1972Sec41Rem2Trace : Serre1972Sec41Rem2) (tate1974Thm2 : TateThm2)
    (carayolThmAFrob : CarayolRefold.CarayolThmAFrob) (l : ℕ) (hl : 0 < l)
    (hsf : Squarefree l) (h2l : ¬ 2 ∣ l) (hl3 : l % 3 = 2) :
    ∃ (M : ℕ) (_ : NeZero M) (g : Newform M 2), g.χ = 1 ∧
      (∀ (q : ℕ) (_ : Fact q.Prime),
        q ∣ M ↔ ¬ ((ZInQ.Contrib.CloudB3RC53.Ecurve l).baseChange ℚ_[q]).HasGoodReduction ℤ_[q]) ∧
      ∀ n : ℕ, 0 < n → (UpperHalfPlane.qExpansion 1 g.toCuspForm).coeff n =
        (((ZInQ.Contrib.CloudB3RC53.Ecurve l).LFunction n : ℤ) : ℂ) := by
  obtain ⟨M, hM, g, hχ, -, hiff, hall⟩ := strongNewform_of_rows bcdtThmAPrinted ddtProp212a
    serre1972Sec56a ddtThm31ae alThm3 serre1972Sec41Rem2Trace tate1974Thm2 carayolThmAFrob l hl
    hsf h2l hl3
  exact ⟨M, hM, g, hχ, hiff, hall⟩

end ZInQ.Manuscript.RC.Even.StrongNewform
