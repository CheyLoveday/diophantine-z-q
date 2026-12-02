import ZInQKernel.Contrib.OneProof.RC.O7Actual.Family
import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Ternary.StageForm

/-!
# The stage form of an actual stage

For an actual stage whose weights are the Schwartz weights (`hf`, `hχN`, `hm`, `hη`), and a
predicate `Good` on primes that excludes the primes of `2 m N ell` (`hgood`), the stage series
`∑_n φ(θ(m n)) qⁿ` is the q-expansion of a form of weight `3/2` whose level primes are not good and
whose character is `± φ(η(r))` at good primes `r` (`stageAt_form`). This is the `form` clause of
the odd stage, read through any ring map `φ` to `ℂ`.
-/

noncomputable section

open Complex
open scoped UpperHalfPlane

namespace ZInQ.Contrib.OneProof.Ms3HalfWeight.Ternary

open ZInQ.Contrib.OneProof.Ms3HalfWeight
open ZInQ.Manuscript.RC
open ZInQ.Manuscript.RC.Adelic ZInQ.Manuscript.RC.Eichler ZInQ.Manuscript.RC.ThetaJoin

/-- **The `form` clause for an actual stage with Schwartz weights.** -/
theorem stageAt_form {O : Type} [CommRing O] [Nontrivial O] {N₀ M₀ : ℕ} {hN₀ : 0 < N₀} {m₀ : ℤ}
    (st : O7Actual.StageAt O N₀ M₀ hN₀ m₀) [Fact st.ell.Prime] (φ : O →+* ℂ) (Good : ℕ → Prop)
    (C : LevelRoots O N₀) (mm : ℕ) (hne : 2 * mm * N₀ * st.ell ≠ 0)
    (χ : FiniteUnits (levelOrder st.ell st.mod_four N₀ hN₀) →* Oˣ)
    (hχ : NormCovariance (schwartzPhase C mm hne) (localFactor st.mod_four C mm) χ)
    (hf : ∀ z x, st.weights.f z x = weightAt (schwartzPhase C mm hne)
      (localFactor st.mod_four C mm) (classRepresentative z) x)
    (hχN : ∀ z, st.weights.χN z = (χ (classRepresentative z) : O))
    (hm : st.weights.m = mm)
    (hη : ∀ r, st.weights.η r = (schwartzPhase C mm hne).eta mm r)
    (hgood : ∀ r, Good r → r.Prime ∧ ¬ r ∣ 2 * mm * N₀ * st.ell) :
    ∃ (N : ℕ) (_ : NeZero N) (ψ : DirichletCharacter ℂ (4 * N)) (g : Wt32 N ψ),
      HasQSeries g.toFun
        (fun n => φ (Visibility.thetaCoeff st.visibility ((st.weights.m * n : ℕ) : ℚ))) ∧
      (∀ q, q.Prime → q ∣ 4 * N → ¬ Good q) ∧
      ∀ r, Good r → ψ (r : ZMod (4 * N)) = φ (st.weights.η r) ∨
        ψ (r : ZMod (4 * N)) = -φ (st.weights.η r) := by
  classical
  let _ : Fintype (ClassSet (levelOrder st.ell st.mod_four N₀ hN₀)) := st.visibility.fintypeX
  set cz : ClassSet (levelOrder st.ell st.mod_four N₀ hN₀) → O := fun z =>
    ((Odd.c0 / Nat.card (st.visibility.G z) : ℕ) : O) * (st.u z : O) with hcz
  obtain ⟨N, hN, ψ, g, hq, hlev, hchar⟩ :=
    stage_form st.mod_four hN₀ C mm hne φ χ hχ cz
  refine ⟨N, hN, ψ, g, ?_, ?_, ?_⟩
  · -- the coefficients
    convert hq using 2 with n
    unfold systemCoeff Visibility.thetaCoeff
    rw [map_sum]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    have hk : ((st.weights.m * n : ℕ) : ℚ) = (mm : ℚ) * n := by rw [hm]; push_cast; ring
    have hco : ∑ᶠ (x : QuaternionAlgebra ℚ (-1) 0 (-(st.ell : ℚ)))
        (_ : x ∈ {x : QuaternionAlgebra ℚ (-1) 0 (-(st.ell : ℚ)) |
          x.re = 0 ∧ Visibility.nrd x = ((st.weights.m * n : ℕ) : ℚ)}), st.visibility.f z x =
        coefficientAt (schwartzPhase C mm hne) (localFactor st.mod_four C mm)
          (classRepresentative z) ((mm : ℚ) * n) := by
      rw [hk]
      unfold coefficientAt sphere
      exact finsum_congr (fun x => finsum_congr (fun _ => hf z x))
    rw [hco]
    change φ (((Odd.c0 / Nat.card (st.visibility.G z) : ℕ) : O) * (st.u z : O) *
      st.weights.χN z * _) = _
    rw [hχN z, hcz]
    simp only [map_mul]
  · intro q hq hqd hg
    exact (hgood q hg).2 (hlev q hq hqd)
  · intro r hr
    obtain ⟨hrp, hrd⟩ := hgood r hr
    have hcop : r.Coprime (2 * mm * N₀ * st.ell) := (Nat.Prime.coprime_iff_not_dvd hrp).2 hrd
    have hK : r.Coprime (stageModulus mm N₀ st.ell) := by
      unfold stageModulus
      have h2 : r.Coprime 2 := Nat.Coprime.coprime_dvd_right ⟨mm * N₀ * st.ell, by ring⟩ hcop
      have h4 : r.Coprime 4 := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num]; exact Nat.Coprime.pow_right 2 h2
      exact Nat.Coprime.mul_right h4 (Nat.Coprime.coprime_dvd_right ⟨2, by ring⟩ hcop)
    have hAway : (schwartzPhase C mm hne).Away r := away_of_coprime_modulus C mm hne r hK
    have hodd : Odd r := odd_of_coprime_four_mul (a := mm * N₀ * st.ell) hK
    have heta : φ (st.weights.η r) = stageChar C mm hne φ (r : ZMod (stageModulus mm N₀ st.ell)) *
        ((ZMod.χ₄ (r : ZMod 4) : ℤ) : ℂ) * ((jacobiSym mm r : ℤ) : ℂ) := by
      rw [hη, stageChar_natCast C mm hne φ r hK]
      unfold PhaseData.eta PhaseData.phase
      simp only [hAway, ↓reduceIte, ↓reduceDIte]
      rw [map_mul, jacobiSym.neg _ hodd]
      push_cast
      rw [map_mul, map_intCast, map_intCast]
      ring
    have hχ4 : ZMod.χ₄ (r : ZMod 4) = 1 ∨ ZMod.χ₄ (r : ZMod 4) = -1 := by
      rw [ZMod.χ₄_nat_eq_if_mod_four]
      have : r % 2 = 1 := Nat.odd_iff.1 hodd
      simp only [this, one_ne_zero, ↓reduceIte]
      split_ifs <;> simp
    rw [heta]
    rcases hchar r hcop with h1 | h1 <;> rcases hχ4 with h4 | h4 <;>
      simp only [h1, h4, Int.cast_one, Int.cast_neg, mul_one, mul_neg] <;>
      first
      | (left; ring1)
      | (right; ring1)

end ZInQ.Contrib.OneProof.Ms3HalfWeight.Ternary
