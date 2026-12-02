import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.Carrier
import ZInQKernel.Contrib.OneProof.RC.Skeleton.Setup

/-!
# Site helpers for the `bcdt` cut: oddness of the twist parameters

At the sites of the cut, the parameters of the twisted curves are odd by the congruence and
support conditions the sites already carry (`d ≡ 1 (mod 8)`, `2 ∤ d`). The modularity statements
for the odd quadratic twists (`OddTwistModular` and its stability lemmas) are in the carrier.

* `odd_of_mod_eight`, `odd_of_not_two_dvd` (PROVED).

Kinds: PROVED. Standard axioms.
-/

namespace ZInQ.Contrib.OneProof.Ms7Mx.BCNB

/-- Oddness from `d ≡ 1 (mod 8)`. PROVED. -/
theorem odd_of_mod_eight {d : ℤ} (h : d % 8 = 1) : Odd d :=
  Int.odd_iff.mpr (by omega)

/-- Oddness from `2 ∤ d`. PROVED. -/
theorem odd_of_not_two_dvd {d : ℤ} (h : ¬ ((2 : ℕ) : ℤ) ∣ d) : Odd d :=
  Int.not_even_iff_odd.mp fun he => h (by exact_mod_cast even_iff_two_dvd.mp he)

/-- `q^*` is odd for an odd prime `q`. PROVED. -/
theorem qstar_odd {q : ℕ} (hp : q.Prime) (h2 : q ≠ 2) : Odd (ZInQ.Manuscript.RC.qstar q) := by
  have hq : Odd (q : ℤ) := by exact_mod_cast hp.odd_of_ne_two h2
  exact (Odd.pow (by decide : Odd (-1 : ℤ))).mul hq

/-- The addresses of an admissible family are odd. PROVED. -/
theorem family_h_odd {S : Finset ℕ} {k : ℤ} {F : ZInQ.Manuscript.RC.Family}
    (hA : ZInQ.Manuscript.RC.Family.Admissible S k F) (x : ZInQ.Manuscript.RC.Addr F.b) :
    Odd (F.h x) := by
  unfold ZInQ.Manuscript.RC.Family.h
  refine Finset.prod_induction _ Odd (fun a b ha hb => ha.mul hb) odd_one ?_
  intro q hq
  obtain ⟨hp, h2, -⟩ := hA q hq
  exact (qstar_odd hp h2).pow

end ZInQ.Contrib.OneProof.Ms7Mx.BCNB
