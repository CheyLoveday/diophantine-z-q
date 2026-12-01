import ZInQKernel.Contrib.OneProof.Ms6Final.EmptyChain.Producer
import ZInQKernel.Contrib.OneProof.CommonCoordinateLeaf.StartShapeSplit
import ZInQKernel.Contrib.CloudB3E1RingClass.CompanionField

/-!
# The moving primes of the chosen core character split

Manuscript `diophantine_zq.tex`, tex 3566 ("for split `r`"), 3677 ("Then `r` splits in `K`"),
4066.

`StartShape.MovingPrimesSplit Ψ` (every moving prime has at least two places in `K`) is the split
input of `CommonCoordinateLeaf.exists_staged_st0_genuine`. For the character of the cores,
`coreCharK hc` (the chosen witness of `CharOver`), over `K = ℚ(√k)`, `k = kfin`, it follows from
the data:

* each moving prime `r` is good for its stage inputs (`r_good`): `r ∉ Sexc`, and an arithmetic
  Frobenius at `r` fixes the inputs' square root `sqrtD`;
* `sqrtD² = D = k` (`sqrtD_sq` and `InputsOver`), so `sqrtD = ±√k`, and a Galois element fixing
  `−√k` fixes `√k`; hence `r` is good for `√k` (`goodPrime_of_sq_eq`);
* the companion fact (`k < 0`, squarefree, `k ≡ 1 mod 4`) gives `disc K = k`, and `InputsOver`
  puts every prime dividing `k` into `Sexc`, so `r` is unramified in `K`;
* a good unramified prime splits (`StartShape.two_le_placesOf_of_good`).

No Chebotarev argument is needed here: the moving primes were chosen good when the character was
built. The proof reads the Galois group of the algebraic closure as automorphisms of
`AlgebraicClosure ℚ` (for `map_neg`), and passes `√k` where the tree's split lemma takes an
element of `AlgebraicClosure ℚ`.

* `galQ_fix_of_fix_neg`, `goodPrime_of_sq_eq` (PROVED);
* **`movingPrimesSplit_coreCharK`** (PROVED): `MovingPrimesSplit (coreCharK hc).toFamily` from the
  companion fact, uniformly in `(ℓ, h, F, hc)`.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E9

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.TateWiring
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger Qbar GalQ)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf (CompanionFact)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.StartShape (MovingPrimesSplit
  two_le_placesOf_of_good)
open ZInQ.Contrib.OneProof.GenuineSelmerW (sqrtQbar sqrtQbar_sq)
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain (idxDataK coreCoefK coreCharK)
open ZInQ.Contrib.OneProof.Ms4Final (CharOver)

/-- A Galois element fixing `−s` fixes `s`. Kind: PROVED. -/
theorem galQ_fix_of_fix_neg (g : GalQ) (s : Qbar) (h : g (-s) = -s) : g s = s := by
  rw [map_neg, neg_inj] at h
  exact h

/-- **Goodness depends on the square root only up to sign**: a prime good for `t` is good for
any `s` with `s² = t²`. Kind: PROVED. -/
theorem goodPrime_of_sq_eq {E : WeierstrassCurve ℚ} {s t : Qbar} {S : Finset ℕ} {r : ℕ}
    (hg : GoodPrime E t S r) (hst : t ^ 2 = s ^ 2) : GoodPrime E s S r := by
  obtain ⟨hp, h2, hE, hS, g, hfr, hfix⟩ := hg
  refine ⟨hp, h2, hE, hS, g, hfr, ?_⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hst with rfl | rfl
  · exact hfix
  · exact galQ_fix_of_fix_neg g s hfix

/-- **The moving primes of the core character split** (tex 3566, 3677, 4066): for every
`(ℓ, h, F)` and every witness `hc` of `CharOver`, with the companion fact at `(ℓ, h)`, every
moving prime of `coreCharK hc` has at least two places in `K = ℚ(√k)`. Kind: PROVED. -/
theorem movingPrimesSplit_coreCharK {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ}
    {serre : SerreThm3} {cmj : CMjInteger} {ℓ : ℕ} {h : ℤ} {hℓ : 0 < ℓ} {F : Family}
    (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
    (hc : CharOver serre cmj hℓ (idxDataK D₀ kSel ℓ h).toRCData.kfin F) :
    MovingPrimesSplit (C := coreCoefK D₀ kSel ℓ h hℓ) (coreCharK hc).toFamily := by
  intro i
  obtain ⟨hk0, hksq, -, -, -, hk4, -⟩ := hcf
  have hIO := (Classical.choose_spec hc).2 i
  have hst : ((coreCharK hc).I i).sqrtD ^ 2 =
      sqrtQbar (idxDataK D₀ kSel ℓ h).toRCData.kfin ^ 2 := by
    rw [((coreCharK hc).I i).sqrtD_sq, sqrtQbar_sq, hIO.1]
  have hg' := goodPrime_of_sq_eq ((coreCharK hc).r_good i) hst
  have hdisc := ZInQ.Contrib.CloudB3E1RingClass.discr_quadField
    (sqrtQbar_sq (idxDataK D₀ kSel ℓ h).toRCData.kfin) hk0 hksq hk4
  exact two_le_placesOf_of_good (sqrtQbar (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (ZInQ.Contrib.OneProof.Ms4Address.finrank_companion hk0) hg'
    (by rw [hdisc]; exact fun hr => hg'.2.2.2.1 (hIO.2 _ hg'.1 hr))

end ZInQ.Contrib.OneProof.Ms7Mx.E9
