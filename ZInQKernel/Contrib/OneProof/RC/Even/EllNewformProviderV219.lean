import ZInQKernel.Contrib.OneProof.HRankV1.RouteC.Twists
import ZInQKernel.Contrib.RC53Assist.NewformGlueG0.HeckeBridge
import ZInQKernel.Contrib.OneProof.RC.Even.KatoLSBridge
import ZInQKernel.Contrib.OneProof.RC.Even.ConstituentOutputEll
import ZInQKernel.Contrib.OneProof.HRankV1.Interfaces

/-!
# The newforms Appendix E consumes, from the newform of level `24` (App E v2.19)

Appendix E uses Theorem A of Breuil–Conrad–Diamond–Taylor only through `newform_of_bcdt`, and only at
quadratic twists of `E₁ = Ecurve 1` by odd squarefree integers: at the curves `E_l = curve l`
(`strongNewform_of_rows`, `strongNewform_of_rows_mod3_one`) and at the integral models
`twistModel c` (`newform_qtwist_ecurve_of_odd`).

* `TwistNewformProviderE1`: for every odd squarefree `c`, a newform of weight `2` and trivial character
  whose prime coefficients are those of `E₁^{(c)} = qtwist (Ecurve 1) c` outside a finite set of
  primes.
* `twistNewformProviderE1_of_es24` (PROVED): `ES24`, the newform of level `24` with the coefficients
  of `E₁`, gives the provider. Route C's `isModular_qtwist_ecurve` at `(1, c)` makes `E₁^{(c)}`
  modular, and the Hecke bridge `NewformGlueG0.exists_newform_almost_all_prime_coeff` turns the cusp
  form into a newform of trivial character with the prime coefficients of `E₁^{(c)}` outside a finite
  set.
* `newform_of_provider` (PROVED): the provider at a curve equal to some `E₁^{(c)}`, in the form of
  `newform_of_bcdt`. The minimality and good-reduction hypotheses of `newform_of_bcdt` are kept, so
  that each call site changes only in its head constant and the twist parameter; they are not used.
* `curve_eq_qtwist_ecurve_one`, `twistModel_map_eq_qtwist_one`, `newform_curve_of_provider` (PROVED):
  `E_l = E₁^{(l)}` and `twistModel c = E₁^{(c)}` over `ℚ`, and the provider at `E_l`.

Kind: PROVED.
-/

namespace ZInQ.Manuscript.RC.Even.NewformProvider

open ZInQ.Manuscript.PoleS12.HRankV1 ZInQ.Contrib.CloudB3RC53 HeckeRing.GL2

/-- **The newforms at the quadratic twists of `E₁`**: for every odd squarefree `c`, a newform of
weight `2` and trivial character with `a_p = a_p(E₁^{(c)})` at every prime `p` outside a finite set.
-/
def TwistNewformProviderE1 : Prop :=
  ∀ c : ℤ, Squarefree c → Odd c →
    ∃ (M : ℕ) (_ : NeZero M) (g : Newform M 2), g.χ = 1 ∧
      ∃ S : Finset ℕ, ∀ p : ℕ, p.Prime → p ∉ S →
        coeffN g p = (((qtwist (Ecurve 1) (c : ℚ)).LFunction p : ℤ) : ℂ)

/-- **The provider from the newform of level `24`** (route C). PROVED. -/
theorem twistNewformProviderE1_of_es24 (hES : ES24) : TwistNewformProviderE1 := by
  intro c hsq hodd
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact absurd hodd (by decide)
  obtain ⟨N, hN, f, hf⟩ := isModular_qtwist_ecurve hES 1 c
    (by rw [Nat.cast_one, one_mul]; exact hsq) (by rw [Nat.cast_one, one_mul]; exact hodd)
  obtain ⟨M, hM, g, -, hgχ, S, hS⟩ :=
    ZInQ.Contrib.RC53Assist.NewformGlueG0.exists_newform_almost_all_prime_coeff
      (qtwist (Ecurve 1) (c : ℚ)) (ZInQ.Manuscript.RC.Even.qtwist_ecurve_isElliptic one_ne_zero hc0)
      N hN f hf
  exact ⟨M, hM, g, hgχ, S, hS⟩

/-- **The newform of a curve equal to a twist `E₁^{(c)}`**, from the provider, in the form of
`newform_of_bcdt` (whose minimality and good-reduction hypotheses are kept and not used). PROVED. -/
theorem newform_of_provider (hNP : TwistNewformProviderE1) (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (_hmin : ∀ (q : ℕ) (_ : Fact q.Prime), (E.baseChange ℚ_[q]).IsMinimal ℤ_[q])
    (_B : Finset ℕ)
    (_hB : ∀ (p : ℕ) (_ : Fact p.Prime), p ∉ _B → (E.baseChange ℚ_[p]).HasGoodReduction ℤ_[p])
    (c : ℤ) (hc : Squarefree c) (hco : Odd c) (hE : E = qtwist (Ecurve 1) (c : ℚ)) :
    ∃ (M : ℕ) (_ : NeZero M) (g : Newform M 2), g.χ = 1 ∧
      ∃ S : Finset ℕ, ∀ p : ℕ, p.Prime → p ∉ S → coeffN g p = ((E.LFunction p : ℤ) : ℂ) := by
  subst hE
  exact hNP c hc hco

/-- `E_l = E₁^{(l)}` over `ℚ`. PROVED (as in route C's `newformOfCurves_of_es24`). -/
theorem curve_eq_qtwist_ecurve_one (l : ℕ) :
    curve (l : ℚ) = qtwist (Ecurve 1) (((l : ℤ)) : ℚ) := by
  rw [RouteC.curve_eq_qtwist (l : ℚ)]
  simp only [Ecurve, Nat.cast_one, Int.cast_natCast]

/-- `twistModel c = E₁^{(c)}` over `ℚ`. PROVED, from `KatoLS.qtwist_ecurve_eq` at `ℓ = 1`. -/
theorem twistModel_map_eq_qtwist_one (c : ℤ) :
    (ZInQ.Manuscript.RC.Even.ExpStar.twistModel c).map (Int.castRingHom ℚ) =
      qtwist (Ecurve 1) (c : ℚ) := by
  rw [ZInQ.Manuscript.RC.Even.KatoLS.qtwist_ecurve_eq 1 c, Nat.cast_one, one_mul]
  rfl

/-- **The newform of `E_l`** for `l` odd and squarefree, from the provider, in the form of
`newform_of_bcdt` at `curve l`. PROVED. -/
theorem newform_curve_of_provider (hNP : TwistNewformProviderE1) (l : ℕ) (hsf : Squarefree l)
    (h2l : ¬ 2 ∣ l) [(curve (l : ℚ)).IsElliptic]
    (hmin : ∀ (q : ℕ) (_ : Fact q.Prime), ((curve (l : ℚ)).baseChange ℚ_[q]).IsMinimal ℤ_[q])
    (B : Finset ℕ)
    (hB : ∀ (p : ℕ) (_ : Fact p.Prime), p ∉ B →
      ((curve (l : ℚ)).baseChange ℚ_[p]).HasGoodReduction ℤ_[p]) :
    ∃ (M : ℕ) (_ : NeZero M) (g : Newform M 2), g.χ = 1 ∧
      ∃ S : Finset ℕ, ∀ p : ℕ, p.Prime → p ∉ S →
        coeffN g p = (((curve (l : ℚ)).LFunction p : ℤ) : ℂ) :=
  newform_of_provider hNP (curve (l : ℚ)) hmin B hB (l : ℤ) (Int.squarefree_natCast.mpr hsf)
    ((Int.odd_coe_nat l).mpr (Nat.odd_iff.mpr (by omega))) (curve_eq_qtwist_ecurve_one l)

end ZInQ.Manuscript.RC.Even.NewformProvider
