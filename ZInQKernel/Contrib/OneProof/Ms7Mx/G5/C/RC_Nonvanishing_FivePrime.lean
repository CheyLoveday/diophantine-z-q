import ZInQKernel.Contrib.OneProof.RC.Nonvanishing.FivePrime
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_X_CloudB3RC53_GenusOdd_LstarBridge
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_RC_Even_EvenSource
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_RC_Nonvanishing_FromPrintsAnalytic
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_RC_PrintsAnalytic_HoffsteinLuo
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_RC_Wiring_Data
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Rows
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3b.SerreCut
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.Serre
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.Carrier
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.LeafA
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.ModNewformOdd
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.SitesNB

/-!
# Edition B copy of `ZInQKernel.Contrib.OneProof.RC.Nonvanishing.FivePrime`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows, Serre's printed theorem or BCDT's Theorem A, over the leaves
`GenusLeavesNB` (rows 6 and 9 at their consumed instances, the prints `BCNB.PrintsNB`) and the
narrowed binders `G3b.SerreSL2At` and `BCNB.OddModular` (modularity at the odd twists),
with the patch records of the edition, each renamed with the suffix `NB`; every other line
verbatim.
-/

namespace ZInQ.Manuscript.RC.Nonvanishing

open ZInQ.Manuscript ZInQ.Manuscript.PoleS12 ZInQ.Contrib.CloudB3RC53 SignedUnitFilter
/-- **Proposition `ex:app-five-prime`** (App G, tex 10001–10033; PROVED from the prints). Let `A/ℚ`
be an elliptic curve (modular by BCDT), `S` a finite set of primes containing `2` and every prime
at which the model of `A` is not good, and `B` a finite exclusion set of primes. In every signed
unit filter at `S` of even root number there is a signed odd squarefree parameter `u`, prime to
`S ∪ B`, with `L(A^{(u)}, 1) ≠ 0` and `ω(u) ≤ r + 1`, where `r` is the Hoffstein–Luo bound
(`r = 4` in the print: `fivePrime_fourNB`). Only the intermediate parameter `d` is fundamental;
`u` itself need not be (its field discriminant may be `4u`). No bound on the size of `u` is
asserted. The hypothesis `3 ∈ S` of the manuscript is not needed here (it enters the root-number
check, `rootNumber_of_mem`). -/
theorem fivePrimeNB {r : ℕ} (hHL : HoffsteinLuoBound r) (hTS : BFHTwistSign)
    {A : WeierstrassCurve ℚ} (hA : A.IsElliptic)
    (hAM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddTwistModular A) (Φ : SignedUnitFilter) (h2 : 2 ∈ Φ.S)
    (hbad : ∀ p : ℕ, p.Prime → ¬ GoodAt A p → p ∈ Φ.S)
    (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) (heven : Φ.RootNumber A 1) :
    ∃ u : ℤ, Φ.Mem u ∧ Odd u ∧ Squarefree u ∧ (∀ p ∈ B, ¬ (p : ℤ) ∣ u) ∧ omega u ≤ r + 1 ∧
      CentralNonzero (qtwist A u) := by
  classical
  -- tex 10016–10017: by CRT and Dirichlet, a signed prime `q₀ = σq` in the filter, outside `S ∪ B`
  obtain ⟨q, hq, hqB, hqS, hmem⟩ := Φ.exists_signed_prime B
  set q₀ : ℤ := (Φ.sign : ℤ) * q with hq₀
  have hq₀0 : (q₀ : ℚ) ≠ 0 := by exact_mod_cast hmem.ne_zero
  have hA' : (qtwist A q₀).IsElliptic := qtwist_isElliptic hA hq₀0
  -- `A^{q₀}` has even root number (the filter is even)
  have hw' : RootNumber (qtwist A q₀) 1 := heven q₀ hmem (squarefree_unit_mul_prime _ hq)
  -- tex 10019–10022: the splitting set `S' = S ∪ B ∪ {|q₀|} ∪ {p ∣ N_{A^{q₀}}}`
  let S' : Finset ℕ := Φ.S ∪ B ∪ {q}
  have hS'p : ∀ p ∈ S', p.Prime := by
    intro p hp
    simp only [S', Finset.mem_union, Finset.mem_singleton] at hp
    rcases hp with (hp | hp) | rfl
    · exact Φ.prime_of_mem p hp
    · exact hB p hp
    · exact hq
  have hS'bad : ∀ p : ℕ, p.Prime → ¬ GoodAt (qtwist A q₀) p → p ∈ S' := by
    intro p hp hng
    rcases bad_twist_subset h2 hbad hq p hp hng with h | h
    · simp [S', h]
    · simp [S', h]
  -- tex 10023–10024: Hoffstein–Luo gives a fundamental `d`, split at `S'`, `ω(d) ≤ r`
  obtain ⟨d, hdF, hdodd, hdω, hdsplit, hdL⟩ :=
    (hHL _ hA' (hAM q₀ hmem.ne_zero (hmem.odd h2)) S' hS'p hS'bad).nonempty
  -- tex 10025–10026: the functional equation forces `d > 0`
  have hdpos : 0 < d := by
    have hwd := hTS _ hA' (hAM q₀ hmem.ne_zero (hmem.odd h2)) 1 hw' d hdF fun p hp h => hdsplit p (hS'bad p hp h)
    have h1 := rootNumber_eq_one_of_centralNonzero hwd hdL
    rw [mul_one] at h1
    exact Int.sign_eq_one_iff_pos.mp h1
  -- tex 10026–10027: splitting at two gives `d ≡ 1 (mod 8)`; `d` is squarefree
  have hdsf : Squarefree d := (hdF.squarefree_of_odd hdodd).1
  have hqd : ¬ (q : ℤ) ∣ d := (hdsplit q (by simp [S'])).not_dvd hq
  -- tex 10027–10029: `q₀d` has the original classes, is prime to `B`, squarefree, `ω ≤ r + 1`
  refine ⟨q₀ * d, Φ.mem_mul hmem hdpos fun p hp => hdsplit p (by simp [S', hp]),
    Int.odd_mul.mpr ⟨hmem.odd h2, hdodd⟩, squarefree_unit_mul_prime_mul hq hdsf hqd, ?_, ?_, ?_⟩
  · intro p hp hdvd
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (hB p hp)
    rcases hpZ.dvd_or_dvd hdvd with h | h
    · exact not_dvd_unit_mul_prime hq (hB p hp) (fun hpq => hqB (hpq ▸ hp)) h
    · exact (hdsplit p (by simp [S', hp])).not_dvd (hB p hp) h
  · rw [omega_unit_mul_prime_mul hq hqd]; omega
  · rw [← twist_mul_cast]; exact hdL

/-- **Proposition `ex:app-five-prime` with the printed bound** (`r = 4`): at most five primes. -/
theorem fivePrime_fourNB (hHL : HoffsteinLuo) (hTS : BFHTwistSign)
    {A : WeierstrassCurve ℚ} (hA : A.IsElliptic)
    (hAM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddTwistModular A) (Φ : SignedUnitFilter) (h2 : 2 ∈ Φ.S)
    (hbad : ∀ p : ℕ, p.Prime → ¬ GoodAt A p → p ∈ Φ.S)
    (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) (heven : Φ.RootNumber A 1) :
    ∃ u : ℤ, Φ.Mem u ∧ Odd u ∧ Squarefree u ∧ (∀ p ∈ B, ¬ (p : ℤ) ∣ u) ∧ omega u ≤ 5 ∧
      CentralNonzero (qtwist A u) :=
  fivePrimeNB hHL hTS hA hAM Φ h2 hbad B hB heven

/-- **Proposition `ex:sec7-nonvanishing`, even case** (tex 1968–1991; PROVED). In a signed unit
filter at `S` (containing `2` and the primes where the model is not good) of even root number,
outside any finite avoidance set `B`, there is a squarefree parameter with at most five prime
factors and nonzero central value. The bound does not depend on `S`, `B` or the filter. -/
theorem nonvanishing_evenNB (hHL : HoffsteinLuo) (hTS : BFHTwistSign)
    {E : WeierstrassCurve ℚ} (hE : E.IsElliptic)
    (hEM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddTwistModular E) (Φ : SignedUnitFilter) (h2 : 2 ∈ Φ.S)
    (hbad : ∀ p : ℕ, p.Prime → ¬ GoodAt E p → p ∈ Φ.S)
    (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) (heven : Φ.RootNumber E 1) :
    ∃ u : ℤ, Φ.Mem u ∧ Squarefree u ∧ (∀ p ∈ B, ¬ (p : ℤ) ∣ u) ∧ omega u ≤ 5 ∧
      CentralNonzero (qtwist E u) := by
  obtain ⟨u, hu, -, hsf, hB', hω, hL⟩ := fivePrime_fourNB hHL hTS hE hEM Φ h2 hbad B hB heven
  exact ⟨u, hu, hsf, hB', hω, hL⟩

end ZInQ.Manuscript.RC.Nonvanishing
