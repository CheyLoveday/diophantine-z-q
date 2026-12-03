import ZInQKernel.Contrib.OneProof.RC.Nonvanishing.Companion
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_FivePrime
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_Curve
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
# Edition B copy of `ZInQKernel.Contrib.OneProof.RC.Nonvanishing.Companion`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows, Serre's printed theorem or BCDT's Theorem A, over the leaves
`GenusLeavesNB` (rows 6 and 9 at their consumed instances, the prints `BCNB.PrintsNB`) and the
narrowed binders `G3b.SerreSL2At` and `BCNB.OddModular` (modularity at the odd twists),
with the patch records of the edition, each renamed with the suffix `NB`; every other line
verbatim.
-/

namespace ZInQ.Manuscript.RC.Nonvanishing

open ZInQ.Manuscript ZInQ.Manuscript.PoleS12 ZInQ.Contrib.CloudB3RC53 SignedUnitFilter
/-- **The sign of the rough companion** (App G 10042–10048: "Then `k₀` is odd fundamental, prime
to `N_{E^h}`, and `w(E^{hk₀}) = w(E^h)χ_{k₀}(−N_{E^h}) = +1`. This proves the sign directly for the
actual application."): with `w(E^{(h)}) = −1`, the companion filter has even root number for
`A = E^{(ha)}` — for every squarefree member `u`, `k₀ = au` is a negative fundamental discriminant
split at every prime where the model of `E^{(h)}` is not good, so `w(E^{(hau)}) = sgn(au) w(E^{(h)})
= +1`. PROVED from `BFHTwistSign`. -/
theorem companionFilter_rootNumberNB (hTS : BFHTwistSign)
    {E : WeierstrassCurve ℚ} (hE : E.IsElliptic)
    (hEM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddTwistModular E) {S : Finset ℕ} {hS : ∀ p ∈ S, p.Prime}
    (h2 : 2 ∈ S) (hbad : ∀ p : ℕ, p.Prime → ¬ GoodAt E p → p ∈ S)
    {h : ℤ} (hh0 : h ≠ 0) (hho : Odd h) (hhw : RootNumber (qtwist E h) (-1))
    {a : ℤ} {ha : a ≠ 0} (ha0 : 0 < a) (hasf : Squarefree a) (haS : ∀ p ∈ S, ¬ (p : ℤ) ∣ a)
    (hah : IsCoprime a h) :
    (companionFilter S hS h a ha).RootNumber (qtwist E ((h * a : ℤ) : ℚ)) 1 := by
  intro u hu hsf
  obtain ⟨hsq, h8, hneg, hsfau, -⟩ := companionFilter_mem h2 ha0 hasf haS hah hu hsf
  have hEh : (qtwist E h).IsElliptic := qtwist_isElliptic hE (by exact_mod_cast hh0)
  have hfund : IsFundamentalDiscriminant (a * u) := isFund_of_mod_eight h8 hsfau (by omega)
  have hsplit : ∀ p : ℕ, p.Prime → ¬ GoodAt (qtwist E h) p → SplitsIn (a * u) p := by
    intro p hp hng
    have hmem := bad_qtwist_mem h2 hbad hh0 p hp hng
    exact splitsIn_of_isSquareAt hp (hsq p hmem).2 (hsq p hmem).1
  have hw := hTS _ hEh (hEM h hh0 hho) (-1) hhw (a * u) hfund hsplit
  rw [Int.sign_eq_neg_one_of_neg hneg, show (-1 : ℤ) * -1 = 1 by norm_num] at hw
  have heq : qtwist (qtwist E ((h * a : ℤ) : ℚ)) (u : ℚ) =
      qtwist (qtwist E (h : ℚ)) ((a * u : ℤ) : ℚ) := by
    rw [qtwist_qtwist, qtwist_qtwist]; push_cast; ring_nf
  rw [heq]; exact hw

/-- **The rough companion, its nonvanishing part** (tex 2373–2395; App G 10035–10053). PROVED.
`E/ℚ` elliptic, `S ∋ 2` a finite set of primes containing every prime at which the model of `E` is
not good (the fixed support), `h > 0` prime to `S` with `w(E^{(h)}) = −1` (the prepared odd-sign
filter, tex 2345–2346), `a > 0` the squarefree dummy product (prime to `S`, to `h` and to the
exclusions; its realization by primes is lane RC2's), `B` a finite exclusion set of primes. Then
there is `k' = a u` with: `k' < 0`, `k' ≡ 1 (mod 8)`, `k'` an odd fundamental discriminant (so
`ℚ(√k')` avoids the extra-unit fields `ℚ(i), ℚ(√−3)`), a square of `ℚ_p` and prime to `p` at every
`p ∈ S ∪ primes(h)` ("square at every place dividing `2Nh`"), prime to `B`, the new part `u`
with at most five primes, all outside `S ∪ primes(h) ∪ primes(a) ∪ B` ("adds at most five new
primes"), `ω(k') ≤ ω(a) + 5`, and `L(E^{(hk')}, 1) ≠ 0` (`L_*(hk') ≠ 0`). The bound does not depend
on `h`, `a`, `S` or `B`; no size bound is asserted. -/
theorem roughCompanion_nonvanishingNB (hHL : HoffsteinLuo) (hTS : BFHTwistSign)
    {E : WeierstrassCurve ℚ} (hE : E.IsElliptic)
    (hEM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddTwistModular E) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (h2 : 2 ∈ S) (hbad : ∀ p : ℕ, p.Prime → ¬ GoodAt E p → p ∈ S)
    {h : ℤ} (hh0 : 0 < h) (hho : Odd h) (hhw : RootNumber (qtwist E h) (-1))
    {a : ℤ} (ha0 : 0 < a) (hasf : Squarefree a) (haS : ∀ p ∈ S, ¬ (p : ℤ) ∣ a)
    (hah : IsCoprime a h) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) (haB : ∀ p ∈ B, ¬ (p : ℤ) ∣ a) :
    ∃ k' u : ℤ, k' = a * u ∧ k' < 0 ∧ k' % 8 = 1 ∧ IsFundamentalDiscriminant k' ∧
      (∀ p ∈ S ∪ h.natAbs.primeFactors, IsSquareAt p (k' : ℚ) ∧ ¬ (p : ℤ) ∣ k') ∧
      (∀ p ∈ B, ¬ (p : ℤ) ∣ k') ∧ omega u ≤ 5 ∧
      (∀ p : ℕ, p.Prime → (p : ℤ) ∣ u →
        p ∉ S ∪ h.natAbs.primeFactors ∪ a.natAbs.primeFactors ∪ B) ∧
      omega k' ≤ omega a + 5 ∧ CentralNonzero (qtwist E ((h * k' : ℤ) : ℚ)) := by
  have ha : a ≠ 0 := ha0.ne'
  set Φ := companionFilter S hS h a ha with hΦ
  have hA : (qtwist E ((h * a : ℤ) : ℚ)).IsElliptic :=
    qtwist_isElliptic hE (by exact_mod_cast (mul_pos hh0 ha0).ne')
  have h2Φ : 2 ∈ Φ.S := by simp [Φ, companionFilter, h2]
  have hbadA : ∀ p : ℕ, p.Prime → ¬ GoodAt (qtwist E ((h * a : ℤ) : ℚ)) p → p ∈ Φ.S := by
    intro p hp hng
    have := bad_qtwist_mem h2 hbad (mul_pos hh0 ha0).ne' p hp hng
    simp only [Φ, companionFilter, Finset.mem_union] at this ⊢
    rcases this with h1 | h1
    · exact Or.inl (Or.inl h1)
    · rw [Int.natAbs_mul, Nat.primeFactors_mul (Int.natAbs_ne_zero.mpr hh0.ne')
        (Int.natAbs_ne_zero.mpr ha), Finset.mem_union] at h1
      rcases h1 with h1 | h1
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h1
  have heven := companionFilter_rootNumberNB (hS := hS) (ha := ha) hTS hE hEM h2 hbad hh0.ne' hho
    hhw ha0 hasf haS hah
  -- "use the preceding nonvanishing theorem in its even filter" (2382–2384)
  obtain ⟨u, hu, -, hsf, huB, huω, hL⟩ :=
    fivePrime_fourNB hHL hTS hA (hEM.twist (mul_ne_zero hh0.ne' ha)
      (Int.odd_mul.mpr ⟨hho, ZInQ.Contrib.OneProof.Ms7Mx.BCNB.odd_of_not_two_dvd (haS 2 h2)⟩))
      Φ h2Φ hbadA B hB heven
  obtain ⟨hsq, h8, hneg, hsfau, hcop⟩ := companionFilter_mem h2 ha0 hasf haS hah hu hsf
  have hu0 : u ≠ 0 := hu.ne_zero
  refine ⟨a * u, u, rfl, hneg, h8, isFund_of_mod_eight h8 hsfau (by omega), hsq, ?_, huω, ?_, ?_,
    ?_⟩
  · intro p hp hdvd
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (hB p hp)
    rcases hpZ.dvd_or_dvd hdvd with h1 | h1
    · exact haB p hp h1
    · exact huB p hp h1
  · intro p hp hpu hmem
    simp only [Finset.mem_union] at hmem
    rcases hmem with ((h1 | h1) | h1) | h1
    · exact hu.not_dvd (by simp [Φ, companionFilter, h1]) hpu
    · exact hu.not_dvd (by simp [Φ, companionFilter, h1]) hpu
    · exact hu.not_dvd (by simp [Φ, companionFilter, h1]) hpu
    · exact huB p h1 hpu
  · have hcop' : Nat.Coprime a.natAbs u.natAbs := Int.isCoprime_iff_gcd_eq_one.mp hcop
    simp only [omega, Int.natAbs_mul]
    rw [ArithmeticFunction.cardDistinctFactors_mul hcop']
    simp only [omega] at huω
    omega
  · have heq : qtwist E ((h * (a * u) : ℤ) : ℚ) = qtwist (qtwist E ((h * a : ℤ) : ℚ)) (u : ℚ) := by
      rw [qtwist_qtwist]; push_cast; ring_nf
    rw [heq]; exact hL

/-- **Proposition `ex:sec7-rough-companion` / `ex:app-rough-companion` (3.3)** (tex 2343–2401,
App G 10056–10149), assembled in Lean from the construction (`roughCompanion_nonvanishingNB`) and
three inputs, in Elliot's order of choices: the constants `A = A₀ + 5` and `C_E = C₁` are fixed
before `h` and before the exclusion set. The inputs:

* `hdummy` (ELLIOT; lane RC2-symbols; tex 2359–2379, 2384–2385, App G 10096–10105, 10131–10139):
  a bounded supply of `A₀` dummy labels, fixed before `h`, is realized for each prepared `h`
  (positive, squarefree, `≡ 1 (mod 8)`, prime to `S`; tex 2344–2346) and exclusion set `X` by a
  squarefree positive product `a` of distinct primes outside `S`, `h` and `X`, and "for the actual
  resulting total type, the already chosen dummy supply makes `hk'` partitionable": every
  `k' = a u` of the companion's shape (negative, `≡ 1 (mod 8)`, a square at every
  `p ∈ S ∪ primes(h)`, squarefree) with `L(E^{(hk')},1) ≠ 0` makes `hk'` partitionable.
* `hforward` (PRINT Kato Cor 14.3, or GLUE Kolyvagin Thm 1, cited statement; `lem:forward-rank`;
  tex 2386): nonvanishing gives Selmer corank zero.
* `h33b` (ELLIOT; (3.3b), tex 2295–2341, App G (F.2) 10107–10129; lane RC2-symbols/RC11-even): a
  partitionable parameter of Selmer corank zero has `v₂L_*(d) − 2ω(d) − s(d) ≤ C₁`.

`vL d` stands for `v₂L_*(d)` and `s d` for `s(d)`; `Partitionable` and `CorankZero` are the
predicates of Definition `ex:sec7-seed-partition` and of the Selmer corank. PROVED. -/
theorem roughCompanionNB (hHL : HoffsteinLuo) (hTS : BFHTwistSign)
    {E : WeierstrassCurve ℚ} (hE : E.IsElliptic)
    (hEM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddTwistModular E) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (h2 : 2 ∈ S) (hbad : ∀ p : ℕ, p.Prime → ¬ GoodAt E p → p ∈ S)
    (Partitionable CorankZero : ℤ → Prop) (vL s : ℤ → ℤ) (C₁ : ℤ) (A₀ : ℕ)
    (hdummy : ∀ h : ℤ, 0 < h → Squarefree h → h % 8 = 1 → (∀ p ∈ S, ¬ (p : ℤ) ∣ h) →
      ∀ X : Finset ℕ, (∀ p ∈ X, p.Prime) →
      ∃ a : ℤ, 0 < a ∧ Squarefree a ∧ omega a = A₀ ∧ (∀ p ∈ S ∪ X, ¬ (p : ℤ) ∣ a) ∧
        IsCoprime a h ∧ ∀ u : ℤ, a * u < 0 → (a * u) % 8 = 1 → Squarefree (a * u) →
          (∀ p ∈ S ∪ h.natAbs.primeFactors, IsSquareAt p ((a * u : ℤ) : ℚ)) →
          CentralNonzero (qtwist E ((h * (a * u) : ℤ) : ℚ)) →
            Partitionable (h * (a * u)))
    (hforward : ∀ d : ℤ, Odd d → CentralNonzero (qtwist E d) → CorankZero d)
    (h33b : ∀ d : ℤ, Partitionable d → CorankZero d → vL d ≤ 2 * omega d + s d + C₁) :
    ∃ (A : ℕ) (CE : ℤ), ∀ h : ℤ, 0 < h → Squarefree h → h % 8 = 1 → (∀ p ∈ S, ¬ (p : ℤ) ∣ h) →
      RootNumber (qtwist E h) (-1) → ∀ X : Finset ℕ, (∀ p ∈ X, p.Prime) →
        ∃ k' : ℤ, k' < 0 ∧ k' % 8 = 1 ∧ IsFundamentalDiscriminant k' ∧
          (∀ p ∈ S ∪ h.natAbs.primeFactors, IsSquareAt p (k' : ℚ) ∧ ¬ (p : ℤ) ∣ k') ∧
          (∀ p ∈ X, ¬ (p : ℤ) ∣ k') ∧ Partitionable (h * k') ∧
          CentralNonzero (qtwist E ((h * k' : ℤ) : ℚ)) ∧ omega k' ≤ A ∧
          vL (h * k') ≤ 2 * omega h + 2 * omega k' + s (h * k') + CE := by
  refine ⟨A₀ + 5, C₁, fun h hh0 hhsf hh8 hhS hhw X hX => ?_⟩
  -- the dummy realization after `h` and the exclusions (2373–2379)
  obtain ⟨a, ha0, hasf, haω, haSX, hah, hpart⟩ := hdummy h hh0 hhsf hh8 hhS X hX
  have haS : ∀ p ∈ S, ¬ (p : ℤ) ∣ a := fun p hp => haSX p (Finset.mem_union_left _ hp)
  have haX : ∀ p ∈ X, ¬ (p : ℤ) ∣ a := fun p hp => haSX p (Finset.mem_union_right _ hp)
  -- the nonvanishing construction (2380–2384)
  obtain ⟨k', u, rfl, hneg, h8, hF, hsq, hX', -, -, hωk, hL⟩ :=
    roughCompanion_nonvanishingNB hHL hTS hE hEM hS h2 hbad hh0
      (ZInQ.Contrib.OneProof.Ms7Mx.BCNB.odd_of_mod_eight hh8) hhw ha0 hasf haS hah X hX haX
  have hsfk : Squarefree (a * u) := (hF.squarefree_of_odd (Int.odd_iff.mpr (by omega))).1
  -- partitionability (2384–2385), corank zero (2386), (3.3b) (2387)
  have hP := hpart u hneg h8 hsfk (fun p hp => (hsq p hp).1) hL
  have hC := hforward _ (Int.odd_mul.mpr ⟨ZInQ.Contrib.OneProof.Ms7Mx.BCNB.odd_of_mod_eight hh8,
    ZInQ.Contrib.OneProof.Ms7Mx.BCNB.odd_of_mod_eight h8⟩) (by exact_mod_cast hL)
  have hV := h33b _ hP hC
  -- `ω(hk') = ω(h) + ω(k')`: `k'` is prime to the primes of `h`
  have hcop : IsCoprime h (a * u) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hg
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg
    have hph : (p : ℤ) ∣ h := (Int.natCast_dvd_natCast.mpr hpg).trans (Int.gcd_dvd_left _ _)
    have hpk : (p : ℤ) ∣ a * u := (Int.natCast_dvd_natCast.mpr hpg).trans (Int.gcd_dvd_right _ _)
    have hmem : p ∈ S ∪ h.natAbs.primeFactors := Finset.mem_union_right _
      (Nat.mem_primeFactors.mpr ⟨hp, Int.natCast_dvd.mp hph, Int.natAbs_ne_zero.mpr hh0.ne'⟩)
    exact (hsq p hmem).2 hpk
  refine ⟨a * u, hneg, h8, hF, hsq, hX', hP, hL, by omega, ?_⟩
  rw [omega_mul_of_coprime hcop] at hV
  push_cast at hV ⊢
  linarith

end ZInQ.Manuscript.RC.Nonvanishing
