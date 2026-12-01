import ZInQKernel.Contrib.OneProof.RC.Even.EllTwistNFBase
import ZInQKernel.Contrib.OneProof.RC.Even.EllBadSetBridge
import ZInQKernel.Contrib.OneProof.RC.Even.KatoLSContinuationCusp

/-!
# The entire continuation of `L(E_ℓ^h, s)`

For `ℓ` admissible and `h` odd, squarefree and nonzero, `L(E_ℓ^h, s)` continues to an entire
function agreeing with the series on `Re s > 3/2` (`isLContinuation_qtwist`).

Write `g = gcd(ℓ, |h|)`, `ℓ = g ℓ₁`, `h = g h₁`. Then `ℓ h = (ℓ₁ h₁) g²` with `ℓ₁ h₁` squarefree and
odd, the local factors of `E_ℓ^h` and `E_{ℓ₁}^{h₁}` are those of `twistModel (ℓ₁ h₁)`
(`localPoly_qtwist_eq_twPoly`), and the two `L`-functions agree (`LFunction_eq_of_localPoly`). For
`E_{ℓ₁}^{h₁}`, the twisted-coefficient identity gives `a_n(E_{ℓ₁}^{h₁}) = (h₁/n) a_n(E_{ℓ₁})` at
every `n`, and `a_n(E_{ℓ₁})` are the coefficients of the strong newform of `E_{ℓ₁}`
(`strongNewform_cuspForm_odd_badSet`). Since `a_n(E_{ℓ₁}) = 0` for even `n`, the twist is by the
function `n ↦ (h₁/n) 1_{n odd}`, periodic modulo `4 |h₁|` (`jacTwist`), and the twist of a cusp form
by a periodic function has an entire `L`-function (`exists_entire_twist`). The equality on
`Re s > 2` extends to `Re s > 3/2` by absolute convergence there, from the Hasse bound for `E_{ℓ₁}`.

`isLContinuation_qtwist` takes the Hasse bound `MilneEC2Thm94` for every integral Weierstrass
curve; `isLContinuation_qtwist_coprime` takes it for `E_ℓ` only and needs `h` prime to `ℓ`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.TwistCont

open ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.Even.ExpStar ZInQ.Manuscript.RC.Even.NewformLevel
open ZInQ.Manuscript.RC.Even.TwistNF ZInQ.Manuscript.RC.Even.KatoLS
open ZInQ.Manuscript.RC.Even.KatoLS.CuspTwist

/-- The twist `n ↦ (D/n) 1_{n odd}` as a function on `ZMod (4 |D|)`. -/
def jacTwist (D : ℤ) : ZMod (4 * D.natAbs) → ℂ :=
  fun x => if x.val % 2 = 1 then ((jacobiSym D x.val : ℤ) : ℂ) else 0

/-- On the coefficients of `E_l`, `jacTwist D n` is `(D/n)`. -/
theorem jacTwist_mul (D : ℤ) (hD : D ≠ 0) (l : ℕ) (hsq : Squarefree (l : ℤ)) (hodd : Odd (l : ℤ))
    (n : ℕ) :
    jacTwist D (n : ZMod (4 * D.natAbs)) * (((Ecurve l).LFunction n : ℤ) : ℂ) =
      ((jacobiSym D n : ℤ) : ℂ) * (((Ecurve l).LFunction n : ℤ) : ℂ) := by
  have hL : 4 * D.natAbs ≠ 0 := mul_ne_zero (by norm_num) (Int.natAbs_ne_zero.mpr hD)
  have : NeZero (4 * D.natAbs) := ⟨hL⟩
  rcases Nat.even_or_odd n with hn | hn
  · rw [TwistCoeff.LFunction_ecurve_even l hsq hodd hn]
    simp
  · congr 1
    have h2 : (n % (4 * D.natAbs)) % 2 = n % 2 :=
      Nat.mod_mod_of_dvd n (show 2 ∣ 4 * D.natAbs from ⟨2 * D.natAbs, by ring⟩)
    have hn2 : n % 2 = 1 := Nat.odd_iff.mp hn
    simp only [jacTwist, ZMod.val_natCast, h2, hn2, ↓reduceIte]
    rw [← jacobiSym.mod_right D hn]

/-- Equal local factors give equal `L`-functions. -/
theorem LFunction_eq_of_localPoly {E E' : WeierstrassCurve ℚ}
    (h : ∀ p : Nat.Primes, localPoly E' p = localPoly E p) : E'.LFunction = E.LFunction := by
  refine ((isMultiplicative_LFunction E').eq_iff_eq_on_prime_powers _ _
    (isMultiplicative_LFunction E)).mpr fun p i hp => ?_
  have hc := TwistCoeff.LFunction_prime_pow_of_comp E E' ⟨p, hp⟩ 1
    (by rw [h ⟨p, hp⟩]; simp) i
  rw [one_pow, one_mul] at hc
  exact hc

/-- A continuation of `L(E, s)` is one of `L(E', s)` when the `L`-functions agree. -/
theorem isLContinuation_of_LFunction_eq {E E' : WeierstrassCurve ℚ} {G : ℂ → ℂ}
    (hL : E'.LFunction = E.LFunction) (hG : IsLContinuation E G) : IsLContinuation E' G := by
  have hS : E'.LSeries = E.LSeries := by
    unfold WeierstrassCurve.LSeries
    rw [hL]
  refine ⟨hG.1, fun s hs => ?_⟩
  rw [hS]
  exact hG.2 s hs

/-- **The continuation of `L(E_l^D, s)`** for `l` positive, squarefree, prime to `6`, with the Hasse
bound for `E_l`, and `lD` squarefree and odd. -/
theorem isLContinuation_qtwist_of_hasse
    (bcdtThmAPrinted : ZInQ.Manuscript.PoleS12.HRankTwist.BCDT.BCDTThmAPrinted)
    (ddtProp212a : ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTProp212a)
    (serre1972Sec56a : ZInQ.Manuscript.PoleS12.HRankTwist.Local.Serre1972Sec56a)
    (ddtThm31ae : ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTThm31ae)
    (alThm3 : ZInQ.Manuscript.PoleS12.HRankTwist.Local.ALThm3)
    (serre1972Sec41Rem2Trace : ZInQ.Manuscript.PoleS12.HRankTwist.Local.Serre1972Sec41Rem2)
    (tate1974Thm2 : ZInQ.Manuscript.PoleS12.HRankTwist.Local.TateThm2)
    (carayolThmAFrob : CarayolRefold.CarayolThmAFrob) {l : ℕ} (hl0 : 0 < l) (hlsf : Squarefree l)
    (hl2 : ¬ 2 ∣ l) (hl3 : ¬ 3 ∣ l)
    (hH : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ (ecurveZ l).Δ →
      ellTraceOfFrob (ecurveZ l) p ^ 2 ≤ 4 * (p : ℤ))
    {D : ℤ} (hsq : Squarefree ((l : ℤ) * D)) (hodd : Odd ((l : ℤ) * D)) :
    ∃ F : ℂ → ℂ, IsLContinuation (qtwist (Ecurve l) (D : ℚ)) F := by
  obtain ⟨M, hM, g, -, -, hco⟩ := strongNewform_cuspForm_odd_badSet bcdtThmAPrinted ddtProp212a
    serre1972Sec56a ddtThm31ae alThm3 serre1972Sec41Rem2Trace tate1974Thm2 carayolThmAFrob l hl0
    hlsf hl2 hl3
  have hD0 : D ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hodd
    exact absurd hodd (by decide)
  have hL : 4 * D.natAbs ≠ 0 := mul_ne_zero (by norm_num) (Int.natAbs_ne_zero.mpr hD0)
  have : NeZero (4 * D.natAbs) := ⟨hL⟩
  have hlsqZ : Squarefree (l : ℤ) := Squarefree.of_mul_left hsq
  have hloddZ : Odd (l : ℤ) := (Int.odd_mul.mp hodd).1
  obtain ⟨G, hGd, hGs⟩ := exists_entire_twist (k := 2) two_pos g.toCuspForm
    (KatoLS.one_mem_strictPeriods_Gamma1 M) (CongruenceSubgroup.strictWidthInfty_Gamma1 M)
    (jacTwist D)
  refine ⟨G, isLContinuation_of_eq_two hGd
    (fun s hs => LSeriesSummable_qtwist_curve hl0 hlsf hl2 hl3 hH hsq hodd hs) fun s hs => ?_⟩
  have h2 : ((2 : ℤ) : ℝ) / 2 + 1 < s.re := by
    push_cast
    linarith
  have hs0 : s ≠ 0 := by
    rintro rfl
    norm_num at hs
  rw [TwistCoeff.LSeries_qtwist_ecurve l D hsq hodd s]
  symm
  refine HasSum.tsum_eq ?_
  convert hGs s h2 using 1
  funext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [LSeries.term, Complex.zero_cpow hs0]
  · rw [LSeries.term_of_ne_zero hn.ne', hco n hn, mul_comm (((Ecurve l).LFunction n : ℤ) : ℂ),
      jacTwist_mul D hD0 l hlsqZ hloddZ n]

/-- The conditions of `strongNewform_cuspForm_odd_badSet` at an admissible `ℓ`. -/
theorem adm_facts' {ℓ : ℕ} (hAdm : Adm ℓ) : 0 < ℓ ∧ Squarefree ℓ ∧ ¬ 2 ∣ ℓ ∧ ¬ 3 ∣ ℓ := by
  obtain ⟨hℓ0, hℓsf, hℓ12⟩ := hAdm
  exact ⟨hℓ0, hℓsf, by omega, by omega⟩

/-- **The continuation of `L(E_ℓ^h, s)` for `h` prime to `ℓ`**, with the Hasse bound for `E_ℓ`. -/
theorem isLContinuation_qtwist_coprime
    (bcdtThmAPrinted : ZInQ.Manuscript.PoleS12.HRankTwist.BCDT.BCDTThmAPrinted)
    (ddtProp212a : ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTProp212a)
    (serre1972Sec56a : ZInQ.Manuscript.PoleS12.HRankTwist.Local.Serre1972Sec56a)
    (ddtThm31ae : ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTThm31ae)
    (alThm3 : ZInQ.Manuscript.PoleS12.HRankTwist.Local.ALThm3)
    (serre1972Sec41Rem2Trace : ZInQ.Manuscript.PoleS12.HRankTwist.Local.Serre1972Sec41Rem2)
    (tate1974Thm2 : ZInQ.Manuscript.PoleS12.HRankTwist.Local.TateThm2)
    (carayolThmAFrob : CarayolRefold.CarayolThmAFrob) (ℓ : ℕ) (hAdm : Adm ℓ)
    (hM94 : ∀ p : ℕ, ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 (ecurveZ ℓ) p) :
    ∀ h : ℤ, h ≠ 0 → Odd h → Squarefree h → Nat.Coprime ℓ h.natAbs →
      ∃ F : ℂ → ℂ, IsLContinuation (qtwist (Ecurve ℓ) (h : ℚ)) F := by
  intro h _ hodd hsq hcop
  obtain ⟨hl0, hlsf, hl2, hl3⟩ := adm_facts' hAdm
  have hsqZ : Squarefree ((ℓ : ℤ) * h) := by
    rw [← Int.squarefree_natAbs, Int.natAbs_mul, Int.natAbs_natCast]
    exact (Nat.squarefree_mul hcop).mpr ⟨hlsf, Int.squarefree_natAbs.mpr hsq⟩
  have hℓodd : Odd (ℓ : ℤ) := by
    have : Odd ℓ := Nat.odd_iff.mpr (by omega)
    exact_mod_cast this
  exact isLContinuation_qtwist_of_hasse bcdtThmAPrinted ddtProp212a serre1972Sec56a ddtThm31ae
    alThm3 serre1972Sec41Rem2Trace tate1974Thm2 carayolThmAFrob hl0 hlsf hl2 hl3
    (hasse_sq_of_milne94 hM94) hsqZ (hℓodd.mul hodd)

/-- **The continuation of `L(E_ℓ^h, s)`** for `ℓ` admissible and `h` odd, squarefree and nonzero,
with the Hasse bound `MilneEC2Thm94` for every integral Weierstrass curve. -/
theorem isLContinuation_qtwist
    (bcdtThmAPrinted : ZInQ.Manuscript.PoleS12.HRankTwist.BCDT.BCDTThmAPrinted)
    (ddtProp212a : ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTProp212a)
    (serre1972Sec56a : ZInQ.Manuscript.PoleS12.HRankTwist.Local.Serre1972Sec56a)
    (ddtThm31ae : ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTThm31ae)
    (alThm3 : ZInQ.Manuscript.PoleS12.HRankTwist.Local.ALThm3)
    (serre1972Sec41Rem2Trace : ZInQ.Manuscript.PoleS12.HRankTwist.Local.Serre1972Sec41Rem2)
    (tate1974Thm2 : ZInQ.Manuscript.PoleS12.HRankTwist.Local.TateThm2)
    (carayolThmAFrob : CarayolRefold.CarayolThmAFrob) (ℓ : ℕ) (hAdm : Adm ℓ)
    (hM94all : ∀ (W : WeierstrassCurve ℤ) (q : ℕ), ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 W q) :
    ∀ h : ℤ, h ≠ 0 → Odd h → Squarefree h →
      ∃ F : ℂ → ℂ, IsLContinuation (qtwist (Ecurve ℓ) (h : ℚ)) F := by
  intro h hh0 hodd hsq
  obtain ⟨hl0, hlsf, hl2, hl3⟩ := adm_facts' hAdm
  obtain ⟨ℓ₁, n', hcop, hℓ, hn⟩ := Nat.exists_coprime ℓ h.natAbs
  set g := Nat.gcd ℓ h.natAbs with hg
  have hg0 : g ≠ 0 := (Nat.gcd_pos_of_pos_left _ hl0).ne'
  have hℓ₁0 : 0 < ℓ₁ := by
    rcases Nat.eq_zero_or_pos ℓ₁ with h0 | h0
    · rw [h0, zero_mul] at hℓ
      omega
    · exact h0
  have hℓ₁sf : Squarefree ℓ₁ := by
    rw [hℓ] at hlsf
    exact Squarefree.of_mul_left hlsf
  have hℓ₁2 : ¬ 2 ∣ ℓ₁ := fun hd => hl2 (hℓ ▸ hd.mul_right g)
  have hℓ₁3 : ¬ 3 ∣ ℓ₁ := fun hd => hl3 (hℓ ▸ hd.mul_right g)
  set h₁ : ℤ := h.sign * (n' : ℤ) with hh₁
  have hsign : h.sign * h.sign = 1 := by
    rcases Int.sign_trichotomy h with hs | hs | hs
    · rw [hs]; norm_num
    · exact absurd (Int.sign_eq_zero_iff_zero.mp hs) hh0
    · rw [hs]; norm_num
  have hhg : h = h₁ * (g : ℤ) := by
    calc h = h.sign * (h.natAbs : ℤ) := (Int.sign_mul_natAbs h).symm
      _ = h₁ * (g : ℤ) := by
        rw [hn, hh₁]
        push_cast
        ring
  have hh₁abs : h₁.natAbs = n' := by
    rw [hh₁, Int.natAbs_mul, Int.natAbs_natCast]
    have : h.sign.natAbs = 1 := by
      rcases Int.sign_trichotomy h with hs | hs | hs
      · rw [hs]; rfl
      · exact absurd (Int.sign_eq_zero_iff_zero.mp hs) hh0
      · rw [hs]; rfl
    rw [this, one_mul]
  have hn'sf : Squarefree n' := by
    have h1 := Int.squarefree_natAbs.mpr hsq
    rw [hn] at h1
    exact Squarefree.of_mul_left h1
  have hn'odd : Odd n' := by
    have h1 : Odd h.natAbs := Int.natAbs_odd.mpr hodd
    rw [hn] at h1
    exact (Nat.odd_mul.mp h1).1
  have hsqZ : Squarefree ((ℓ₁ : ℤ) * h₁) := by
    rw [← Int.squarefree_natAbs, Int.natAbs_mul, Int.natAbs_natCast, hh₁abs]
    exact (Nat.squarefree_mul hcop).mpr ⟨hℓ₁sf, hn'sf⟩
  have hℓ₁odd : Odd (ℓ₁ : ℤ) := by
    have : Odd ℓ₁ := Nat.odd_iff.mpr (by omega)
    exact_mod_cast this
  have hh₁odd : Odd h₁ := by
    rw [← Int.natAbs_odd, hh₁abs]
    exact hn'odd
  have hoddZ : Odd ((ℓ₁ : ℤ) * h₁) := hℓ₁odd.mul hh₁odd
  have hcast : (ℓ : ℤ) * h = ((ℓ₁ : ℤ) * h₁) * (g : ℤ) ^ 2 := by
    rw [hhg, hℓ]
    push_cast
    ring
  have hloc : ∀ p : Nat.Primes, localPoly (qtwist (Ecurve ℓ) (h : ℚ)) p =
      localPoly (qtwist (Ecurve ℓ₁) (h₁ : ℚ)) p := fun p => by
    rw [localPoly_qtwist_eq_twPoly hsqZ hoddZ (by exact_mod_cast hg0) hcast p,
      TwistCoeff.localPoly_qtwist_ecurve ℓ₁ h₁ hsqZ hoddZ p]
  obtain ⟨F, hF⟩ := isLContinuation_qtwist_of_hasse bcdtThmAPrinted ddtProp212a serre1972Sec56a
    ddtThm31ae alThm3 serre1972Sec41Rem2Trace tate1974Thm2 carayolThmAFrob hℓ₁0 hℓ₁sf hℓ₁2 hℓ₁3
    (hasse_sq_of_milne94 (hM94all (ecurveZ ℓ₁))) hsqZ hoddZ
  exact ⟨F, isLContinuation_of_LFunction_eq (LFunction_eq_of_localPoly hloc) hF⟩

end ZInQ.Manuscript.RC.Even.TwistCont
