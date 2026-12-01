import ZInQKernel.Contrib.OneProof.RC.Wiring.CalPointBlockZ
import ZInQKernel.Contrib.OneProof.RC.Wiring.CalibrationLeafLitMin
import ZInQKernel.Contrib.CloudB3RC53.Finiteness.TwoInSupportCompositum

/-!
# The calibration leaf: the cheap fields from the companion and address facts

Proposition `ex:arith-central-calibration` (`diophantine_zq.tex`, tex 3987–4141). The models of
the calibration leaf (`CalibrationModelH` and its refinements) carry a number of fields that are
not genuine inputs: they follow from the facts the companion step proves about the final `k`
(`CompanionTarget`, tex 2595–2603), from the admissibility of the family (tex 2678–2680), from the
genuine Kummer data of the address, or they are free normalizations. This file derives them.

* `CompanionFacts D`: the part of the companion conclusion used here (`k < 0`, `k` squarefree,
  `k ≡ 1 (mod 4)`, the primes of `k` in the fixed support, `k` a unit square at the primes of
  `2N`); `CompanionFacts.of_target`.
* At a prime `p ∣ k`: `p ≠ 2` (`companion_odd`), `p² ∤ k` (`companion_ram`), `p ∤ h_x` at every
  address of an admissible family (`companion_not_dvd_h`), and `p ∤ 3ℓ` provided every prime of
  `3ℓ` divides `2N` (`companion_not_dvd_three_ell`, from `UnitSquareAt` at the primes of `2N`);
  together `p ∤ 6 h_x ℓ` (`companion_not_dvd_six`).
* `goodModel_of_companion`: the field `goodModel`, as `(goodModelE0 ℓ h_x _ _).toIso`.
* `hEdix_canonical`, `cB_eq_canonical`: the field `hEdix` holds for `cB := cBcanonical`, and any
  `cB` satisfying `hEdix` agrees with `cBcanonical` at the primes of `k`.
* `milneIsogenyInvariance_canonical_iff`: with the cancellation `c_p(𝒜) = c_p(ℬ)` away from `k`,
  `c_p(𝒜) = 1` at `p ∣ k` and positive component numbers, Milne's identity over any finite set of
  primes containing those of `k` is equivalent to the identity over the primes of `k` with
  `c_p(𝒜) := 1`; so `Scomp := primes of k`, `cA := 1` is a normalization, not a restriction
  (`canonical_hTS`, `canonical_hcpos`, `canonical_hcancel`, `canonical_hA1`).
* `hK_of_companion`: no real places, from `k < 0` and `√k ∈ K`.
* `h2_of_genuine`: the places above `2` lie in the support, from full `2`-power torsion over
  `K_S` (the ramification step proved in the tree).
* `hfinite_of_genuine`: finite generation of the compact central cohomology, from the two
  finiteness statements among the nine book statements and `h2_of_genuine`.
* `centralCurve_eq_curveEll`, `hdiv_of_support`: the central twist of the genuine data is
  `y² = x(x − hℓ)(x + 3hℓ)`, so it has global towers of `2`-power division points as soon as the
  support contains the places above `3hℓ` (good reduction outside `S`).
* `m_ne_zero_of_nd`: the field `hm` (`a_r − 2χ ≠ 0`).

Not derived here:
* `finite2` (finiteness of `E^{(h)}(K)[2^∞]`): no theorem concluding it is in the import closure
  of the calibration modules; it remains an input (standard: torsion of an elliptic curve over a
  number field is finite).
* `3ℓ ∣ N`: `newformLevel` is the least level of a cusp form with the `L`-coefficients of `E_ℓ`;
  nothing in the tree computes it, so `p ∤ 3ℓ` is proved under the hypothesis that the primes of
  `3ℓ` divide `2N`. (The hypothesis needs `ℓ` squarefree: for `ℓ = q²` the curve `E_ℓ` is
  isomorphic over `ℚ` to `E_1`, whose conductor is a power of `2` times a power of `3`.)

Kind: definitions and PROVED theorems. Standard axioms.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.CalibrationLeaf

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.CloudB3RC53.Calibration
open ZInQ.Contrib.RC53Assist.Calibration (GenuineKummerData)
open ZInQ.Contrib.RC53Assist.CalibrationIntegral (centralCurve compactCentralComplex)
open NumberField IsDedekindDomain

/-! ### The companion facts -/

/-- **The companion facts used by the calibration** (tex 2595–2603): the part of
`CompanionTarget` that the cheap fields consume. -/
structure CompanionFacts {ℓ : ℕ} (D : RCData ℓ) : Prop where
  /-- `k < 0` -/
  neg : D.kfin < 0
  /-- `k` is squarefree -/
  sqfree : Squarefree D.kfin
  /-- `k ≡ 1 (mod 4)` -/
  mod4 : D.kfin % 4 = 1
  /-- the primes of `k` lie in the fixed support -/
  inS : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ D.kfin → p ∈ D.S
  /-- `k` is a unit square at every prime of `2N` -/
  unitSq : ∀ p : ℕ, p.Prime → p ∣ 2 * CST.newformLevel (Ecurve ℓ) → UnitSquareAt p D.kfin

/-- The companion facts from the companion step. PROVED. -/
theorem CompanionFacts.of_target {ℓ : ℕ} {D : RCData ℓ} (h : Wiring.CompanionTarget D)
    (hne : ¬ D.OddEmptyUnit) : CompanionFacts D := by
  obtain ⟨h1, h2, -, -, h5, h6, h7, -, -⟩ := h hne
  exact ⟨h1, h2, h6, h5, h7⟩

variable {ℓ : ℕ} {D : RCData ℓ}

/-! ### The primes of `k` -/

theorem prime_of_mem {k : ℤ} {p : ℕ} (hp : p ∈ k.natAbs.primeFactors) : p.Prime :=
  Nat.prime_of_mem_primeFactors hp

theorem dvd_of_mem {k : ℤ} {p : ℕ} (hp : p ∈ k.natAbs.primeFactors) : (p : ℤ) ∣ k :=
  Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hp)

/-- The primes of `k` are odd (`k ≡ 1 (mod 4)`). PROVED. -/
theorem companion_odd (hc : CompanionFacts D) :
    ∀ p ∈ D.kfin.natAbs.primeFactors, p ≠ 2 := by
  intro p hp h2
  obtain ⟨c, hc'⟩ := dvd_of_mem hp
  subst h2
  have := hc.mod4
  push_cast at hc'
  omega

/-- The primes of `k` divide it exactly (`k` squarefree). PROVED. -/
theorem companion_ram (hc : CompanionFacts D) :
    ∀ p ∈ D.kfin.natAbs.primeFactors, ¬ ((p : ℤ) ^ 2 ∣ D.kfin) := by
  intro p hp hd
  have hu := hc.sqfree (p : ℤ) (by rw [← sq]; exact hd)
  rw [Int.isUnit_iff_natAbs_eq, Int.natAbs_natCast] at hu
  exact (prime_of_mem hp).one_lt.ne' hu

/-- **`p ∤ h_x` for `p ∣ k`**, at every address of an admissible family: the primes of `h_x` lie
in `Q`, outside the fixed support, which contains the primes of `k`. PROVED. -/
theorem companion_not_dvd_h (hc : CompanionFacts D) {F : Family}
    (hF : F.Admissible D.S D.kfin) (x : Addr F.b) :
    ∀ p ∈ D.kfin.natAbs.primeFactors, ¬ ((p : ℤ) ∣ F.h x) := by
  intro p hp hd
  have hQ := Family.mem_Q_of_prime_dvd hF x (prime_of_mem hp) hd
  exact (hF p hQ).2.2.1 (hc.inS p (prime_of_mem hp) (dvd_of_mem hp))

/-- **`p ∤ 3ℓ` for `p ∣ k`**, provided every prime of `3ℓ` divides `2N`: `k` is a unit square,
in particular prime to `p`, at every prime of `2N`. PROVED. -/
theorem companion_not_dvd_three_ell (hc : CompanionFacts D)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ)) :
    ∀ p ∈ D.kfin.natAbs.primeFactors, ¬ (p ∣ 3 * ℓ) := by
  intro p hp hd
  exact (hc.unitSq p (prime_of_mem hp) (hN p (prime_of_mem hp) hd)).1 (dvd_of_mem hp)

/-- The hypothesis of `companion_not_dvd_three_ell` from `3ℓ ∣ N`. PROVED. -/
theorem primes_three_ell_of_dvd (h : 3 * ℓ ∣ CST.newformLevel (Ecurve ℓ)) :
    ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ) :=
  fun _ _ hq => (hq.trans h).trans (dvd_mul_left _ _)

/-- **`p ∤ 6 h_x ℓ` for `p ∣ k`** (tex 4116–4118). PROVED. -/
theorem companion_not_dvd_six (hc : CompanionFacts D)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ)) {F : Family}
    (hF : F.Admissible D.S D.kfin) (x : Addr F.b) :
    ∀ p ∈ D.kfin.natAbs.primeFactors, ¬ ((p : ℤ) ∣ 6 * F.h x * ℓ) := by
  intro p hp hd
  have hpr := prime_of_mem hp
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpr
  have h3 := companion_not_dvd_three_ell hc hN p hp
  have hh := companion_not_dvd_h hc hF x p hp
  have h2 := companion_odd hc p hp
  have e : (6 : ℤ) * F.h x * ℓ = F.h x * (2 * ((3 * ℓ : ℕ) : ℤ)) := by push_cast; ring
  rw [e] at hd
  rcases hpZ.dvd_or_dvd hd with hd | hd
  · exact hh hd
  rcases hpZ.dvd_or_dvd hd with hd | hd
  · have : p ∣ 2 := by exact_mod_cast hd
    exact h2 ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp this)
  · exact h3 (by exact_mod_cast hd)

/-! ### Good models and the Edixhoven field -/

/-- **The field `goodModel`** (tex 4116–4117): `E^{(h_x)}` has the good integral model
`y² = x³ + 2hℓx² − 3h²ℓ²x` at every `p ∣ k`. PROVED. -/
def goodModel_of_companion (hc : CompanionFacts D)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ)) {F : Family}
    (hF : F.Admissible D.S D.kfin) (x : Addr F.b) :
    ∀ p ∈ D.kfin.natAbs.primeFactors, GoodModelIso (qtwist (Ecurve ℓ) (F.h x : ℚ)) p :=
  fun p hp => (goodModelE0 ℓ (F.h x) (prime_of_mem hp)
    (companion_not_dvd_six hc hN hF x p hp)).toIso

/-- **The field `hEdix` with `cB := cBcanonical`.** PROVED. -/
theorem hEdix_canonical (h : ℚ) (k : ℤ) : EdixhovenComponentNumberIso ℓ h k (cBcanonical ℓ h) :=
  (edixhovenComponentNumber_canonical ℓ h k).1

/-- **Any `cB` satisfying the Edixhoven field is `cBcanonical` at the primes of `k`**, given a
good model up to isomorphism there. PROVED. -/
theorem cB_eq_canonical {h : ℚ} {k : ℤ} {cB : ℕ → ℕ} (hE : EdixhovenComponentNumberIso ℓ h k cB)
    (hodd : ∀ p ∈ k.natAbs.primeFactors, p ≠ 2)
    (hram : ∀ p ∈ k.natAbs.primeFactors, ¬ ((p : ℤ) ^ 2 ∣ k))
    (models : ∀ p ∈ k.natAbs.primeFactors, GoodModelIso (qtwist (Ecurve ℓ) h) p) :
    ∀ p ∈ k.natAbs.primeFactors, cB p = cBcanonical ℓ h p := by
  intro p hp
  have h1 := hE p (prime_of_mem hp) (hodd p hp) (dvd_of_mem hp) (hram p hp) (models p hp)
  have h2 := hEdix_canonical (ℓ := ℓ) h k p (prime_of_mem hp) (hodd p hp) (dvd_of_mem hp)
    (hram p hp) (models p hp)
  exact h1.trans h2.symm

/-! ### The canonical component data -/

/-- **Milne's identity reduces to the primes of `k`** (tex 4105–4112, 4116–4138): if the
component numbers of `𝒜` are positive on `Scomp ⊇ T`, equal to those of `ℬ` off `T` and equal
to one on `T`, and `cB = cB'` on `T`, then Milne's identity over `Scomp` is equivalent to the
identity over `T` with `c_p(𝒜) := 1` and `c_p(ℬ) := cB' p`: both products acquire the common
nonzero factor `∏_{Scomp \ T} c_p(𝒜)`. PROVED. -/
theorem milneIsogenyInvariance_canonical_iff {shaA shaB tA tB : ℕ} {RA RB ΩA ΩB : ℝ}
    {T Scomp : Finset ℕ} {cA cB cB' : ℕ → ℕ} (hTS : T ⊆ Scomp) (hcpos : ∀ p ∈ Scomp, 0 < cA p)
    (hcancel : ∀ p ∈ Scomp, p ∉ T → cA p = cB p) (hA1 : ∀ p ∈ T, cA p = 1)
    (hB : ∀ p ∈ T, cB p = cB' p) :
    Central.MilneIsogenyInvariance shaA shaB tA tA tB tB (∏ p ∈ Scomp, cA p)
        (∏ p ∈ Scomp, cB p) RA RB ΩA ΩB ↔
      Central.MilneIsogenyInvariance shaA shaB tA tA tB tB (∏ p ∈ T, (fun _ => 1) p)
        (∏ p ∈ T, cB' p) RA RB ΩA ΩB := by
  set c : ℕ := ∏ p ∈ Scomp \ T, cA p with hcdef
  have hc0 : (c : ℝ) ≠ 0 := by
    have : 0 < c := Finset.prod_pos fun p hp => hcpos p (Finset.mem_sdiff.mp hp).1
    exact_mod_cast this.ne'
  have hA : ∏ p ∈ Scomp, cA p = c * ∏ p ∈ T, (fun _ => 1) p := by
    rw [← Finset.prod_sdiff hTS, Finset.prod_congr rfl hA1]
  have hBc : ∏ p ∈ Scomp, cB p = c * ∏ p ∈ T, cB' p := by
    rw [← Finset.prod_sdiff hTS, Finset.prod_congr rfl hB, hcdef]
    congr 1
    exact Finset.prod_congr rfl fun p hp =>
      (hcancel p (Finset.mem_sdiff.mp hp).1 (Finset.mem_sdiff.mp hp).2).symm
  unfold Central.MilneIsogenyInvariance
  rw [hA, hBc]
  push_cast
  have e1 : (shaA : ℝ) * RA * ΩA * ((c : ℝ) * ∏ p ∈ T, (1 : ℝ)) / ((tA : ℝ) * tA) =
      (c : ℝ) * ((shaA : ℝ) * RA * ΩA * (∏ p ∈ T, (1 : ℝ)) / ((tA : ℝ) * tA)) := by ring
  have e2 : (shaB : ℝ) * RB * ΩB * ((c : ℝ) * ∏ p ∈ T, (cB' p : ℝ)) / ((tB : ℝ) * tB) =
      (c : ℝ) * ((shaB : ℝ) * RB * ΩB * (∏ p ∈ T, (cB' p : ℝ)) / ((tB : ℝ) * tB)) := by ring
  rw [e1, e2]
  exact ⟨fun h => mul_left_cancel₀ hc0 h, fun h => by rw [h]⟩

/-- The canonical component data: the companion primes are among them. PROVED. -/
theorem canonical_hTS : D.kfin.natAbs.primeFactors ⊆ D.kfin.natAbs.primeFactors := subset_rfl

/-- The canonical component numbers of `𝒜` are positive. PROVED. -/
theorem canonical_hcpos : ∀ p ∈ D.kfin.natAbs.primeFactors, 0 < (fun _ : ℕ => (1 : ℕ)) p :=
  fun _ _ => Nat.one_pos

/-- The cancellation away from `k` is vacuous for the canonical data. PROVED. -/
theorem canonical_hcancel (cB : ℕ → ℕ) : ∀ p ∈ D.kfin.natAbs.primeFactors,
    p ∉ D.kfin.natAbs.primeFactors → (fun _ : ℕ => (1 : ℕ)) p = cB p :=
  fun _ hp hn => absurd hp hn

/-- The canonical component numbers of `𝒜` are one at the primes of `k`. PROVED. -/
theorem canonical_hA1 : ∀ p ∈ D.kfin.natAbs.primeFactors, (fun _ : ℕ => (1 : ℕ)) p = 1 :=
  fun _ _ => rfl

/-! ### The field and the genuine data -/

/-- **The field `hK`** (no real places), from `k < 0` and `√k ∈ K`. PROVED. -/
theorem hK_of_companion (hc : CompanionFacts D) {K : Type} [Field K] [NumberField K]
    (q : ZInQ.Manuscript.RC.Height.QuadData K (D.kfin : ℚ)) : IsTotallyComplex K :=
  Wiring.isTotallyComplex_of_quadData_neg hc.neg q

variable {K : Type} [Field K] [NumberField K] {E₀ : WeierstrassCurve ℚ} {hZ : ℤ}

/-- **The field `h2`**: the support of genuine data contains the places above `2`, from full
`2`-power torsion over `K_S`. PROVED. -/
theorem h2_of_genuine (G : GenuineKummerData K E₀ hZ) :
    ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ G.S := by
  have : LambdaCoef.HasFullTwoTorsion K G.S G.W := ⟨G.hFull⟩
  exact ZInQ.Contrib.CloudB3RC53.Finiteness.h2_of_hasFullTwoTorsion_proof G.W

/-- **The field `hfinite`**, from the two finiteness statements among the book statements.
PROVED. -/
theorem hfinite_of_genuine (B : Wiring.CalibrationBookProps) (G : GenuineKummerData K E₀ hZ) :
    ∀ n : ℤ, Module.Finite ℤ_[2] ((compactCentralComplex G).homology n) :=
  ZInQ.Contrib.RC53Assist.CalibrationShape.centralCohomologyFinite G B.milneLocalFiniteness
    B.milneGlobalFiniteness (h2_of_genuine G)

/-- **The central twist of the genuine data is `y² = x(x − hℓ)(x + 3hℓ)`.** PROVED. -/
theorem centralCurve_eq_curveEll {h : ℤ} (G : GenuineKummerData K (Ecurve ℓ) h) :
    centralCurve G = CoefModules.curveEll ((h : K) * ℓ) := by
  show TwistDictionary.twistK G.W (h : K) = _
  rw [G.hW]
  ext <;> simp [TwistDictionary.twistK, CoefModules.curveEll, CoefModules.cubicCurve, Ecurve,
    ZInQ.Manuscript.curve, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆] <;> ring

/-- **The field `hdiv`**: global towers of `2`-power division points of the central twist, when
the support contains the places above `3hℓ` (then the twist has good reduction outside `S`; if
`hℓ = 0` every place is in the support). PROVED. -/
theorem hdiv_of_support [DecidableEq K] {h : ℤ} (G : GenuineKummerData K (Ecurve ℓ) h)
    (hS : ∀ v : HeightOneSpectrum (𝓞 K), ((3 * h * ℓ : ℤ) : 𝓞 K) ∈ v.asIdeal → v ∈ G.S) :
    CalPoint.GlobalDivisionTowers G.S (centralCurve G) := by
  have e : ((3 * h * ℓ : ℤ) : 𝓞 K) = 3 * ((h * ℓ : ℤ) : 𝓞 K) := by push_cast; ring
  by_cases hz : (h * ℓ : ℤ) = 0
  · refine CalPoint.globalDivisionTowers_of_goodReduction G.S (centralCurve G) (h2_of_genuine G)
      fun v hv => absurd (hS v ?_) hv
    rw [e, hz, Int.cast_zero, mul_zero]
    exact v.asIdeal.zero_mem
  rw [centralCurve_eq_curveEll G]
  refine CalPoint.globalDivisionTowers_curveEll G.S ?_ (h2_of_genuine G) ?_ ?_
  · have : ((h * ℓ : ℤ) : K) ≠ 0 := Int.cast_ne_zero.mpr hz
    push_cast at this
    exact this
  · intro v hv
    apply hS
    rw [e]
    exact v.asIdeal.mul_mem_right _ hv
  · intro v hv
    have hnot : ((h * ℓ : ℤ) : 𝓞 K) ∉ v.asIdeal := fun hm =>
      hv (hS v (by rw [e]; exact v.asIdeal.mul_mem_left _ hm))
    have hval : v.valuation K (algebraMap (𝓞 K) K ((h * ℓ : ℤ) : 𝓞 K)) = 1 :=
      (HeightOneSpectrum.valuation_eq_one_iff_notMem v).mpr hnot
    have e2 : algebraMap (𝓞 K) K ((h * ℓ : ℤ) : 𝓞 K) = (h : K) * ℓ := by push_cast; simp
    rw [← e2]
    exact hval

/-- `m = a_r − 2χ ≠ 0` from the non-divisibility of the moving-prime construction. PROVED. -/
theorem m_ne_zero_of_nd {amov chimov : ℤ} {cE : ℕ}
    (hnd : ¬ (2 : ℤ) ^ (cE + 1) ∣ amov - 2 * chimov) : amov - 2 * chimov ≠ 0 := fun h0 =>
  hnd (by rw [h0]; exact dvd_zero _)

end ZInQ.Manuscript.RC.CalibrationLeaf
