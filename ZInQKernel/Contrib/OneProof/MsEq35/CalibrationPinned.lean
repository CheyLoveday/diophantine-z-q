import ZInQKernel.Contrib.OneProof.MsEq35.Pinned

/-!
# The calibration (4.6) at the ring instances of the package

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-central-calibration` (tex 3987–4141) at
the ring instances `(h, k')` (tex 2418–2446), where the (3.5) leaf asks for it (tex 5197–5202).

`CalibrationModelRI W vL G₀ h k' u` carries the Néron period `Ω_𝒜` (`OmA`), the rational period
ratio `ρ_Ω = Ω_ℬ/Ω_𝒜` (`rhoOm`) and the real change of variables `hcv` as free fields. Neither
period is a Lean object, and neither is free:

* the real change of variables forces `ρ_Ω = |a| γ / κ` (`rhoOm_eq`, PROVED: tex 4098–4111);
* Milne's form of Cassels' isogeny invariance is homogeneous in the periods
  (`milne_scale`, PROVED), so `Ω_𝒜` cancels.

`CalibrationModelRIP` is the model with these three fields removed: the period ratio is the
**defined** `rhoOf = |a| γ / κ` and Milne's identity is stated at `(Ω_𝒜, Ω_ℬ) = (1, rhoOf)`. The
remaining printed inputs stay inputs (Milne, *Arithmetic Duality Theorems*, I.7.3, Cassels'
isogeny invariance (UNREAD); Edixhoven's component count at the companion primes (UNREAD);
the finiteness of the Tate–Shafarevich groups at a known simple zero, Kolyvagin (UNREAD)), and the
determinant multiplicativity `hvprim` (tex 4058–4080) stays the manuscript-only input.

PROVED:
* `CalibrationModelRIP.toRI` and `CalibrationModelRIP.ofRI`: the two models are interchangeable
  (`nonempty_calibrationModelRIP_iff`);
* `CalibrationAtPackage pkg vL G₀ r`: the model at the package's coordinate `pkg.uprim r`, with its
  moving prime among the package's moving primes at a retained stage;
  `PackageInputsCalP`, `PackageInputsCalP.toCal`, `eq35InputsPinned_of_packageCalP`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Manuscript.MsEq35

open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
  ZInQ.Manuscript.RC.Uniform ZInQ.Manuscript.RC.Rings ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Wiring.Eq35Leaf (RingInstance CalibrationModelRI)
open ZInQ.Manuscript.RC (Central.MilneIsogenyInvariance)

attribute [local instance] Nat.fact_prime_two

/-- **Milne's identity is homogeneous in the periods** (tex 4105–4113): for `c ≠ 0`, the identity at
`(c Ω_𝒜, c Ω_ℬ)` is the identity at `(Ω_𝒜, Ω_ℬ)`. Kind: PROVED. -/
theorem milne_scale {shaA shaB tA tAd tB tBd CA CB : ℕ} {RegA RegB ΩA ΩB c : ℝ} (hc : c ≠ 0) :
    ZInQ.Manuscript.RC.Central.MilneIsogenyInvariance shaA shaB tA tAd tB tBd CA CB RegA RegB
        (c * ΩA) (c * ΩB) ↔
      ZInQ.Manuscript.RC.Central.MilneIsogenyInvariance shaA shaB tA tAd tB tBd CA CB RegA RegB
        ΩA ΩB := by
  unfold ZInQ.Manuscript.RC.Central.MilneIsogenyInvariance
  have e1 : (shaA : ℝ) * RegA * (c * ΩA) * CA / (tA * tAd) =
      c * ((shaA : ℝ) * RegA * ΩA * CA / (tA * tAd)) := by ring
  have e2 : (shaB : ℝ) * RegB * (c * ΩB) * CB / (tB * tBd) =
      c * ((shaB : ℝ) * RegB * ΩB * CB / (tB * tBd)) := by ring
  rw [e1, e2]
  exact ⟨fun h => mul_left_cancel₀ hc h, fun h => by rw [h]⟩

variable {ℓ : ℕ} (W : WData ℓ)

/-- **The rational period ratio `|a| γ / κ`** (tex 4098–4111). Kind: definition. -/
def rhoOf (aPull : ℤ) (gam kap : ℕ) : ℚ := ((aPull.natAbs * gam : ℕ) : ℚ) / kap

/-- **The remaining inputs of (4.6) at a ring instance, with the periods removed** (tex 3987–4141):
the fields of `CalibrationModelRI` except `OmA`, `hOmA`, `rhoOm`, `hcv`, with Milne's identity at
the defined period ratio `rhoOf aPull gam kap`. Kinds of the remaining fields as in
`CalibrationModelRI`. Kind: definition. -/
structure CalibrationModelRIP (vL G₀ : ℤ) (h k' : ℤ) (u : FractionRing Lambda) : Type where
  shaA : ℕ
  shaB : ℕ
  tA : ℕ
  tB : ℕ
  shaA_ne : shaA ≠ 0
  shaB_ne : shaB ≠ 0
  tA_ne : tA ≠ 0
  tB_ne : tB ≠ 0
  Scomp : Finset ℕ
  cA : ℕ → ℕ
  cB : ℕ → ℕ
  tp : ℕ → ℕ
  hTS : k'.natAbs.primeFactors ⊆ Scomp
  hcpos : ∀ p ∈ Scomp, 0 < cA p
  hcancel : ∀ p ∈ Scomp, p ∉ k'.natAbs.primeFactors → cA p = cB p
  hA1 : ∀ p ∈ k'.natAbs.primeFactors, cA p = 1
  hB : ∀ p ∈ k'.natAbs.primeFactors, cB p = 2 ^ tp p
  htp : ∀ p ∈ k'.natAbs.primeFactors, tp p ≤ 2
  alpha : ℤ
  beta : ℤ
  hIJ : alpha * beta = 2
  RegA : ℝ
  RegB : ℝ
  hadj : (alpha : ℝ) * RegB = (beta : ℝ) * RegA
  aPull : ℤ
  bPull : ℤ
  hab : aPull * bPull = 4
  gam : ℕ
  kap : ℕ
  hgam : 1 ≤ gam ∧ gam ≤ 4
  hkap : 1 ≤ kap ∧ kap ≤ 4
  hRegA : RegA ≠ 0
  /-- Cassels' isogeny invariance in Milne's form (Milne ADT I.7.3), at the periods
  `(1, |a| γ / κ)` -/
  hmilne : ZInQ.Manuscript.RC.Central.MilneIsogenyInvariance shaA shaB tA tA tB tB
    (∏ p ∈ Scomp, cA p) (∏ p ∈ Scomp, cB p) RegA RegB 1 ((rhoOf aPull gam kap : ℚ) : ℝ)
  hsB : ((padicValNat 2 shaB : ℕ) : ℤ) = sFun ℓ h + sFun ℓ (h * k')
  hgB : ((padicValNat 2 tB : ℕ) : ℤ) ≤ G₀
  rmov : ℤ
  amov : ℤ
  chimov : ℤ
  Bexp : ℕ
  hchi : chimov = 1 ∨ chimov = -1
  hmne : amov - 2 * chimov ≠ 0
  hrmov : (2 : ℤ) ^ Bexp ∣ rmov - 1
  hBexp : padicValInt 2 (amov - 2 * chimov) < Bexp
  hvprim : ∀ uh : LambdaHalf, lambdaHalfToFrac uh = u →
    ZInQ.Manuscript.RC.v2 (centralSpecialization uh) =
      ((primValuation (W.jrc h k') vL ((padicValInt 2 (amov - 2 * chimov) : ℕ) : ℤ)
        ((padicValNat 2 tA : ℕ) : ℤ) ((padicValNat 2 shaA : ℕ) : ℤ)
        ((padicValInt 2 (rmov + 1 - chimov * amov) : ℕ) : ℤ)
        ((ZInQ.Manuscript.RC.omega h : ℕ) : ℤ) : ℤ) : WithTop ℤ)

variable {W}

/-- **The real change of variables forces the period ratio** (tex 4098–4111): in every
`CalibrationModelRI`, `ρ_Ω = |a| γ / κ`. Kind: PROVED. -/
theorem rhoOm_eq {vL G₀ h k' : ℤ} {u : FractionRing Lambda}
    (M : CalibrationModelRI W vL G₀ h k' u) : M.rhoOm = rhoOf M.aPull M.gam M.kap := by
  have hper := ZInQ.Manuscript.RC.Central.padicValRat_period_ratio
    (ΩB := (M.rhoOm : ℝ) * M.OmA) M.hOmA
    (ZInQ.Manuscript.RC.Central.pullback_values M.hab) M.hgam M.hkap M.hcv
  have h1 := hper.1
  rw [mul_div_assoc, div_self M.hOmA, mul_one] at h1
  rw [rhoOf]
  exact_mod_cast h1

/-- **A period-free model gives a calibration model** (`Ω_𝒜 = 1`, `ρ_Ω = |a| γ / κ`).
Kind: PROVED. -/
def CalibrationModelRIP.toRI {vL G₀ h k' : ℤ} {u : FractionRing Lambda}
    (M : CalibrationModelRIP W vL G₀ h k' u) : CalibrationModelRI W vL G₀ h k' u where
  shaA := M.shaA
  shaB := M.shaB
  tA := M.tA
  tB := M.tB
  shaA_ne := M.shaA_ne
  shaB_ne := M.shaB_ne
  tA_ne := M.tA_ne
  tB_ne := M.tB_ne
  Scomp := M.Scomp
  cA := M.cA
  cB := M.cB
  tp := M.tp
  hTS := M.hTS
  hcpos := M.hcpos
  hcancel := M.hcancel
  hA1 := M.hA1
  hB := M.hB
  htp := M.htp
  alpha := M.alpha
  beta := M.beta
  hIJ := M.hIJ
  RegA := M.RegA
  RegB := M.RegB
  hadj := M.hadj
  aPull := M.aPull
  bPull := M.bPull
  hab := M.hab
  gam := M.gam
  kap := M.kap
  hgam := M.hgam
  hkap := M.hkap
  OmA := 1
  hRegA := M.hRegA
  hOmA := one_ne_zero
  rhoOm := rhoOf M.aPull M.gam M.kap
  hcv := by
    have hg : (M.gam : ℝ) ≠ 0 := by have := M.hgam.1; positivity
    have hk : (M.kap : ℝ) ≠ 0 := by have := M.hkap.1; positivity
    rw [rhoOf]
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs]
    field_simp
  hmilne := by
    have := M.hmilne
    rwa [mul_one]
  hsB := M.hsB
  hgB := M.hgB
  rmov := M.rmov
  amov := M.amov
  chimov := M.chimov
  Bexp := M.Bexp
  hchi := M.hchi
  hmne := M.hmne
  hrmov := M.hrmov
  hBexp := M.hBexp
  hvprim := M.hvprim

/-- **A calibration model gives a period-free model**: the period ratio is forced (`rhoOm_eq`) and
Milne's identity scales (`milne_scale`). Kind: PROVED. -/
def CalibrationModelRIP.ofRI {vL G₀ h k' : ℤ}
    {u : FractionRing Lambda} (M : CalibrationModelRI W vL G₀ h k' u) :
    CalibrationModelRIP W vL G₀ h k' u where
  shaA := M.shaA
  shaB := M.shaB
  tA := M.tA
  tB := M.tB
  shaA_ne := M.shaA_ne
  shaB_ne := M.shaB_ne
  tA_ne := M.tA_ne
  tB_ne := M.tB_ne
  Scomp := M.Scomp
  cA := M.cA
  cB := M.cB
  tp := M.tp
  hTS := M.hTS
  hcpos := M.hcpos
  hcancel := M.hcancel
  hA1 := M.hA1
  hB := M.hB
  htp := M.htp
  alpha := M.alpha
  beta := M.beta
  hIJ := M.hIJ
  RegA := M.RegA
  RegB := M.RegB
  hadj := M.hadj
  aPull := M.aPull
  bPull := M.bPull
  hab := M.hab
  gam := M.gam
  kap := M.kap
  hgam := M.hgam
  hkap := M.hkap
  hRegA := M.hRegA
  hmilne := by
    have h := M.hmilne
    rw [← rhoOm_eq M]
    have e1 : M.OmA = M.OmA * 1 := (mul_one _).symm
    have e2 : (M.rhoOm : ℝ) * M.OmA = M.OmA * (M.rhoOm : ℝ) := mul_comm _ _
    rw [e2] at h
    conv at h => rw [e1]
    rw [mul_one] at h
    exact (milne_scale M.hOmA).1 (by simpa using h)
  hsB := M.hsB
  hgB := M.hgB
  rmov := M.rmov
  amov := M.amov
  chimov := M.chimov
  Bexp := M.Bexp
  hchi := M.hchi
  hmne := M.hmne
  hrmov := M.hrmov
  hBexp := M.hBexp
  hvprim := M.hvprim

/-- **The two models are interchangeable.** Kind: PROVED. -/
theorem nonempty_calibrationModelRIP_iff {vL G₀ h k' : ℤ} {u : FractionRing Lambda} :
    Nonempty (CalibrationModelRIP W vL G₀ h k' u) ↔ Nonempty (CalibrationModelRI W vL G₀ h k' u) :=
  ⟨fun ⟨M⟩ => ⟨M.toRI⟩, fun ⟨M⟩ => ⟨CalibrationModelRIP.ofRI M⟩⟩

/-! ### At the package -/

variable [(Ecurve ℓ).IsElliptic]

/-- **The calibration model of the ring instance `r` at the package's coordinate**
(tex 3987–4141, 4909–4918): a period-free model at `u = pkg.uprim r` whose moving prime is one of
the package's moving primes at a retained stage (tex 2729–2737, 4066–4080). Kind: definition. -/
structure CalibrationAtPackage (pkg : RingInstancePackage W) (vL G₀ : ℤ) (r : RingInstance W) :
    Type where
  model : CalibrationModelRIP W vL G₀ r.h r.k (pkg.uprim r)
  stage : ℕ
  stage_mem : stage ∈ (pkg.inst r).data.G
  hrmov : model.rmov = ((pkg.inst r).data.P.Ψ.r stage : ℤ)

/-- **The inputs of the pinned (3.5) leaf with (4.6) from calibration models at the package**.
Kind: definition. -/
structure PackageInputsCalP (pkg : RingInstancePackage W) : Prop where
  hgen : ∀ r, ZInQ.Contrib.RC53Assist.OuterRealization.IsGenuineTwoTermModel (pkg.X r).M
  cal : ∃ vL G₀ : ℤ, 0 ≤ vL ∧ ∀ r : RingInstance W, Nonempty (CalibrationAtPackage pkg vL G₀ r)
  hreg : ∀ r : RingInstance W, RegularityInputsILP ℓ r.h r.k (pkg.uprim r)
  hout : ∀ A, OuterPinned pkg A

/-- The calibration models at the package give the calibration inputs. Kind: PROVED. -/
theorem PackageInputsCalP.toCal {pkg : RingInstancePackage W} (hin : PackageInputsCalP pkg) :
    PackageInputsCal pkg where
  hgen := hin.hgen
  cal := by
    obtain ⟨vL, G₀, hvL, hcal⟩ := hin.cal
    exact ⟨vL, G₀, hvL, fun r => ⟨(hcal r).some.model.toRI⟩⟩
  hreg := hin.hreg
  hout := hin.hout

/-- **The pinned (3.5) leaf from the package and calibration models at the package.**
Kind: PROVED (from the inputs). -/
theorem eq35InputsPinned_of_packageCalP (pkg : RingInstancePackage W)
    (hin : PackageInputsCalP pkg) : Eq35Leaf.Eq35InputsPinned W :=
  eq35InputsPinned_of_packageCal pkg hin.toCal

end ZInQ.Manuscript.MsEq35
