import ZInQKernel.Contrib.OneProof.Ms3Eq35.Cal.Moving
import ZInQKernel.Contrib.OneProof.MsEq35.CalibrationPinned
import ZInQKernel.Contrib.OneProof.Ms2Retained.RiRetained
import ZInQKernel.Contrib.OneProof.Ms2Calibration.TameInertia

/-!
# Lane T7a: the input `cal` of the (3.5) inputs from finer calibration inputs

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-central-calibration` (tex 3987–4141), at
the ring instances `(h, k')` (tex 2418–2446), where Proposition `ex:limits-uniform-lower-bound`
uses it (tex 4909–4972).

The (3.5) inputs ask

`cal : ∃ vL G₀ : ℤ, 0 ≤ vL ∧ ∀ r, Nonempty (CalibrationAtPackage Q.toPackage vL G₀ r)`

for a retained package `Q`. A `CalibrationAtPackage` is a period-free calibration model whose
moving prime is the moving prime `Ψ.r s` of the instance's presentation at a retained stage `s`.
Here the model is assembled from strictly finer statements, following the proof of the
proposition step by step:

* **the moving prime** (tex 4066–4075): the stage `s` is CHOSEN (a retained stage with
  `c_E + 1 ≤ s` and `r_s ∤ h`, `exists_stage`), and the trace, sign and exponent are the GENUINE
  values `a_r` (point count), `(h/r)` and `v₂(r − 1)`; all moving facts are PROVED
  (`movingFieldsAt_of_bound`, `two_pow_dvd_of_tame`) from `RIMovingInputs Q c_E` (the
  tame-inertia bound, the degree one of the moving places, the trace bound, `h ≠ 0`);
* **the isogeny bookkeeping** (tex 4020–4040, 4050–4137) for `𝒜 = Res_{K/ℚ}(E^{(h)}_K)` and
  `ℬ = E^{(h)} × E^{(hk')}`: the values `IsogenyNumbers` of the invariants of `𝒜`, `ℬ` and six
  separately stated properties, each with its own source (`FiniteOrders`, `ComponentCount`,
  `IsogenyIndices`, `PullbackPeriods`, `MilneIdentity`, `TorsionBound`). The order
  `|Ш(ℬ)[2^∞]|` is DEFINED as `2^{s(h) + s(hk')}` (`shaBOf`; tex 4053–4056), so
  `s_ℬ = s(h) + s(hk')` and its nonvanishing are PROVED (`shaBOf_length`, `shaBOf_ne`). The
  component exponent is the manuscript's `t_p = 2` (full rational two-torsion, tex 4000–4001,
  4140), so `t_p ≤ 2` is PROVED;
* **the coordinate** (tex 4050–4080, with Lemma `ex:arith-central-specialization`, tex
  3895–3986): `CoordinateNet`, the valuation of the central specialization of the package's
  coordinate, in its net form `2 j + 2 v₂L + 2 g_𝒜 − s_𝒜 − 4 ω(h)` (the moving prime cancels,
  tex 4076–4078). The bookkeeping form the model asks (with the two moving lengths `v₂ N` and the
  two occurrences of `v₂ m`) is PROVED from it (`primValuation_eq_net`, `MovingFieldsAt.hvN`).

PROVED:
* `CalRIInputs.toRIP`: a period-free model from the inputs at any moving facts;
* `calibrationAtPackage_of_inputs`: the model at the package, at a chosen retained stage;
* **`cal_of_inputs`**: the field `cal` for an arbitrary retained package.

Kinds: definitions and PROVED. Standard axioms.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3Eq35

open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
  ZInQ.Manuscript.RC.Uniform ZInQ.Manuscript.RC.Rings ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Wiring.Eq35Leaf (RingInstance)
open ZInQ.Manuscript.MsEq35 (CalibrationModelRIP CalibrationAtPackage rhoOf)
open ZInQ.Contrib.OneProof.Ms2Retained (RIPrints RetainedPackage)
open ZInQ.Contrib.OneProof.MsCalibration (aTrace chiSign MovingTraceBound)

attribute [local instance] Nat.fact_prime_two

/-! ### The isogeny bookkeeping -/

/-- **The values of the invariants of the isogenous pair** `𝒜 = Res_{K/ℚ}(E^{(h)}_K)`,
`ℬ = E^{(h)} × E^{(hk')}` (tex 4050–4113): `|Ш(𝒜)[2^∞]|`, `|Ш(ℬ)[2^∞]|`, `|𝒜(ℚ)_tors[2^∞]|`,
`|ℬ(ℚ)_tors[2^∞]|` (the order `|Ш(ℬ)[2^∞]|` is not a field: it is DEFINED from the two twists,
`shaBOf`), a finite set of primes with the component numbers of `𝒜`, `ℬ` at them, the
isogeny indices `I`, `J` (tex 4082–4087), the regulators, the pullback coefficients `a`, `b`
(tex 4093–4095) and `|coker φ_ℝ|`, `|ker φ_ℝ|` (tex 4097–4102). The tree has no Lean objects for
`𝒜`, `ℬ`, their Néron models or Tate–Shafarevich groups; these are the values those objects
have. Kind: definition (data). -/
structure IsogenyNumbers : Type where
  /-- `|Ш(𝒜)[2^∞]|` -/
  shaA : ℕ
  /-- `|𝒜(ℚ)_tors[2^∞]|` -/
  tA : ℕ
  /-- `|ℬ(ℚ)_tors[2^∞]|` -/
  tB : ℕ
  /-- the primes carrying the component numbers -/
  Scomp : Finset ℕ
  /-- the component numbers of `𝒜` -/
  cA : ℕ → ℕ
  /-- the component numbers of `ℬ` -/
  cB : ℕ → ℕ
  /-- the index `I = [ℬ(ℚ)_free : φ 𝒜(ℚ)_free]` -/
  alpha : ℤ
  /-- the index `J = [𝒜(ℚ)_free : ψ ℬ(ℚ)_free]` -/
  beta : ℤ
  /-- the regulator of `𝒜` -/
  RegA : ℝ
  /-- the regulator of `ℬ` -/
  RegB : ℝ
  /-- `φ^*ω_ℬ = a ω_𝒜` -/
  aPull : ℤ
  /-- `ψ^*ω_𝒜 = b ω_ℬ` -/
  bPull : ℤ
  /-- `|coker φ_ℝ|` -/
  gam : ℕ
  /-- `|ker φ_ℝ|` -/
  kap : ℕ

/-- **`|Ш(ℬ)[2^∞]| = 2^{s(h) + s(hk')}`** (tex 4053–4056: `Ш` of the product `ℬ` is the product
of the two `Ш`'s, with the lengths `s(h) = sFun ℓ h` of the twists). Kind: definition. -/
def shaBOf (ℓ : ℕ) (h k' : ℤ) : ℕ :=
  2 ^ (ZInQ.Manuscript.RC.shaLength (ZInQ.Manuscript.RC.Etw ℓ h) +
    ZInQ.Manuscript.RC.shaLength (ZInQ.Manuscript.RC.Etw ℓ (h * k')))

/-- `|Ш(ℬ)[2^∞]| ≠ 0`. Kind: PROVED. -/
theorem shaBOf_ne (ℓ : ℕ) (h k' : ℤ) : shaBOf ℓ h k' ≠ 0 := by
  unfold shaBOf; positivity

/-- **`s_ℬ = s(h) + s(hk')`** (tex 4053–4056). Kind: PROVED. -/
theorem shaBOf_length (ℓ : ℕ) (h k' : ℤ) :
    ((padicValNat 2 (shaBOf ℓ h k') : ℕ) : ℤ) = sFun ℓ h + sFun ℓ (h * k') := by
  unfold shaBOf sFun
  rw [padicValNat.prime_pow]
  push_cast
  rfl

/-- **Finite Tate–Shafarevich groups and nonzero torsion orders** (tex 4003–4004, 4020–4021: at a
known simple zero, Lemma `lem:forward-rank` gives finite `Ш`; printed source of that lemma:
Kolyvagin's theorem, UNREAD). The torsion orders are orders of groups. Kind: definition. -/
structure FiniteOrders (N : IsogenyNumbers) : Prop where
  shaA_ne : N.shaA ≠ 0
  tA_ne : N.tA ≠ 0
  tB_ne : N.tB ≠ 0

/-- **The component numbers** (tex 4032–4040, 4114–4137): the companion primes are among the
primes carried; component numbers of `𝒜` are positive; they agree with those of `ℬ` away from the
companion primes (split primes and good primes, tex 4131); at a companion prime the Weil
restriction has connected special fibre (tex 4128–4130), and the ramified twist has
`#Ẽ₀[2](𝔽_p) = 2^2` components (Edixhoven, Thm 5.3 and Rem. 5.4.1, pp. 299–300, UNREAD, with the
full rational two-torsion of the setting, tex 4000–4001, 4140). Kind: definition. -/
structure ComponentCount (k' : ℤ) (N : IsogenyNumbers) : Prop where
  hTS : k'.natAbs.primeFactors ⊆ N.Scomp
  hcpos : ∀ p ∈ N.Scomp, 0 < N.cA p
  hcancel : ∀ p ∈ N.Scomp, p ∉ k'.natAbs.primeFactors → N.cA p = N.cB p
  hA1 : ∀ p ∈ k'.natAbs.primeFactors, N.cA p = 1
  hB : ∀ p ∈ k'.natAbs.primeFactors, N.cB p = 2 ^ 2

/-- **The isogeny indices and regulators** (tex 4022–4025, 4082–4090): the sum/difference
isogenies are dual and compose to `[2]`, so `IJ = 2`, and the height adjunction on generators
gives `I Reg_ℬ = J Reg_𝒜` (equivalently `Reg_ℬ / Reg_𝒜 = 2 / I^2`); the regulator of the rank-one
`𝒜` is nonzero. Kind: definition. -/
structure IsogenyIndices (N : IsogenyNumbers) : Prop where
  hIJ : N.alpha * N.beta = 2
  hadj : (N.alpha : ℝ) * N.RegB = (N.beta : ℝ) * N.RegA
  hRegA : N.RegA ≠ 0

/-- **The pullback coefficients and the real change of variables** (tex 4093–4104): `ab = 4`, and
`|ker φ_ℝ|`, `|coker φ_ℝ|` are orders of groups of order at most four. Kind: definition. -/
structure PullbackPeriods (N : IsogenyNumbers) : Prop where
  hab : N.aPull * N.bPull = 4
  hgam : 1 ≤ N.gam ∧ N.gam ≤ 4
  hkap : 1 ≤ N.kap ∧ N.kap ≤ 4

/-- **Cassels' isogeny invariance in Milne's form** (tex 4027–4030, 4106–4113; Milne, *Arithmetic
Duality Theorems*, proof of I.7.3, (7.3.1), UNREAD), with the periods normalized by the real change
of variables to `(Ω_𝒜, Ω_ℬ) = (1, |a| γ / κ)` (both sides are homogeneous in the periods,
`MsEq35.milne_scale`). Kind: definition (a proposition). -/
def MilneIdentity (ℓ : ℕ) (h k' : ℤ) (N : IsogenyNumbers) : Prop :=
  ZInQ.Manuscript.RC.Central.MilneIsogenyInvariance N.shaA (shaBOf ℓ h k') N.tA N.tA N.tB N.tB
    (∏ p ∈ N.Scomp, N.cA p) (∏ p ∈ N.Scomp, N.cB p) N.RegA N.RegB 1
    ((rhoOf N.aPull N.gam N.kap : ℚ) : ℝ)

/-- **The rational two-primary torsion of `ℬ` is uniformly bounded** (tex 4115–4116: "bounded by
the fixed local types at two"). Kind: definition (a proposition). -/
def TorsionBound (G₀ : ℤ) (N : IsogenyNumbers) : Prop :=
  ((padicValNat 2 N.tB : ℕ) : ℤ) ≤ G₀

/-! ### The coordinate -/

/-- **The coordinate valuation in net form** (tex 4050–4080, with Lemma
`ex:arith-central-specialization`, tex 3895–3986): for every `u_h ∈ Λ[1/2]` with image `u`, the
central specialization has valuation `2 j_rc(h, k') + 2 v₂L + 2 g_𝒜 − s_𝒜 − 4 ω(h)`: the class and
the functional contribute `j_rc + v₂(Lm)` each (tex 4061–4062), the ordinary Kummer torsion disks
`g_𝒜, s_𝒜, g_𝒜` contribute `2 g_𝒜 − s_𝒜` (tex 4057–4060), the two moving local lengths cancel the
two `v₂ m` (tex 4066–4078), and the two places above each active prime contribute `−4`
(tex 4078–4080). Kind: definition (a proposition). -/
def CoordinateNet {ℓ : ℕ} (W : WData ℓ) (vL : ℤ) (h k' : ℤ) (u : FractionRing Lambda)
    (N : IsogenyNumbers) : Prop :=
  ∀ uh : LambdaHalf, lambdaHalfToFrac uh = u →
    ZInQ.Manuscript.RC.v2 (centralSpecialization uh) =
      ((netValuation (W.jrc h k') vL ((padicValNat 2 N.tA : ℕ) : ℤ)
        ((padicValNat 2 N.shaA : ℕ) : ℤ) ((ZInQ.Manuscript.RC.omega h : ℕ) : ℤ) : ℤ) : WithTop ℤ)

/-- **The calibration inputs at a ring instance `(h, k')` and coordinate `u`** (tex 3987–4141):
the values of the isogeny invariants with their six properties, and the net coordinate
valuation. No moving-prime datum and no stage is an input. Kind: definition (data). -/
structure CalRIInputs {ℓ : ℕ} (W : WData ℓ) (vL G₀ : ℤ) (h k' : ℤ) (u : FractionRing Lambda) :
    Type where
  N : IsogenyNumbers
  fin : FiniteOrders N
  comp : ComponentCount k' N
  idx : IsogenyIndices N
  per : PullbackPeriods N
  milne : MilneIdentity ℓ h k' N
  tors : TorsionBound G₀ N
  coord : CoordinateNet W vL h k' u N

variable {ℓ : ℕ} {W : WData ℓ}

/-- **The period-free model from the inputs and moving facts** (tex 3987–4141): the isogeny
fields from the six properties (with `|Ш(ℬ)[2^∞]|` defined by `shaBOf`, so `s_ℬ = s(h) + s(hk')`
is PROVED, and `t_p = 2`, so `t_p ≤ 2` holds), the moving fields from the
moving facts, and the bookkeeping valuation from the net valuation (`primValuation_eq_net`, with
`v₂ N = v₂ m`). Kind: definition. -/
def CalRIInputs.toRIP {vL G₀ h k' : ℤ} {u : FractionRing Lambda}
    (I : CalRIInputs W vL G₀ h k' u) (rmov amov chimov : ℤ) (Bexp : ℕ)
    (hm : MovingFieldsAt rmov amov chimov Bexp) : CalibrationModelRIP W vL G₀ h k' u where
  shaA := I.N.shaA
  shaB := shaBOf ℓ h k'
  tA := I.N.tA
  tB := I.N.tB
  shaA_ne := I.fin.shaA_ne
  shaB_ne := shaBOf_ne ℓ h k'
  tA_ne := I.fin.tA_ne
  tB_ne := I.fin.tB_ne
  Scomp := I.N.Scomp
  cA := I.N.cA
  cB := I.N.cB
  tp := fun _ => 2
  hTS := I.comp.hTS
  hcpos := I.comp.hcpos
  hcancel := I.comp.hcancel
  hA1 := I.comp.hA1
  hB := I.comp.hB
  htp := fun _ _ => le_rfl
  alpha := I.N.alpha
  beta := I.N.beta
  hIJ := I.idx.hIJ
  RegA := I.N.RegA
  RegB := I.N.RegB
  hadj := I.idx.hadj
  aPull := I.N.aPull
  bPull := I.N.bPull
  hab := I.per.hab
  gam := I.N.gam
  kap := I.N.kap
  hgam := I.per.hgam
  hkap := I.per.hkap
  hRegA := I.idx.hRegA
  hmilne := I.milne
  hsB := shaBOf_length ℓ h k'
  hgB := I.tors
  rmov := rmov
  amov := amov
  chimov := chimov
  Bexp := Bexp
  hchi := hm.hchi
  hmne := hm.hmne
  hrmov := hm.hrmov
  hBexp := hm.hBexp
  hvprim := fun uh huh => by
    rw [I.coord uh huh, hm.hvN, primValuation_eq_net]

/-! ### At the retained package -/

/-- **`2^{2s} ∣ r_s − 1` for a moving character of a presentation** (tex 3585–3586): the
character `ψ_s` is onto `ℤ/2^{2s}` on inertia at the place over `r_s` (a field of the character),
`r_s` is odd (`r_s ∤ 2N`), and the place has residue field `𝔽_{r_s}`; the tame-inertia bound
(isolated statement `TameInertiaTwoPower`) gives the divisibility. Kind: PROVED. -/
theorem two_pow_dvd_of_tame {K : Type} [Field K] [NumberField K] {Q : Finset ℕ}
    (hT : ZInQ.Contrib.OneProof.Ms2Calibration.TameInertiaTwoPower)
    (Ψ : FamilyMovingCharacter K ℓ Q) (s : ℕ)
    (hdeg : Nat.card (NumberField.RingOfIntegers K ⧸ (Ψ.placeR s).asIdeal) = Ψ.r s) :
    2 ^ (2 * s) ∣ Ψ.r s - 1 := by
  have hr := Ψ.r_prime s
  have hr2 : Ψ.r s ≠ 2 := by
    intro h2
    apply Ψ.r_not_twoN s
    rw [h2]
    exact dvd_mul_right 2 _
  have hodd : Odd (Nat.card (NumberField.RingOfIntegers K ⧸ (Ψ.placeR s).asIdeal)) := by
    rw [hdeg]; exact hr.odd_of_ne_two hr2
  have h := hT K (Ψ.Sr s) (Ψ.placeR s) (2 * s) (Ψ.ψ s) (Ψ.ψ_open s) hodd (Ψ.inertia_onto s)
  rwa [hdeg] at h

variable [(Ecurve ℓ).IsElliptic] {pr : RIPrints}

/-- **The moving inputs of a retained package** (Proposition `ex:arith-moving-character`,
tex 3500–3702, as used at tex 4066–4075), with one constant `c_E`:

* `tame`: the tame-inertia bound (isolated statement of the tree, `TameInertiaTwoPower`; local
  class field theory / the tame quotient of inertia, Serre, *Local Fields*, Ch. IV §2, UNREAD);
* `deg`: the place of the presentation's character over each moving prime `r_s` has residue field
  `𝔽_{r_s}` (the moving prime splits in `K`, tex 4066: "the split moving prime `r_i`"; the
  presentation does not record the degree);
* `trace`: the trace bound `v₂(2 ± a_{r_s}) ≤ c_E` at every stage (tex 3507–3511, 3686–3693; the
  presentation's character `FamilyMovingCharacter` does not carry it, while the bounded
  construction of the family characters proves it from Serre's open image theorem);
* `hne`: `h ≠ 0` at every ring instance (`h` is a fundamental discriminant, tex 2404–2408;
  `RingInstance` keeps the filter `prepared` abstract).

Kind: definition (a proposition). -/
structure RIMovingInputs (Q : RetainedPackage W pr) (cE : ℕ) : Prop where
  tame : ZInQ.Contrib.OneProof.Ms2Calibration.TameInertiaTwoPower
  deg : ∀ (r : RingInstance W) (s : ℕ),
    Nat.card (NumberField.RingOfIntegers (Q.D r).P.K ⧸ ((Q.D r).P.Ψ.placeR s).asIdeal) =
      (Q.D r).P.Ψ.r s
  trace : ∀ (r : RingInstance W) (s : ℕ), MovingTraceBound ℓ ((Q.D r).P.Ψ.r s) cE
  hne : ∀ r : RingInstance W, r.h ≠ 0

/-- **The calibration model at the package from the inputs** (tex 3987–4141, 4066–4075): the
stage is a retained stage `s` with `c_E + 1 ≤ s` and `r_s ∤ h` (it exists: the stage set is
large for a nonprincipal ultrafilter and the moving primes are injective, `exists_stage`), the
moving prime is the presentation's `r_s`, with the genuine trace, sign and exponent, and
`2^{2s} ∣ r_s − 1` from the tame-inertia bound (`two_pow_dvd_of_tame`). Kind: PROVED. -/
theorem calibrationAtPackage_of_inputs (Q : RetainedPackage W pr) {cE : ℕ}
    (hmov : RIMovingInputs Q cE) {vL G₀ : ℤ} (r : RingInstance W)
    (I : CalRIInputs W vL G₀ r.h r.k (Q.toPackage.uprim r)) :
    Nonempty (CalibrationAtPackage Q.toPackage vL G₀ r) := by
  obtain ⟨s, hsG, hs, hh⟩ := exists_stage (Q.D r).U (Q.D r).hU ((Q.D r).hG pr)
    (Q.D r).P.Ψ.r_injective (hmov.hne r) (cE + 1)
  have hc := two_pow_dvd_of_tame hmov.tame (Q.D r).P.Ψ s (hmov.deg r s)
  have hm := movingFieldsAt_of_bound ((Q.D r).P.Ψ.r_prime s) hh hc (by omega) (hmov.trace r s)
  exact ⟨{ model := I.toRIP _ _ _ _ hm
           stage := s
           stage_mem := hsG
           hrmov := rfl }⟩

/-- **The field `cal` of the (3.5) inputs from the finer calibration inputs**, for an arbitrary
retained package `Q` (Proposition `ex:arith-central-calibration`, tex 3987–4141, at the ring
instances, tex 4909–4972): the fixed constants `v₂L ≥ 0` (the fixed multiplier `L` of (4.5),
tex 3897, 3914) and `G₀` (tex 4115–4116), the moving inputs of the presentations with one
constant `c_E`, and at every ring instance the calibration inputs at the package's coordinate.
Kind: PROVED (from the inputs). -/
theorem cal_of_inputs (Q : RetainedPackage W pr) (cE : ℕ) (vL G₀ : ℤ) (hvL : 0 ≤ vL)
    (hmov : RIMovingInputs Q cE)
    (hin : ∀ r : RingInstance W, Nonempty (CalRIInputs W vL G₀ r.h r.k (Q.toPackage.uprim r))) :
    ∃ vL G₀ : ℤ, 0 ≤ vL ∧ ∀ r, Nonempty (CalibrationAtPackage Q.toPackage vL G₀ r) :=
  ⟨vL, G₀, hvL, fun r => calibrationAtPackage_of_inputs Q hmov r (hin r).some⟩

end ZInQ.Contrib.OneProof.Ms3Eq35
