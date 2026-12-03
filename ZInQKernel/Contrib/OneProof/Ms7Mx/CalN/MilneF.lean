import ZInQKernel.Contrib.OneProof.Ms7Mx.CalN.Milne

/-!
# The ring-instance calibration inputs with Milne's identity under the finiteness of Ш

Manuscript `diophantine_zq.tex`, proof of Proposition `ex:arith-central-calibration`
(tex 3987–4141), with Milne, *Arithmetic Duality Theorems*, Theorem I.7.3, (7.3.1).

The field `milne` of `Ms7Mx.CalN.CalRIInputsGMN` asserts Milne's identity with the order
`shaBOf ℓ h k = 2^{len Ш(E^{(h)})[2^∞] + len Ш(E^{(hk)})[2^∞]}`, whose lengths are taken of
`Nat.card`s, also when those groups are infinite (where `Nat.card` is `0`). Milne's identity is a
statement about finite Ш. Here:

* `CalRIInputsGMF` (definition, data): the fields of `CalRIInputsGMN`, with `milne` asked only
  when `Ш(E^{(h)})[2^∞]` and `Ш(E^{(hk)})[2^∞]` are finite;
* **`CalRIInputsGMF.toGMN`** (definition): the inputs `CalRIInputsGMN`, given that finiteness;
* `CalRIInputsGMN.toF` (definition) and **`CalRIInputsGMN.toF_toGMN`** (PROVED): the inputs of
  G2′ give the new ones (the identity without the premises), and back.

The finiteness is supplied at the consumer (`Ms78Final.Eq35InputsMS77MF.toMN`) from the prints
and the ring instance's analytic ranks. Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.CalN

open ZInQ.Manuscript.RC ZInQ.Contrib.OneProof.Ms3Calibration ZInQ.Contrib.OneProof.Ms3Eq35
open ZInQ.Contrib.OneProof.Ms7E5.RingInstance
open ZInQ.Manuscript.RC.Height (heightB)
open ZInQ.Contrib.CloudB3RC53.Calibration (cBcanonical)
open ZInQ.Manuscript.SelmerTwoPower (sha)

attribute [local instance] Nat.fact_prime_two

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]

/-- **The ring-instance calibration inputs, with Milne's identity under the finiteness of Ш**
(tex 3987–4141): as `CalRIInputsGMN`, with Milne's identity (7.3.1) at the pair `(gA, gB)` asked
only when `Ш(E^{(h)})[2^∞]` and `Ш(E^{(hk)})[2^∞]` are finite. Kind: definition (data). -/
structure CalRIInputsGMF (W : ZInQ.Manuscript.RC.Wiring.WData ℓ) (hℓ : 0 < ℓ) (vL : ℤ) (h k : ℤ)
    (hh : h ≠ 0) (u : FractionRing ZInQ.Manuscript.RC.Uniform.Lambda) : Type 1 where
  /-- `|Ш(𝒜)[2^∞]|` -/
  shaA : ℕ
  /-- the Selmer sequence of the genuine Kummer complex with `|Ш| = shaA` (tex 4011–4014) -/
  hSel : ZInQ.Contrib.OneProof.Ms2Calibration.Disk.SelH1Selmer (riKummerData hℓ h k hh) shaA
  /-- finiteness of `Ш(𝒜)[2^∞]` (tex 4003–4006) -/
  shaA_ne : shaA ≠ 0
  /-- a point of `𝒜(ℚ) = E^{(h)}(K)` (e.g. a free generator) -/
  gA : APtsQ ℓ h k
  /-- a point of `ℬ(ℚ)` (e.g. a free generator) -/
  gB : BPtsQ ℓ h k
  /-- the isogeny indices `I`, `J` (tex 4082–4087) -/
  alpha : ℤ
  beta : ℤ
  hIJ : alpha * beta = 2
  /-- the height adjunction on the regulators `Reg_𝒜 = ĥ(gA)`, `Reg_ℬ = ĥ_ℬ(gB)`:
  `I Reg_ℬ = J Reg_𝒜` (tex 4022–4025, 4088–4090) -/
  hadj : (alpha : ℝ) * heightB (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) (h : ℚ) (k : ℚ) gB =
    (beta : ℝ) * gA.canonicalHeight
  /-- the regulator of `𝒜` is nonzero -/
  hRegA : gA.canonicalHeight ≠ 0
  /-- the component number of the ramified twist at `p ∣ k` is `|E[2]| = 4` (tex 4000–4001,
  4131–4140) -/
  hcB : ∀ p ∈ k.natAbs.primeFactors, cBcanonical ℓ (h : ℚ) p = 2 ^ 2
  /-- the pullback coefficients and the real kernel/cokernel orders (tex 4093–4104) -/
  aPull : ℤ
  bPull : ℤ
  gam : ℕ
  kap : ℕ
  hab : aPull * bPull = 4
  hgam : 1 ≤ gam ∧ gam ≤ 4
  hkap : 1 ≤ kap ∧ kap ≤ 4
  /-- **Milne's identity** (proof of I.7.3, (7.3.1)) at the pair of points `(gA, gB)` (e.g. free
  generators; at points that are not free generators this is not the printed identity), with the
  genuine orders, the canonical component numbers at the primes of `k` and the periods normalized
  to `(1, |a| γ / κ)`, **when `Ш(E^{(h)})[2^∞]` and `Ш(E^{(hk)})[2^∞]` are finite** -/
  milne : Finite (AddCommGroup.primaryComponent (sha (Etw ℓ h)) 2) →
    Finite (AddCommGroup.primaryComponent (sha (Etw ℓ (h * k))) 2) →
    ZInQ.Manuscript.RC.Central.MilneIsogenyInvariance shaA (shaBOf ℓ h k) (tAOf hℓ h k hh)
      (tAOf hℓ h k hh) (tB ℓ h k) (tB ℓ h k) (∏ p ∈ k.natAbs.primeFactors, (fun _ => 1) p)
      (∏ p ∈ k.natAbs.primeFactors, cBcanonical ℓ (h : ℚ) p) gA.canonicalHeight
      (heightB (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) (h : ℚ) (k : ℚ) gB) 1
      ((ZInQ.Manuscript.MsEq35.rhoOf aPull gam kap : ℚ) : ℝ)
  /-- the three central pieces of (4.6), the Kummer side with the fields it is read through -/
  models : CoordinateModelsKN W vL h k u
    (numbersOf hℓ h k hh shaA (genuineValues ℓ h k gA gB alpha beta aPull bPull gam kap))

/-- **The inputs of G2′ from the new ones, given the finiteness of Ш**: every field copied,
Milne's identity at the given finiteness. Kind: definition. -/
def CalRIInputsGMF.toGMN {W : ZInQ.Manuscript.RC.Wiring.WData ℓ} {hℓ : 0 < ℓ} {vL h k : ℤ}
    {hh : h ≠ 0} {u : FractionRing ZInQ.Manuscript.RC.Uniform.Lambda}
    (I : CalRIInputsGMF W hℓ vL h k hh u)
    (hfin : Finite (AddCommGroup.primaryComponent (sha (Etw ℓ h)) 2) ∧
      Finite (AddCommGroup.primaryComponent (sha (Etw ℓ (h * k))) 2)) :
    CalRIInputsGMN W hℓ vL h k hh u where
  shaA := I.shaA
  hSel := I.hSel
  shaA_ne := I.shaA_ne
  gA := I.gA
  gB := I.gB
  alpha := I.alpha
  beta := I.beta
  hIJ := I.hIJ
  hadj := I.hadj
  hRegA := I.hRegA
  hcB := I.hcB
  aPull := I.aPull
  bPull := I.bPull
  gam := I.gam
  kap := I.kap
  hab := I.hab
  hgam := I.hgam
  hkap := I.hkap
  milne := I.milne hfin.1 hfin.2
  models := I.models

/-- **The inputs of G2′ give the new ones**: every field copied, Milne's identity without its
premises. Kind: definition. -/
def CalRIInputsGMN.toF {W : ZInQ.Manuscript.RC.Wiring.WData ℓ} {hℓ : 0 < ℓ} {vL h k : ℤ}
    {hh : h ≠ 0} {u : FractionRing ZInQ.Manuscript.RC.Uniform.Lambda}
    (I : CalRIInputsGMN W hℓ vL h k hh u) : CalRIInputsGMF W hℓ vL h k hh u where
  shaA := I.shaA
  hSel := I.hSel
  shaA_ne := I.shaA_ne
  gA := I.gA
  gB := I.gB
  alpha := I.alpha
  beta := I.beta
  hIJ := I.hIJ
  hadj := I.hadj
  hRegA := I.hRegA
  hcB := I.hcB
  aPull := I.aPull
  bPull := I.bPull
  gam := I.gam
  kap := I.kap
  hab := I.hab
  hgam := I.hgam
  hkap := I.hkap
  milne := fun _ _ => I.milne
  models := I.models

/-- **Fit**: the inputs of G2′, through the new ones, are themselves. Kind: PROVED. -/
theorem CalRIInputsGMN.toF_toGMN {W : ZInQ.Manuscript.RC.Wiring.WData ℓ} {hℓ : 0 < ℓ}
    {vL h k : ℤ} {hh : h ≠ 0} {u : FractionRing ZInQ.Manuscript.RC.Uniform.Lambda}
    (I : CalRIInputsGMN W hℓ vL h k hh u)
    (hfin : Finite (AddCommGroup.primaryComponent (sha (Etw ℓ h)) 2) ∧
      Finite (AddCommGroup.primaryComponent (sha (Etw ℓ (h * k))) 2)) :
    I.toF.toGMN hfin = I :=
  rfl

end ZInQ.Contrib.OneProof.Ms7Mx.CalN
