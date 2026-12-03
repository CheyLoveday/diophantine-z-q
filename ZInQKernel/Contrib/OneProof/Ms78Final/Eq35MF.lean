import ZInQKernel.Contrib.OneProof.Ms78Final.Eq35MN
import ZInQKernel.Contrib.OneProof.Ms7Mx.CalN.MilneF
import ZInQKernel.Contrib.OneProof.Ms7Mx.R17.ShaFin

/-!
# The reduced (3.5) inputs with the ring-instance calibration under the finiteness of Ш

Manuscript `diophantine_zq.tex`: (3.5) (tex 2441–2446), the calibration (tex 3987–4141).

`Eq35InputsMS77MN` asks at every ring instance with `h ≠ 0` the inputs `Ms7Mx.CalN.CalRIInputsGMN`
(field `hinGM`), whose Milne identity is asserted without the finiteness of Ш. Here the same
(3.5) inputs ask `Ms7Mx.CalN.CalRIInputsGMF` (Milne's identity under the finiteness of
`Ш(E^{(h)})[2^∞]` and `Ш(E^{(hk)})[2^∞]`):

* `Eq35InputsMS77MF` (definition, data): the fields of `Eq35InputsMS77MN`, with `hinGM` asking
  `CalRIInputsGMF`;
* **`Eq35InputsMS77MF.toMN`** (definition): the inputs `Eq35InputsMS77MN`, the finiteness supplied
  at every ring instance by `Ms7Mx.R17.ShaFin.finite_shaTwo_pair_of_ringInstance` from the prints
  `Pr`, the instance's simple zero (rank one of `E^{(h)}`) and its rough-companion condition
  (`k < 0` and the central nonvanishing, rank zero, of `E^{(hk)}`);
* `Eq35InputsMS77MN.toF` (definition) and **`Eq35InputsMS77MN.toF_toMN`** (PROVED): the inputs of
  G2′ give the new ones, and back.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms78Final

open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
  ZInQ.Manuscript.RC.Uniform ZInQ.Manuscript.RC.Rings ZInQ.Manuscript.RC.Wiring Filter
open ZInQ.Manuscript.RC.Wiring.Eq35Leaf (RingInstance)
open ZInQ.Manuscript.MsEq35
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.Ms7E6
open ZInQ.Contrib.OneProof.Ms74Final (OuterValLarge Eq35LeafS3V)
open ZInQ.Contrib.OneProof.Ms7Mx.E6 (E6BaseN77M PoitouTateH2Tail)
open ZInQ.Contrib.OneProof.Ms7Mx.RSV (RIPrintsM RIMovingInputsTM CoordModelURM GaloisURM)
open ZInQ.Contrib.RC53Assist.CalibrationShape (MilneGlobalDimensionTwo)

section Inputs

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ} {pr : RIPrintsM}
  {hN : newformLevel (Ecurve ℓ) ≠ 0}

variable (W pr hN) in
/-- **The reduced (3.5) inputs, with the ring-instance calibration under the finiteness of Ш**
(definition, data): the fields of `Eq35InputsMS77MN`, with `hinGM` asking
`Ms7Mx.CalN.CalRIInputsGMF`. -/
structure Eq35InputsMS77MF (hℓ : 0 < ℓ) (hcd : MilneGlobalDimensionTwo) (hPT : PoitouTateH2Tail)
    (hNOS : NOSInertiaTwoPower ℓ) : Type 1 where
  /-- the base on Route B (Lemma 8.8 on the claim-free core and the central fibre facts, the
  stage prints) -/
  base : E6BaseN77M W pr hN
  /-- the moving constant -/
  cE : ℕ
  /-- the valuation of the fixed multiplier -/
  vL : ℤ
  /-- it is nonnegative -/
  hvL : 0 ≤ vL
  /-- the moving inputs -/
  hmov : RIMovingInputsTM (base.Q hcd hPT hNOS) cE
  /-- the ring-instance calibration on the genuine invariants, at `h ≠ 0` (tex 4022–4141), with
  Milne's identity at the structure's pair under the finiteness of Ш and the Kummer side read
  through its fields -/
  hinGM : ∀ r : RingInstance W, ∀ hne : r.h ≠ 0,
    Nonempty (Ms7Mx.CalN.CalRIInputsGMF W hℓ vL r.h r.k hne
      ((base.Q hcd hPT hNOS).toRetainedM.toPackage.uprim r))
  /-- the regularity identification up to units of `Λ_𝔭` (unit split) -/
  IRU : ∀ r : RingInstance W, (base.Q hcd hPT hNOS).toRetainedM.toPackage.uprim r ≠ 0 →
    ∀ (P : Ideal ZInQ.Manuscript.RC.Uniform.Lambda) [P.IsPrime], P.height = 1 →
      P ≠ Ideal.span {2} →
        ∃ M : CoordModelURM (base.Q hcd hPT hNOS).toRetainedM r P, Nonempty (GaloisURM M)
  /-- the outer input, at the starting valuations -/
  houtV : ∀ A, OuterValLarge (base.Q hcd hPT hNOS).toRetainedM.toPackage A

/-- **The inputs of G2′ from the new ones** (definition): `hinGM` through
`Ms7Mx.CalN.CalRIInputsGMF.toGMN`, the finiteness of Ш at every ring instance from the prints
`Pr` (`Ms7Mx.R17.ShaFin.finite_shaTwo_pair_of_ringInstance`), every other field copied. -/
def Eq35InputsMS77MF.toMN {hℓ : 0 < ℓ} {hcd : MilneGlobalDimensionTwo}
    {hPT : PoitouTateH2Tail} {hNOS : NOSInertiaTwoPower ℓ} (Pr : Prints)
    (I : Eq35InputsMS77MF W pr hN hℓ hcd hPT hNOS) : Eq35InputsMS77MN W pr hN hℓ hcd hPT hNOS where
  base := I.base
  cE := I.cE
  vL := I.vL
  hvL := I.hvL
  hmov := I.hmov
  hinGM r hne := (I.hinGM r hne).map fun J =>
    J.toGMN (Ms7Mx.R17.ShaFin.finite_shaTwo_pair_of_ringInstance Pr hℓ r hne)
  IRU := I.IRU
  houtV := I.houtV

/-- **The inputs of G2′ give the new ones** (definition): `hinGM` through
`Ms7Mx.CalN.CalRIInputsGMN.toF`, every other field copied. -/
def Eq35InputsMS77MN.toF {hℓ : 0 < ℓ} {hcd : MilneGlobalDimensionTwo} {hPT : PoitouTateH2Tail}
    {hNOS : NOSInertiaTwoPower ℓ} (I : Eq35InputsMS77MN W pr hN hℓ hcd hPT hNOS) :
    Eq35InputsMS77MF W pr hN hℓ hcd hPT hNOS where
  base := I.base
  cE := I.cE
  vL := I.vL
  hvL := I.hvL
  hmov := I.hmov
  hinGM r hne := (I.hinGM r hne).map Ms7Mx.CalN.CalRIInputsGMN.toF
  IRU := I.IRU
  houtV := I.houtV

/-- **Fit**: the inputs of G2′, through the new ones, are themselves. Kind: PROVED. -/
theorem Eq35InputsMS77MN.toF_toMN {hℓ : 0 < ℓ} {hcd : MilneGlobalDimensionTwo}
    {hPT : PoitouTateH2Tail} {hNOS : NOSInertiaTwoPower ℓ} (Pr : Prints)
    (I : Eq35InputsMS77MN W pr hN hℓ hcd hPT hNOS) : I.toF.toMN Pr = I :=
  rfl

end Inputs

end ZInQ.Contrib.OneProof.Ms78Final
