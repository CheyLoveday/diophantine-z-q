import ZInQKernel.Contrib.OneProof.MsProp96.Start
import ZInQKernel.Contrib.OneProof.MsProp96.Local

/-!
# Proposition 9.6 on the genuine Selmer package: assembly and the residual statement

Manuscript `diophantine_zq.tex`, Proposition `ex:limits-uniform-lower-bound`, paragraph
"Height-one regularity, including quadratic specializations" (tex 4976–5194), and the base clause
(tex 5196–5199).

The text fixes a height-one prime `𝔭 ≠ (2)`, works with the actual primitive scalar complex over
`R = Λ_𝔭`, cancels the degree-zero and degree-three disks, and obtains a square two-term model
`C = [R^s → R^s]` whose generic kernel has rank one; if its fibre dimension is one, terminal
integrality gives `u_prim ∈ R` at once; otherwise one or two switches at new derivative primes
lower the fibre dimension, preserving the valuation of the coordinate, until it is one.

PROVED here, on the package's actual objects (the start stage is `actualStartStage`, built from the
package's limit chain, with coordinate `uPrimG`):

* **`regularAt_uPrimG_of_fiberDim_one`**: at a height-one prime `𝔭` at which the actual start stage
  has fibre dimension one, `uPrimG` is regular at `𝔭` (terminal integrality, no switch);
* `regularAt_uPrimG_of_eq_zero`: the base clause "if its actual generic class is zero, its
  coordinate is zero" in the form needed: a zero coordinate is regular everywhere;
* `SwitchPrimesRegular pkg` (definition): the residual statement — regularity of `uPrimG` at the
  height-one primes `𝔭 ≠ (2)` at which the actual start stage has fibre dimension different from one
  (the primes at which the text's switches are needed);
* **`primRegularG_iff_switchPrimesRegular`**: the package leaf `PrimRegularG pkg` is equivalent to
  `SwitchPrimesRegular pkg`; so Proposition 9.6 on the package is reduced, unconditionally, to the
  switch-needed primes;
* `primRegularG_of_switchedFrom`: switching data in the repo's frame, started at the actual start
  stage, at every switch-needed prime, give `PrimRegularG pkg`. The frame does not tie its later
  stages to actual derivative configurations, so this records the shape of the remaining argument;
  it is not a discharge;
* `inLamHalf_of_switchPrimesRegular`: hence `InLamHalf (W.uPrim F x)` at every address.

What remains (OPEN): `SwitchPrimesRegular pkg`, i.e. the switches of tex 4994–5170 on actual
objects. The tree has no Selmer complexes with the derivative local conditions
`D⁰ ⊕ (F ⊕ S)[-1] ⊕ D²[-2]` at new inert primes attached to the package, its staged presentation
pins the index type of relaxed primes to the chain indices, and its limit chain carries no
comparison maps to a `Λ`-adic Galois Selmer complex; so the switch configurations cannot be formed
from the package.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.MsProp96

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Uniform ZInQ.Manuscript.RC.Wiring
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.UniformSwitch
  ZInQ.Contrib.OneProof.GenuineSelmer

section Address

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ Filter.cofinite} {h28 : ZInQ.Manuscript.RC.Limits.MilneADT_I_2_8}
  {hI : ZInQ.Manuscript.RC.Local.IwasawaGenerators}
  (A : AddressPackage C D F x Ψ U hU h28 hI)

/-- **No switch needed: terminal integrality on the actual start stage** (tex 4983–4993,
5159–5189): at a height-one prime at which the actual start stage has fibre dimension one, the
primitive coordinate is regular. Kind: PROVED. -/
theorem regularAt_uPrimG_of_fiberDim_one (P : Ideal Lambda) [P.IsPrime] (hP : P.height = 1)
    (hne : A.uPrimG ≠ 0) (h1 : (actualStartStage A P hP hne).fiberDim (resAt P) = 1) :
    RegularAt P A.uPrimG :=
  regularAt_of_stage P hP _ h1 (actualStartStage_u A P hP hne)

/-- **A zero coordinate is regular** (tex 5196–5197). Kind: PROVED. -/
theorem regularAt_uPrimG_of_eq_zero (P : Ideal Lambda) [P.IsPrime] (h0 : A.uPrimG = 0) :
    RegularAt P A.uPrimG :=
  ⟨0, by rw [map_zero, h0]⟩

/-- **Switching data started at the actual start stage give regularity** (the algebraic frame of
tex 4994–5187). Kind: PROVED. -/
theorem regularAt_uPrimG_of_switchedFrom (P : Ideal Lambda) [P.IsPrime] (hP : P.height = 1)
    (hne : A.uPrimG ≠ 0) (X : SwitchedFrom P (actualStartStage A P hP hne)) :
    RegularAt P A.uPrimG := by
  have h := regularAt_of_switchedFrom P hP X
  rwa [actualStartStage_u] at h

end Address

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **The residual statement of Proposition 9.6 on the package**: at every address of every final
family and every height-one prime `𝔭 ≠ (2)` at which the actual start stage has fibre dimension
different from one (the primes where the text needs switches, tex 4994–5170), the primitive
coordinate is regular. Kind: definition. -/
def SwitchPrimesRegular (pkg : GenuineSelmerPackage W) : Prop :=
  ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F, ∀ x : Addr F.b,
    ∀ (P : Ideal Lambda) [P.IsPrime] (hP : P.height = 1), P ≠ Ideal.span {2} →
      ∀ hne : (pkg.at_ hF x).uPrimG ≠ 0,
        (actualStartStage (pkg.at_ hF x) P hP hne).fiberDim (resAt P) ≠ 1 →
          RegularAt P (pkg.at_ hF x).uPrimG

/-- **Proposition 9.6 on the package reduces to the switch-needed primes** (tex 4976–5194): the
package leaf holds iff the primitive coordinate is regular at the primes where the actual start
stage has fibre dimension different from one. The backward direction is the text's argument at
every other prime: the zero case, and terminal integrality on the actual start stage. Kind: PROVED. -/
theorem primRegularG_iff_switchPrimesRegular (pkg : GenuineSelmerPackage W) :
    PrimRegularG pkg ↔ SwitchPrimesRegular pkg := by
  rw [primRegularG_iff_regularAt]
  constructor
  · intro h Co Ce F hF x P _ hP hne _ _
    exact h Co Ce F hF x P hP hne
  · intro h Co Ce F hF x P _ hP hne
    by_cases h0 : (pkg.at_ hF x).uPrimG = 0
    · exact regularAt_uPrimG_of_eq_zero _ P h0
    · by_cases h1 : (actualStartStage (pkg.at_ hF x) P hP h0).fiberDim (resAt P) = 1
      · exact regularAt_uPrimG_of_fiberDim_one _ P hP h0 h1
      · exact h Co Ce F hF x P hP hne h0 h1

/-- **The package leaf from the residual statement.** Kind: PROVED. -/
theorem primRegularG_of_switchPrimesRegular {pkg : GenuineSelmerPackage W}
    (h : SwitchPrimesRegular pkg) : PrimRegularG pkg :=
  (primRegularG_iff_switchPrimesRegular pkg).2 h

/-- **`InLamHalf` of the primitive coordinates from the residual statement** (tex 4915–4918).
Kind: PROVED. -/
theorem inLamHalf_of_switchPrimesRegular {pkg : GenuineSelmerPackage W}
    (h : SwitchPrimesRegular pkg) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (x : Addr F.b) :
    InLamHalf (W.toRCData.uPrim F x) :=
  (primRegularG_of_switchPrimesRegular h).inLamHalf hF x

/-- **The package leaf from switching data started at the actual stage at every switch-needed
prime** (the repo's frame; see the module docstring for its scope). Kind: PROVED. -/
theorem primRegularG_of_switchedFrom {pkg : GenuineSelmerPackage W}
    (h : ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F, ∀ x : Addr F.b,
      ∀ (P : Ideal Lambda) [P.IsPrime] (hP : P.height = 1), P ≠ Ideal.span {2} →
        ∀ hne : (pkg.at_ hF x).uPrimG ≠ 0,
          (actualStartStage (pkg.at_ hF x) P hP hne).fiberDim (resAt P) ≠ 1 →
            Nonempty (SwitchedFrom P (actualStartStage (pkg.at_ hF x) P hP hne))) :
    PrimRegularG pkg :=
  primRegularG_of_switchPrimesRegular fun Co Ce F hF x P _ hP h2 hne h1 =>
    let ⟨X⟩ := h Co Ce F hF x P hP h2 hne h1
    regularAt_uPrimG_of_switchedFrom _ P hP hne X

end ZInQ.Contrib.OneProof.MsProp96
