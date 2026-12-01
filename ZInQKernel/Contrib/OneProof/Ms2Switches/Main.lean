import ZInQKernel.Contrib.OneProof.Ms2Switches.QuadStep
import ZInQKernel.Contrib.OneProof.MsProp96.Summary

/-!
# Proposition 9.6 on the package from the switching configurations

Manuscript `diophantine_zq.tex`, Proposition `ex:limits-uniform-lower-bound`, paragraph
"Height-one regularity, including quadratic specializations" (tex 4976–5194).

`MsProp96.SwitchPrimesRegular pkg` is the residual statement of Proposition 9.6 on the package:
regularity of the primitive coordinate at the height-one primes `𝔭 ≠ (2)` at which the actual
start stage has fibre dimension different from one. Here:

* `SwitchConfigs pkg` (definition): at every such prime of every address, nonquadratic
  (`NqChain`) or quadratic (`QChain`) switching configurations started at the actual start stage
  `actualStartStage`;
* **`switchPrimesRegular_of_switchConfigs`** (PROVED): they give `SwitchPrimesRegular pkg`, hence
  (`MsProp96.primRegularG_of_switchPrimesRegular`) the package leaf `PrimRegularG pkg`;
  `NqSwitchConfigs`, `switchPrimesRegular_of_nqSwitchConfigs`: the nonquadratic special case.

The configurations are inputs; see `NqSwitch` for exactly which fields are derived and which are
not. In particular the chain is not tied here to the actual
Galois Selmer complexes with derivative local conditions, so this is a reduction, not a discharge.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Switches

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.MsProp96 (actualStartStage actualStartStage_u SwitchPrimesRegular
  primRegularG_of_switchPrimesRegular)

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **Nonquadratic switching configurations at every switch-needed prime** (tex 4976–5002,
5137–5158). Kind: definition. -/
def NqSwitchConfigs (pkg : GenuineSelmerPackage W) : Prop :=
  ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F, ∀ x : Addr F.b,
    ∀ (P : Ideal Lambda) [P.IsPrime] (hP : P.height = 1), P ≠ Ideal.span {2} →
      ∀ hne : (pkg.at_ hF x).uPrimG ≠ 0,
        (actualStartStage (pkg.at_ hF x) P hP hne).fiberDim (resAt P) ≠ 1 →
          Nonempty (NqChain P (actualStartStage (pkg.at_ hF x) P hP hne))

/-- **The residual statement of Proposition 9.6 from the switching configurations** (tex
4976–5191): at each switch-needed prime, the chain's switching data started at the actual start
stage make its coordinate, which is `uPrimG`, regular. Kind: PROVED. -/
theorem switchPrimesRegular_of_nqSwitchConfigs {pkg : GenuineSelmerPackage W}
    (h : NqSwitchConfigs pkg) : SwitchPrimesRegular pkg := by
  intro Co Ce F hF x P _ hP h2 hne h1
  obtain ⟨Ch⟩ := h Co Ce F hF x P hP h2 hne h1
  have := Ch.regularAt hP
  rwa [actualStartStage_u] at this

/-- **The package leaf from the switching configurations.** Kind: PROVED. -/
theorem primRegularG_of_nqSwitchConfigs {pkg : GenuineSelmerPackage W}
    (h : NqSwitchConfigs pkg) : PrimRegularG pkg :=
  primRegularG_of_switchPrimesRegular (switchPrimesRegular_of_nqSwitchConfigs h)

/-- **Switching configurations at every switch-needed prime**, nonquadratic or quadratic
(tex 4976–5158). Kind: definition. -/
def SwitchConfigs (pkg : GenuineSelmerPackage W) : Prop :=
  ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F, ∀ x : Addr F.b,
    ∀ (P : Ideal Lambda) [P.IsPrime] (hP : P.height = 1), P ≠ Ideal.span {2} →
      ∀ hne : (pkg.at_ hF x).uPrimG ≠ 0,
        (actualStartStage (pkg.at_ hF x) P hP hne).fiberDim (resAt P) ≠ 1 →
          Nonempty (NqChain P (actualStartStage (pkg.at_ hF x) P hP hne)) ∨
            Nonempty (QChain (actualStartStage (pkg.at_ hF x) P hP hne))

/-- **The residual statement of Proposition 9.6 from the switching configurations** (tex
4976–5191). Kind: PROVED. -/
theorem switchPrimesRegular_of_switchConfigs {pkg : GenuineSelmerPackage W}
    (h : SwitchConfigs pkg) : SwitchPrimesRegular pkg := by
  intro Co Ce F hF x P _ hP h2 hne h1
  rcases h Co Ce F hF x P hP h2 hne h1 with ⟨⟨Ch⟩⟩ | ⟨⟨Ch⟩⟩
  · have := Ch.regularAt hP
    rwa [actualStartStage_u] at this
  · have := Ch.regularAt hP h2
    rwa [actualStartStage_u] at this

/-- **The package leaf from the switching configurations.** Kind: PROVED. -/
theorem primRegularG_of_switchConfigs {pkg : GenuineSelmerPackage W}
    (h : SwitchConfigs pkg) : PrimRegularG pkg :=
  primRegularG_of_switchPrimesRegular (switchPrimesRegular_of_switchConfigs h)

end ZInQ.Contrib.OneProof.Ms2Switches
