import ZInQKernel.Contrib.OneProof.RC.PrintsAnalytic.ModularNewformPrinted
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.Carrier

/-!
# Modularity in newform form, narrowed to the odd quadratic twists of `E₁ = curve 1`

The narrowed replacement of `PrintsAnalytic.ModularNewform` in the copied cone: the passage from a
modular curve to its newform (`LiCarayolNewformOfModular`, proved from two prints and two readings)
together with modularity of the curves `curve c` with `c` odd (`OddModular`, route C, from the
level-24 newform). From it, each `curve c` with `c` odd has a weight-two newform of trivial
nebentypus with the coefficients of `L(curve c, s)`, and every modular elliptic curve has one.

* `ModularNewformOdd` (definition): `LiCarayolNewformOfModular ∧ OddModular`;
* `ModularNewformOdd.newformAt` (PROVED): the newform of a modular elliptic curve;
* `ModularNewformOdd.newformOdd` (PROVED): the newform of `curve c`, `c` odd (the narrowed
  form of `modularNewform_of_bcdt_liCarayol`);
* `modularNewformOdd_of_printed`, `modularNewformOdd_of_es24` (PROVED): the producers;
* `isModular_of_modularNewformOdd` (PROVED): `OddModular` (the narrowed form of
  `bcdtThmA_of_modularNewform`).

Kinds: definitions and PROVED. Standard axioms.
-/

namespace ZInQ.Contrib.OneProof.Ms7Mx.BCNB

open ZInQ.Manuscript.RC.PrintsAnalytic
open ZInQ.Contrib.CloudB3RC53.ModularWeil (LiCarayolNewformOfModular)
open ZInQ.Contrib.RC53Assist.NewformGlueG0 (Li1975StrongMultiplicityOneWeightTwo)
open ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent
  (Shimura1973ConjugateEigenforms Carayol1986RationalNewformEulerFactors
    Faltings1983EulerFactorRigidityQ liCarayolNewformOfModular_of_printed_corollaries)

/-- **The narrowed modularity-in-newform-form input**: the newform of a modular curve, and
modularity of the curves `curve c` with `c` odd. Definition. -/
def ModularNewformOdd : Prop := LiCarayolNewformOfModular ∧ OddModular

/-- **The newform of a modular elliptic curve** (PROVED). -/
theorem ModularNewformOdd.newformAt (h : ModularNewformOdd) {E : WeierstrassCurve ℚ}
    (hE : E.IsElliptic) (hM : ZInQ.Manuscript.PoleS12.IsModular E) :
    ∃ N : ℕ, ∃ (_ : NeZero N), ∃ f : HeckeRing.GL2.Newform N 2, IsNewformOf E f := by
  obtain ⟨N, hN, f, hf⟩ := hM
  obtain ⟨M, hM0, F, -, hχ, hcoeff⟩ := h.1 E hE N hN f hf
  exact ⟨M, hM0, F, hχ, fun n hn => by simpa [nfCoeff, lcoeff] using hcoeff n hn⟩

/-- **The newform of `curve c`, `c` odd** (PROVED). -/
theorem ModularNewformOdd.newformOdd (h : ModularNewformOdd) (c : ℤ) (hc : c ≠ 0) (hodd : Odd c) :
    ∃ N : ℕ, ∃ (_ : NeZero N), ∃ f : HeckeRing.GL2.Newform N 2,
      IsNewformOf (ZInQ.Manuscript.curve (c : ℚ)) f :=
  h.newformAt (ZInQ.Manuscript.PoleRC.curve_isElliptic (by exact_mod_cast hc)) (h.2 c hc hodd)

/-- **From odd modularity, two prints and two readings** (PROVED). -/
theorem modularNewformOdd_of_printed (hM : OddModular)
    (hS : Shimura1973ConjugateEigenforms) (hL : Li1975StrongMultiplicityOneWeightTwo)
    (hC : Carayol1986RationalNewformEulerFactors) (hF : Faltings1983EulerFactorRigidityQ) :
    ModularNewformOdd :=
  ⟨liCarayolNewformOfModular_of_printed_corollaries hS hL hC hF, hM⟩

/-- **From the level-24 newform** (PROVED). -/
theorem modularNewformOdd_of_es24 (h24 : ZInQ.Manuscript.PoleS12.HRankV1.ES24)
    (hLC : LiCarayolNewformOfModular) : ModularNewformOdd :=
  ⟨hLC, oddModular_of_es24 h24⟩

/-- **Back to modularity at the odd family** (the narrowed round trip). PROVED. -/
theorem isModular_of_modularNewformOdd (h : ModularNewformOdd) : OddModular := h.2

end ZInQ.Contrib.OneProof.Ms7Mx.BCNB
