import ZInQKernel.Contrib.OneProof.VonKanelJ1.Print
import ZInQKernel.Contrib.OneProof.SSFaltings
import ZInQKernel.OneProof.H.LPrefix

/-!
# From von Känel's Lemma 4.1 to the interface `JavanpeykarJ1`

The interface `HDec.HSyn.G0Split.JavanpeykarJ1` bounds the stable Faltings height of an abelian
variety `J` over `ℚ` isomorphic to `J₁(N)` by `13·10⁶·N¹²`. Von Känel's Lemma 4.1
(`VonKanelJ1.vonKanelLemma41Print`, second clause) gives the bound `17·10³·N¹²`, stated through the
characterization `IsStableFaltingsHeight` of the stable Faltings height.

The theorem below passes from one to the other. To identify `IsStableFaltingsHeight J x` with
`stableFaltingsHeight J = x` it uses `ZInQ.SSFaltings.isStableFaltingsHeight_iffF`, whose inputs are:
- existence of Néron models;
- the base-change property `FaltingsSemistableHeightBC`;
- the semistable reduction theorem.
-/

set_option autoImplicit false

namespace VonKanelJ1

/-- Von Känel's Lemma 4.1 gives `JavanpeykarJ1`, given Néron models, the base-change property
`FaltingsSemistableHeightBC` and the semistable reduction theorem. -/
theorem javanpeykarJ1_of_vonKanelLemma41F (h : vonKanelLemma41Print)
    (hN1 : ZInQ.H5Neron.NeronModelExists) (hF : ZInQ.SSFaltings.FaltingsSemistableHeightBC)
    (hSS1 : ZInQ.HeightSplit.SemistableReductionThm) : HDec.HSyn.G0Split.JavanpeykarJ1 := by
  intro N hN J hJ g _ _ x hx
  have hx' : ZInQ.HeightSplit.IsStableFaltingsHeight J x :=
    (ZInQ.SSFaltings.isStableFaltingsHeight_iffF hN1 hF hSS1 J x).mpr hx
  have hle : x ≤ 17 * 10 ^ 3 * (N : ℝ) ^ 12 := (h N (by omega)).2.1 J hJ x hx'
  have hpow : (0 : ℝ) ≤ (N : ℝ) ^ 12 := by positivity
  nlinarith

end VonKanelJ1
