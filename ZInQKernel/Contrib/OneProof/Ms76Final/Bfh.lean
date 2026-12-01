import ZInQKernel.Contrib.OneProof.Ms7Mx.E26.Composite
import ZInQKernel.Contrib.OneProof.Ms7E19.Discharge
import ZInQKernel.Contrib.OneProof.Ms3Interface.FinalAll

/-!
# Theorem 5.3, edition MS7.6: the nonvanishing of twists from Waldspurger's theorem

The input `BFHNonvanishing` of edition MS7.5 (Bump–Friedberg–Hoffstein, Invent. Math. 102 (1990),
Theorem, both signs) is replaced by Waldspurger's route:

* at sign `+1`, `BFHNonvanishingPos` from Waldspurger, Compositio Math. 54 (1985), Théorème 5
  (`AutomorphicGL2.WaldspurgerThm5`) and the representation of a newform with its rows
  (`AutomorphicGL2.PiOfNewform`), through the dictionary
  (`Ms7Mx.E26.bfhNonvanishingPos_of_dictionaryE26`:
  Li's Euler product and the bad coefficients of the curve's newform are PROVED);
* the sign `-1` reduces to the sign `+1` (`Ms7E19.bfhNonvanishing_iff_pos`, PROVED).

The two other inputs of the dictionary are already available: `ModularNewform` from the genus
leaves (`Ms3Interface.hM3`) and `HasseConvergence` PROVED (`Hasse.hasseConvergence_proved`).

* **`bfhNonvanishing_of_waldspurger`** (PROVED).

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms76Final

open ZInQ.Manuscript.RC.Ms7E21 (AutomorphicGL2)

/-- **`BFHNonvanishing` from Waldspurger's Théorème 5 and the representation of a newform**
(PROVED): the sign `+1` by `Ms7Mx.E26.bfhNonvanishingPos_of_dictionaryE26`, the sign `-1` by
`Ms7E19.bfhNonvanishing_iff_pos`, at `ModularNewform` from the genus leaves and the proved
`HasseConvergence`. -/
theorem bfhNonvanishing_of_waldspurger (Lv : ZInQ.Manuscript.RC.GenusData.GenusLeaves)
    (𝒜 : AutomorphicGL2) (h5 : 𝒜.WaldspurgerThm5) (hπ : 𝒜.PiOfNewform) :
    ZInQ.Manuscript.RC.Nonvanishing.BFHNonvanishing :=
  (ZInQ.Manuscript.RC.Ms7E19.bfhNonvanishing_iff_pos (Ms3Interface.hM3 Lv)
      ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved).mpr
    (Ms7Mx.E26.bfhNonvanishingPos_of_dictionaryE26 𝒜 h5 hπ (Ms3Interface.hM3 Lv)
      ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved)

end ZInQ.Contrib.OneProof.Ms76Final
