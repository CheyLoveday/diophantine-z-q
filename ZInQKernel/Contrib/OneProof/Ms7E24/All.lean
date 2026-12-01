import ZInQKernel.Contrib.OneProof.Ms7E24.Local.MilneP26
import ZInQKernel.Contrib.OneProof.Ms7E24.Local.AdicCompletion
import ZInQKernel.Contrib.OneProof.Ms7E24.GoodReduction.Adapters

/-!
# Lane E24: the short Lean steps after E20

* `Local/MilneP26.lean`: Milne's local-field hypothesis of ADT p. 26 (`MilneP26`), step N
  (`exists_milneP26`), the three printed local theorems restated over it, and adapters to the
  E20 forms, E17's printed forms and the consumed rows.
* `Local/AdicCompletion.lean`: L0v for the completion `K_v` (in Milne's form,
  `exists_milneP26_Kv`) and B4′ (its residue field is `𝓞 K / v`), from the base's theorems;
  the inertia links with L0v explicit.
* `GoodReduction/Adapters.lean`: base change of good reduction from `K` to `K_v`, and the
  Milne I.3.8 and Serre–Tate adapters with the L0v and B4′ links.
-/
