import ZInQKernel.Contrib.OneProof.Ms74Final.Inputs
import ZInQKernel.Contrib.OneProof.Ms74Final.Rows
import ZInQKernel.Contrib.OneProof.Ms74Final.Eq35
import ZInQKernel.Contrib.OneProof.Ms74Final.Leaves
import ZInQKernel.Contrib.OneProof.Ms74Final.Final
import ZInQKernel.Contrib.OneProof.Ms74Final.Sweep
import ZInQKernel.Contrib.OneProof.Ms7E17.Local.CartierDual
import ZInQKernel.Contrib.OneProof.Ms7E17.Local.RingChange
import ZInQKernel.Contrib.OneProof.Ms7E17.Local.DualCount
import ZInQKernel.Contrib.OneProof.Ms7E17.Local.Prints
import ZInQKernel.Contrib.OneProof.Ms7E17.Local.IndexArith
import ZInQKernel.Contrib.OneProof.Ms7E17.Local.Adapters23
import ZInQKernel.Contrib.OneProof.Ms7E17.Local.Adapters28
import ZInQKernel.Contrib.OneProof.Ms7E17.Local.Satisfiability
import ZInQKernel.Contrib.OneProof.Ms7E17.Global.FinitenessBridge
import ZInQKernel.Contrib.OneProof.Ms7E17.Global.GlobalEulerStd
import ZInQKernel.Contrib.OneProof.Ms7E17.Global.GlobalEulerSat
import ZInQKernel.Contrib.OneProof.Ms7E17.GoodReduction.GoodReductionPrinted
import ZInQKernel.Contrib.OneProof.Ms7E17.GoodReduction.GoodReductionSat
import ZInQKernel.Contrib.OneProof.Ms7E17.FixedLevel.NOSConverse
import ZInQKernel.Contrib.OneProof.Ms7E17.FixedLevel.GoodModelDescent
import ZInQKernel.Contrib.OneProof.Ms7E17.LocalCompletion.Generic
import ZInQKernel.Contrib.OneProof.Ms7E17.LocalCompletion.Embedding
import ZInQKernel.Contrib.OneProof.Ms7E17.LocalCompletion.Printed

/-!
# Edition MS7.4: the aggregator

Imports every module of this contribution: the final theorem
`Ms74Final.restrictedConverseGenuine_of_leavesMS74`, its narrowed inputs and adapters, the
satisfiability lemmas, and the printed-leaf modules `Ms7E17` (the printed forms of Milne ADT
Cor. I.2.3, Thm I.2.1, Thm I.2.8, Thm I.5.1, Prop. I.3.8, and Ostrowski 1935, §4 Satz III, with
their adapters to the leaves the proof consumes; the converse Néron–Ogg–Shafarevich leaf). It
contains no declarations.
-/
