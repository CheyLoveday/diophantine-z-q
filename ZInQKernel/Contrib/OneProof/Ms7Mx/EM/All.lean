import ZInQKernel.Contrib.OneProof.Ms7Mx.EM.RelaxedEuler
import ZInQKernel.Contrib.OneProof.Ms7Mx.EM.Staged
import ZInQKernel.Contrib.OneProof.Ms7Mx.EM.Models
import ZInQKernel.Contrib.OneProof.Ms7Mx.EM.Core
import ZInQKernel.Contrib.OneProof.Ms7Mx.EM.MattuckCount
import ZInQKernel.Contrib.OneProof.Ms7Mx.EM.CountFree

/-!
# The empty-support models at re-sourced retained stages, and `σB`

Aggregator: `RelaxedEuler` (Euler characteristic zero for Selmer complexes with relaxed places),
`Staged` (the staged instantiation and the staged Kummer count from the count leaf), `Models`
(the variant model data `modelDataEM`, the empty models `emptyModelsEM` at its retained stages and
the coordinate datum's `σB`, `sigmaBOf`), `Core` (the shape at the cores, with the split of the
moving primes proved), `MattuckCount` (the local Kummer count from the tree's proved Mattuck
theorem, for integral models at every place of every number field) and `CountFree` (the same
statements without the count leaf).
-/
