import ZInQKernel.Contrib.OneProof.Ms7E23.TameRigid
import ZInQKernel.Contrib.OneProof.Ms7E23.Bridge
import ZInQKernel.Contrib.OneProof.Ms7E23.Leaves
import ZInQKernel.Contrib.OneProof.Ms7E23.TameLift
import ZInQKernel.Contrib.OneProof.Ms7E23.Nsw752
import ZInQKernel.Contrib.OneProof.Ms7E23.Adapter
import ZInQKernel.Contrib.OneProof.Ms7E23.Sat

/-!
# Lane E23: `IwasawaGenerators` from NSW Ch. VII §5 (the row `JannsenWingbergThm2`)

* `TameRigid`: (i) the profinite tame group `⟨σ, τ | σ τ σ⁻¹ = τ ^ q⟩` has no nontrivial normal
  pro-`p` subgroup (relative form `le_of_isTameQuotient`).
* `Bridge`: (ii) the pro-`p` kernel of any abstract decomposition `G = N ⋊ 𝒢` is the wild
  inertia; (iii) the complement carries an exact Frobenius / tame-inertia pair
  (`exact_tame_pair`).
* `Leaves`: the print row `JannsenWingbergThm2`, sourced on NSW Ch. VII §5 (its witness is
  checked in `JwWitness`, built as its own module), and the former cross-check leaf
  `TameQuotientNSW`, now a theorem.
* `TameLift`: `G ⧸ V ≅ 𝒢` (`IsTameQuotient`, with its `lift` field) PROVED from the split
  structure of the tame quotient (`isTameQuotient_of_split`).
* `Nsw752`: the cross-check leaf `TameStructureNSW752` (NSW (7.5.1)–(7.5.2) shape) and
  `tameQuotientNSW_of_752`.
* `Adapter`: `iwasawa_of_JW : JannsenWingbergThm2 → TameStructureNSW752 → IwasawaGenerators`.
* `Sat`: the leaves at `ℚ₃`.
-/
