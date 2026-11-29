# DegEqDetTate: Mumford's `deg ψ = det T_ℓ ψ` from the polynomiality of the degree

This directory and its umbrella module `ZInQKernel/Contrib/OneProof/DegEqDetTate.lean` derive
`CharPolyEll.DegEqDetTate` (Mumford, *Abelian varieties*, §19 Thm 4: `det V_ℓ(ψ) = deg ψ` for
`ψ ∈ End(A)` and `ℓ ≠ char k`, `k` algebraically closed, `deg` the function-field degree
`CharPolyEll.degEnd`) from the polynomiality of the degree (`DegHomogPoly`), the torsion count
`AvSplit.MumfordTorsionAlgClosed` and `ZInQ.Contrib.AVB1.HomFreeFiniteAlgClosed`, and with it the
bundle field `charPolyIndepOfEllAlgClosed` (`ZInQ.Contrib.AVB1.CharPolyIndepOfEllAlgClosed`). The
other steps of Mumford's proof are proved here: the algebra of the proof,
`deg(ψχ) = deg ψ · deg χ`, `|det T_ℓ ψ|_ℓ = |#ker ψ|_ℓ` and `#ker ψ ∣ deg ψ`. The chain
fills `charPolyIndepOfEllAlgClosed` in `ZInQKernel/OneProof/H/TailZ73.lean` by a different
route (`CharPolyCharP.charPolyIndepOfEllAlgClosed_of_degHomogPoly'` applied to
`DegPolyFLT.degHomogPoly`) that reuses this directory's lemmas; see the last section. Namespace:
`ZInQ.Contrib.OneProof.DegDet` (subnamespaces `TateIndex` and `KerDvd`).

## Main results

* `degEqDetTate_of_degHomogPoly_mumford` (umbrella): `DegEqDetTate` from three hypotheses: the
  leaf `DegHomogPoly` (`hP`), `AvSplit.MumfordTorsionAlgClosed` (`hM`, `A[n] ≅ (ℤ/n)^{2g}` for
  `char k ∤ n`) and `HomFreeFiniteAlgClosed` (`hH`; only "`End(A)` is finite over `ℤ`" is used).
  `charPolyIndepOfEllAlgClosed_of_degHomogPoly_mumford` composes it with
  `CharPolyEll.charPolyIndepOfEllAlgClosed_of_degEqDetTate` and gives
  `CharPolyIndepOfEllAlgClosed` from the same three hypotheses.
* `card_basis_V` (umbrella): under `hM`, for `ℓ ≠ char k`, a `ℚ_ℓ`-basis of `V_ℓ(A)` has `2g`
  elements, where `A.dim = g`. `norm_det_V_eq_card_ker`: under `hM`, for `ℓ ≠ char k`,
  `|det V_ℓ(χ)|_ℓ = |#ker χ(k̄)|_ℓ` when the kernel is finite. `norm_deg_le_norm_det`: under
  `hM`, for `ℓ ≠ char k` and with `k` algebraically closed, `|deg χ|_ℓ ≤ |det V_ℓ(χ)|_ℓ` when
  `deg χ ≠ 0`.
* `KerDvd.kerDvdDeg` (`KerDvd.lean`): for `k` algebraically closed and `deg ψ ≠ 0`, the kernel of
  `ψ` on `A(k̄)` is finite and its order divides `deg ψ`. It takes no other hypothesis. The kernel
  acts faithfully on the function field by translations (`σP`, `eq_one_of_σP_eq`), fixing
  `ψ^*K(A)` (`stalkMap_comp_σP`), and Artin's theorem gives the divisibility.
* `degEnd_mul_of_isIsogeny` (`Reduction.lean`): `deg(ψχ) = deg ψ · deg χ` for isogenies (tower law
  of function fields); `isIsogenyMor_of_degEnd_ne_zero`: `deg ψ ≠ 0` implies `ψ` is an isogeny.
* `TateIndex.norm_det_map_eq` (`TateIndex.lean`): for an abelian group `M` with
  `#M[ℓⁿ] = ℓ^{nr}` for all `n` and `φ : M →+ M` with finite kernel,
  `|det T_ℓ(φ)|_ℓ = |#ker φ|_ℓ` (Smith normal form over `ℤ_ℓ`; `norm_det_eq_inv_card`,
  `map_injective_of_finite_ker`).
* `det_eq_deg_abstract` and `det_eq_deg_abstract_le` (`Algebra.lean`, Mathlib only): for a ring
  `E`, `deg : E → ℕ` and `φ ∈ E` with a monic `R ∈ ℤ[X]`, `R(φ) = 0`, if `deg` is a homogeneous
  polynomial function of degree `n` on `ℤ[φ]`, `deg 1 = 1`, `deg` is multiplicative on pairs of
  nonzero values, and `ρ : E →+* M_I(ℚ_ℓ)` satisfies `|det ρ ψ|_ℓ = |deg ψ|_ℓ` whenever
  `deg ψ ≠ 0`, then `det ρ(φ) = deg φ`. The `_le` form asks only `|deg ψ|_ℓ ≤ |det ρ ψ|_ℓ`,
  together with `#I = n`. Ingredients: `eq_Rs_of_mul` and `det_aeval_eq_Rs` (products over roots),
  the comparison lemmas `eq_of_norm_RsZ` and `eq_of_norm_RsZ_le`, and `Nt_mul`, `P0_monic`
  (multiplicativity over every nontrivial `ℚ`-algebra by the Combinatorial Nullstellensatz).
* `degEqDetTate_of_degHomogPoly` (`Reduction.lean`): `DegEqDetTate` from `DegHomogPoly`, the glue
  statement `DegLadicIsogeny` and `HomFreeFiniteAlgClosed`, and
  `charPolyIndepOfEllAlgClosed_of_degHomogPoly`: `CharPolyIndepOfEllAlgClosed` from the same three.
  `degLadicIsogeny_of_sepDegKernel`: `DegLadicIsogeny` from the leaf `SepDegKernel` and
  `MumfordTorsionAlgClosed`. `degEqDetTate_of_printed` and `charPolyIndepOfEllAlgClosed_of_printed`:
  `DegEqDetTate` and `CharPolyIndepOfEllAlgClosed` from `DegHomogPoly`, `SepDegKernel`,
  `MumfordTorsionAlgClosed` and `HomFreeFiniteAlgClosed`.

## Files

| File | Imports inside the tree | Content |
|---|---|---|
| `Algebra.lean` | none (Mathlib only) | `Rs`, `eq_Rs_of_mul`, `det_aeval_eq_Rs`, `RsZ`, `eq_of_norm_RsZ`, `eq_of_norm_RsZ_le`, `Nt`, `Nt_mul`, `P0`, `P0_monic`, `det_eq_deg_abstract`, `det_eq_deg_abstract_le` |
| `TateIndex.lean` | `OneProof.H.LF4T5` | `norm_det_eq_inv_card`, `map_injective_of_finite_ker`, `norm_det_map_eq` |
| `Reduction.lean` | `Contrib.OneProof.CharPolyIndepOfEllAlgClosed`, `Algebra`, `TateIndex`, `OneProof.H.TailQ` | the Props `DegHomogPoly`, `DegLadicIsogeny`, `SepDegKernel`; `degEnd_mul_of_isIsogeny`, `isIsogenyMor_of_degEnd_ne_zero`; `degEqDetTate_of_degHomogPoly`, `degLadicIsogeny_of_sepDegKernel`, `degEqDetTate_of_printed` and the `charPolyIndepOfEllAlgClosed_of_*` forms |
| `KerDvd.lean` | `Reduction` | translations `τ`, the function-field action `σ`, `σP`, `kerDvdDeg` |
| `../DegEqDetTate.lean` (umbrella) | `KerDvd` | `card_tb_of_mumford`, `norm_det_V_eq_card_ker`, `card_basis_V`, `norm_deg_le_norm_det`, `degEqDetTate_of_degHomogPoly_mumford`, `charPolyIndepOfEllAlgClosed_of_degHomogPoly_mumford` |

The four files and the umbrella contain no `sorry` and declare no `axiom`.

Modules outside the directory that import it (scratch excluded):
`ZInQKernel/Contrib/OneProof/CharPolyCharP/Algebra.lean` (imports `Algebra.lean`),
`ZInQKernel/Contrib/OneProof/DegHomogPolyFLT.lean` (imports `Reduction.lean`) and
`ZInQKernel/Contrib/OneProof/DegHomogPolyC.lean` (imports the umbrella).

## Hypotheses, leaves and how the chain uses the directory

* `DegHomogPoly` (`Reduction.lean`) is stated as a printed leaf (Mumford §19; its docstring marks
  the locator UNVERIFIED): over an algebraically closed `k`, for every finite family
  `e : Fin r → End(A)`, `x ↦ deg(∑ xᵢ eᵢ)` (`x ∈ ℤ^r`) is a homogeneous rational polynomial of
  degree `2 dim A`. `ZInQKernel/Contrib/OneProof/DegHomogPolyFLT.lean` states
  `DegPolyFLT.degHomogPoly : DegDet.DegHomogPoly` with no hypothesis, from a vendored FLT library;
  `ZInQKernel/Contrib/OneProof/DegHomogPolyC.lean` (`DegPolyC.degHomogPoly_of_noEmb`) gives it
  from `BPAnalytic.Uniformization.UniformizationLeafAll`, `MumfordTorsionAlgClosed` and the
  remainder `DegPolyC.DegHomogPolyNoEmb` (fields with no ring homomorphism to `ℂ`).
* `SepDegKernel` (`Reduction.lean`, printed leaf, Mumford §4 and §7, locators UNVERIFIED): over an
  algebraically closed `k`, for an isogeny `ψ`, `ker ψ(k̄)` is finite and
  `deg ψ = #ker ψ(k̄) · (ringExpChar k)^e` for some `e`. Only `degLadicIsogeny_of_sepDegKernel` and
  the `_printed` forms need it; the umbrella's route uses the divisibility `kerDvdDeg` instead.
  `DegLadicIsogeny` is glue, proved here only from `SepDegKernel` and `MumfordTorsionAlgClosed`.
* `MumfordTorsionAlgClosed` was removed from the bundle in `ZInQKernel/OneProof/H/TailZ64.lean`,
  filled by `ZInQ.Contrib.CloudB3W16Torsion.mumfordTorsionAlgClosed_proof`.
  `HomFreeFiniteAlgClosed` was removed in `ZInQKernel/OneProof/H/TailZ48.lean` by rerouting its
  readers, not by a proof, so the theorems above that take `hH` keep it as a hypothesis.
* `ZInQKernel/OneProof/H/TailZ73.lean` removes the field `charPolyIndepOfEllAlgClosed`: its
  conversion `HDec.HSyn.openTextbookLeaves17_of_OpenTextbookLeaves18` fills it with
  `CharPolyCharP.charPolyIndepOfEllAlgClosed_of_degHomogPoly' DegPolyFLT.degHomogPoly`, and later
  generations reach the field through that conversion (for example `TailZ74.lean`). That route
  needs no `HomFreeFiniteAlgClosed`. `TailZ73.lean` imports `DegHomogPolyFLT.lean` (which imports
  `Reduction.lean`) and `ZInQKernel/Contrib/OneProof/CharPolyCharP.lean`, which imports
  `CharPolyCharP/Algebra.lean` (built on `Algebra.lean`: `Rs`, `RsZ`, `det_aeval_eq_Rs`) and
  `DegHomogPolyC.lean` (which imports the umbrella). `CharPolyCharP.charPoly_of_degPoly` calls
  `degEnd_mul_of_isIsogeny`, `isIsogenyMor_of_degEnd_ne_zero`, `card_basis_V` and
  `norm_deg_le_norm_det`, the last two with `mumfordTorsionAlgClosed_proof`;
  `norm_deg_le_norm_det` rests on `KerDvd.kerDvdDeg` and `TateIndex.norm_det_map_eq`. So the chain
  uses all four files through `TailZ73.lean`, but not `degEqDetTate_of_degHomogPoly_mumford`,
  `charPolyIndepOfEllAlgClosed_of_degHomogPoly_mumford` or the reductions of `Reduction.lean`
  (`degEqDetTate_of_degHomogPoly`, `degLadicIsogeny_of_sepDegKernel`, the `_printed` forms).
  Neither the field nor `DegHomogPoly` is a hypothesis of `ZInQ.OneProof.frozenTarget`
  (`ZInQKernel/OneProof/Main.lean`), whose textbook bundle `HDec.HSyn.OpenTextbookLeaves18` has no
  fields.

Research notes: `docs/research/deg-det.md` (this directory), `docs/research/charpoly-p.md` (the
route without finiteness of `End(A)`), `docs/research/charpoly-port.md` (`DegHomogPoly` from the
FLT library) and `docs/research/degpoly-proof.md` (`DegHomogPoly` over fields embedding into `ℂ`).
