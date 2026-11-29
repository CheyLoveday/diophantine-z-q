# CharPolyCharP: Mumford §19 Thm 4 from the polynomiality of the degree alone

This directory and its umbrella module `ZInQKernel/Contrib/OneProof/CharPolyCharP.lean` prove the
textbook field `ZInQ.Contrib.AVB1.CharPolyIndepOfEllAlgClosed` (Mumford, *Abelian varieties*, §19
Thm 4 over an algebraically closed field `k`: for `φ ∈ End(A)` one monic `P ∈ ℤ[X]` is the
characteristic polynomial of `V_ℓ(φ)` for every prime `ℓ ≠ char k`) from
`ZInQ.Contrib.OneProof.DegDet.DegHomogPoly` alone: `x ↦ deg(∑ xᵢ eᵢ)` is a homogeneous rational
polynomial of degree `2 dim A` on every finite family in `End(A)`. The route through
`DegEqDetTate.lean` (`DegDet.charPolyIndepOfEllAlgClosed_of_degHomogPoly_mumford`) also needed
`End(A)` finite over `ℤ` (from `ZInQ.Contrib.AVB1.HomFreeFiniteAlgClosed`, Mumford §19 Thm 3) to
get a monic relation for `φ`; `Algebra.lean` removes that input by working with polynomials of
bounded degree in `φ` and proving the integrality of `P₀` `q`-adically. The chain uses the umbrella
in `ZInQKernel/OneProof/H/TailZ73.lean`, whose "Fields removed" line lists
`charPolyIndepOfEllAlgClosed`: `HDec.HSyn.openTextbookLeaves17_of_OpenTextbookLeaves18` fills the
field with `charPolyIndepOfEllAlgClosed_of_degHomogPoly' DegPolyFLT.degHomogPoly`, where
`ZInQ.Contrib.OneProof.DegPolyFLT.degHomogPoly` (`DegHomogPolyFLT.lean`) proves `DegHomogPoly`
with no hypothesis, in every characteristic.

## Main results

Namespace `ZInQ.Contrib.OneProof.CharPolyCharP` unless noted.

- `DegPolyAt A` (`CharPolyCharP.lean`): the body of `DegHomogPoly` at one field `k` and one
  abelian variety `A : PkgI3.AbVar k`.
- `charPoly_of_degPoly A hP φ`: for `k` algebraically closed and `hP : DegPolyAt A`, some
  monic `P : ℤ[X]` equals, for every prime `ℓ` with `(ℓ : k) ≠ 0` and every basis `b` of
  `A.V ℓ`, the characteristic polynomial of the matrix of `homT φ ⊗ ℚ_ℓ` in `b`. The proof
  takes the rank of `V_ℓ` and the bound `|deg ψ|_ℓ ≤ |det V_ℓ(ψ)|_ℓ` from `DegEqDetTate.lean`
  (`DegDet.card_basis_V`, `DegDet.norm_deg_le_norm_det`), both applied to
  `ZInQ.Contrib.CloudB3W16Torsion.mumfordTorsionAlgClosed_proof` (`MumfordTorsionAlgClosed.lean`).
- `charPolyIndepOfEllAlgClosed_of_degHomogPoly' (hP : DegDet.DegHomogPoly)`: the field.
- `charPolyIndepOfEllAlgClosedNoEmb_of_degHomogPolyNoEmb (HR : DegPolyC.DegHomogPolyNoEmb)`:
  `CharPolyLattice.CharPolyIndepOfEllAlgClosedNoEmb`, the statement of the field on algebraically
  closed fields with no ring homomorphism to `ℂ`. From the same `HR`,
  `charPolyIndepOfEllAlgClosed_of_degHomogPolyNoEmb'` gives the field; the `k` that have a ring
  homomorphism `k →+* ℂ` are handled by `CharPolyLattice.charPolyIndepOfEllAlgClosed_of_noEmb`
  with `uniformizationLeafAll_proof` and `mumfordTorsionAlgClosed_proof`.
- `NtD N S F` and `NtD_mul` (`Algebra.lean`): `N` read on the coefficients `0, …, D` of `F`.
  If `NtDZ N 1 = 1` and `N` is multiplicative on integer polynomials of degrees `≤ a`, `≤ b`
  with nonzero values (`a + b ≤ D`), it is multiplicative on such pairs over every
  `ℚ`-algebra `S`.
- `P0D N`, the polynomial `P₀(t) = N(t − X)`, and `P0D_monic`: monic of degree `n` when `N` is
  homogeneous of degree `n` and `NtDZ N 1 = 1`.
- `NtD_eq_Rs`: over an algebraically closed field of characteristic `0`,
  `N(F) = ∏_{P₀(a)=0} F(a)` for `deg F ≤ D`, under three hypotheses on `deg : E → ℕ` and
  `φ ∈ E` (`E` a ring): `deg` is given by `N`, homogeneous of degree `n`, on polynomials of
  degree `≤ D` in `φ`; `deg 1 = 1`; and `deg (ψχ) = deg ψ · deg χ` whenever both factors have
  nonzero degree.
- `eq_of_norm_RsZ_le_bdd`: monic `P, Q` over `ℚ_ℓ` of the same degree with
  `|∏_{P(a)=0} F(a)|_ℓ ≤ |∏_{Q(b)=0} F(b)|_ℓ` for every `F ∈ ℤ[X]` of degree `≤ deg Q`
  with nonzero left side are equal.
- `charpoly_eq_P0D`: given the three hypotheses of `NtD_eq_Rs` with `n ≤ D`, and a ring
  homomorphism `ρ : E →+* Matrix I I ℚ_ℓ` with `#I = n` and `|deg ψ|_ℓ ≤ |det ρ(ψ)|_ℓ` when
  `deg ψ ≠ 0`, `P₀` mapped to `ℚ_ℓ` is `charpoly ρ(φ)`. No relation for `φ` is assumed.
- `exists_int_poly_of_Rs` (the module docstring calls it `int_of_Rs_pow_sub`): a monic
  `P ∈ ℚ[X]` with `∏_{P(a)=0} (aᵐ − q)` an integer for every prime `q` and every `m` (roots
  in `ℚ̄_q`) is the image of a monic `Z ∈ ℤ[X]`; `norm_roots_le_one` is the `q`-adic step.
- `P0D_int`: `P₀ ∈ ℤ[X]`, given `1 ≤ D`, the three hypotheses of `NtD_eq_Rs` and, for every
  `D'`, a homogeneous `N'` of degree `n` giving `deg` on polynomials of degree `≤ D'` in `φ`.
- `ChiDecomp.degPolyAt_of_chi A g hg hE hP hL hN` (`ChiDecomp.lean`): `DegPolyAt A` from
  `A.dim = g` and the four statements `EulerPullbackDegAt A` (`χ(ψ^*L) = deg ψ · χ(L)` for
  invertible `L`), `ChiPullbackPolyAt A` (`x ↦ χ((∑ xᵢ eᵢ)^*L)` is a polynomial),
  `ExistsChiNeZeroAt A` (some invertible `L` has `χ(L) ≠ 0`) and `DegMulNAt A g`
  (`deg [m] = m^{2g}` for `(m : k) ≠ 0`). `χ` is `Scheme.Modules.eulerChar` from the vendored
  `CloudW07JacobiansCurves` library, invertibility the vendored AnthropicFLT's
  `Scheme.Modules.IsInvertible`. `ChiDecomp.charPolyIndepOfEllAlgClosed_of_chi` is the field
  from the four, each over fields with no ring homomorphism to `ℂ` (`DegMulNAt` in the form
  `DegMulNDimAt`).
- `ChiDecomp.eval_eq_homogeneousComponent`: a rational polynomial with `N(m x) = mⁿ N(x)` at
  integer points for infinitely many `m ∈ ℕ` agrees at integer points with its degree-`n`
  homogeneous component.

## Files

| File | Imports inside the tree | Content |
|---|---|---|
| `Algebra.lean` | `DegEqDetTate.Algebra` | lemmas on the products over roots `DegDet.Rs`, `eq_Rs_of_mul_trunc`, `NtD`, `NtD_mul`, `P0D`, `eq_of_norm_RsZ_le_bdd`, `q`-adic integrality (`norm_roots_le_one`, `exists_int_poly_of_Rs`), `NtD_eq_Rs`, `charpoly_eq_P0D`, `P0D_int`; `#print axioms` for the last two |
| `../CharPolyCharP.lean` (umbrella) | `CharPolyCharP.Algebra`, `DegHomogPolyC`, `MumfordTorsionAlgClosed`, `UniformizationLeafAll` | `DegPolyAt`, `charPoly_of_degPoly`, the field from `DegHomogPoly` or from `DegHomogPolyNoEmb`; `#print axioms` for the two field theorems |
| `ChiDecomp.lean` | the umbrella, `CloudW07JacobiansCurves.Jacobian.AlgebraicGeometry.Cohomology.Basic`, `CloudB3W16Torsion`'s vendored AnthropicFLT module `Def_AlgebraicGeometry_RelativePicardFunctor` | `eval_eq_homogeneousComponent`, `chi`, `pb`, the four Euler-characteristic statements, `degPolyAt_of_chi`, `DegMulNDimAt`, `charPolyIndepOfEllAlgClosed_of_chi` |

The three files contain no `sorry` and declare no `axiom`.

## Assumptions and what is left open

- `charPolyIndepOfEllAlgClosed_of_degHomogPoly'` takes `DegHomogPoly` as its hypothesis. In
  the chain it is discharged by `DegPolyFLT.degHomogPoly` (`TailZ73.lean`,
  `HDec.HSyn.openTextbookLeaves17_of_OpenTextbookLeaves18`), so the field is not a hypothesis of
  `ZInQ.OneProof.frozenTarget`: at 3d7fd0759, `ZInQKernel/OneProof/Main.lean` takes
  `t : HDec.HSyn.OpenTextbookLeaves18`, the textbook bundle `TailZ73.lean` defines without
  `charPolyIndepOfEllAlgClosed`, and `TailZ118.lean`, the generation `Main.lean` imports there,
  takes that bundle (`sixContactMin_of_open111`).
- The theorems over `DegPolyC.DegHomogPolyNoEmb` keep it as a hypothesis. No module outside this
  directory uses them; `ChiDecomp.charPolyIndepOfEllAlgClosed_of_chi` builds on
  `charPolyIndepOfEllAlgClosed_of_degHomogPolyNoEmb'`.
- `ChiDecomp.lean` is imported by no module. Its four statements are named `Prop`s whose
  docstrings cite Mumford (§4, §6, §7, §10, §12, §16) and Kleiman 1966, with locators marked
  UNVERIFIED. `docs/research/charpoly-p.md` §6 maps them to the tree: the theorem of the cube,
  a one-variable Snapper polynomiality, `deg [m] = m^{2g}` for AnthropicFLT's `endDegree` and a
  symmetric invertible sheaf with positive leading coefficient are in the vendored AnthropicFLT
  up to framework bridges (joint polynomiality in several variables is also glue);
  `χ(ψ^*L) = 0` for a `ψ` that is not an isogeny is missing.
- Readings. `CharPolyIndepOfEllAlgClosed` (`ZInQKernel/Contrib/AVB1/AlgClosed.lean`) drops two
  clauses of Mumford's statement, `deg P = 2g` and `P(n) = deg(n − φ)`. `DegHomogPoly`
  (`DegEqDetTate/Reduction.lean`) reads the polynomial function on `End(A)` family by family,
  with `deg` the function-field degree `CharPolyEll.degEnd` (`CharPolyIndepOfEllAlgClosed.lean`;
  `0` for non-isogenies).
- `docs/research/charpoly-p.md` is the report for this directory; its §1 verdict (the field not
  proved in characteristic `p`) concerns the tree without `DegHomogPolyFLT.lean`.
  `docs/research/charpoly-port.md` reports the proof of `DegHomogPoly` and its assembly with
  `charPolyIndepOfEllAlgClosed_of_degHomogPoly'`.
