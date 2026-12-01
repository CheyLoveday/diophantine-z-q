import ZInQKernel.Contrib.OneProof.RC.Wiring.CalibrationLeafLit

/-!
# Lane E5: the two duality fields of the calibration book statements, re-sourced to Milne

Manuscript `diophantine_zq.tex`, proof of Proposition `ex:arith-central-calibration`
(tex 4005–4018): the shape of the ordinary compact Kummer complex comes from universal
coefficients, the local degree-zero identifications and self-duality.

The tree's `Wiring.CalibrationBookProps` cites, for its fields `nekovarCompactLocality` and
`nekovarGlobalDuality`, Nekovář, *Selmer complexes*, 5.4.1 and 5.4.3(ii). Nekovář's 5.1.5 and
5.7.1.5 print the reciprocity sequence at `p = 2` as left exact,
`0 → H²(G_{K,S}, ℤ/2ⁿ(1)) → ⊕_{v ∈ S} H²(K_v, ℤ/2ⁿ(1)) → ℤ/2ⁿ → 0`, which would force
`Ш²_S(K, μ_{2ⁿ}) = 0`; over an imaginary quadratic `K` this group is dual to `Ш¹_S(K, ℤ/2ⁿ)`
(Milne, *Arithmetic Duality Theorems*, I.4.10(a)) and need not vanish.

Neither Lean statement encodes that left exactness (checked on the statements):

* `NekovarIntegralCompactLocality` asserts, over a totally complex `K` and a fixed finite `S`
  containing the places above `2` with `μ_{2^∞} ⊆ K_S`, that `H³` of the compact cone of
  `res_S` with the continuous coefficients `ℤ₂(1)` is `≅ ℤ₂` and that, for each single `v ∈ S`,
  the inclusion of `C^•(K_v, ℤ₂(1))[−1]` into the compact cone is a quasi-isomorphism in degree
  three: the right-exact tail `H²(G_{K,S}) → ⊕_v H²(K_v) → ℤ₂ → 0`, with `inv_v` an isomorphism on
  one summand.
* `NekovarIntegralGlobalDuality` asserts the derived Poitou–Tate duality (the traced global cup
  adjoint between the strict complex and the compact complex of the dual is a
  quasi-isomorphism on bounded finite free models).

Both are consequences of Milne, ADT (2nd ed.), Theorem I.4.10(a)–(c) (pp. 56–57; the displayed
sequence on p. 57), with `M = μ_{2ⁿ}`, `M^D = ℤ/2ⁿ`, through steps NOT printed in Milne:

1. compact support as `Cone(res_S)[−1]`, with its long exact sequence;
2. the passage from the finite levels `μ_{2ⁿ}` to continuous `ℤ₂(1)` cochains (Neukirch–Schmidt–
   Wingberg, *Cohomology of Number Fields*, II.2.7.5–2.7.6, pp. 141–142);
3. for the global duality, the compatibility with cup products (NSW VIII.8.6.7–8.6.8,
   pp. 485–488);
4. the trace and the invariance under the choice of bounded finite free model.

So both fields are kept as they are, and `Ш²_S` is kept: nothing asserts its vanishing. This file
only re-cites them.

* `MilneCompactLocalityPrint`, `MilneGlobalDualityPrint`: the same propositions, with the Milne
  citation (GLUE: consequences of a print through the steps 1–4);
* `CalibrationBookPropsM` (structure): the nine book statements with these two fields re-cited;
* `CalibrationBookPropsM.toBook`, `calibrationBookPropsM_iff` (PROVED): the tree's
  `CalibrationBookProps`, and the equivalence.

Kinds: definitions (re-cited GLUE readings), PROVED adapter.
-/

namespace ZInQ.Contrib.OneProof.Ms7E5.Book

open ZInQ.Contrib.RC53Assist.DerivedKummerActual.FiniteLocalDegreeBound
  (milneFiniteDegreeBoundPrint_proof)

/-- **GLUE: a consequence of Milne, ADT, I.4.10(a)–(c)** (the displayed sequence, p. 57), through
the steps 1, 2 and 4 of the module docstring: the top cohomology of the compact cone of `res_S`
with coefficients `ℤ₂(1)` is `ℤ₂`, and each single place's `H²(K_v, ℤ₂(1))` maps isomorphically
onto it (the right-exact tail of the nine-term sequence; no injectivity of
`H²(G_{K,S}) → ⊕_v H²(K_v)` is asserted). The proposition is the tree's
`NekovarIntegralCompactLocality`. Kind: definition (a proposition). -/
def MilneCompactLocalityPrint : Prop :=
  ZInQ.Contrib.RC53Assist.IntegralDuality.NekovarIntegralCompactLocality

/-- **GLUE: a consequence of Milne, ADT, I.4.10(a)–(c)** (the displayed sequence, p. 57), through
the steps 1–4 of the module docstring: the derived Poitou–Tate duality on bounded finite free
models over `ℤ₂`. The proposition is the tree's `NekovarIntegralGlobalDuality`. Kind: definition
(a proposition). -/
def MilneGlobalDualityPrint : Prop :=
  ZInQ.Contrib.RC53Assist.IntegralDuality.NekovarIntegralGlobalDuality

/-- **The nine book statements with the two duality fields re-cited to Milne** (six other fields
are those of `Wiring.CalibrationBookProps`, with its citations; the field `milneFiniteDegreeBound`
is the finite higher-degree bound, which the tree proves as `milneFiniteDegreeBoundPrint_proof`
and no longer lists in `Wiring.CalibrationBookProps`). Kind: definition. -/
structure CalibrationBookPropsM : Prop where
  milneLocalDuality : ZInQ.Contrib.RC53Assist.DerivedKummer.MilneLocalDualityPrint
  milneFiniteLocalDuality : ZInQ.Contrib.RC53Assist.DerivedKummer.MilneFiniteLocalDualityPrint
  milneFiniteDegreeBound :
    ZInQ.Contrib.RC53Assist.DerivedKummerActual.FiniteLocalDegreeBound.MilneFiniteDegreeBoundPrint
  milneLocalFiniteness : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneLocalFiniteness
  milneGlobalFiniteness : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneGlobalFiniteness
  milneGlobalDimensionTwo : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo
  milneLocalDimensionTwo : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneLocalDimensionTwo
  /-- Milne ADT I.4.10(a)–(c) with the steps 1, 2, 4 (in place of Nekovář 5.4.1) -/
  compactLocality : MilneCompactLocalityPrint
  /-- Milne ADT I.4.10(a)–(c) with the steps 1–4 (in place of Nekovář 5.4.3(ii)) -/
  globalDuality : MilneGlobalDualityPrint

/-- **The tree's book statements from the re-cited ones.** Kind: PROVED. -/
theorem CalibrationBookPropsM.toBook (B : CalibrationBookPropsM) :
    ZInQ.Manuscript.RC.Wiring.CalibrationBookProps where
  milneLocalDuality := B.milneLocalDuality
  milneFiniteLocalDuality := B.milneFiniteLocalDuality
  milneLocalFiniteness := B.milneLocalFiniteness
  milneGlobalFiniteness := B.milneGlobalFiniteness
  milneGlobalDimensionTwo := B.milneGlobalDimensionTwo
  milneLocalDimensionTwo := B.milneLocalDimensionTwo
  nekovarCompactLocality := B.compactLocality
  nekovarGlobalDuality := B.globalDuality

/-- The re-citation loses nothing: the two structures are equivalent. Kind: PROVED. -/
theorem calibrationBookPropsM_iff :
    CalibrationBookPropsM ↔ ZInQ.Manuscript.RC.Wiring.CalibrationBookProps :=
  ⟨CalibrationBookPropsM.toBook, fun B =>
    ⟨B.milneLocalDuality, B.milneFiniteLocalDuality,
      milneFiniteDegreeBoundPrint_proof,
      B.milneLocalFiniteness, B.milneGlobalFiniteness, B.milneGlobalDimensionTwo,
      B.milneLocalDimensionTwo, B.nekovarCompactLocality, B.nekovarGlobalDuality⟩⟩

end ZInQ.Contrib.OneProof.Ms7E5.Book
