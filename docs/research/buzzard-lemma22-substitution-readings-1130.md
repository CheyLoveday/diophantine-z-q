# buzzardLemma22Full5: three-lens reading of Buzzard Lemma 2.2 at full level 5, with the textbook substitution (2026-11-30)

**Result.** The integrator ruled on 2026-11-30 at 23:45Z, under the maintainer's delegation, that the step Buzzard's proof defers may be supplied by textbook facts. Three independent lenses on three model families confirm that the row is LEAF under that ruling and the reading standard of 2026-11-30.

| Lens | (1) Buzzard's text | (2) Substitution | (3) Characteristic | Overall |
| --- | --- | --- | --- | --- |
| Fidelity (Claude) | OTHER GAPS (all off the substitution's path) | COVERS THE DEFERRED CONTENT (by bypassing Buzzard's route) | OK | LEAF-ELIGIBLE UNDER THE RULING |
| Skeptic (GPT) | OTHER GAPS (same) | COVERS THE DEFERRED CONTENT | OK | LEAF-ELIGIBLE UNDER THE RULING |
| Red team (Gemini) | OTHER GAPS (same) | COVERS THE DEFERRED CONTENT | OK | LEAF-ELIGIBLE UNDER THE RULING |

No lens found a blocking problem. AI readings only; no person has read these pages, and the evidence is AI-READ.

## Copies

| Source | Copy | SHA-256 |
| --- | --- | --- |
| Buzzard, *Integral models of certain Shimura curves*, Duke Math. J. 87 (1997) | the author's copy on his institutional page; its robots.txt answers 403, which RFC 9309 §2.3.1.3 treats as unavailable | `4854cb4adc99fec7eac47596dea86832e2e468f3c80d78726afeb98d2404b915` |
| Milne, *Abelian varieties*, in Cornell–Silverman (eds.), *Arithmetic Geometry* (1986), 103–150 | the author's scan of the printed article (jmilne.org; robots.txt allows); printed page = PDF page + 102 | `86259344a576e4ef75a9d81e9bf43143f872a72b14cf8fcc2703f3aea6349136` |

## What Buzzard prints

**The polarization (§1, p. 3).**
- In characteristic 0 the principal polarization inducing x* = t⁻¹x̄t is cited to Boutot–Carayol III 1.5.
- In characteristic p ∤ d, "the proof extends" is asserted without proof.
- Boutot [B] §11 is cited only for the deduction over a general base. It is not cited in Lemma 2.2 or its proof; the references to [B] on pp. 5 and 7 concern other results.

So the row's earlier residual, "rests on Boutot [B] §11 in characteristic p", pointed at the wrong place. The actual gap is Buzzard's own assertion on p. 3.

**Lemma 2.2 (pp. 6–7).** The finite-order step reads: "One can check that this implies that it preserves the principal polarisation defined in §1. By [M] proposition 17.5, this implies that θ has finite order". [M] is Milne 1986, read here. The lenses also list further unproved steps on Buzzard's route:
- the transpose identity ψᵗψ = [n], with n a positive integer (asserted on p. 3);
- θᵗθ = 1, used before polarization preservation is justified;
- the step "D has no unital map to …", whose End⁰(E) classification is uncited.

The substitution below uses none of these. It bypasses Buzzard's route instead of filling it in.

## The substitution (Steps 0–2)

**Step 0.** θ commutes with ι(O) and fixes P, so it fixes every ι(a)P. By IsGenAt's two clauses these are all of A[5](k). So θ is the identity on A[5](k).

**Step 1: finite order.**
- Λ, the centralizer of ι(O) in End(A), is an order in the centralizer C of B in End⁰(A) (Milne Thm 12.5, pp. 123–124).
- C is ℚ, an imaginary quadratic field, or a definite quaternion algebra. The argument uses Poincaré reducibility (Milne p. 122), the double centralizer theorem, Albert's classification with Mumford's characteristic-p restrictions, and End⁰ of a supersingular elliptic curve. These are textbook facts, counted as known. All three lenses checked the case analysis; no case is missing. On the details:
  - In the non-isogenous non-simple case, B embeds unitally in *each* factor; the packet said "one factor", which is loose wording.
  - The supersingular case gives a definite C for every p, including p = 2 and 3.
  - The skeptic notes that the imaginary-quadratic type IV case passes the characteristic-p bound but cannot actually occur for this datum. Listing it is harmless.
- Λ^× is finite: ±1; at most 6 units in an imaginary quadratic order; units of reduced norm 1 under a positive definite form in a definite quaternion order. So θ has finite order.

**Step 2: θ = 1.**
- θ − 1 = 5β, by Milne Lemma 12.6 (p. 124). Its divisibility hypothesis comes from A₅(k) = T₅A/5T₅A, Milne Thm 8.2 and Rem. 8.4 (pp. 115–116).
- The eigenvalues of θ are roots of unity of the form 1 + 5γ with γ integral (Prop. 12.9, p. 125), so each is 1 by Lemma 17.6 (p. 139).
- θ is semisimple on V_ℓA, being of finite order in characteristic 0, so θ = 1 there, hence θ = 1 by the faithfulness in Thm 12.5.
- Alternatively, an ample class averaged over ⟨θ⟩ gives a θ-invariant polarization (not necessarily principal), and Milne Prop. 17.5(b) (p. 139) applies with n = 5.

**Characteristic.**
- Step 0 needs no restriction.
- Step 1 holds in every characteristic.
- Step 2 needs char k ≠ 5 (A₅ étale, Lemma 12.6, ℓ = 5 ≠ char k).
- The row's (30 : k) ≠ 0, characteristic 0 included, is stronger than needed; excluding 2 and 3 matches Buzzard's d = 6.
- Milne's Prop. 17.5(b) omits "char k ∤ n" (red team, acceptable). It is not needed here.

## Rating

`buzzardLemma22Full5`: LEAF in the strict column, as before, and now LEAF under the reading standard of 2026-11-30 (headline column). The deferred finite-order step is supplied by textbook facts (integrator ruling of 2026-11-30, delegated), and the rest of the argument rests on Milne 1986, read in the author's scan of the printed article. The residual "rests on Boutot [B] §11 in characteristic p" no longer counts. As found here, Lemma 2.2 does not cite [B]; the gap was Buzzard's own p. 3 assertion together with the "one can check" on p. 6.

## Comment-only fixes (non-blocking)

- `SerreRigidityZ30/Leaves.lean` line 38, and `Y3FullThreeRepZ30/BuzzardLeaves.lean` around line 27, cite "Milne 1986, Prop. 20.7, p. 44" (and p. 42 for §20). In the scan of the printed article these are pp. 147 and 144–146. Name the edition: the author's retyped edition has its own pagination.
- The row's residual wording should become the finding above.
