# rows-ega1757-bz22

- Folds in this run: none yet. Both rows stay in OpenResearchLeaves89 until the lead's fold.
- Error verdicts: none.
- egaIV1757SmoothNormal: closed by `{"field": "egaIV1757SmoothNormal", "proof": "_root_.Y3Buzzard.SmoothNormal.egaIV17_5_7_proof"}`, with no hypotheses. It imports the compiled R2NOS ring theorem and copies nothing (step (4) took the first way).
- buzzardLemma22Full5: closed by `{"field": "buzzardLemma22Full5", "proof": "_root_.Y3Buzzard.buzzardLemma22Full5_of_xdv15 {n}.buzzardXDV15Lit {n}.milneProp207At5 {n}.milneTorsionCount"}`. The one copy is the proof block of LevelM.surjM (FrameRepM.lean:481-512 at e6069e194), which became Y3Buzzard.RowsEga1757Bz22.isGen_of_isGenAt.
- Main result: both rows are proved. Both modules under ZInQKernel/Contrib/OneProof/RowsEga1757Bz22/ build, with axioms only propext, Classical.choice and Quot.sound. `#discharges` gives 691 discharge one (baseline 689), with the two new DISCHARGES lines. The autofold dry run prints `strict count: 26/3 on 29 -> 24/3 on 27; strictest 23/6 -> 21/6`, which is 39 -> 37 open hypotheses.
- What remains: the lead's fold. The spec, the variant for after the y3 lane's fold, the reviews.tsv -> reviews-retired move and the stale docstrings are in docs/research/rows-ega1757-bz22.md. Item 2 does not use IsAlgClosed k, injectivity of ι or IsMonHom θ; a scratch check confirms this. All three are the print's (Lemma 2.2's algebraically closed field, Buzzard's definition of a false elliptic curve, and his automorphisms of abelian varieties); see the report.
- Commits: the Lean and the report are at 72b052bf8 (this note is committed on top of it).
