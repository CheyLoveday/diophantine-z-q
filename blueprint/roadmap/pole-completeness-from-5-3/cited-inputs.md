---
article_id: af_da5f38b69bfe3d6aee9db599
declaration: def
origin: cited
statement: formalized
lean: ZInQ.Manuscript.PoleS12.CasselsTatePairingCurves
---

# The cited input: the Cassels–Tate pairing

Write $E_\ell:y^2=x(x-\ell)(x+3\ell)$. Besides Theorem 5.3 and a point of infinite order on each curve, the
derivation of Theorem 5.2 from Theorem 5.3 uses one cited statement.

**The Cassels–Tate pairing on the curves $E_\ell$.** For every positive squarefree $\ell\equiv11\pmod{12}$
there is a biadditive pairing $Ш(E_\ell/\mathbb Q)\times Ш(E_\ell/\mathbb Q)\to\mathbb Q/\mathbb Z$ that is
alternating and whose kernel is the maximal divisible subgroup of $Ш(E_\ell/\mathbb Q)$. This is Cassels'
theorem as Poonen and Stoll restate it in their introduction; the manuscript cites it in the proof of
Lemma 5.4. Because that sentence reports the theorem rather than proving it, the project counts this
statement as glue until it is re-cited to a source that proves it and that page is read.

`ZInQ.OneProof.frozenTarget` takes the pairing as its hypothesis `hCT`, beside Theorem 5.3 (`hRC`). The
other cited input of the manuscript's Section 5.1, the rank half of Lemma 5.5, enters only as
[a point of infinite order](point-of-infinite-order.md) on the curves $E_\ell$, proved from
[eight printed inputs](printed-rank-inputs.md).

## Depends on

None.

## Sources

- [Lemma 5.4](../../sources/manuscript.md#lemma-54)
- [Lemma 5.5](../../sources/manuscript.md#lemma-55)
