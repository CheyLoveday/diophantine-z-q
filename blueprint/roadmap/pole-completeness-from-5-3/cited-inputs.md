---
article_id: af_da5f38b69bfe3d6aee9db599
declaration: def
origin: cited
statement: formalized
lean: ZInQ.Manuscript.SelmerTwoPower.CasselsIVThm11Elliptic, ZInQ.Manuscript.SelmerTwoPower.CasselsIVThm11
---

# The cited input: Cassels' Theorem 1.1

Write $E_\ell:y^2=x(x-\ell)(x+3\ell)$. Besides Theorem 5.3 and a point of infinite order on each curve, the
derivation of Theorem 5.2 from Theorem 5.3 uses one cited statement.

**Cassels' Theorem 1.1.** For every elliptic curve $E$ over $\mathbb Q$ there is a biadditive form
$l:Ш(E/\mathbb Q)\times Ш(E/\mathbb Q)\to\mathbb Q/\mathbb Z$ with $l(\xi,\xi)=0$ for every $\xi$, such that
for every integer $m\ge1$ and every $\eta\inШ(E/\mathbb Q)$: if $l(\xi,\eta)=0$ for every $\xi$ with
$m\xi=0$, then $\eta=mH$ for some $H\inШ(E/\mathbb Q)$.

This is Cassels, *Arithmetic on curves of genus 1. IV*, J. reine angew. Math. 211 (1962), Theorem 1.1,
p. 95, over the number field $\mathbb Q$. The print's form is naturally defined; the statement here only
says that such a form exists. The manuscript cites the pairing in the proof of Lemma 5.4 through Poonen
and Stoll's restatement, and [the form Poonen and Stoll print](pairing-ps-form.md) is proved from this
theorem.

`ZInQ.OneProof.frozenTarget` takes this theorem as its hypothesis `hCT`, beside Theorem 5.3 (`hRC`);
`docs/one-proof/OPEN.md` gives its reading steps and rating. The other cited input of the manuscript's
Section 5.1, the rank half of Lemma 5.5, enters only as
[a point of infinite order](point-of-infinite-order.md) on the curves $E_\ell$, proved from
[seven printed inputs](printed-rank-inputs.md).

## Depends on

None.

## Sources

- [Lemma 5.4](../../sources/manuscript.md#lemma-54)
- [Lemma 5.5](../../sources/manuscript.md#lemma-55)
