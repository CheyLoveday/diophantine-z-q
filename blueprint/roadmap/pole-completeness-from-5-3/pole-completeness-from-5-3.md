# Theorem 5.2 from Theorem 5.3

Assume Theorem 5.3, [Cassels' Theorem 1.1](cited-inputs.md),
[the seven printed inputs](printed-rank-inputs.md),
[Serre's Frobenius polynomial at primes of good reduction](serre-trace-from-tate.md), which is proved from
one of them, and
[Carayol's theorem on the conductor](../height-decomposition/modular-galois/carayol-conductor.md). Then pole completeness holds: the manuscript's Theorem 5.2, for the
manuscript's pole polynomial.

This is the manuscript's derivation in Section 5.1. The single proof derives pole
completeness through it from its hypotheses Theorem 5.3, Cassels' Theorem 1.1 and the seven printed inputs, with Serre's
Frobenius polynomial proved from Tate's theorem and Carayol's theorem from its height-decomposition
hypotheses, and passes the result to
[the main theorem by Elliot's route](../main/main-theorem.md).

**Proof sketch.** Lemma 5.4 at the curves $E_\ell$ follows from Cassels' theorem, through
[the pairing in Poonen and Stoll's form](pairing-ps-form.md). With Theorem 5.3 it gives
analytic rank $1$, and the printed inputs with Carayol's theorem give
[a point of infinite order](point-of-infinite-order.md); together these give $\mathrm{CR}_M$, and
$\mathrm{CR}_M$ with the simultaneous construction gives Theorem 5.2.

## Lean

The single proof is `ZInQ.OneProof.frozenTarget`, with Theorem 5.3 as `hRC` and Cassels' Theorem 1.1 as
`hCT`. Serre's Frobenius polynomial is `ZInQ.SerreTate.TraceB.traceB_serre1972Sec41Rem2_of_tateThm2`,
and Carayol's theorem is the height-decomposition field `carayolThmAFrob`.

## Depends on

- [Pole completeness](../statements/pole-completeness.md)
- [Theorem 5.3: the restricted converse](../restricted-converse/restricted-converse.md)
- [The cited input: Cassels' Theorem 1.1](cited-inputs.md)
- [The seven printed inputs for a point of infinite order](printed-rank-inputs.md)
- [Serre's Frobenius polynomial at primes of good reduction, from Tate's theorem](serre-trace-from-tate.md)
- [Carayol's theorem on the conductor](../height-decomposition/modular-galois/carayol-conductor.md)

## Proof depends on

- [The Cassels–Tate pairing in Poonen and Stoll's form, from Cassels' Theorem 1.1](pairing-ps-form.md)
- [Lemma 5.4 from the Cassels–Tate pairing](lemma-5-4.md)
- [A point of infinite order from analytic rank one](point-of-infinite-order.md)
- [CR_M from Theorem 5.3, Lemma 5.4 and a point of infinite order](crm.md)
- [The simultaneous construction](simultaneous-construction.md)
- [Theorem 5.2 from CR_M and the simultaneous construction](pole-completeness-from-crm.md)

## Sources

- [Theorem 5.2](../../sources/manuscript.md#theorem-52)
- [Theorem 5.3](../../sources/manuscript.md#theorem-53)
- [Section 5.1](../../sources/manuscript.md#section-51)
