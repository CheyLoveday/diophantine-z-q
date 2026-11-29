---
article_id: af_2a5124708aae5ffef3d413e4
declaration: theorem
origin: bridged
statement: formalized
proof: formalized
lean: ZInQ.Manuscript.PoleS12.casselsTatePairingCurvesPS_of_casselsIV, ZInQ.Manuscript.SelmerTwoPower.casselsTatePairingPS_of_casselsIV, ZInQ.Manuscript.PoleS12.CasselsTatePairingCurvesPS, ZInQ.Manuscript.SelmerTwoPower.CasselsTatePairingPS
---

# The Cassels–Tate pairing in Poonen and Stoll's form, from Cassels' Theorem 1.1

Assume [Cassels' Theorem 1.1](cited-inputs.md). Let $\ell$ be a positive squarefree integer with
$\ell\equiv11\pmod{12}$ and $E_\ell:y^2=x(x-\ell)(x+3\ell)$. Then there is a biadditive pairing
$b:Ш(E_\ell/\mathbb Q)\times Ш(E_\ell/\mathbb Q)\to\mathbb Q/\mathbb Z$ such that:
- $b(x,x)=0$ for every $x$;
- $b(x,y)=0$ for every $y$ whenever $x$ lies in the maximal divisible subgroup;
- if $b(x,y)=0$ for every $y$, then $x$ is infinitely divisible: for every $n\ge1$ there is $g$ with
  $x=ng$.

This is the form of the Cassels–Tate pairing that Poonen and Stoll print (Ann. of Math. 150 (1999),
Theorem 8 with Corollary 12 at $g=1$, with the divisible part defined element by element). The manuscript
cites their paper in the proof of Lemma 5.4, and [Lemma 5.4](lemma-5-4.md) is proved from this form. The
same proof gives the form for every elliptic curve over $\mathbb Q$.

**Proof sketch.** Take Cassels' form $l$. It vanishes on the diagonal by Theorem 1.1. Every class in $Ш$
has finite order: if $y$ has order $N$ and $x$ is divisible, then $x=Ng$ for some $g$, and
$l(x,y)=l(g,Ny)=0$. If $l(x,y)=0$ for every $y$, then $l(\xi,x)=0$ for every $\xi$, since a form that
vanishes on the diagonal is skew-symmetric. So the hypothesis of Theorem 1.1 holds for $\eta=x$ at every
$m\ge1$, and $x=mH$. No finiteness of $Ш/qШ$ or of $Ш[q]$ is needed.

## Depends on

- [The cited input: Cassels' Theorem 1.1](cited-inputs.md)

## Sources

- [Lemma 5.4](../../sources/manuscript.md#lemma-54)
