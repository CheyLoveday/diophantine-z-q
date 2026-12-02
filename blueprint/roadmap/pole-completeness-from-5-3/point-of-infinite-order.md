# A point of infinite order from analytic rank one

Let $\ell$ be a positive squarefree integer with $\ell\equiv11\pmod{12}$, and write
$E_\ell:y^2=x(x-\ell)(x+3\ell)$. If $L(E_\ell,s)$ vanishes to order exactly $1$ at $s=1$, then
$E_\ell(\mathbb Q)$ has a point of infinite order.

This is the part of the manuscript's Lemma 5.5 that the derivation of Theorem 5.2 uses. It is proved from
[the three printed inputs](printed-rank-inputs.md).

**Proof sketch.** Since $\ell\equiv11\pmod{12}$, $\ell$ is odd and prime to $3$, so the twist of the
newform $f$ of level $24$ by the quadratic character $\chi_\ell$ of $\mathbb Q(\sqrt\ell)$ is a newform $h$
of weight $2$ and trivial character with $a_n(h)=\chi_\ell(n)\,a_n(E_1)$ for every $n\ge1$. The curve
$E_\ell$ is the quadratic twist of $E_1$ by $\ell$ (proved), so:
- at odd $n$, $\chi_\ell(n)=(\ell/n)$ and $a_n(E_\ell)=(\ell/n)\,a_n(E_1)$ (proved);
- at even $n$, $a_n(E_1)=0$ (proved), so both sides are $0$.

So $a_n(h)=a_n(E_\ell)$ for every $n\ge1$, and Gross–Zagier at the level of $h$ gives the point.

## Depends on

- [The three printed inputs for a point of infinite order](printed-rank-inputs.md)

## Sources

- [Lemma 5.5](../../sources/manuscript.md#lemma-55)
