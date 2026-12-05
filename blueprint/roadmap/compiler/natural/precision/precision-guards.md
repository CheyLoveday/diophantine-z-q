# Admissibility of nonzero indices

Every $k\in\mathbb Z\setminus\{0\}$ is admissible. Consequently, for $c\in\mathbb N^5$ passing the early tests of the precision
relation, the indices $l,a,j$ are admissible, and $\operatorname{accepts}(c)$ holds if and
only if the closeness and precision tests hold.

**Proof sketch.** $P_0$ has infinite order in $E(K_0)$, since the torsion of $E(K_0)$ is the
full two-torsion and the ordinate of $P_0$ is nonzero. So for $k\ne0$, $[k]P_0\ne O$. If its ordinate
were $0$ then $[k]P_0=-[k]P_0$, so $[2k]P_0=O$ with $2k\ne0$, again impossible. For inputs
passing the early tests, $l,a\ge1$ and $j=na\ne0$ because $n\ne0$ ($0\in\mathcal C$) and
$a\ne0$.

## Depends on

- [The precision relation](precision-relation.md)
- [The point $P_0$](../../../curve/generator-point.md)

## Proof depends on

- [The torsion of $E(K_0)$ is the full two-torsion](../../../model/descent/torsion.md)

## Informally uses

- [The generator certificate](../../../model/generator.md)

## Sources

- [Section 10 decision predicate](../../../../sources/compiler-natural-locators.md#section-10-decision-predicate)
