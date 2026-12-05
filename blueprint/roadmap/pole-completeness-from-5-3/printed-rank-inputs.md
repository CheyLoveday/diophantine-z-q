# The three printed inputs for a point of infinite order

The point of infinite order on the curves $E_\ell:y^2=x(x-\ell)(x+3\ell)$ of analytic rank one is proved
from three printed theorems, each stated as it is printed and taken as a hypothesis:

- **The newform of level 24.** Ligozat, *Courbes modulaires de genre 1*, Theorem 2.2.3 (p. 18), with the
  local factors at the primes of bad reduction of p. 17 and the Euler product (2.1.3.1): there is a newform
  $f$ of weight $2$, level $24$ and trivial character with $a_n(f)=a_n(E_1)$ for every $n\ge1$, where
  $E_1:y^2=x(x-1)(x+3)$ is Cremona's curve 24A1.
- **Gross–Zagier.** Invent. Math. 84 (1986), Theorem 7.3 of Chapter I, clause 1), in the form proved in
  Chapter V for a newform of weight $2$ and any level: if $L(E,s)=L(f,s)$ and $L(E,s)$ vanishes to order
  $1$ at $s=1$, then $E(\mathbb Q)$ has a point of infinite order.
- **Twists of newforms.** Atkin and Li, Invent. Math. 48 (1978), Theorems 3.1 and 3.2 and Corollary 3.1:
  for a newform $f$ of weight $2$, level $24$ and trivial character, and every odd squarefree $D$ prime
  to $3$, there is a newform $h$ of weight $2$ and trivial character, at some level, with
  $a_n(h)=\chi_D(n)\,a_n(f)$ for every $n\ge1$, where $\chi_D$ is the quadratic character of
  $\mathbb Q(\sqrt D)$.

None is proved here. The single proof takes the three as hypotheses, outside the open
statements of the height decomposition. The project's list of open statements gives each one's reading
steps and rating.

## Lean

The single proof `ZInQ.OneProof.frozenTarget` takes the three as `es24`, `gzThm73NonTorsionAtLevel` and
`atkinLiTwistNewform`; the reading steps and ratings are in `docs/one-proof/OPEN.md`.

## Depends on

None.

## Sources

- [Lemma 5.5](../../sources/manuscript.md#lemma-55)
