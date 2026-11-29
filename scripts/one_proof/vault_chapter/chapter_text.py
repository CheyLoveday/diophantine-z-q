"""Prose for blueprint/roadmap/height-decomposition/ (regenerated at each fold).

One entry per field of the H bundles. `gen.py` refuses to run when a field has no entry here, and
reports entries whose field is gone.
"""

GROUPS = [
    dict(dir='shimura-curves', title='Shimura curves of discriminant 6', intro=r"""
Let $B=\left(\frac{2,-3}{\mathbb Q}\right)$ be the quaternion algebra over $\mathbb Q$ with basis
$1,i,j,ij$, where $i^2=2$, $j^2=-3$ and $ij=-ji$; it has discriminant $6$, and
$\mathcal O=\mathbb Z+\mathbb Zi+\mathbb Z\frac{1+j}2+\mathbb Z\frac{i+ij}2$ is a maximal order. A
*QM abelian surface* over a field $F$ is an abelian surface $A$ over $F$ with an injective ring
homomorphism $\iota:\mathcal O\to\operatorname{End}_F(A)$; its *twist* by a ring automorphism $\alpha$
of $\mathcal O$ is $(A,\iota\circ\alpha)$. A *level-$3$ structure* on $(A,\iota)$ is an
$\mathcal O$-linear homomorphism $\eta:\mathcal O\to A(F)$ with kernel $3\mathcal O$, where
$\mathcal O$ acts on $A(F)$ through $\iota$. Isomorphisms are isomorphisms of abelian surfaces
compatible with $\iota$ and, when a level structure is part of the data, with $\eta$.

In the manuscript $Y_3$ is the Shimura curve of $B$ of level
$K_3=\ker\bigl(\widehat{\mathcal O}^\times\to(\mathcal O/3\mathcal O)^\times\bigr)$, where
$\widehat{\mathcal O}=\mathcal O\otimes\widehat{\mathbb Z}$, obtained as the generic fibre of a fine
moduli scheme over $\mathbb Z[1/30]$ for QM abelian surfaces with their canonical principal
polarization and a level-$3$ structure. A statement about $Y_3$ over $\mathbb Q$ is made for every
curve with the moduli properties that it lists, and asserts nothing about the existence of such a
curve; the lists differ from one statement to another. A *proper smooth curve* over a base is a
scheme over it that is proper and smooth of relative dimension $1$; it need not be connected.
"""),
    dict(dir='cm-fibres', title='Complex multiplication', intro=r"""
Let $k$ be an imaginary quadratic field, with ring of integers $\mathcal O_k$ and discriminant $d_k$. An *order* of $k$ is a subring $R$ of $\mathcal O_k$ of finite index $f=[\mathcal O_k:R]$, the conductor of $R$; its discriminant is $\Delta_R=f^2d_k$, and its class number is the order of its Picard group $\operatorname{Pic}(R)$, the group of isomorphism classes of invertible $R$-modules under the tensor product. An elliptic curve $E$ over a field $L$, an abelian variety of dimension $1$, has *complex multiplication by* $R$ when its ring of endomorphisms over an algebraic closure of $L$ is isomorphic to $R$.

Over a number field $L$, $E$ has *good reduction everywhere* when it is, as a group scheme, the generic fibre of an abelian scheme over $\mathcal O_L$: a smooth separated group scheme of finite type over $\mathcal O_L$ that is proper over $\mathcal O_L$. For an embedding $\sigma:L\to\mathbb C$, a *period* of $E$ at $\sigma$ is a complex number $\tau$ such that some surjective holomorphic homomorphism $\mathbb C\to E_\sigma(\mathbb C)$ has kernel $c(\mathbb Z+\tau\mathbb Z)$ for some $c\ne0$; on the upper half-plane, $\Delta(\tau)=(2\pi)^{12}\eta(\tau)^{24}$ is the modular discriminant, with Dedekind's $\eta(\tau)=e^{\pi i\tau/12}\prod_{n\ge1}(1-e^{2\pi in\tau})$. The manuscript's proof of its Theorem 4.1, the six-contact estimate, meets these curves at its CM fibres: abelian surfaces with quaternionic multiplication whose geometric endomorphism algebra is $\mathrm M_2(k)$ rather than the quaternion algebra, which the manuscript splits, up to isogeny, as the square of an elliptic curve with complex multiplication by an order of $k$.
"""),
    dict(dir='abelian-varieties', title='Abelian varieties', intro=r"""
Let $K$ be a field, $\overline K$ an algebraic closure of $K$ and $G_K=\operatorname{Aut}_K(\overline K)$;
let $A$ be an abelian variety over $K$, $A_{\overline K}=A\times_K\overline K$, and $\ell$ a prime
different from the characteristic of $K$. The Tate module $T_\ell A=\varprojlim_nA(\overline K)[\ell^n]$
is a $\mathbb Z_\ell$-module on which $G_K$ acts through its action on the points of $A$. The
$\ell$-adic cohomology of $A_{\overline K}$ is taken on the pro-étale site, with coefficients in the
sheaf of continuous $\mathbb Z_\ell$-valued functions, and $G_K$ acts on it through its action on
$\overline K$. The duality between the first cohomology group and the Tate module carries the
comparison theorems of $p$-adic Hodge theory, which are stated for cohomology, over to Tate modules.
"""),
    dict(dir='neron-models', title='Néron models, semistable reduction and monodromy', intro=r"""
Let $\mathcal O$ be a discrete valuation ring with fraction field $K$ and residue field $k$, and $A$
an abelian variety over $K$. A *Néron model* of $A$ over $\mathcal O$ is a smooth separated group
scheme of finite type over $\mathcal O$, with an isomorphism of group schemes from its generic fibre
to $A$, such that every morphism to $A$ from the generic fibre of a smooth $\mathcal O$-scheme
extends uniquely to a morphism into it; over a Dedekind domain the definition is the same. $A$ has
*semistable reduction* when the identity component of the special fibre of a Néron model is an
extension of an abelian variety by a torus. The condition is read in more than one way, over $k$ or
over an algebraic closure of $k$, with a split torus or with any torus, and a statement that uses it
says which reading it takes.

For an algebraic closure $\Omega$ of $K$ and a valuation ring $w$ of $\Omega$ over $\mathcal O$, the
*inertia group* of $w$ consists of the elements of $\operatorname{Gal}(\Omega/K)$ that map $w$ to
itself and act trivially on its residue field. For a prime $\ell$ invertible in $\mathcal O$,
$\operatorname{Gal}(\Omega/K)$ acts on the Tate module $T_\ell A=\varprojlim_nA(\Omega)[\ell^n]$.
"""),
    dict(dir='heights', title='Faltings 1983 and Faltings heights', intro=r"""
Let $K$ be a number field with absolute Galois group $G_K$, $A$ an abelian variety of dimension $g$
over $K$, and, for a prime $\ell$, $T_\ell A$ the $\ell$-adic Tate module of $A$ and
$V_\ell(A)=T_\ell A\otimes_{\mathbb Z_\ell}\mathbb Q_\ell$. For a number field $L\supseteq K$ and a
Néron model $\mathcal N$ of $A_L$ over $\mathcal O_L$, the $\mathcal O_L$-module $\omega$ of invariant
differentials of top degree on $\mathcal N$ carries at each embedding $\tau:L\to\mathbb C$ the metric
$\|\eta\|_\tau^2=(i/2)^g\int_{A_\tau(\mathbb C)}\eta\wedge\overline\eta$; the *height* of
$\mathcal N$ is the Arakelov degree of $\omega$ with these metrics, divided by $[L:\mathbb Q]$.

A *stable Faltings height* of $A$ is the height of such a Néron model with semistable reduction at
every maximal ideal of $\mathcal O_L$: the identity component of each special fibre is an extension
of an abelian variety by a torus, over the residue field, over its algebraic closure or over both,
as each statement that uses it says. This is Faltings' normalization $h_F$; Deligne's is
$h_D=h_F+\frac g2\log\pi$. The height and semistable reduction enter through the project's own
definitions; that these agree with the published ones is a judgement of AI reviews.

Two statements below take instead the height of Gaudron and Rémond. For a number field $L\supseteq K$,
a *semi-abelian model* of $A_L$ is a smooth separated group scheme of finite type over
$\mathcal O_L$, with an isomorphism of group schemes from its generic fibre to $A_L$, whose fibre at
every maximal ideal is connected and an extension of an abelian variety by a torus, over the residue
field and over its algebraic closure; its height is built in the same way from its invariant
differentials of top degree along the zero section. By the constructibility statement of EGA IV
(9.7.7) and a proof in Lean, every stable Faltings height in the sense above is such a height; the
converse is not proved here.
"""),
    dict(dir='p-adic-hodge', title='p-adic Hodge theory', intro=r"""
Let $p$ be a prime, $\overline{\mathbb Q}_p$ an algebraic closure of $\mathbb Q_p$, $\mathbb C_p$ its
completion, and $G_K=\operatorname{Gal}(\overline{\mathbb Q}_p/K)$ for a finite extension $K$ of
$\mathbb Q_p$ inside $\overline{\mathbb Q}_p$. Let $\chi_p$ be the cyclotomic character and
$\mathbb C_p(w)$ the space $\mathbb C_p$ on which $\sigma$ acts as $\chi_p(\sigma)^w\sigma$.
Hodge–Tate weights are read off these twists, and the literature gives $\chi_p$ the weight $1$ or
$-1$; a statement that uses Hodge–Tate weights says which convention it takes.

Let $A_{\rm inf}=W(\mathcal O_{\mathbb C_p}^\flat)$, with Fontaine's map
$\theta:A_{\rm inf}\to\mathcal O_{\mathbb C_p}$; $B_{\rm dR}^+$ is the completion of
$A_{\rm inf}[1/p]$ along $\ker\theta$, and $B_{\rm dR}$ is $B_{\rm dR}^+$ with the generators of
$\ker\theta$ inverted. A representation $V$ of $G_K$ on a finite-dimensional $\mathbb Q_p$-vector
space is *de Rham* when
$\dim_{\mathbb Q_p}(B_{\rm dR}\otimes_{\mathbb Q_p}V)^{G_K}=[K:\mathbb Q_p]\dim_{\mathbb Q_p}V$, and
*potentially semistable* when
$\dim_{B_{\rm st}^{G_{K'}}}(B_{\rm st}\otimes_{\mathbb Q_p}V)^{G_{K'}}=\dim_{\mathbb Q_p}V$ for some
finite extension $K'$ of $K$ inside $\overline{\mathbb Q}_p$, where $B_{\rm st}=B_{\rm cris}[\log[\tilde p]]$
is Fontaine's ring as Brinon and Conrad define it, taken inside $B_{\rm dR}$ with $\log_p(p)=0$.
"""),
    dict(dir='modular-galois', title='Galois representations of modular forms', intro=r"""
Cusp forms $f=\sum_{n\ge1}a_n(f)q^n$ of weight $k$ on $\Gamma_1(N)$ carry the Hecke operators $T_n$
and the diamond operators $\langle d\rangle$, $d\in(\mathbb Z/N)^\times$; $S_k(N,\chi)$ is the space of
those on which every $\langle d\rangle$ acts by $\chi(d)$, for a Dirichlet character $\chi$ modulo
$N$. A *normalized eigenform* is an element of some $S_k(N,\chi)$ that is an eigenvector of every
$T_n$ and has $a_1(f)=1$. A *newform* of level $N$ is a cusp form $f$ with $a_1(f)=1$ on which the
diamond operators act through a character and which is a Hecke eigenform new at level $N$ in the
sense of Atkin, Lehner and Li. The statements read this in one of two ways, which agree by the
theory of newforms: $f$ is an eigenvector of every $T_n$ and lies outside the span of the forms
coming from lower levels, or $f$ is an eigenvector of the $T_n$ with $n$ prime to $N$ and lies in the
new subspace. The *coefficient field* $K_f\subset\mathbb C$ is generated over $\mathbb Q$ by the
$a_n(f)$, and $K_{f,\lambda}$ is its completion at a finite place $\lambda$.

An *arithmetic Frobenius* at a prime $p$ is an element of
$G_{\mathbb Q}=\operatorname{Gal}(\overline{\mathbb Q}/\mathbb Q)$ that maps a place of
$\overline{\mathbb Q}$ above $p$ to itself and acts on its residue field as $x\mapsto x^p$; a
*geometric Frobenius* is the inverse of one. In weight $2$ the forms are studied on a Jacobian $J$ of
a model of $X_1(N)$ over $\mathbb Q$. For $N\ge2$, a *model of $X_1(N)$ over $\mathbb Q$* is a proper smooth
geometrically connected integral curve $X$ over $\mathbb Q$ whose function field is generated by two
functions $j_X,t_X$ with exactly the polynomial relations over $\mathbb Z$ of $j(\tau)$ and the Weber
function $f_1(\tau)=\frac{g_2(\tau)g_3(\tau)}{\Delta(\tau)}\wp_\tau(1/N)$ on the upper half-plane, $\wp_\tau$
being the Weierstrass function of $\mathbb Z+\mathbb Z\tau$. Write $x_\tau$ for a point of $X(\mathbb C)$
at $\tau$: a point at which every rational function of $j_X,t_X$ whose counterpart in $j,f_1$ has a
limit at $\tau$ is regular with that value. Let $P_0$ be a rational point of $X$ and $J$ a Jacobian
of $X$ with its Abel–Jacobi map based at $P_0$. *Hecke operators on $J$* are endomorphisms $T_p$
($p$ prime) and $\langle d\rangle$ ($d\in(\mathbb Z/N)^\times$) of $J$ over $\mathbb Q$ that act on the
classes of degree-zero divisors supported on such points by
$$T_p[x_\tau]=\sum_{i<p}[x_{(\tau+i)/p}]+[x_{g(p\tau)}],\qquad\langle d\rangle[x_\tau]=[x_{g\tau}],$$
for every choice of these points, where the last term of $T_p$ occurs only for $p\nmid N$, and $g$ is
any element of $\mathrm{SL}_2(\mathbb Z)$ with lower row $(c,d')$, $N\mid c$ and $d'\equiv p$,
respectively $d'\equiv d$, modulo $N$. That such operators exist on every model, for Shimura's Hecke
correspondences, is proved here and is no longer an open statement.
"""),
]

LEAVES = {
    'voightQMComplexModuliPrint': dict(
        group='shimura-curves', slug='complex-qm-abelian-surfaces-voight',
        title="Complex abelian surfaces with quaternionic multiplication, in lattice form",
        anchor='Voight 43.6.14',
        statement=r"""
Let $B$ be the quaternion algebra over $\mathbb Q$ of discriminant $6$, $\mathcal O$ its maximal order, $\iota:B\to M_2(\mathbb R)$ the fixed splitting, and for $\tau$ in the upper half-plane let $\Lambda_\tau=\iota(\mathcal O)\binom{\tau}{1}\subset\mathbb C^2$. (i) For every $\tau$ there is a complex abelian surface $A$ with an injective ring homomorphism $\mathcal O\to\operatorname{End}(A)$ and an $\mathcal O$-equivariant analytic isomorphism $\mathbb C^2/\Lambda_\tau\cong A(\mathbb C)$. (ii) Every complex abelian surface with such an action and a principal polarization whose Rosati involution induces $x\mapsto\mu^{-1}\bar x\mu$ on $\mathcal O$, $\mu=2j+ij$, is of this form for some $\tau$. (iii) If one such surface is of this form for $\tau$ and for $\tau'$, then $\tau'=\gamma\tau$ for some $\gamma\in\mathcal O$ of reduced norm $1$, acting by Möbius transformations through $\iota$.
""",
        caveat=r"""
It is Voight's construction 43.6.12, Main Theorem 43.6.14 and Proposition 43.6.28, with the polarization kept only as the hypothesis of (ii) and dropped from the conclusions. A complex abelian surface is read as an algebraic one through Riemann's theorem (43.4.6) and GAGA. The proof of 43.6.28 cites Lemma 43.4.17 to put $\tau$ in the upper half-plane, which that lemma does not give; a unit of norm $-1$ (43.7.1) repairs the step, and the statement is unaffected. The author's corrected edition was read; the quotations agree with the printed book.
""",
        src=r"""
J. Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288, Springer (2021), §43.4 and §43.6: 43.4.6, 43.6.12, Main Theorem 43.6.14, Proposition 43.6.28.
""",
    ),
    'boutotCarayolPolarizationPrint': dict(
        group='shimura-curves', slug='principal-polarization-qm-surfaces',
        title="Complex QM abelian surfaces carry a compatible principal polarization",
        anchor='Boutot–Carayol III 1.5',
        statement=r"""
Every abelian surface over $\mathbb C$ with an action of $\mathcal O$ and a full level-$3$ structure has a principal polarization whose Rosati involution induces $x\mapsto\mu^{-1}\bar x\mu$ on $\mathcal O$, with $\mu=2j+ij$.
""",
        caveat=r"""
It is Boutot and Carayol's Proposition (1.5) over $\mathbb C$, at the level $U(3)$ and for their choice $t=\mu$ (III.0.5). A polarization is read as a principal Riemann form on the period lattice (Appell–Humbert). The article cites the existence of a polarization up to a rational multiple and sketches the proof that it can be taken principal; uniqueness, which it also states, is not used.
""",
        src=r"""
J.-F. Boutot, H. Carayol, *Uniformisation $p$-adique des courbes de Shimura : les théorèmes de Čerednik et de Drinfeld*, Astérisque 196–197 (1991), 45–158, Ch. III, 0.5 (p. 127) and 1.5 (p. 129).
""",
    ),
    'moduliMapHolomorphic': dict(
        group='shimura-curves', slug='family-over-complex-shimura-curve',
        title="The moduli map of the level-three Shimura curve is holomorphic",
        anchor='Milne 14.8, Boutot–Carayol III 1.4',
        statement=r"""
Let $Y$ be a proper smooth curve over $\mathbb Q$ whose points with values in every field $K\supseteq\mathbb Q$ are in bijection, compatibly with extension of fields, with the isomorphism classes of abelian surfaces over $K$ with an action of $\mathcal O$ and a full level-$3$ structure, carrying a universal family through which every such family over a proper smooth curve over $\mathbb Q$ is classified. For $(z,g)\in\mathbb H^\pm\times(B\otimes\mathbb A_f)^\times$ let $\Psi(z,g)\in Y(\mathbb C)$ be the point of the level-$3$ QM surface of $[z,g]$. Then for every $g$ the map $\tau\mapsto\Psi(\tau,g)$ from the upper half-plane to $Y(\mathbb C)$ is holomorphic: the preimage of every Zariski open set is open, and every regular function on such a set pulls back to a holomorphic function on its preimage.
""",
        caveat=r"""
It is what the proof of the canonical model takes from two statements that it no longer uses separately: Boutot and Carayol's 1.4, that the level-$3$ moduli problem is representable over $\mathbb Q$ by a proper smooth curve, and the family of QM surfaces over the complex Shimura curve, with a holomorphic uniformization, that Milne constructs in his existence proof for canonical models (his Theorem 14.8, which is Deligne's Rappel (4.4.3) in *Théorie de Hodge II*, with Baily–Borel). The two give it in Lean: the classifying map of that family, composed with the uniformization and with the isomorphism between two fine moduli curves, is the moduli map. It is not printed as such. Milne's Corvallis paper proves the pointwise description: a bijection between $B^\times\backslash(\mathbb H^\pm\times(B\otimes\mathbb A_f)^\times)/K_3$ and the isomorphism classes, with the surface, its $\mathcal O$-action and its level structure explicit (Lemma 1.1 and Theorem 1.2); the analytic family over the quotient is outlined there, and its algebraicity and the comparison of the moduli scheme with the analytic quotient are asserted. The compatibility of the algebraic model with the analytic quotient (Baily–Borel, or GAGA), the level structure as global sections at level $3$, and the relative dimension are derived steps, not printed.
""",
        src=r"""
J. S. Milne, *Introduction to Shimura varieties*, in *Harmonic Analysis, the Trace Formula, and Shimura Varieties*, Clay Math. Proc. 4 (2005), 265–378, Theorem 14.8 (p. 352) and its use on p. 354, Theorem 3.12 (pp. 291–292), Proposition 3.8 (p. 290), Theorem 6.8 (p. 319); P. Deligne, *Théorie de Hodge II*, Publ. Math. IHÉS 40 (1971), Rappel (4.4.3), p. 51; J.-F. Boutot, H. Carayol, Astérisque 196–197 (1991), Ch. III, 1.1–1.4 (pp. 127–129); J. S. Milne, *Points on Shimura varieties mod p*, Proc. Sympos. Pure Math. 33, Part 2 (1979), 165–184, Lemma 1.1 and Theorem 1.2 (pp. 169–170), Remark 1.4(b) and §2 (pp. 170–172).
""",
    ),
    'milneCanonicalModelPrint': dict(
        group='shimura-curves', slug='moduli-model-is-canonical',
        title="A model on which Galois acts as on the moduli objects is canonical",
        anchor='Milne §14, Def. 12.8',
        statement=r"""
For every proper smooth curve $M$ over $\mathbb Q$ with a uniformization $\psi$ of $M(\mathbb C)$ by $B^\times\backslash(\mathbb H^\pm\times(B\otimes\mathbb A_f)^\times/K_3)$, holomorphic in the first variable, on which every automorphism $\sigma$ of $\mathbb C$ acts as on the level-$3$ QM surfaces of the points, there is a sign $\varepsilon$ such that, at every CM point $z$ of an imaginary quadratic field $K$, the automorphism $\sigma=\mathrm{rec}_K(\lambda)$ acts by $\sigma\,\psi(z,g)=\psi(z,\hat q(\lambda)^{\varepsilon}g)$.
""",
        caveat=r"""
It is Milne's statement in the PEL case of type A or C, that a model over the reflex field on which $\mathrm{Aut}(\mathbb C/E)$ acts as on the moduli quadruples is canonical, with his definition of a canonical model at one level (Definition 12.8 and (54)). The reflex field is $\mathbb Q$ and the datum is of type C (proved in Lean). Milne's quadruples are read on the integral objects: the polarization is the unique compatible principal one, and the level structure is the level-$3$ structure of the Tate module. Milne's Artin map is the reciprocal of the arithmetic one ((51), p. 341). The source is a survey that states the result with an outline.
""",
        src=r"""
J. S. Milne, *Introduction to Shimura varieties*, Clay Math. Proc. 4 (2005), §14, pp. 353–355 (the PEL case), Definition 12.8 and (54), p. 346, (52), p. 345, (51), p. 341, and "Models of varieties", p. 343.
""",
    ),
    'buzzardXDV15Lit': dict(
        group='shimura-curves', slug='buzzard-v15-moduli-problem',
        title="Buzzard's moduli problem at level V₁(5) is a projective curve over ℤ[1/30]",
        anchor='Buzzard Thm 2.1 and Cor 2.3 at V1(5), literal',
        statement=r"""
Fix the isomorphism $\kappa:\mathcal O/5\mathcal O\to\mathrm M_2(\mathbb F_5)$ sending the classes of $e=3+2ij$, $X$, $Y$, $1-e$ to the four matrix units, and let $H\subset(\mathcal O/5\mathcal O)^\times$ be the group of units $\delta$ with $\kappa(\delta)=\left(\begin{smallmatrix}a&b\\0&1\end{smallmatrix}\right)$. For a scheme $S$ over $\mathbb Z[1/30]$ and an abelian scheme $\mathcal A$ of relative dimension $2$ over $S$ with a ring homomorphism $\iota:\mathcal O\to\operatorname{End}_S(\mathcal A)$, a *full level-$5$ structure* over an $S$-scheme $T$ is an isomorphism of $T$-schemes $(\mathcal O/5\mathcal O)_T\to\mathcal A[5]_T$ commuting with the left actions of $\mathcal O$; $\delta$ acts by $\alpha\mapsto\alpha\circ r_\delta$; and a *level-$V_1(5)$ structure* on $\mathcal A$ is a section over $S$ of the étale sheafification, on $S$-schemes, of $T\mapsto H\backslash\{\text{full level-5 structures over }T\}$. There are a scheme $X$ over $\mathbb Z[1/30]$, proper and smooth of relative dimension $1$, with a closed immersion into some $\mathbb P^N_{\mathbb Z[1/30]}$ over $\mathbb Z[1/30]$, and such an $(\mathcal A,\iota)$ over $X$ with a level-$V_1(5)$ structure, such that for every scheme $S$ over $\mathbb Z[1/30]$ and every such $(\mathcal A',\iota')$ over $S$ with a level-$V_1(5)$ structure there is exactly one $g:S\to X$ over which $(\mathcal A',\iota')$ maps to $(\mathcal A,\iota)$ (a cartesian square commuting with $\mathcal O$ and carrying the one level structure to the other), and that map is unique.
""",
        caveat=r"""
It is Buzzard's Theorem 2.1 with Corollary 2.3 at the level $U=V_1(5)$, for which $\mathbb Z[1/M_Ud]=\mathbb Z[1/30]$, with his own definitions of level structures (Definitions 1.1 and 1.2) and of the morphisms of $X^D(U)$. Buzzard fixes $\kappa$ once and for all; every isomorphism $\mathcal O/5\mathcal O\cong\mathrm M_2(\mathbb F_5)$ is the reduction of an admissible one, so his results hold for the $\kappa$ above. "Algebraic stack" and "regular" are dropped, and projectivity over the affine base is stated as the closed immersion (EGA II (5.5.4)(ii)). Buzzard asks that $\mathcal A'\to\mathcal A_S$ be an isomorphism compatible with $\iota$; the statement asks for a cartesian square commuting with $\mathcal O$, which carries zero to zero and so is a homomorphism (Milne, Corollary 20.2(a)). Over the empty base, which Buzzard's injectivity of $\iota$ excludes, every clause holds trivially. The concrete form of level-$V_1(5)$ structures used elsewhere in the proof (a section $Q$ with $5Q=0$ and $\iota(e)Q=0$, nonzero at every geometric point) is derived from this one in the Lean proof, with Milne's Proposition 20.7 and Remark 8.4 at $n=5$.
""",
        src=r"""
K. Buzzard, *Integral models of certain Shimura curves*, Duke Math. J. 87 (1997), §1, Theorem 2.1, Lemma 2.2 and Corollary 2.3, read in the author's preprint (pp. 2–7; Theorem 2.1, p. 5; Corollary 2.3, p. 7). The journal pages are unverified.
""",
    ),
    'buzzardLemma22Full5': dict(
        group='shimura-curves', slug='buzzard-lemma-2-2-level-5',
        title="An automorphism fixing a full level-5 structure is the identity",
        anchor='Buzzard Lemma 2.2 at N = 5',
        statement=r"""
Let $k$ be an algebraically closed field whose characteristic is not $2$, $3$ or $5$, $\mathcal A$ an abelian surface over $k$ with an injective ring homomorphism $\iota:\mathcal O\to\operatorname{End}(\mathcal A)$, and $\theta$ an automorphism of $\mathcal A$ commuting with $\iota(a)$ for every $a\in\mathcal O$. If $\theta$ fixes a point $P\in\mathcal A(k)$ such that $a\mapsto\iota(a)P$ is a bijection from $\mathcal O/5\mathcal O$ onto the $5$-torsion of $\mathcal A(k)$, then $\theta$ is the identity.
""",
        caveat=r"""
It is Buzzard's Lemma 2.2 at $N=5$, which is at least $4$ and prime to $d=6$. The map $x\mapsto\iota(x)P$ is a full level-$5$ structure in his sense (Definition 1.1): $\mathcal A[5]$ is finite étale because $5$ is invertible (Milne, Proposition 20.7), hence constant over $k$. Its orbit under Buzzard's group $H$ is a $V_1(5)$-structure, for any choice of his $\kappa$, and an automorphism fixing $P$ fixes it. The order $\mathcal O$ meets Buzzard's standing hypotheses: it is a maximal order (reduced discriminant $6$; Voight, Theorem 15.5.5) in the indefinite quaternion algebra $(2,-3)_{\mathbb Q}$, which is ramified exactly at $2$ and $3$.
""",
        src=r"""
K. Buzzard, *Integral models of certain Shimura curves*, Duke Math. J. 87 (1997), Definition 1.1 and Lemma 2.2, read in the author's preprint (pp. 3 and 6); J. S. Milne, *Abelian varieties*, in G. Cornell and J. H. Silverman (eds.), *Arithmetic Geometry*, Springer (1986), Proposition 20.7, read in the author's retyped edition (p. 44 there); J. Voight, *Quaternion algebras*, Graduate Texts in Mathematics 288, Springer (2021), Theorem 15.5.5. The journal pages and those of the 1986 printing are unverified.
""",
    ),
    'milneThm125Pts': dict(
        group='abelian-varieties', slug='milne-tate-module-injectivity',
        title="Endomorphisms agreeing on l-power torsion are equal",
        anchor='Milne Thm 12.5',
        statement=r"""
Let $k$ be an algebraically closed field, $\mathcal A$ an abelian surface over $k$ with a ring homomorphism $\iota:\mathcal O\to\operatorname{End}(\mathcal A)$, and $\ell$ a prime different from the characteristic of $k$. If two endomorphisms of $\mathcal A$ agree on every point of $\mathcal A(k)$ of $\ell$-power order, they are equal.
""",
        caveat=r"""
It follows from Milne's Theorem 12.5 by the printed parts only: if $f$ and $g$ agree on every $\mathcal A_{\ell^n}(k)$, then $T_\ell(f-g)=0$ (Remark 8.4 describes $T_\ell\mathcal A$ as the limit of the $\mathcal A_{\ell^n}(k)$); the map $\mathbb Z_\ell\otimes\operatorname{End}(\mathcal A)\to\operatorname{End}(T_\ell\mathcal A)$ is injective, so $1\otimes(f-g)=0$; and $\operatorname{End}(\mathcal A)$ is a free $\mathbb Z$-module, so $f=g$. The difference is taken in the commutative group $\operatorname{End}(\mathcal A)$ (Corollary 2.4). The action of $\mathcal O$ plays no part.
""",
        src=r"""
J. S. Milne, *Abelian varieties*, in G. Cornell and J. H. Silverman (eds.), *Arithmetic Geometry*, Springer (1986), Corollary 2.4, Remark 8.4 and Theorem 12.5, read in the author's retyped edition (pp. 3, 14 and 21 there). The pages of the 1986 printing are unverified.
""",
    ),
    'milneProp207At3': dict(
        group='abelian-varieties', slug='milne-multiplication-by-3',
        title="Multiplication by 3 on an abelian scheme is finite étale",
        anchor='Milne Prop 20.7 at n = 3',
        statement=r"""
For every scheme $S$ over $\mathbb Z[1/30]$ and every abelian scheme $\mathcal A$ of relative dimension $2$ over $S$ with a ring homomorphism $\iota:\mathcal O\to\operatorname{End}_S(\mathcal A)$, the endomorphism $\iota(3)$ of $\mathcal A$ is finite and étale.
""",
        caveat=r"""
It is the case $g=2$, $n=3$ of Milne's Proposition 20.7, which states for an abelian scheme of relative dimension $g$ that multiplication by $n$ is flat, surjective and finite, and étale exactly when $n$ is divisible by no residue characteristic of the base; no residue characteristic of a $\mathbb Z[1/30]$-scheme divides $3$. That $\iota(3)$ is multiplication by $3$ is proved here, and the action of $\mathcal O$ plays no other part.
""",
        src=r"""
J. S. Milne, *Abelian varieties*, in G. Cornell and J. H. Silverman (eds.), *Arithmetic Geometry*, Springer (1986), Proposition 20.7, read in the author's retyped edition (p. 44 there; abelian schemes are defined on p. 42). The pages of the 1986 printing are unverified.
""",
    ),
    'milneTorsionCount': dict(
        group='abelian-varieties', slug='milne-torsion-count',
        title="The n-torsion of an abelian surface has n⁴ points",
        anchor='Milne Rem 8.4',
        statement=r"""
For every scheme $S$ over $\mathbb Z[1/30]$, every abelian scheme $\mathcal A$ of relative dimension $2$ over $S$ with a ring homomorphism $\iota:\mathcal O\to\operatorname{End}_S(\mathcal A)$, every geometric point $s:\operatorname{Spec}k\to S$ and every positive integer $n$ not divisible by the characteristic of $k$, exactly $n^4$ points of $\mathcal A_s(k)$ are killed by $n$.
""",
        caveat=r"""
It is Milne's Remark 8.4 at $g=2$: over a separably closed field whose characteristic does not divide $n$, the $n$-torsion of an abelian variety of dimension $g$ has $n^{2g}$ elements. The fibre $\mathcal A_s$ is an abelian surface over $k$ (Milne, §20, and the relative dimension). The action of $\mathcal O$ plays no part. The counts at $n=3$ and $n=5$ are proved from it here, and with Milne's Proposition 20.7 at $n=5$ they give the representability of full level-$5$ structures by an étale torsor, which Buzzard prints without proof.
""",
        src=r"""
J. S. Milne, *Abelian varieties*, in G. Cornell and J. H. Silverman (eds.), *Arithmetic Geometry*, Springer (1986), Theorem 8.2, Remark 8.4 and §20, read in the author's retyped edition (pp. 13, 14 and 42 there); the same statement is Remark 7.3 of Milne's course notes *Abelian varieties*, v2.0 (2008). The pages of the 1986 printing are unverified.
""",
    ),
    'milneZeroPreservingHomLN': dict(
        group='abelian-varieties', slug='milne-zero-preserving-homomorphism',
        title="Morphisms of abelian schemes fixing zero are homomorphisms",
        anchor='Milne Cor 20.2(a)',
        statement=r"""
For every locally noetherian scheme $S$, abelian schemes $\mathcal A$ and $\mathcal A'$ of relative dimension $2$ over $S$ with ring homomorphisms from $\mathcal O$ to their endomorphism rings, and every morphism $f:\mathcal A\to\mathcal A'$ over $S$ carrying the zero section of $\mathcal A$ to that of $\mathcal A'$, $f$ is a homomorphism.
""",
        caveat=r"""
It is Milne's Corollary 20.2(a), which is stated for abelian schemes over any base, restricted to locally noetherian bases and relative dimension $2$; the actions of $\mathcal O$ play no part. Milne's proof applies his rigidity lemma, Proposition 20.1, which is stated for a connected base. Lan states the corollary over any base, citing Mumford's *Geometric invariant theory*, Corollary 6.4.
""",
        src=r"""
J. S. Milne, *Abelian varieties*, in G. Cornell and J. H. Silverman (eds.), *Arithmetic Geometry*, Springer (1986), Corollary 20.2(a) and Proposition 20.1, read in the author's retyped edition (p. 43 there); K.-W. Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, Harvard thesis (2008), Corollary 1.3.1.6. The pages of the 1986 printing are unverified, and Mumford's corollary was not read.
""",
    ),
    'egaIV1757SmoothNormal': dict(
        group='shimura-curves', slug='smooth-over-normal-is-normal',
        title="A scheme smooth over a normal base is normal",
        anchor='EGA IV 17.5.7',
        statement=r"""
For every smooth morphism of schemes $f:X\to Y$ and every point $x$ of $X$, if the local ring of $Y$ at $f(x)$ is an integrally closed domain, then so is the local ring of $X$ at $x$.
""",
        caveat=r"""
It is Grothendieck's Proposition (17.5.7) of EGA IV, in its "intégralement clos" case, in the direction from the base to the source, for a morphism smooth at every point. A smooth morphism is locally of finite presentation and formally smooth, which are EGA's hypotheses: formal smoothness in EGA's sense is the lifting property along nilpotent ideals, which smooth ring maps have. In EGA's usage "intégralement clos" for a local ring includes "intègre". It shows that the moduli curve at level $V_1(5)$, smooth over $\mathbb Z[1/30]$, has integrally closed local rings, which the projectivity statement below needs.
""",
        src=r"""
A. Grothendieck, *Éléments de géométrie algébrique IV, Étude locale des schémas et des morphismes de schémas (quatrième partie)*, Publ. Math. IHÉS 32 (1967), Proposition (17.5.7), p. 70, with (17.1.1), (17.1.2), (17.1.6), (17.3.1) and (17.3.7), pp. 56–62; EGA I, Publ. Math. IHÉS 4 (1960), (4.1.4), p. 37; EGA IV₂, Publ. Math. IHÉS 24 (1965), (5.8.6) and (5.13.5), pp. 108 and 133.
""",
    ),
    'raynaudLNM119Normal': dict(
        group='abelian-varieties', slug='abelian-schemes-over-normal-bases-are-projective',
        title="Abelian schemes over a normal base are projective",
        anchor='Raynaud LNM 119 XI 1.4',
        statement=r"""
For every noetherian ring $R$ all of whose localizations at primes are integrally closed domains, and every abelian scheme $\mathcal A$ of relative dimension $2$ over $\operatorname{Spec}R$ with a ring homomorphism $\iota:\mathcal O\to\operatorname{End}(\mathcal A)$, there is a closed immersion of $\mathcal A$ into some $\mathbb P^N_R$ over $R$.
""",
        caveat=r"""
Raynaud prints, at the opening of Chapter XI of his Lecture Notes, that an abelian scheme over a normal base is projective over it, a theorem of Grothendieck proved in that chapter (Théorème XI 1.4); Chapter XII recalls it for an integral, geometrically unibranch base, which covers the noetherian normal case one component at a time. "Projectif" is read in the sense of EGA II (5.5.2); over the affine base it gives the closed immersion into $\mathbb P^N_R$ (EGA II (5.5.4)(ii)), and the other usual readings give the same (EGA II (5.5.3)(ii) and (5.5.4)(i)). The action of $\mathcal O$ plays no part. Restricted to affine opens of the moduli curve, it gives the projectivity of the universal false elliptic curve that the level-three construction uses, in place of the earlier argument through Buzzard's polarization. The page of Théorème XI 1.4 itself was not read.
""",
        src=r"""
M. Raynaud, *Faisceaux amples sur les schémas en groupes et les espaces homogènes*, Lecture Notes in Mathematics 119, Springer (1970), Chapter XI, §1, p. 159, and Chapter XII, p. 185, read in the publisher's preview; A. Grothendieck, EGA II, Publ. Math. IHÉS 8 (1961), (4.1.1), (5.1.1)–(5.1.2) and (5.5.1)–(5.5.6), pp. 71, 94 and 103–105; EGA IV₂, Publ. Math. IHÉS 24 (1965), (5.13.5), p. 133.
""",
    ),
    'milneProp207At5': dict(
        group='abelian-varieties', slug='milne-multiplication-by-5',
        title="Multiplication by 5 on an abelian scheme is finite étale",
        anchor='Milne Prop 20.7 at n = 5',
        statement=r"""
For every scheme $S$ over $\mathbb Z[1/30]$ and every abelian scheme $\mathcal A$ of relative dimension $2$ over $S$ with a ring homomorphism $\iota:\mathcal O\to\operatorname{End}_S(\mathcal A)$, the endomorphism $\iota(5)$ of $\mathcal A$ is finite and étale.
""",
        caveat=r"""
It is the case $g=2$, $n=5$ of Milne's Proposition 20.7, which states for an abelian scheme of relative dimension $g$ that multiplication by $n$ is flat, surjective and finite, and étale exactly when $n$ is divisible by no residue characteristic of the base; no residue characteristic of a $\mathbb Z[1/30]$-scheme divides $5$. That $\iota(5)$ is multiplication by $5$ is proved here, and the action of $\mathcal O$ plays no other part.
""",
        src=r"""
J. S. Milne, *Abelian varieties*, in G. Cornell and J. H. Silverman (eds.), *Arithmetic Geometry*, Springer (1986), Proposition 20.7, read in the author's retyped edition (p. 44 there; abelian schemes are defined on p. 42). The pages of the 1986 printing are unverified.
""",
    ),
    'cmHeight62': dict(
        group='cm-fibres', slug='elliptic-height-discriminant-formula',
        title='The discriminant formula for the Faltings height of an elliptic curve',
        anchor='Barquero-Sanchez et al. Eq. (6.2)',
        statement=r"""
The *discriminant formula statement* is the following assertion. Let $K$ be a number field, $L$ a number field containing $K$, and $E$ an elliptic curve over $K$ with good reduction everywhere over $L$: some smooth separated group scheme $\mathcal G$ of finite type over $\mathcal O_L$, proper over $\mathcal O_L$, has generic fibre isomorphic to $E_L$ as a group scheme. For each embedding $\sigma:L\to\mathbb C$ let $\tau_\sigma$ be a period of $E$ at $\sigma$, that is, at the restriction of $\sigma$ to $K$, with $\operatorname{Im}\tau_\sigma>0$: some surjective homomorphism $\Phi$ from $\mathbb C$ to the complex points $E_\sigma(\mathbb C)$ of $E$ through $\sigma$, under which the preimage of the complex points of each Zariski open subset $U$ of $E$ is open and each regular function on $U$ is holomorphic along $\Phi$, has kernel $c(\mathbb Z+\tau_\sigma\mathbb Z)$ for some $c\ne0$. Then
$$h_F(E)\le\frac1{[L:\mathbb Q]}\sum_{\sigma:L\to\mathbb C}-\frac1{12}\log\Bigl(\bigl|\Delta(\tau_\sigma)\bigr|\,(\operatorname{Im}\tau_\sigma)^6\Bigr),\qquad\Delta(\tau)=(2\pi)^{12}\eta(\tau)^{24}.$$
Here $h_F(E)$ is the stable Faltings height of $E$: the infimum in $[-\infty,+\infty]$, over all number fields $L'\supseteq K$ and all smooth separated group schemes $\mathcal N$ of finite type over $\mathcal O_{L'}$ whose generic fibre is isomorphic to $E_{L'}$ as a group scheme, of the height of $\mathcal N$, which is the Arakelov degree of the $\mathcal O_{L'}$-module $\omega_{\mathcal N}$ of invariant differentials of $\mathcal N$, with the metric $\|\omega\|_{\sigma'}^2=\frac i2\int_{E_{\sigma'}(\mathbb C)}\omega\wedge\overline\omega$ at each embedding $\sigma':L'\to\mathbb C$, divided by $[L':\mathbb Q]$.
""",
        caveat=r"""
Equation (6.2) of Barquero-Sanchez, Cadwallader, Cannon, Genao and Masri is the general formula for the Faltings height of an elliptic curve over a number field through its minimal discriminant and the modular discriminant at its periods, which the paper attributes to Silverman; the upstream review of the manuscript's CM argument read it in the published article, in Faltings' original metric and with $\Delta(\tau)=(2\pi)^{12}\eta(\tau)^{24}$. The statement is its case of good reduction everywhere, where the term of the minimal discriminant vanishes, and keeps only the inequality $\le$, the half the manuscript uses; it is not restricted to curves with complex multiplication. The manuscript's remark that the extension to $L$ does not change the stable height is built into the definition above, an infimum over all extensions. An exact formula is proved here for every smooth group scheme $\mathcal G$ as above, proper or not: if $D$ is the discriminant of a short Weierstrass equation of $E$ over $K$, $\eta$ its invariant differential and $J$ the fractional ideal of $\mathcal O_L$ of the $a\in L$ with $a\eta\in\omega_{\mathcal G}$, then the height $h(\mathcal G)$ of $\mathcal G$ satisfies $[L:\mathbb Q]\,h(\mathcal G)=\sum_\sigma-\frac1{12}\log\bigl(|\Delta(\tau_\sigma)|(\operatorname{Im}\tau_\sigma)^6\bigr)+\frac1{12}\bigl(\log|N_{L/\mathbb Q}D|-12\log N(J)\bigr)$. The statement follows from this formula and the inequality $|N_{L/\mathbb Q}D|\le N(J)^{12}$ for proper $\mathcal G$, which is not proved here. The display of (6.2) has not been re-read for this statement, and a review of the statement is pending.
""",
        src=r"""
A. Barquero-Sanchez, L. Cadwallader, O. Cannon, T. Genao and R. Masri, *Faltings heights of CM elliptic curves and special Gamma values*, Res. Number Theory 3 (2017), art. 13, §6, Eq. (6.2), pp. 13–14, with the metric on p. 1, read in the published article by the upstream review of the manuscript's CM argument (project note `docs/reviews/height-replacement/height/AUDIT.md`, item 2); the manuscript's citation (`diophantine_zq.tex`, lines 595–605). The paper attributes the formula to Silverman, Proposition 1.1 (not read).
""",
    ),
    'fowlerProp27PrintCanonical': dict(
        group='cm-fibres', slug='fowler-class-number-bound',
        title="Fowler's bound for discriminants of bounded class number",
        anchor='Fowler Proposition 2.7',
        statement=r"""
The *Fowler statement* is the following assertion. Let $\Delta<0$ be an integer with $\Delta\equiv0$ or $1\pmod4$, and let $h(\Delta)$ be the class number of the imaginary quadratic order of discriminant $\Delta$: the order of the Picard group of the order $\mathbb Z[\omega]$, $\omega^2=\lfloor\Delta/4\rfloor+(\Delta\bmod4)\,\omega$, whose discriminant is $\Delta$. Then for every integer $n\ge1$ with $h(\Delta)\le n$,
$$\sqrt{|\Delta|}\le2n^2\exp\bigl(21000\,n^2\bigr).$$
""",
        caveat=r"""
This is Fowler's Proposition 2.7 as printed: the print takes $h(\Delta)$ to be the class number of the imaginary quadratic order of discriminant $\Delta$, which it calls unique. Lean proves that uniqueness, up to ring isomorphism, and that every order of an imaginary quadratic field with discriminant $\Delta$ has class number $h(\Delta)$, so the statement gives the form the height argument uses: $\sqrt{|\Delta_R|}\le2n^2\exp(21000n^2)$ for every order $R$ with $\#\operatorname{Pic}(R)\le n$. The manuscript cites the proposition and applies it at $n=D$. A reviewer and a two-lens re-check rated it published against the printed page; no reading by a person is recorded.
""",
        src=r"""
G. Fowler, *Some uniform effective results on André–Oort for sums of powers in $\mathbb C^n$*, Math. Proc. Cambridge Philos. Soc. 180 (2026), 607–641, Proposition 2.7, p. 615, with the class number defined on p. 613; the manuscript's citation (`diophantine_zq.tex`, lines 588–593).
""",
    ),
    'silverbergZarhinThm34Printed': dict(
        group='neron-models', slug='semistable-reduction-theorem',
        title="Grothendieck's semistable reduction theorem",
        anchor='Semistable reduction theorem',
        statement=r"""
The *semistable reduction statement* is the following assertion. Let $K$ be a field, $\mathcal O$ a
valuation ring of $K$ that is a discrete valuation ring, and $A$ an abelian variety over $K$. Then
there is a finite Galois extension $E$ of $K$ inside an algebraic closure of $K$ such that for every
valuation ring $V$ of $E$ with $V\cap K=\mathcal O$, every Néron model of $A_E$ over $V$ (a smooth,
separated, quasi-compact group model with the Néron mapping property for smooth schemes) has a special
fibre over the residue field whose identity component is an extension of an abelian variety by a
torus, not necessarily split.
""",
        caveat=r"""
It is Théorème 3.6 of SGA 7 IX for $S=\operatorname{Spec}\mathcal O$, with semistable reduction as in
its Définition 3.4 and Proposition 3.2(i), read on the Néron model over each localization of the
normalization of $\mathcal O$ in $E$ (§3.2.1, §3.4.0); Silverberg and Zarhin restate it as their
Theorem 3.4. The statement takes the Néron model as given; that $A_E$ has a Néron model at each such
$V$ is proved here, so the statement is equivalent to the form the proof uses. That the valuation rings
of $E$ over $\mathcal O$ are the localizations of the integral closure of $\mathcal O$ in $E$ at its
maximal ideals, and that a Néron model is unique up to unique isomorphism, are reading steps; the
second is proved here. The definition of the Néron model (SGA 7 I, §1.1) was compared with Silverberg
and Zarhin's (p. 405), not read in SGA 7.
""",
        src=r"""
A. Grothendieck, *Modèles de Néron et monodromie*, SGA 7 I, Exposé IX, Lecture Notes in Math. 288
(1972), Théorème 3.6, p. 351, with Définition 3.4, p. 349, Proposition 3.2(i), p. 347, 3.2.1, p. 348,
and 3.4.0, p. 349; restated in A. Silverberg and Yu. G. Zarhin, *Semistable reduction and torsion
subgroups of abelian varieties*, Ann. Inst. Fourier 45 (1995), 403–420, Theorem 3.4, pp. 405–406.
These SGA 7 pages were read by a human reader for the earlier statement (Deicyde/diophantine-z-q#14
comment 7200201479); this statement is AI-read: a three-lens adversarial reading of the scans,
2026-11-28 (docs/research/sga7-conrad-duke-readings-1128.md).
""",
    ),
    'egaIV_9_7_7_OL': dict(
        group='neron-models', slug='ega-geometrically-connected-fibres',
        title='The locus of geometrically connected fibres',
        anchor='EGA IV 9.7.7',
        statement=r"""
The *constructibility statement* is the following assertion. Let $L$ be a number field,
$S=\operatorname{Spec}\mathcal O_L$, and $f:X\to S$ a smooth, quasi-compact and quasi-separated
morphism of schemes. Let $E$ be the set of points $s\in S$ whose fibre
$X_s=X\times_S\operatorname{Spec}k(s)$ is geometrically connected, in the sense that
$X_s\otimes_{k(s)}F$ is empty or connected for every field extension $F$ of $k(s)$. Then $E$ is
locally constructible in $S$: every point of $S$ has an open neighbourhood $V$ such that $E\cap V$
belongs to the smallest family of subsets of $V$ that contains the retrocompact open subsets and is
stable under finite intersections and complements.
""",
        caveat=r"""
It is Théorème (9.7.7)(ii) of EGA IV for $S=\operatorname{Spec}\mathcal O_L$ and smooth morphisms,
which are of finite presentation when quasi-compact and quasi-separated (EGA IV (1.6.1)). EGA defines
geometric connectedness by the number of connected components over an algebraic closure, at most
one; its equivalence with the form above is printed in EGA IV (4.5.1)–(4.5.2) and is not a Lean
theorem. The proof uses the statement only to show that a stable Faltings height built from a Néron
model is a height of a semi-abelian model in the sense of Gaudron and Rémond.
""",
        src=r"""
A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique IV, troisième partie*, Publ.
Math. IHÉS 28 (1966), Théorème (9.7.7), p. 79; with EGA IV₁, Publ. Math. IHÉS 20 (1964), (1.6.1),
p. 234; EGA IV₂, Publ. Math. IHÉS 24 (1965), (4.5.1)–(4.5.2), p. 61; and EGA 0_III, Publ. Math.
IHÉS 11 (1961), (9.1.1), (9.1.2) and (9.1.11), pp. 12–14. AI-read: a three-lens adversarial reading
of page images of the numdam scans, 2026-11-27 (docs/research/item-m-adversarial-readings.md); no
person has read these pages.
""",
    ),
    'gaudronRemondDuke163Bost': dict(
        group='heights', slug='bost-lower-bound',
        title='The lower bound for the Faltings height',
        anchor='Gaudron-Remond lower bound',
        statement=r"""
The *lower bound statement* is the following assertion. Let $A$ be an abelian variety of dimension
$g\ge1$ over a number field $K$. Then every height $h_F(A)$ of a semi-abelian model of $A$, in
Faltings' normalization, satisfies $h_F(A)\ge-\tfrac32\,g$. Here such a height is a real number of
the form
$$h_F(A)=\frac1{[L:\mathbb Q]}\Bigl(\log\#\bigl(\omega/\mathcal O_L\eta\bigr)-\frac12\sum_{\tau:L\to\mathbb C}\log\|\eta\|_\tau^2\Bigr),$$
where $L\supseteq K$ is a number field, $\mathcal A$ is a semi-abelian model of $A_L$ over
$\mathcal O_L$ (a smooth separated group scheme of finite type over $\mathcal O_L$, with an
isomorphism of group schemes from its generic fibre to $A_L$, whose fibre at every maximal ideal is
connected and an extension of an abelian variety by a torus, over the residue field and over its
algebraic closure), $\omega$ is the lattice of invariant differentials of top degree on
$\mathcal A$ along its zero section, $\eta\in\omega$ is nonzero with $\omega/\mathcal O_L\eta$
finite, and $\|\eta\|_\tau^2=2^{-g}\int_{A_\tau(\mathbb C)}|\eta\wedge\overline\eta|$, integrated
over the complex manifold $A_\tau(\mathbb C)$.
""",
        caveat=r"""
Gaudron and Rémond state this inequality in the proof of the main theorems of *Polarisations et
isogénies* (p. 2101), for the abelian variety of their introduction, any abelian variety of dimension
$g\ge1$ over a number field (p. 2058), and attribute it to Bost; they use it again on pp. 2098 and 2102,
and on p. 2098 they cite for it Corollaire 8.4 of their *Théorème des périodes et degrés minimaux
d'isogénies*. That corollary states $h(A)\ge-\frac g2\log(2\pi)$ for their height $h=h_F+\frac g2\log\pi$
of a semi-abelian model, that is $h_F(A)\ge-\frac g2\log(2\pi^2)$, and $\frac12\log(2\pi^2)<\frac32$, a
weakening they make on p. 352. The statement is thus printed, and its proof is in the cited corollary;
the strictest count does not count an attributed sentence as published. The case $g=0$, which the
print leaves out, is proved here (the height is then $0$), so the statement is equivalent to the bound
for every $g$, the form the proof uses.
They print no formula for the normalized Arakelov degree, and the standard one is used here. The
model is not required to be commutative; that it is, is proved in Lean, and so are the passage from
stalks to global sections, one identity of wedges in the Hodge line, and the identification of the
stalk formula and the global sections used here with those of the sheaf of relative differentials. With the constructibility statement of EGA IV (9.7.7),
the statement implies the same bound for the stable Faltings heights of this section, built from
Néron models, and this implication is proved in Lean; the converse is not proved here.
""",
        src=r"""
É. Gaudron and G. Rémond, *Polarisations et isogénies*, Duke Math. J. 163 (2014), 2057–2108, §9,
p. 2101, with the setting on p. 2058 and the same bound on pp. 2098 and 2102, read in Duke's version of
record; the proof: É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*,
Comment. Math. Helv. 89 (2014), 343–403, Corollaire 8.4, p. 400, attributed there to Bost, with the
height of §2.3, p. 351, and the normalization and the weakening on p. 352. The manuscript cites the
Duke paper, §9, proof of Lemme 9.1, p. 2098. AI-read: three-lens adversarial readings of page images,
2026-11-27 and 2026-11-28 (docs/research/sga7-conrad-duke-readings-1128.md and
docs/research/item-m-adversarial-readings.md); no person has read these pages.
""",
    ),
    'gaudronRemondThm14GR1': dict(
        group='heights', slug='gaudron-remond-isogeny-bound',
        title='The isogeny theorem of Gaudron and Rémond',
        anchor='Gaudron-Remond isogeny bound',
        statement=r"""
The *isogeny statement* is the following assertion. Let $A$ and $B$ be abelian varieties over a number
field $K$ of degree $d$ that are isogenous over $K$, with $\dim A=g\geq1$, and let $h_F(A)$ be a
height of a semi-abelian model of $A$, built as for the [lower bound](bost-lower-bound.md). Then
there are isogenies $A\to B$ and $B\to A$ over $K$ of degree at most
$$\kappa=\Bigl((14g)^{64g^2}\,d\,\max\bigl(h_F(A),\log d,1\bigr)^2\Bigr)^{1024g^3}.$$
""",
        caveat=r"""
It is Theorem 1.4 of Gaudron and Rémond for isogenies over the base field, with their stable height
$h_F$ in Faltings' original normalization, which they take from §2.3 of their paper in
*Commentarii*; the printed couple of isogenies is split into two isogenies, each of degree at most
$\kappa$. It was read in Duke's typeset version of record, as posted on the first author's page
(its first-page footer gives the volume, issue and DOI, and its pages 2057–2108 match the journal's
record), so the reading is against the journal text. Three steps of the height that the reading took
as arguments, the commutativity of the model, the passage from stalks to global sections and one
identity of wedges in the Hodge line, are now proved in Lean, and so is the
identification of the stalk formula and the global sections used here with those of the sheaf of
relative differentials. The published rating still waits on the lead's confirmation. With the
constructibility statement of EGA IV (9.7.7), the statement implies the
same theorem for the stable Faltings heights of this section, built from Néron models, and this
implication is proved in Lean; the converse is not proved here.
""",
        src=r"""
É. Gaudron and G. Rémond, *Polarisations et isogénies*, Duke Math. J. 163 (2014), 2057–2108,
Théorème 1.4, p. 2060, with $\kappa$ and $g\ge1$ on p. 2058 and isogenies and their degree on
p. 2062. AI-read: a three-lens adversarial reading of page images of Duke's version of record, posted
on the first author's page, 2026-11-27 (docs/research/item-m-adversarial-readings.md,
docs/research/duke163-version-of-record.md); no person has read these pages.
""",
    ),
    'vonKanelLemma41Print': dict(
        group='heights', slug='javanpeykar-bound',
        title="Von Känel's bound for the heights of modular Jacobians",
        anchor='von Kanel bound',
        statement=r"""
The *von Känel statement* is the following assertion. Let $N\ge1$ be an integer, $E_j$ a fixed
Weierstrass model over $\mathbb Q(j)$ of the elliptic curve with $j$-invariant $j$, $x$ its
$x$-coordinate and $P$ a point of order $N$ of $E_j$ over an algebraic closure of $\mathbb Q(j)$. A
*model of $X_1(N)$* over $\mathbb Q$ is a proper smooth geometrically connected integral curve over
$\mathbb Q$ whose function field is isomorphic to $\mathbb Q(j)(x(P))$; a *model of $X_0(N)$* is
the same with $\mathbb Q(j)$ and the coefficients of $\prod_{0<k<N,\,kP\ne0}(T-x(kP))$ in place of
$\mathbb Q(j)(x(P))$; and a *model of $X(N)$* over a number field $K$ is such a curve over $K$ whose
function field is isomorphic to $\mathbb Q(j)(x(E_j[N]))$. Let $J$ be a Jacobian, with its
Abel–Jacobi map at a rational point, of such a model, and $h$ a stable Faltings height of $J$, in
the sense of the [introduction](README.md), with semistable reduction read on the fibres over an
algebraic closure of the residue fields. Then $h\le7\cdot10^7(N\log N)^6$ for a model of $X_0(N)$,
$h\le17\cdot10^3N^{12}$ for a model of $X_1(N)$, and $h\le17\cdot10^3N^{18}$ for a model of
$X(N)$, where $\log$ is the natural logarithm.
""",
        caveat=r"""
It is Lemma 4.1 of von Känel's paper, all three bounds, with the stable height $h_F$ of its §2.1,
built from the Néron model over a field where the abelian variety has semistable reduction, with
the metric $(i/2)^g\int\alpha\wedge\overline\alpha$ and $h_F(0)=0$. The paper takes the curves over
$\overline{\mathbb Q}$ and $J(\Gamma)=\operatorname{Pic}^0(X(\Gamma))$, and notes that the stable
height makes $h_F(\operatorname{Pic}^0(X))$ well defined; the statement takes models over
$\mathbb Q$, or over a number field for $X(N)$, characterized by their function fields, with the
Albanese form of the Jacobian, which restricts when it applies and does not strengthen it. Von
Känel proves the lemma from Javanpeykar's Theorem 1.1.1, the bound for curves with a Belyi map that
this statement replaces, and the index and genus formulas of Diamond and Shurman, through his
(4.2). His proof does not check that Javanpeykar's height has the normalization of §2.1, and the
step for $J_0(N)$ cites his earlier paper without the arithmetic, so the strictest count does not
count the statement as published. Javanpeykar's theorem thus implies the statement mathematically,
which is not proved here; the statement covers only the three modular families and does not imply
Javanpeykar's. The proof reads only the bound for models of $X_1(N)$: with the existence of Néron
models, Faltings' invariance of the height of a semistable Néron model under extension of the base
field and the semistable reduction theorem, it gives the bound $13\cdot10^6N^{12}$ for the stable
Faltings height of a Jacobian of positive dimension that the proof uses, and that step is proved
here.
""",
        src=r"""
R. von Känel, *The effective Shafarevich conjecture for abelian varieties of
$\mathrm{GL}_2$-type*, Forum Math. Sigma 9 (2021), e39, Lemma 4.1, p. 8, with the stable Faltings
height of §2.1, p. 5, the curves, (4.1) and (4.2) on p. 8, and the proof on p. 9; read in the
publisher's version of record (DOI 10.1017/fms.2021.29, CC BY 4.0). The proof rests on
A. Javanpeykar, *Polynomial bounds for Arakelov invariants of Belyi curves*, Algebra Number Theory 8
(2014), Theorem 1.1.1, p. 90, the manuscript's citation, and on F. Diamond and J. Shurman, *A First
Course in Modular Forms*, GTM 228, §3.9. AI-read: a three-lens adversarial reading of page images of
the version of record, 2026-11-28 (docs/research/vonkanel-lemma41-readings-1128.md); no person has
read these pages.
""",
    ),
    'pazukiCor13Upper': dict(
        group='heights', slug='pazuki-bound',
        title="Pazuki's comparison of the theta height with the Faltings height",
        anchor='Pazuki bound',
        statement=r"""
The *Pazuki statement* is the following assertion. Let $A$ be an abelian surface over a number field
$K$ and $h$ a stable Faltings height of $A$: the height of a Néron model $\mathcal N$ of $A_L$ over
$\mathcal O_L$, for some number field $L\supseteq K$, such that at every maximal ideal of
$\mathcal O_L$ the identity component of the fibre of $\mathcal N$ over an algebraic closure of the
residue field is an extension of an abelian variety by a torus. The height of $\mathcal N$ is the
Arakelov degree of its line of invariant differentials of top degree, with the metric
$\|\eta\|_\tau^2=(i/2)^2\int_{A_\tau(\mathbb C)}\eta\wedge\overline\eta$ at each embedding
$\tau:L\to\mathbb C$, divided by $[L:\mathbb Q]$. Let $\sigma:K\to\mathbb C$ be an embedding and
$\Lambda$ the kernel of a uniformization $\Phi:\mathbb C^2\to A_\sigma(\mathbb C)$: a surjective
homomorphism under which the preimage of the complex points of each Zariski open subset $U$ of $A$
is open and each regular function on $U$ is holomorphic along $\Phi$. Let $\Omega\in\mathfrak H_2$,
a symmetric complex $2\times2$ matrix with positive definite imaginary part, be a period matrix of
$\Lambda$: some $\mathbb C$-linear automorphism of $\mathbb C^2$ maps $\Lambda$ onto
$\Omega\mathbb Z^2+\mathbb Z^2$. For the sixteen characteristics $m=(\alpha,\beta)$ with
$\alpha,\beta\in\{0,\frac12\}^2$, let
$\theta_m(0,\Omega)=\sum_{n\in\mathbb Z^2}\exp\bigl(\pi i\,(n+\alpha)^{T}\Omega(n+\alpha)+2\pi i\,(n+\alpha)^{T}\beta\bigr)$.
Let $z=(z_m)$ have coordinates in a number field $F$ with an embedding $F\to\mathbb C$ that sends
$z_m$ to $c\,\theta_m(0,\Omega)$ for all $m$, for some $c\ne0$, and let $h_2(z)$ be its absolute
logarithmic height, with the $L^2$ norm at the archimedean places and the maximum norm at the finite
ones. Put $a=\max(1,h_2(z))$ and $b=\max(1,h+\log\pi)$. Then
$$a-\tfrac b2\le C_2\log\bigl(\min(a,b)+2\bigr),\qquad C_2=1000\cdot2^4(\log2^4)^5.$$
""",
        caveat=r"""
It is the upper half of the printed corollary. Reaching it from the print takes reading an analytic
principal polarization of $\mathbb C^2/\Lambda$ as an algebraic one (Appell–Humbert and Lefschetz with
GAGA, and the equality of the Néron–Severi groups of $A$ over $\overline{\mathbb Q}$ and over
$\mathbb C$), and showing that the uniformization is biholomorphic. If the level-$2$ theta coordinates
in Pazuki's paper are the second-order ones, this statement is about $\log4$ stronger than the print,
and whether the argument tolerates the weaker constant has not been checked.
""",
        src=r"""
F. Pazuki, *Theta height and Faltings height*, Bull. SMF 140 (2012), Corollary 1.3(2), upper half,
read by the locator audit. The level-$2$ coordinates are a risk (project note height-split, §8).
""",
    ),
    'bergerSurveyF': dict(
        group='p-adic-hodge', slug='berger-de-rham-potentially-semistable',
        title="Berger's theorem: de Rham representations are potentially semistable",
        anchor='Berger monodromy theorem',
        statement=r"""
The *Berger statement* is the following assertion. Let $E$ be a finite extension of $\mathbb Q_p$ inside $\overline{\mathbb Q}_p$ and $\rho:G_{\mathbb Q_p}\to\mathrm{GL}_n(E)$ a continuous representation, and let $V=E^n$, viewed as a representation of $G_{\mathbb Q_p}$ over $\mathbb Q_p$ of dimension $d=\dim_{\mathbb Q_p}V$. If $V$ is de Rham, that is, $\dim_{\mathbb Q_p}(B_{\rm dR}\otimes_{\mathbb Q_p}V)^{G_{\mathbb Q_p}}=d$, then $V$ is potentially semistable: there is a finite extension $K$ of $\mathbb Q_p$ inside $\overline{\mathbb Q}_p$ with $\dim_{B_{\rm st}^{G_K}}(B_{\rm st}\otimes_{\mathbb Q_p}V)^{G_K}=d$. Here $B_{\rm st}$ is the $\mathbb Q_p$-subalgebra of $B_{\rm dR}$ generated by $A_{\rm cris}$, $1/t$ and $\log[\tilde p]$: $A_{\rm cris}$ is the set of sums $\sum_{m\ge0}a_m\omega^m/m!$ in $B_{\rm dR}^+$ with $a_m\in A_{\rm inf}=W(\mathcal O_{\mathbb C_p}^\flat)$ tending to $0$ $p$-adically, where $\omega$ generates the kernel of $\theta:A_{\rm inf}\to\mathcal O_{\mathbb C_p}$; $t=\log[\varepsilon]$, where $\varepsilon=(1,\zeta_p,\zeta_{p^2},\dots)\in\mathcal O_{\mathbb C_p}^\flat$ is a compatible system of primitive $p$-power roots of unity; and $\log[\tilde p]=-\sum_{m\ge1}(1-[\tilde p]/p)^m/m$ for $\tilde p=(p,p^{1/p},\dots)$, Fontaine's $\log[\tilde p]$ with $\log_p(p)=0$. The assertion is made for every such $\omega$ and $\varepsilon$.
""",
        caveat=r"""
It is Théorème 0.7 of Berger's Inventiones paper (Théorème 0.6 in the arXiv version), at the base field $\mathbb Q_p$ for representations of the form $E^n$, with potential semistability in Fontaine's sense: the representation becomes $B_{\rm st}$-admissible over a finite extension, admissibility meaning the equality of dimensions, with $B_{\rm st}$ taken as its image in $B_{\rm dR}$, as Fontaine describes it. Berger works over his own variant of $B_{\rm st}$ and states that it has the same $D_{\rm st}$ as Fontaine's; reaching Fontaine's ring from his is a step of the reading, not a theorem proved here. Its de Rham condition is the one above because $B_{\rm dR}^{G_{\mathbb Q_p}}=\mathbb Q_p$, which is proved here. Colmez prints the conclusion in the stronger form of a basis (Théorème 0.1 of his 2008 paper); that form implies this statement, which is proved here, and the converse is proved here from two properties of $B_{\rm st}$ that make it $G_K$-regular, for every finite extension $K$ of $\mathbb Q_p$ in $\overline{\mathbb Q}_p$: the $G_K$-invariants of its field of fractions lie in $B_{\rm st}$, and a nonzero element $b$ of $B_{\rm st}$ with $\sigma(b)\in\mathbb Q_pb$ for every $\sigma\in G_K$ is a unit of $B_{\rm st}$. Both are in Fontaine's account of $B_{\rm st}$ (the locator is unverified); neither is proved here.
""",
        src=r"""
L. Berger, *Représentations $p$-adiques et équations différentielles*, Invent. Math. 148 (2002), 219–284, the manuscript's citation: Théorème 0.7, p. 6, proved as Corollaire 5.22, p. 52, read in the author's post-referee copy (dated May 2002). Two refereed papers cite it as Théorème 0.7 of the journal paper (Diamond–Flach–Guo, Ann. Sci. ÉNS 37 (2004), p. 669; Ohkubo, Algebra Number Theory 7 (2013), p. 1978); in arXiv math/0102179v3 it is Théorème 0.6 = Théorème 5.19, pp. 6 and 56. The journal pages were not compared. Potential semistability in the sense of J.-M. Fontaine, *Représentations $p$-adiques semi-stables*, Astérisque 223 (1994), Exp. III: potential $B_{\rm st}$-admissibility, 5.6.1, p. 166; admissibility by dimension, 1.8.5, pp. 134–135; $B_{\rm st}$ inside $B_{\rm dR}$ as in J.-M. Fontaine, *Le corps des périodes $p$-adiques*, Astérisque 223 (1994), Exp. II, 4.2.4–4.2.5, p. 86. The basis form: P. Colmez, Astérisque 319 (2008), 117–186, Théorème 0.1, p. 118 (a corroborating record, not this row's source). AI-read: a three-lens adversarial reading of page images of the author copy, 2026-11-27 (docs/research/berger-thm07-readings-1129.md); no person has read these pages.
""",
    ),
    'panThm104F': dict(
        group='p-adic-hodge', slug='pan-fontaine-mazur',
        title="Pan's Fontaine–Mazur theorem",
        anchor='Pan Theorem 1.0.4',
        statement=r"""
The *Fontaine–Mazur statement* is the following assertion. Let $p\ge5$ be a prime, $\iota_p:\overline{\mathbb Q}_p\to\mathbb C$ an isomorphism of fields, and $\rho:G_{\mathbb Q}\to\mathrm{GL}_2(\overline{\mathbb Q}_p)$ a continuous representation that is irreducible over $\overline{\mathbb Q}_p$, unramified outside finitely many primes and odd ($\det\rho(c)=-1$ for every complex conjugation $c$), and whose restriction to $G_{\mathbb Q_p}$ is potentially semistable in the sense of Fontaine and Hodge–Tate with two distinct Hodge–Tate weights. Then $\rho$ comes from a cuspidal eigenform up to twist: there are a nonzero cusp form $g$ of some weight on some $\Gamma_1(N)$, on which the diamond operators act through a character, that is an eigenvector of every Hecke operator $T_n$ with $n$ prime to $N$, with eigenvalues $\lambda_n(g)$; a continuous representation $\rho_g:G_{\mathbb Q}\to\mathrm{GL}_2(\overline{\mathbb Q}_p)$ attached to $g$ through $\iota_p$, in the sense that for all but finitely many primes $q\nmid N$ it is unramified at $q$ and every geometric Frobenius at $q$ has trace $\iota_p^{-1}(\lambda_q(g))$; a continuous character $\psi:G_{\mathbb Q}\to\overline{\mathbb Q}_p^\times$; and a matrix $P\in\mathrm{GL}_2(\overline{\mathbb Q}_p)$ with $\rho=\psi\cdot P\rho_gP^{-1}$. Each of the two local conditions is asked on some model $V=E^2$ of $\rho|_{G_{\mathbb Q_p}}$ over a finite extension $E$ of $\mathbb Q_p$ inside $\overline{\mathbb Q}_p$. *Hodge–Tate with two distinct weights* means that $\dim_E(V\otimes_{\mathbb Q_p}\mathbb C_p(w))^{G_{\mathbb Q_p}}$ is $1$ for two distinct integers $w$ and $0$ for every other $w$, where $\mathbb C_p(w)$ is $\mathbb C_p$ with $\sigma$ acting as $\chi_p(\sigma)^w\sigma$ for the cyclotomic character $\chi_p$, so that $\chi_p$ has Hodge–Tate weight $-1$. *Potentially semistable* means that for some finite extension $K$ of $\mathbb Q_p$ inside $\overline{\mathbb Q}_p$, $\dim_{B_{\rm st}^{G_K}}(B_{\rm st}\otimes_{\mathbb Q_p}V)^{G_K}=\dim_{\mathbb Q_p}V$, where $B_{\rm st}=B_{\rm cris}[\log[\tilde p]]$ is Fontaine's ring inside $B_{\rm dR}$, with $B_{\rm cris}=A_{\rm cris}[1/t]$ and $\log_p(p)=0$.
""",
        caveat=r"""
It is Theorem 1.0.4 of Pan, whose hypotheses are those of his Conjecture 1.0.1, taken for $p\ge5$; the print covers every odd $p$, with a further residual condition at $p=3$. A three-lens AI reading checked every clause against the arXiv version that the manuscript cites, with Pan's conventions: geometric Frobenius, Hodge–Tate weight $-1$ for the cyclotomic character, and a fixed $\iota_p$; the journal text has not been read. Potential semistability is Fontaine's notion: the representation becomes $B_{\rm st}$-admissible over a finite extension, admissibility meaning the equality of dimensions, with $B_{\rm st}$ taken as its image in $B_{\rm dR}$, as Fontaine describes it; that it does not depend on the model of $\rho$ is proved here, and so is the same for the Hodge–Tate condition. The conclusion asks only for the traces at almost every prime, which is weaker than the printed modularity. Pan obtains Theorem 1.0.4 by combining his results with work of Skinner–Wiles, Kisin and Hu–Tan.
""",
        src=r"""
L. Pan, *The Fontaine–Mazur conjecture in the residually reducible case*, J. Amer. Math. Soc. 35 (2022), 1031–1169, Theorem 1.0.4, read in arXiv:1901.07166v2, the version the manuscript cites: Conjecture 1.0.1, p. 2; Theorem 1.0.4, p. 5; conventions (geometric Frobenius, Hodge–Tate weight $-1$ for the cyclotomic character), pp. 6–7. The journal text and its numbering are unread. Potential semistability in the sense of J.-M. Fontaine, *Représentations $p$-adiques semi-stables*, Astérisque 223 (1994), Exp. III: potential $B_{\rm st}$-admissibility, 5.6.1, p. 166; admissibility by dimension, 1.8.5, pp. 134–135, under the regularity that 5.1.2(ii), p. 155, supplies for $B_{\rm st}$; $B_{\rm st}$ inside $B_{\rm dR}$ as in J.-M. Fontaine, *Le corps des périodes $p$-adiques*, Astérisque 223 (1994), Exp. II, 4.2.4–4.2.5, p. 86. AI-read: a three-lens adversarial reading of page images, 2026-11-26 (docs/research/pb-adversarial-readings.md).
""",
    ),
    'milneThm71Projective': dict(
        group='abelian-varieties', slug='abelian-varieties-are-projective',
        title="Every abelian variety is projective",
        anchor='Milne 1986 Thm 7.1',
        statement=r"""
For every field $K$ and every abelian variety $A$ over $K$ there are $N$ and a closed immersion $A\to\mathbb P^N_K$ over $K$.
""",
        caveat=r"""
It is Milne's Theorem 7.1 in his survey in *Arithmetic Geometry*. Milne calls a variety projective when it has a very ample linear system (citing Hartshorne II 7.8.2), which gives the closed immersion. His proof treats an algebraically closed field first and then descends to any field. Here $\mathbb P^N_K$ is the base change of $\mathbb P^N_{\mathbb Z}$ (EGA II (4.1.1), (4.1.3)). Taking the closure of $A$ in $\mathbb P^N$ over the integers of a finite extension of $\mathbb Q_p$ gives a proper model of $A$, which Colmez's theorem below assumes. The page and wording of the 1986 printing were not checked; the author's retyped edition was read.
""",
        src=r"""
J. S. Milne, *Abelian varieties*, in G. Cornell, J. H. Silverman (eds.), *Arithmetic Geometry* (Storrs 1984), Springer (1986), 103–150, §7, Theorem 7.1 (author's retyped edition, p. 10); A. Grothendieck, EGA II, Publ. Math. IHÉS 8 (1961), (4.1.1) and (4.1.3), pp. 71–72.
""",
    ),
    'colmez1992DeRhamAbVarModel': dict(
        group='p-adic-hodge', slug='colmez-periods-on-a-proper-model',
        title="Colmez's p-adic periods of an abelian variety, on a proper model",
        anchor='Colmez 1992 Thm 5.2',
        statement=r"""
For every prime $p$, every finite extension $F$ of $\mathbb Q_p$, every abelian variety $A$ over $F$ and every proper model $\mathcal X$ of $A$ over $\mathcal O_F$, there is a family of $\mathbb Z_p$-linear maps from the Tate module of $\mathcal X(\mathcal O_{\mathbb C_p})$ to $B_{\mathrm{dR}}$, with values in $B^+_{\mathrm{dR}}$, compatible with the action of $\mathrm{Gal}(\bar F/F)$, whose extension of scalars to $B_{\mathrm{dR}}$ has no common kernel.
""",
        caveat=r"""
It is Colmez's Théorème 5.2 (i)–(ii), in his own setting: a proper model of the abelian variety over the integers, points with coordinates in $\mathcal O_{\mathbb C_p}$, and $B^+_{\mathrm{dR}}$ built from $W(R)[1/p]$ as on p. 632. The de Rham cohomology is kept only as an index set; linearity in it, the filtration clause and the Riemann relation (iii) are dropped. The model is not required to be flat: replacing it by the closure of its generic fibre changes neither its points nor the statement. Given a proper model for every abelian variety, which Milne's theorem above supplies, it is equivalent to the row it replaces.
""",
        src=r"""
P. Colmez, *Périodes p-adiques des variétés abéliennes*, Math. Ann. 292 (1992), 629–644, Théorème 5.2 (i)–(ii), p. 639 (setting p. 638; $B^+_{\mathrm{dR}}$ p. 632; proof pp. 639–641).
""",
    ),
    'fontaine1982HTAbVar': dict(
        group='p-adic-hodge', slug='fontaine-hodge-tate-abelian',
        title='The Hodge–Tate theorem of Tate and Raynaud for abelian varieties',
        anchor='Fontaine Theorem 2',
        statement=r"""
The *Hodge–Tate statement* is the following assertion. Let $F$ be a finite extension of $\mathbb Q_p$, $\overline F$ an algebraic closure of $F$, $G_F=\operatorname{Gal}(\overline F/F)$, $A$ an abelian variety of dimension $g$ over $F$, and $V_pA=\mathbb Q_p\otimes_{\mathbb Z_p}T_pA$ with $T_pA=\varprojlim_nA(\overline F)[p^n]$, on which $G_F$ acts through its action on the points of $A$. Let $G_F$ act on $\mathbb C_p$ through the restriction map $G_F\to G_{\mathbb Q_p}$ along an embedding of $\overline{\mathbb Q}_p$ in $\overline F$, and let $F$ act on $\mathbb C_p$ through the same embedding. For $i=0,1$ let $W_i$ be the $F$-vector space of $\mathbb Q_p$-linear maps $\varphi:V_pA\to\mathbb C_p$ with $\varphi(\sigma v)=\chi_p(\sigma)^i\,\sigma\bigl(\varphi(v)\bigr)$ for all $\sigma\in G_F$ and $v\in V_pA$, that is, of the $G_F$-equivariant maps $V_pA\to\mathbb C_p(i)$. Then $\dim_FW_1=\dim_FW_0=g$.
""",
        caveat=r"""
It is Théorème 2 of Fontaine, which he credits to Tate and Raynaud and proves anew, for $K=F$ finite over $\mathbb Q_p$, in dimension form. Fontaine gives canonical $F$-linear bijections from $H^1(A,\mathcal O_A)$ onto $\operatorname{Hom}_{\mathbb Z_p[G_F]}(T_pA,\mathbb C_p)$ and from $H^0(A,\Omega^1_A)$ onto $\operatorname{Hom}_{\mathbb Z_p[G_F]}(T_pA,\mathbb C_p(1))$, and the equality of both dimensions with $g$ is printed in the proof on the same page; the statement keeps only the two dimensions. A $\mathbb Z_p$-linear map from $T_pA$ to $\mathbb C_p(i)$ extends uniquely to $V_pA$, and a generator of $\varprojlim_n\mu_{p^n}(\overline F)$ identifies Fontaine's $\mathbb C_p(1)$ with the twist used here. Fontaine allows any complete discretely valued field of characteristic $0$ with perfect residue field of characteristic $p$; the statement takes only finite extensions of $\mathbb Q_p$.
""",
        src=r"""
J.-M. Fontaine, *Formes différentielles et modules de Tate des variétés abéliennes sur les corps locaux*, Invent. Math. 65 (1982), 379–409, Théorème 2 and its proof, p. 388, with the standing hypotheses in 0.1, p. 379, §1.1, p. 381, and §3, p. 387, and $T_p(X)$ as in 3.1, p. 388. AI-read: a three-lens adversarial reading of page images, 2026-11-26 (docs/research/tate-prints-adversarial-readings.md); no person has read these pages. For this step the manuscript's lemma on de Rham comparison and finite descent (`diophantine_zq.tex`, lines 10939–10973) cites Scholze's Corollary 1.8 and Milne's Theorem 12.1(a), and it states the Hodge numbers $2,2$ of $H^1_{\rm dR}(A/F)$ and the weights $0,0,-1,-1$ of the Tate module without a citation (lines 10996–10997). With Colmez's Théorème 5.2 this statement replaces the two citations, and Lean derives from the pair the de Rham property and the Hodge filtration of the dual of $V_pA$ that those lines use (`DeRhamScholze.TatePrints.vpDual_of_colmezFontaine`).
""",
    ),
    'afConradThm514': dict(
        group='modular-galois', slug='shimura-af-frobenius',
        title="Frobenius on the Tate module of Shimura's abelian variety",
        anchor='Conrad 5.14 on Af',
        statement=r"""
The *Frobenius statement on $A_f$* is the following assertion. Let $f\in S_2(\Gamma_1(N))$ be a newform with character $\chi$, $N\ge2$; let $X$, $P_0$ and $J$ be as in the [introduction](README.md), $T_p$ ($p$ prime) and $\langle d\rangle$ ($d\in(\mathbb Z/N)^\times$) Hecke operators on $J$ in the sense there, and $I_f$ the set of endomorphisms $h(T_p,\langle d\rangle)$ of $J$, for $h$ a polynomial with integer coefficients in noncommuting variables, one for each prime $p$ and each $d$, such that $h(a_p(f),\chi(d))=0$; a homomorphism $\phi$ from $J$ *kills $I_fJ$* when $\phi\circ u=0$ for every $u\in I_f$. Let $A$ be an abelian variety over $\mathbb Q$ with a surjective homomorphism $\pi:J\to A$ that kills $I_fJ$ and through which every homomorphism from $J$ to an abelian variety killing $I_fJ$ factors uniquely, and let $\theta:K_f\to\operatorname{End}^0(A)$ be a ring homomorphism such that, for every prime $p$, $\theta(a_p(f))$ is an endomorphism $e$ of $A$ with $\pi\circ T_p=e\circ\pi$, and, for every $d$, $\chi(d)$ lies in $K_f$ and $\theta(\chi(d))$ is an endomorphism $e$ of $A$ with $\pi\circ\langle d\rangle=e\circ\pi$. Suppose that $K_f$ is a number field, and let $\ell$ be a prime and $V_\ell(A)$ the rational Tate module of $A$, a module over $\mathbb Q_\ell\otimes_{\mathbb Q}K_f$ through $\theta$. Then $V_\ell(A)$ is free of rank $2$ over $\mathbb Q_\ell\otimes_{\mathbb Q}K_f$, and for every prime $p\nmid N\ell$, $\chi(p)$ lies in $K_f$ and every arithmetic Frobenius at $p$ acts on $V_\ell(A)$ with characteristic polynomial $X^2-(1\otimes a_p(f))X+1\otimes p\,\chi(p)$ over $\mathbb Q_\ell\otimes_{\mathbb Q}K_f$.
""",
        caveat=r"""
It is Theorem 5.14 (Shimura) of Conrad's appendix to Ribet and Stein's lectures, without its first clause $\dim A_f=[K_f:\mathbb Q]$, asked of every $(A,\pi,\theta)$ with these properties of $A_f$. That $K_f$ is a number field is an input, which Conrad asserts, and his standing $N\ge5$ is no restriction, since $S_2(\Gamma_1(N))=0$ for $N<5$. Through the decomposition of $\mathbb Q_\ell\otimes_{\mathbb Q}K_f$ over the places of $K_f$ above $\ell$ and Mumford's theorem on torsion points, both proved here, the statement is equivalent to the form at each place $\lambda$ that the proof uses. That $(A,\pi)$ is unique up to unique isomorphism, and $\theta$ determined by it, is proved here; that the operators given in the sense of the introduction are Conrad's $(T_p)_*$ and $\langle d\rangle_*$ was checked by the readers on lattices, not proved here. Conrad omits the proofs of several compatibilities (his Theorem 5.1, and verifications he refers to his [18, Ch. 3]). The theorem was read in the authors' revised version of 2010 and checked against their version of April 2003, which agree; its number in the 2001 print is confirmed only by these two versions.
""",
        src=r"""
B. Conrad, *The Shimura construction in weight 2*, appendix to K. A. Ribet and W. A. Stein, *Lectures on Serre's conjectures*, in *Arithmetic Algebraic Geometry* (Park City, UT, 1999), IAS/Park City Math. Ser. 9, Amer. Math. Soc. (2001), 143–232, Theorem 5.14, with Definitions 5.6 and 5.13 and the standing $N\ge5$ (p. 63 of the appendix), read in the authors' revised version (2010), p. 73. AI-read: a three-lens adversarial reading, 2026-11-28 (docs/research/sga7-conrad-duke-readings-1128.md); no person has read these pages. The manuscript cites F. Diamond and J. Shurman, *A First Course in Modular Forms*, GTM 228, Theorem 9.6.5, p. 404, which states the polynomial for $k=2$ without proof (read by a human reader, Deicyde/diophantine-z-q#14 comment 7121091136).
""",
    ),
    'carayolThmAFrob': dict(
        group='modular-galois', slug='carayol-conductor',
        title="Carayol's theorem on the conductor",
        anchor='Carayol conductor',
        statement=r"""
The *Carayol statement* is the following assertion. Let $f$ be a newform of weight $2$, level $N$ and character $\psi$, whose coefficient field $K_f$ is a number field, and $\lambda$ a place of $K_f$ above a prime $\ell$. Then there is a continuous representation $\rho:G_{\mathbb Q}\to\mathrm{GL}_2(K_{f,\lambda})$ on $V=K_{f,\lambda}^2$ that is irreducible over $K_{f,\lambda}$; at every prime $p\nmid N\ell$ it is unramified, and every arithmetic Frobenius at $p$ has trace $a_p(f)$ and determinant $p\,\psi(p)$, so characteristic polynomial $X^2-a_p(f)X+p\,\psi(p)$; and at every prime $p\ne\ell$ the conductor exponent of its restriction to a decomposition group, $\operatorname{codim}V^{I_p}+\int_0^\infty\operatorname{codim}V^{G_p^u}\,du$ in the upper numbering, equals $v_p(N)$.
""",
        caveat=r"""
Darmon, Diamond and Taylor print the package as Theorem 3.1 (a)–(d) of their survey of Fermat's
Last Theorem, with absolute irreducibility; an AI reading found every clause printed there, the
conductor as clause (d). The Frobenius clause is in the normalization that the manuscript reads off
Carayol's theorem, and oddness is proved here from the determinant. Carayol's own statement,
compatibility with the local Langlands correspondence, has no Lean form; his §0.8 states the
conductor only for newforms with rational coefficients on $\Gamma_0(N)$.
""",
        src=r"""
H. Darmon, F. Diamond and R. Taylor, *Fermat's Last Theorem*, Current Developments in Mathematics 1995 (1997), Theorem 3.1 (a)–(d), pp. 85–86, and the conductor in §2, p. 54 (read in Darmon's copy); H. Carayol, Ann. Sci. ÉNS (4) 19 (1986), 409–468, Théorème (A), pp. 409–411, the manuscript's citation, with §0.8, p. 411 (read in the numdam copy); W. Casselman, Math. Ann. 201 (1973), Theorem 1; K. Ribet, LNM 601 (1977), Theorem 2.3. The numbers of Casselman's and Ribet's theorems are unverified.
""",
    ),
    'dsThm966Printed': dict(
        group='modular-galois', slug='deligne-serre',
        title='The Deligne–Serre theorem',
        anchor='Deligne-Serre',
        statement=r"""
The *Deligne–Serre statement* is the following assertion. Let $N\ge1$, let $\varepsilon$ be a Dirichlet character modulo $N$ with $\varepsilon(-1)=-1$, and let $f$ be a nonzero cusp form of weight $1$ on $\Gamma_1(N)$ on which every diamond operator $\langle d\rangle$ acts by $\varepsilon(d)$ and which is an eigenvector of every Hecke operator $T_n$ with $n$ prime to $N$, with eigenvalue $\lambda_n$. Then there is a continuous representation $\rho:G_{\mathbb Q}\to\mathrm{GL}_2(\mathbb C)$ with finite image, unramified at every prime $p\nmid N$, such that every arithmetic Frobenius at such a prime $p$ has trace $\lambda_p$ and determinant $\varepsilon(p)$.
""",
        caveat=r"""
It is Theorem 4.1 of Deligne and Serre with their hypotheses: a nonzero form of type $(1,\varepsilon)$ with $\varepsilon(-1)=-1$ that is an eigenvector of the Hecke operators away from the level, with no normalization of its coefficients; the statement takes the cusp forms among their modular forms. The condition $\varepsilon(-1)=-1$, which every nonzero form of weight $1$ and character $\varepsilon$ satisfies, is kept as in the print. The project's earlier form, for normalized eigenforms with trace $a_p(f)$, is proved here from this one. Only AI agents have read it against the paper, which is not in the manuscript's bibliography.
""",
        src=r"""
P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. ÉNS (4) 7 (1974), Théorème 4.1 with display (4.1.1), pp. 513–514 (AI-read). The form for normalized eigenforms is F. Diamond and J. Shurman, GTM 228 (2005), Theorem 9.6.6 (numbering unverified).
""",
    ),
    'modularHTCoeff': dict(
        group='modular-galois', slug='kato-hodge-tate-weights',
        title='Hodge–Tate weights of the representation of a newform',
        anchor='Kato Hodge-Tate weights',
        statement=r"""
The *Hodge–Tate weight statement* is the following assertion. Let $\ell$ be a prime, $\iota_{\mathbb C}:\overline{\mathbb Q}\to\mathbb C$ and $\iota_\ell:\overline{\mathbb Q}\to\overline{\mathbb Q}_\ell$ embeddings, and $f$ a newform of weight $k\ge2$ and level $N$; $\ell$ may divide $N$. Then there are a finite extension $E$ of $\mathbb Q_\ell$ inside $\overline{\mathbb Q}_\ell$ and a continuous representation $\rho:G_{\mathbb Q}\to\mathrm{GL}_2(E)$, unramified at every prime $p\nmid N\ell$, for which one of the following holds, where $V=E^2$ with $\rho$ restricted to $G_{\mathbb Q_\ell}$, and $\mathbb C_\ell(w)$ is $\mathbb C_\ell$ with $\sigma$ acting as $\chi_\ell(\sigma)^w\sigma$ for the cyclotomic character $\chi_\ell$: every arithmetic Frobenius at every prime $p\nmid N\ell$ has trace $\iota_\ell\iota_{\mathbb C}^{-1}(a_p(f))$, and $\dim_E(V\otimes_{\mathbb Q_\ell}\mathbb C_\ell(-w))^{G_{\mathbb Q_\ell}}$ is $1$ for $w\in\{0,k-1\}$ and $0$ for every other integer $w$, that is, the Hodge–Tate weights are $0$ and $k-1$ in the convention in which the cyclotomic character has weight $+1$; or every geometric Frobenius at every such prime has trace $\iota_\ell\iota_{\mathbb C}^{-1}(a_p(f))$, and the same holds with $\mathbb C_\ell(w)$ in place of $\mathbb C_\ell(-w)$, that is, the Hodge–Tate weights are $0$ and $k-1$ in the convention in which the cyclotomic character has weight $-1$.
""",
        caveat=r"""
The two alternatives are the two normalizations in which the literature states the theorem. The representation is Deligne's and its Hodge–Tate weights are due to Faltings, Saito and Kato; Kato constructs it over the completion of the coefficient field, at every level. Gee's survey states the existence of the representations attached to regular algebraic cuspidal automorphic representations as a fact, with geometric Frobenius and the cyclotomic character of weight $-1$; reaching the statement from it takes the passage from a newform to its automorphic representation and from de Rham to Hodge–Tate, and a matching of coefficients and embeddings. The statement asks for the traces only. The project's earlier form, over $\overline{\mathbb Q}_\ell$, is proved here from this one. A review of this statement is pending, and no print of the existence form for newforms has been read.
""",
        src=r"""
P. Deligne, Sém. Bourbaki 355 (1969); G. Faltings, Math. Ann. 278 (1987); T. Saito, Invent. Math. 129 (1997); K. Kato, Astérisque 295 (2004), §§9.2–9.4, (9.2.2), pp. 187–188 (read by the locator audit) and §11.3; T. Gee, *Modularity lifting theorems*, Essent. Number Theory 1 (2022), read in arXiv:2202.05818v2: Fact 4.20 in §4.19, p. 28, with the conventions on pp. 2–3 (AI-read); R. Taylor, *Galois representations*, Ann. Fac. Sci. Toulouse Math. (6) 13 (2004). Kato's §11.3, Taylor and the journal numbering of Gee are unverified.
""",
    ),
}
