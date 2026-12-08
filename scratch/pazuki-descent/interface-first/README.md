# Pazuki global scalar descent

Research draft, integrated 8 December 2026. The Lean source covers the whole-overlap replacement through fpqc full faithfulness and recovery of the original field fibre. Compilation, kernel checking and axiom inspection are pending. The arithmetic consumer still needs the normalized doubling identity for its spread class and assembly of the finite number-field model.

- [Normalized descent theorem](../../../ZInQKernel/Contrib/OneProof/PazukiGlobalDescent/NormalizedDescent.lean) descends the chosen trivialization and gives its pullback equality.
- [Field-fibre recovery](../../../ZInQKernel/Contrib/OneProof/PazukiGlobalDescent.lean) uses the actual class at the chosen special point as the model. It recovers the given class along the original field map and transports symmetry from the spread.
- [Worker check file](CheckPazukiGlobalDescent.lean) contains a consuming example and axiom queries.

## Scratch argument

Let $k$ be the algebraic closure of the embedded number field in $\mathbb C$. Let $T=\operatorname{Spec}R$ be the integral affine parameter of the spread, $t_0:R\to k$ its chosen $k$-valued point and $X=A_k\times_k T$. Write $f=[2]\times 1_T$ and $H=\ker[2]$ over $k$. Take an invertible sheaf $N$ on $X$ with trivial $i_{t_0}^*N$ and a chosen isomorphism $f^*N\simeq f^*\mathcal O_X$. These are the two pullbacks used in the normalized descent theorem.

1. **The actual overlap.** Put $W=A_k\times_k(T\times_k H)$. The maps to $X$ take $(a,t,h)$ to $(a,t)$ and $(a+h,t)$. On any test scheme a pair with equal doubling images has the same parameter and a difference that factors uniquely through the scheme kernel. This gives the universal property of $X\times_{f,X,f}X$. The swap on $W$ is $(a,t,h)\mapsto(a+h,t,h)$ since $2h=0$ on the kernel scheme. The group identity holds on all test schemes, including nonreduced ones. [Stacks, principal homogeneous spaces](https://stacks.math.columbia.edu/tag/0498)

2. **One algebra of functions.** The projection $p:W\to T\times_k H$ is a base change of the proper geometrically integral $A_k\to\operatorname{Spec}k$. Its pullback identifies the global functions of $W$ with $B=R\otimes_k\Gamma(H,\mathcal O_H)$. Here $H$ is finite over $k$, hence affine with finite-dimensional coordinate ring. The affine chart respects both projections. At the map $H\to T\times_k H$ induced by $t_0$, the map on functions is $r\otimes b\mapsto t_0(r)b$. The diagram with $A_k\times_k H\to W$ identifies this with restriction on the whole overlap. [Stacks, universal pushforward of the structure sheaf](https://stacks.math.columbia.edu/tag/0E0L)

3. **The chosen isomorphism and its scalar.** Compare the two canonical descent data via the chosen isomorphism above $f$. The ratio on $W$ is a global scalar $c$, invertible by the cocycle identity. The product of its values along a pair and its reverse is one. Swap fixes $p$ and therefore fixes $c$, giving $c^2=1$. On the special fibre, $i_{t_0}^*N$ has a trivialization. It induces an isomorphism of the two canonical descent data there. The difference from the original comparison restricted to the special cover is an automorphism of an invertible sheaf on $A_k$, so it acts by a global unit. The global functions of $A_k$ are constants. Those constants pull back identically on both projections, so the specialized ratio is one. The Lean draft implements this comparison by transporting the scalar twist across the commuting square and cancelling the scalar of the induced isomorphism on the special cover.

4. **Rigidity over the actual algebra.** In $B$ put $e=(1-c)/2$. Then $e^2=e$ and $t_0(e)=0$ in the specialized algebra. For a $k$-basis of $\Gamma(H,\mathcal O_H)$, the extended basis gives the multiplication matrix $P$ of $e$ over $R$. Entrywise specialization is precisely the multiplication matrix of the specialized $e$, because it sends coefficients in the extended basis to coefficients in the original one. Now $P^2=P$ and $P(t_0)=0$. The determinant of $I-P$ specializes to one. Multiplying $(I-P)P=0$ by the adjugate gives $\det(I-P)P=0$. The determinant is nonzero and $R$ is a domain, so $P=0$. Multiplication by $e$ applied to $1$ gives $e=0$, and thus $c=1$. The matrix lemma also allows the zero-size matrix and works in every characteristic. Invertibility of two is used in forming the idempotent.

5. **Descent and the original field fibre.** The identity ratio pulls back along the unique lift from every test pair to $W$. The chosen isomorphism therefore defines an isomorphism of descent data. The finite étale surjective multiplication map supplies the single fpqc cover. Full faithfulness lifts the isomorphism and its inverse and gives back the chosen pullback isomorphism. For the Picard-class application, let $L_T$ be the spread, set $M=i_{t_0}^*L_T$, and write the normalized difference as $L_T\otimes(p_A^*M\otimes p_T^*P)^{-1}$ with $P$ a class on $T$. Its specialization at $t_0$ is trivial. Given its doubling identity, the preceding proof gives $L_T=p_A^*M\otimes p_T^*P$ in the Picard group. Pullback along the original $R\to\mathbb C$ kills the parameter factor and recovers the prescribed class from this same $M$. The code gives this equality for every field $F$ equipped with an actual map $R\to F$. [Stacks, fpqc descent for quasi-coherent sheaves](https://stacks.math.columbia.edu/tag/023T)

The domain, finite-free and invertibility guards have distinct roles. The idempotent $(0,1)$ in $\mathbb F_3\times\mathbb F_3$ survives globally and vanishes at the first projection. The finite $\mathbb Q[t]$-algebra $\mathbb Q[t]\times\mathbb Q[t]/(t-1)$ has a second summand killed at $t=0$ and gives the same failure without freeness. In characteristic two, $1+t\epsilon$ in $\mathbb F_2[t,\epsilon]/(\epsilon^2)$ is a nonidentity sign that specializes to one at $0$.

## Source correspondence

| Obligation | Lean draft | Pinned suppliers |
| --- | --- | --- |
| LP1–LP3 and finite free scalar rigidity | [ScalarRigidity.lean](../../../ZInQKernel/Contrib/OneProof/PazukiGlobalDescent/ScalarRigidity.lean) | RingHom.map_det, Matrix.adjugate_mul, Algebra.leftMulMatrix, Module.Basis.baseChange, Algebra.TensorProduct.map |
| LP4 and the fpqc cover | [DoublingOverlap.lean](../../../ZInQKernel/Contrib/OneProof/PazukiGlobalDescent/DoublingOverlap.lean) | Tangent.KerN, MulRigidity.diffKer, kernelIncl_doubling, AbVarBC.comp_natCast_hom, AbVarBC.mulIsogeny, PhiSurj.AVDesc.mul_props |
| LP5 and the specialization square | [OverlapFunctions.lean](../../../ZInQKernel/Contrib/OneProof/PazukiGlobalDescent/OverlapFunctions.lean) | PicDict.pushforwardUnitUniversal, bijective_appTop_of_isIso_pushforwardUnitMap, finite_globalSections_of_isFinite, pullbackSpecIso, naturality of ΓSpecIso |
| LP6 and LP7 | [Cocycle.lean](../../../ZInQKernel/Contrib/OneProof/PazukiGlobalDescent/Cocycle.lean), [NormalizedDescent.lean](../../../ZInQKernel/Contrib/OneProof/PazukiGlobalDescent/NormalizedDescent.lean) | DescentCocycle.ratioCocycle, appTop_c, pullFunctor_obj_twist, toDescentDataCompPullFunctorIso, bijective_toDescentData_map_of_mem_fpqcTopology |
| Same field fibre and same special class | [PazukiGlobalDescent.lean](../../../ZInQKernel/Contrib/OneProof/PazukiGlobalDescent.lean) | Pic.map_comp, Pic.mapHom, triviality of the Picard group of a field |

The integrated draft is based on the Pazuki research branch at DZQ 9994fe28937309b94d09f801a3ff56987ee852f6, with Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. The pilot used DZQ a948473df201b868b3fb8fcaaf491e3ab785ba84. [Integration review](REVIEW.md)

The archived endpoint PazukiInputs.SymmPrincipalDefinedOver at 7f58b0149966df60ccc1008cb9ef2de12df3c66e quantifies over the number field, its specified complex embedding and the given symmetric principal class. The new field-fibre lemma supplies a conditional class identity before that endpoint. PicLFT.picSpreadOut already gives finitely generated models of Picard classes. The integration still owes a spread preserving the specified complex class and symmetry, the relative doubling identity for the normalized difference, and the finite number-field model with ampleness, section rank and the prescribed embedding. The height argument has further inputs. [Pinned source for spreading](https://github.com/Deicyde/diophantine-z-q/blob/a948473df201b868b3fb8fcaaf491e3ab785ba84/ZInQKernel/Contrib/OneProof/PicLocFinType.lean#L441) · [Archived arithmetic endpoint](https://github.com/Deicyde/diophantine-z-q/blob/7f58b0149966df60ccc1008cb9ef2de12df3c66e/ZInQKernel/Contrib/OneProof/PazukiInputs.lean#L105)

## Local checks

- DZQ_interface_first_pilot.zip had 21 safe members and all 20 listed hashes matched. Its SHA-256 is ffc610eeee9ace28e937832b5ed2448ff60854ac1eddbd36ef5a18c7edcf1e8e.
- Its three Python replays matched the retained JSON after excluding timings. The matrix replay covered 397,442 eligible matrices with 354 idempotents and three zero-specialization cases, all zero. The independent reference convolution matched for its two fields.
- The new control exhausts 6,561 linear-or-constant polynomials for an algebra with a nonsplit factor over $\mathbb F_3$. It found eight square-one elements, with exactly one specializing to one at each of the three base points. A separate finite-group control gives zero swap changes for doubling and 12 for tripling. [Exact control](check_overlap_controls.py) · [Retained output](CONTROL-RESULTS.json)
- Static checks matched the direct DZQ imports to the receiving branch and checked the source paths and text. The mathematical correspondence review was a self-review. Lean and Lake were never invoked and no Modal inputs were uploaded.

## Prepared worker checks

The source lives at its intended module paths. The following commands are prepared for the odProof Modal worker, from the repository root after authorization. The manifest is relative to the repository root. [Candidate file identities](MANIFEST.sha256)

~~~sh
lake --offline --no-cache --fail-fast build +ZInQKernel.Contrib.OneProof.PazukiGlobalDescent
lake --offline --no-cache env lean scratch/pazuki-descent/interface-first/CheckPazukiGlobalDescent.lean
~~~
