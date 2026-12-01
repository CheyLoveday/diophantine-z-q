# Adversarial AI readings: `modularHTCoeff` (2026-11-28)

**Result.** The row is not a direct instance of any refereed print that contains its proof, and it cannot be made one
by splitting it into printed leaves. It is a consequence (GLUE) of two printed theorems about one object that Mathlib
cannot define. The Hodge–Tate clause, at every level and every weight `≥ 2`, is Faltings, Math. Ann. 278 (1987),
Theorem 7. The Frobenius-trace clause is Deligne's congruence relation (Sém. Bourbaki 355, Théorème 4.9), which
Scholl, Invent. Math. 100 (1990), Theorem 1.2.4(i), prints and proves for each newform, but only in weight `≥ 3`.
Faltings's theorem prints no Frobenius trace: it names its representation only as "the associated
Galois-representation ... (compare [D])". The two theorems meet only through the `f`-part of the étale cohomology of
modular curves with coefficients. Kato, Astérisque 295 (2004) prints every clause for its `V_{F_λ}(f)`, but it
recalls the trace clause and the Hodge–Tate decomposition with citations and proves only the de Rham filtration. The
surveys that print the whole existence form (Taylor 2004, Theorem 3.6; Gee 2022, Fact 4.20) give no proof, so they are
reports under the 2026-11-27 ruling. The row stays GLUE, and the count does not change.

No person has read these pages. The maintainer ruled on 2026-11-26 that, with no human reader available, an
adversarial AI reading stands in for the human reading. The evidence stays AI-READ.

## 1. Method

Three independent AI readings, each from page images of the scans (two of them have no text layer, and the numdam OCR
layers are garbled), with verbatim quotes and printed page numbers. The three readers ran on three different model
families. Two readers hit an image limit. The first fidelity reader could not open six scan pages, and a second
fidelity reader of the same model family read them. The red-team reader had two transcription helpers, each with the
same hashed packet, transcribe nine pages (Faltings pp. 133, 144–147, Scholl pp. 420, 430, Deligne, Taylor); its
packet also showed it the Lean statement before the sources, so its reading was not fully cold. Every quote below was
checked by hand on the page images; quotes from the prose of Kato, Deligne and Taylor were also checked mechanically
against the numdam text layer, and every Lean name against the named file.

The readers used "MISMATCH" in two senses. The fidelity and skeptic readers used it for a citation that leaves a
clause of the Lean unprinted; the red team used it only for a false clause. No reader found a false clause.

| Lens | Task |
| --- | --- |
| Fidelity | Unfold the Lean statement into atomic clauses and map each clause to the printed text: MATCH, MATCH AFTER A STATED IDENTIFICATION, DIRECT INSTANCE, MISSING FROM PRINT, MISMATCH, STRONGER or WEAKER THAN THE PRINT. |
| Skeptic | Try to break the match: standing hypotheses, conventions (Frobenius, Hodge–Tate sign, Tate twists), whether each Lean definition means the printed notion, quantifiers, every level, weight 2, and what each print proves rather than recalls. |
| Red team | Read the sources cold before the Lean, state what each asserts and proves, then list every difference with the Lean and try to build a split into printed leaves. |

Sources (legal open copies; SHA-256 of the files read):

| Source | Access | SHA-256 |
| --- | --- | --- |
| G. Faltings, *Hodge-Tate structures and modular forms*, Math. Ann. 278 (1987), 133–149 | GDZ, PPN235181684_0278, LOG_0024 (scan) | `104e477581001563e14d7dd193d13085f705b6aebba89f70e98e3ec399581769` |
| A. J. Scholl, *Motives for modular forms*, Invent. Math. 100 (1990), 419–430 | GDZ, PPN356556735_0100, LOG_0023 (scan) | `aede90adbfad5cf1fe00f20af01169a20308ef854ec2e391adce47845aca6068` |
| K. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*, Astérisque 295 (2004), 117–290 | numdam AST_2004__295__117_0 (scan) | `3c6e14b11fa60262db8aff782ce3cf4d83e9100c0be83621a7e4ce502cec605d` |
| P. Deligne, *Formes modulaires et représentations l-adiques*, Sém. Bourbaki 355 (1969), Lect. Notes in Math. 179 (1971), 139–172 | numdam SB_1968-1969__11__139_0 | `19509c19b0cb056f4a5eba83a48a99f54bb6df0c7a96ab7f4018b0765e1ed98c` |
| R. Taylor, *Galois representations*, Ann. Fac. Sci. Toulouse Math. (6) 13 (2004), 73–119 (a survey) | numdam AFST_2004_6_13_1_73_0 | `5404f8d7e0969d0b4d0280bef5fa72d5d428835993284534a8de1046f1e95de6` |

Not available: T. Saito, *Modular forms and p-adic Hodge theory*, Invent. Math. 129 (1997), 607–620. Volume 129 is
not on GDZ and the author's page links only the publisher; no lawful open copy was found, so it was not read.

## 2. What the route uses

The row reaches the proof through `modularHTPrinted_of_coeff`, `eigenformHTNew_of_printed` and `eigenformHT_of_kato`
(the transport by Chebotarev and Brauer–Nesbitt, duals and semisimplification are Lean theorems). `EigenformHT` is
applied once, in `G0Galois.g12Weight_of`: at `ℓ = 5`, to the semisimple representation attached to the eigenform that
Pan's theorem returns, whose level is not controlled (`5 ∣ N` is possible). The trace clause is consumed at every
`p ∤ N·5` (through `AttachedTo`), and the Hodge–Tate clause in either convention. Only weights `k ≥ 3` matter: at
`k = 2` the conclusion of `G12Weight` holds with `n = 0` (an earlier branch report, ht-bypass, built the `ℓ = 5`,
`k ≥ 3` form and the consumers over it; it is not on main). So the route needs every level and weights `≥ 3` at
`ℓ = 5`, with a trace clause and a Hodge–Tate clause for one and the same representation.

## 3. The readings

| Reading | Fidelity | Skeptic | Red team |
| --- | --- | --- | --- |
| Faltings, Theorem 7 alone | MISMATCH as a citation of the row: no trace or unramified clause is printed for `U` | MISMATCH: trace and unramified clauses absent; on the `(k + 1)`-twisted `U` arithmetic Frobenius has trace `ε(p)^{-1} a_p` | CONSEQUENCE: no unramified or trace clause; weights printed with the sign of the dual of Deligne's representation; two "it is known" steps |
| Faltings, Theorem 7 with Scholl, Theorem 1.2.4(i) | CONSEQUENCE for weights `≥ 3` (the identification of the two realizations and the Frobenius normalization are inferred); MISMATCH at weight 2 | MISMATCH (weight 2 excluded by Scholl); CONSEQUENCE if the row is narrowed to `k ≥ 3` | CONSEQUENCE: the two prints land in different disjuncts and need an identification no print states; Scholl stops at weight `≥ 3` |
| Kato 2004 alone | CONSEQUENCE; not a proof-containing leaf (the Frobenius formula is recalled) | CONSEQUENCE; fails the proof-in-source rule | CONSEQUENCE: one object in the geometric disjunct, but the Hodge–Tate and trace facts are recalled with citations |

The clauses, as the readers mapped them:

* **Hodge–Tate clause.** Faltings, Theorem 7, p. 149: "Suppose f ∈ S_{k+2}(Γ_0(N), ε) is an eigenform of weight
  k + 2 ≧ 2 and nebentypus ε. Consider the associated Galois-representation ϱ_f of Gal(Q̄/Q) on U = L², L a finite
  extension of Q_p (compare [D]). For any embedding L ↪ Q̄_p, we obtain a Gal(Q̄_p/Q_p)-invariant decomposition
  U ⊗_L Q̄_p ≅ Q̂̄_p ⊕ Q̂̄_p(k + 1)." With `k_Lean = k + 2` this is the cyclotomic-weight `+1` half of the Lean's first
  disjunct (multiplicities `dim_E (V ⊗ C_ℓ(−w))^G` equal to one at `w = 0` and `w = k_Lean − 1`), after splitting the
  `ℚ_ℓ`-tensor product along the embeddings of `L` (a reading step, not printed). Every level: p. 144, "Choose a prime
  p" and "We assume that V is big enough so that X(N) has stable reduction over V" — no condition `p ∤ N`; p. 149,
  "(Strictly speaking, we have shown this after a finite extension of K, but it is known that this suffices.)".
  Weight 2 is included (`k + 2 ≧ 2`). The proof is Theorem 6 (pp. 146–147) with §4 e) (pp. 148–149).
* **Twist normalization.** Faltings, p. 144: "V_k = S^k(R^1φ_*Z_p)(k + 1) is a locally constant étale sheaf on
  Y ⊗_V K̄." So Faltings's `U` is a piece of the parabolic cohomology twisted by `(k + 1)`, not Deligne's cohomological
  representation. For a newform with nebentypus, the arithmetic Frobenius of that twist has trace `ε(p)^{-1} a_p`
  rather than `a_p`; the Lean's first disjunct needs `U` identified with the dual of the cohomological representation
  of `f` (equivalently the twist for the conjugate form), and that identification is inferred, not printed. p. 148
  also fixes the action on `W = Q_p(ε)` by "(a b; c d) ↦ ε(a)", which is the inverse of the more common `ε(d)`.
* **Trace and unramified clauses.** Not printed in Faltings (MISSING FROM PRINT in all readings). Scholl,
  Theorem 1.2.4(i), p. 421: "If p ∤ nl, and λ is a prime of L dividing l, then the λ-adic realisation H_λ(M(f)) of
  M(f) is unramified at p, and the characteristic polynomial of a geometric Frobenius at p is the Hecke polynomial
  T_p(X) = X² − a_pX + χ(p)p^{w−1}." Every level ("If n < 3 then we replace n by nd for some d ≧ 3", p. 429), but
  1.0.0, p. 419: "Consider integers n ≧ 3, k ≧ 1. (We do not treat here the case k = 0, which corresponds to cusp forms
  of weight 2; ...)". Proved in 4.2.2, p. 429, from Deligne's congruence relation ("we can then use the congruence
  relation ([4] 4.9)"). This is the geometric-Frobenius half of the Lean's second disjunct; its Hodge–Tate half needs
  Faltings's `U` identified with Scholl's `H_λ(M(f))` twisted by `(w − 1)`, again inferred.
* **Kato 2004.** 8.3, pp. 181–182, defines `V_{F_λ}(f)` (free of rank 2 over `O_λ` after a lattice); 9.4, p. 188:
  "Then by (9.2.2), V_{F_λ}(f) is a de Rham representation of Gal(Q̄_p/Q_p)" with filtration jumps at `0` and
  `k − 1`, every level, proved in §11 from Tsuji's comparison ((11.3.3)–(11.3.4), pp. 204–205; 11.10). But
  (13.13.1), p. 233, "V_{F_λ}(f) ⊗_{F_λ} C_p ≃ C_p ⊕ C_p(1 − k) [Fa1]", is cited to Faltings, and the Frobenius clause
  is recalled: p. 240, "14.10. We review some basic properties of the Galois representation V_{F_λ}(f). The following
  are known (see [Ca, Sa1, Sa2]):" with "(14.10.3) For any prime number ℓ which is not divided by λ,
  det_{F_λ}(1 − Fr_ℓ^{-1}u ; H^0(Q_ℓ^{ur}, V_{F_λ}(f))) = 1 − a_ℓu + ε(ℓ)ℓ^{k−1}u². Here Fr_ℓ is the arithmetic
  Frobenius of ℓ." Kato's statements land in the Lean's second disjunct (geometric Frobenius, `C_p(1 − k)`), but the
  trace clause is not proved in the source.
* **Surveys.** Taylor 2004, Theorem 3.6, p. 101 ("[Kot], [Cl2], [HT]"), prints the existence form for `GL_n` with
  `n ≤ 2` allowed (de Rham, `HT(R_{l,ι}|G_{Q_l}) = H`, local–global compatibility away from `l`); its only proof is a
  sketch of the deduction from Harris–Taylor for `n > 2` ("As theorem 3.6 is not explicitly in the literature we
  indicate how it can be deduced from theorem VII.1.9 of [HT]"). Gee 2022, Fact 4.20, was read earlier (arXiv v2) as a
  Fact without proof. Both are reports.

Printed slips the readers found: Faltings's Theorem 7 prints the left side as `U ⊗_L Q̄_p` and the right side over
the completion `Q̂̄_p` (Theorem 6, p. 146, tensors with the completion); Scholl's 4.2.2 says "to deduce 1.4.2 (i)" for
Theorem 1.2.4(i); Kato's reference list titles Faltings's paper "Hodge-Tate decompositions and modular forms" (p. 287).

## 4. Why no split leaves every row LEAF

A Hodge–Tate statement is about one representation. In Lean the only handle on "the representation attached to `f`"
is its Frobenius traces (Chebotarev and Brauer–Nesbitt pin it down among semisimple representations, and the tree
proves that transport). So any leaf that carries the Hodge–Tate clause must also carry a trace clause, for the same
witness. No print that contains its proof states both: Faltings proves the Hodge–Tate clause and prints no trace;
Scholl and Deligne prove the trace clause and print no Hodge–Tate weights at bad primes; Kato prints both but proves
neither. A split into a trace leaf (Scholl) and a Hodge–Tate leaf (Faltings) would need a third statement identifying
the two witnesses, which is a statement about étale cohomology of modular curves with coefficients and their Hecke
action. Mathlib cannot state it today, so it can be neither a printed leaf nor Lean glue. Two existential witnesses
cannot be joined without it.

## 5. What would change the rating

* **A ruling on stated identifications.** If a theorem stated for "the associated Galois-representation (compare
  [D])" may be read with [D]'s printed characterization, the row is Faltings's Theorem 7 with Scholl's
  Theorem 1.2.4(i), a direct instance after stated identifications (the twist of p. 144, the conjugate form or dual
  for the nebentypus, the splitting of the `ℚ_ℓ`-tensor product) for weights `≥ 3`; weight 2 then needs Deligne 355
  (Lect. Notes in Math. 179, to be ruled published; Théorème 4.9, p. 167, is on the whole parabolic cohomology, and
  the per-newform statement is not printed there) or a row narrowed to `k ≥ 3`. Lean glue for that reading: the
  Tate-twist shift of `PrintHTMult` and the dual and conjugate-form step, a few hundred lines over the tree's
  `PrintHTSpace`, `HTDual` and `NewformDict`; narrowing the row to `ℓ = 5`, `k ≥ 3` would also re-thread the consumers
  (ht-bypass's `afterG7_of3Weak`), count-neutral.
* **Otherwise** the row needs the étale realization itself in Lean, at Mathlib scale.

## 6. Corrections to the row's current text

* Faltings 1987 is not limited to `ℓ ∤ N`: its models are semistable over a large enough `V` (p. 144) and Theorem 7
  has no condition on `p` and `N`. The tree's docstrings (`ModularHTCoeff`, `ModularHTPrinted`, I4-L2) say "`ℓ ∤ N`"
  or "UNVERIFIED there".
* Kato's §11.3 is verified: (11.3.3)–(11.3.4), pp. 204–205, give the filtration jumps `0` and `k − 1` for the
  parabolic cohomology of `X(N)` from Tsuji's comparison; the per-newform statement is 9.4, p. 188.
* Taylor 2004's locator is Theorem 3.6, p. 101 (with the definition of `HT(R)` on p. 79).
* Scholl 1990 does not reach weight 2, and its crystalline statement (ii) needs `p ∤ n` and `p ≥ w`.

## 7. What the readings do not establish

* **Copies.** The Faltings and Scholl pages are GDZ scans of the printed journals, and the Kato, Deligne and Taylor
  pages are numdam scans. Whether such scans count as the copy of record is for the maintainer to rule. The verdict
  does not depend on it: the missing trace clause is missing from the printed page, whatever the copy.
* **Saito 1997** was not read. Kato cites it, with Carayol, for the properties in 14.10. A refereed theorem there that
  states both the trace and the Hodge–Tate clauses for one representation, with proof, would change the verdict.
* **The proofs.** No reader checked Faltings's proof (pp. 134–148) or Scholl's argument beyond 4.2.0–4.2.2.

## 8. Effect on the board

None: the row stays GLUE (strict and strictest), with its flag recording the reading. The strict count does not change.

## 9. Scout note (2026-11-29): Diamond, Flach and Guo

Diamond, Flach and Guo, Ann. Sci. École Norm. Sup. (4) 37 (2004), 663–727 (read in the publisher's PDF on numdam)
state both clauses for the motive M_f of a newform of weight k ≥ 2: the Hodge–Tate comparison with jumps 0 and k−1 is
proved for ℓ ∤ Nk! through Faltings (1989), Theorems 2.6, 5.3 and 6.2 (pp. 668–669, 675–676, 683); the comparison at
every λ rests on footnote 1, p. 684, citing the main theorem of Saito, Invent. Math. 129 (1997), which was not read
(no lawful copy); the Frobenius clause, (17)–(18), p. 684, is attributed to Deligne without a numbered result. The
route uses this row at ℓ = 5 for every level and every weight k ≥ 3, where ℓ ∤ Nk! covers only k ∈ {3, 4} with 5 ∤ N,
so this print does not supply the row (2026-11-29). Faltings–Jordan appeared in Israel J. Math. 90 (1995) and was not
read.

## 10. Addendum (2026-11-30): substitute search at the one-level standard

Faltings, Math. Ann. 278, Thm 7 (p. 149), gives the Hodge–Tate property only; its last step rests on two "it is known" claims (p. 149), and Lemma 1** is left to the reader (p. 136). Scholl, Invent. Math. 100, Thm 1.2.4 (p. 421), gives the trace clause but crystallinity only for p ∤ n and p ≥ w. No single print covers the row, and it stays GLUE.
