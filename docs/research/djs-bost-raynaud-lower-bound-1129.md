# The lower bound h_F(A) ≥ −log(π√2)·dim A from de Jong–Shokrieh, Bost and Raynaud (reading of 2026-11-29)

This note records a printed proof chain for the lower bound on the stable Faltings height. The bound is the inline statement of Gaudron–Rémond, Duke Math. J. 163 (2014), p. 2101, attributed there to Bost, in the setting of p. 2058. The chain does not use the appendix proof of Gaudron–Rémond, Comment. Math. Helv. 89 (2014) ("GR1"), §8. All quotations are verbatim from page images of the copies listed in §6. Displayed formulas are transcribed.

## 1. Statement

Let A be an abelian variety of dimension g ≥ 1 over a number field (equivalently over Q̄). Let h_F(A) be its stable Faltings height in Faltings' original normalization. Then

  h_F(A) ≥ −κ₀ g,  κ₀ = log(π√2) = log π + ½ log 2 = 1.49130…

Since κ₀ < 3/2, this gives h_F(A) ≥ −(3/2) g. In the normalization with the factor (2π)^{−g} (Bost, GR1, Deligne), the same bound reads h(A) ≥ −(g/2) log(2π). This is the form of GR1 Corollaire 8.4, p. 400.

## 2. The printed inputs

**(a) de Jong–Shokrieh, Compositio Math. 158 (2022), 1–32.**
- Setting, p. 1: "Let (A, λ) be a principally polarized abelian variety of positive dimension over the field of algebraic numbers Q̄. Let Θ be an effective symmetric ample divisor on A that defines the principal polarization λ and put L = O_A(Θ)." Also: "Let k ⊂ Q̄ be a number field and assume that the pair (A, L) is defined over k."
- κ₀ and the archimedean terms, p. 2: "Write κ₀ = log(π√2) and let g = dim(A)." and "We have I(A_v, λ_v) > 0 by the Jensen inequality."
- The finite terms, p. 3: "It follows from the definition that I(A_v, λ_v) ⩾ 0 and equality is obtained if A has good reduction at v (we verify this in § 10.1)."
- §1.3, p. 4: "First, as h′_L(Θ) is non-negative, Theorem A immediately implies the following lower bound for the stable Faltings height of A." It continues: "Corollary. Assume that A has semistable reduction over the number field k and set g = dim(A). Then the lower bound

  h_F(A) ⩾ −κ₀ g + (2/[k : Q]) ( Σ_{v∈M(k)₀} I(A_v, λ_v) log Nv + Σ_{v∈M(k)∞} I(A_v, λ_v) )  (1.7)

  holds."
- Proof of Theorem A: Theorem A (p. 3) is proved in §15 (pp. 29–30). The proof starts from Theorem 13.1 (p. 26): "The following is a special case of Bost's formula from [Bos96b, Theorem 4.10(v)]", where [Bos96b] is Bost, *Intrinsic heights of stable varieties and abelian varieties*, Duke Math. J. 82 (1996), 21–70 (bibliography, p. 31).
- Normalization, (12.1) and Remark 12.1, p. 24: ‖α‖²_Fa = (√−1^{g²}/2^g) ∫_{A(C)} α ∧ ᾱ. "Our normalization is compatible with the original source [Fal83], and with [Aut06], but unfortunately not with [Bos96b], where the normalization factor is √−1^{g²}(2π)^{−g}."
- Height, (13.1)–(13.2), pp. 25–26: the height is the Arakelov degree of ω_{G/S} = e*Ω^g_{G/S}, where G is "the identity component of the Néron model of A over S = Spec O_k". The degree is deg M̄ = Σ_{v∈M(k)₀} ord_v(s) log Nv − Σ_{v∈M(k)∞} log‖s‖_v, normalized by [k : Q] h_F(A) = deg ω̄_{G/S}. On p. 26: "The stable Faltings height is independent of the choice of the number field k ⊂ Q̄."

**(b) Bost, Sém. Bourbaki exp. 795, Astérisque 237 (1996), 115–161.**
- 2.1.3, p. 118: "Il existe un corps de nombres K ⊂ Q̄ sur lequel A peut être défini et admet réduction semi-stable." Metric (2.4): ‖α‖²_σ = (i^{g²}/(2π)^g) ∫_{𝒜_σ(C)} α ∧ ᾱ. Then: "Le degré arakelovien normalisé du fibré en droites hermitien ω̄_{𝒜/S} := (ω_{𝒜/S}, ‖ ‖) est indépendant des choix de K et 𝒜 et définit la hauteur de Faltings (stable normalisée) de A", (2.5) h(A) := deg_n ω̄_{𝒜/S}.
- p. 119: "Enfin, si A et B sont deux variétés abéliennes sur Q̄, il vient: (2.7) h(A × B) = h(A) + h(B)."
- p. 155: "Comme pour toute variété abélienne A sur Q̄, la variété abélienne Z(A) := A⁴ × Â⁴ admet une polarisation principale et que, d'après (2.7) et l'invariance par dualité de la hauteur de Faltings (cf. [R2]), h(A) = ⅛ h(Z(A)), on en déduit une minoration effective en fonction de g de la hauteur de Faltings des variétés abéliennes quelconques de dimension g sur Q̄".
- Bibliography, p. 160: "[R2] M. RAYNAUD - Hauteurs et isogénies, in [Sz2], 199-234." [Sz2] is Astérisque 127 (1985).

**(c) Raynaud, Hauteurs et isogénies, Astérisque 127 (1985), 199–234.** On p. 207: "COROLLAIRE 2.1.3.- Supposons K global. Soient A_K une K-variété abélienne, A′_K la variété abélienne duale, A et A′ les modèles de Néron respectifs de A_K et A′_K sur l'anneau d'entiers O. Alors les faisceaux d'Arakélov ω²_A et ω²_A′ sont isomorphes ; en particulier deg(ω_A) = deg(ω_A′)." It is proved on the same page from Théorème 2.1.1, which is proved in the following sections.

**(d) The height of a semi-abelian model.**
- GR1 p. 351, §2.3, for a semi-abelian model 𝒜 over a field of semi-abelian reduction, with the metric (1/(2π)^g) ∫_{A_σ} |s ∧ s̄|: "Définition 2.1. La hauteur h(A) de A est le degré d'Arakelov normalisé de ω̄_{𝒜/𝒪_K}." Then: "Cette définition est indépendante des choix de K et de 𝒜."
- GR1 p. 352: "En particulier la définition originale h_F(A) de Faltings [Fa] ne fait pas apparaître le π dans la définition de la norme ci-dessus et donc on a h_F(A) = h(A) − (g/2) log π." It continues: "ainsi qu'aux propriétés h(A₁ × A₂) = h(A₁) + h(A₂) et h(Â) = h(A) (corollaire 2.1.3 de [Ra2])".
- Deligne, *Preuve des conjectures de Tate et de Shafarevitch (d'après G. Faltings)*, Sém. Bourbaki exp. 616, Astérisque 121–122 (1985), 25–41, p. 27, Remarque: "On dit que A est à réduction semi-stable si son modèle de Néron connexe A°_O (de fibres les composantes neutres du modèle de Néron) est semi-abélien. Il revient au même d'exiger que A soit la fibre générale d'un schéma semi-abélien sur Spec(O) ; ce dernier est unique."
- de Jong–Shokrieh p. 19, over a discrete valuation ring R: "As both 𝒜 and 𝒩 are semistable models of A over R, the natural map 𝒜 → 𝒩 given by the Néron mapping property is an open immersion."

## 3. The normalization bridge

At each complex embedding, Bost's (2.4) and de Jong–Shokrieh's (12.1) differ by the factor 2^g/(2π)^g = π^{−g}: ‖α‖²_Bost = π^{−g} ‖α‖²_Fa. So log‖α‖_Bost = log‖α‖_Fa − (g/2) log π. The Arakelov degree subtracts Σ_σ log‖s‖_σ over the [K : Q] complex embeddings. Dividing by [K : Q] therefore gives

  h_Bost(A) = h_F(A) + (g/2) log π.

This is the relation printed in GR1 p. 352. The shift is linear in the dimension. Hence (2.7) and duality invariance hold equally for h_F: Z(A) has dimension 8g, Â has dimension g, and the shifts cancel.

## 4. The combination

1. Let A have dimension g ≥ 1. By Zarhin's trick (Bost p. 155), Z(A) = A⁴ × Â⁴ admits a principal polarization λ_Z. Choose a number field k over which Z(A), λ_Z and a symmetric effective theta divisor defining λ_Z are defined, and over which Z(A) has semistable reduction. This is possible by Grothendieck's semistable reduction theorem (SGA 7 I, exp. IX). Bost p. 118 also states, without a reference, that such a field exists. The stable height does not change (de Jong–Shokrieh p. 26; Deligne p. 27).
2. All local terms in (1.7) are non-negative: they are positive at the archimedean places and at least 0 at the finite places, by pp. 2–3. Since log Nv > 0, (1.7) for (Z(A), λ_Z) gives h_F(Z(A)) ≥ −κ₀ · 8g.
3. By (2.7) and Raynaud's Corollaire 2.1.3, transferred to h_F by §3: h_F(Z(A)) = 4 h_F(A) + 4 h_F(Â) = 8 h_F(A). This is Bost's identity h(A) = ⅛ h(Z(A)) (p. 155) in Faltings' normalization.
4. Hence h_F(A) ≥ −κ₀ g. Finally κ₀ = log(π√2) < 3/2.

The height in the row being replaced is GR1's §2.3 height of a semi-abelian model over any field of semi-abelian reduction, converted to Faltings' normalization by p. 352. That height equals the height through the identity component of the Néron model used by de Jong–Shokrieh (13.2), for two reasons. First, the identity component of the Néron model is itself a semi-abelian model (Deligne p. 27; de Jong–Shokrieh pp. 6–7). Second, GR1 p. 351 and Bost p. 118 state that the height does not depend on the semi-abelian model. Deligne p. 27 states the stronger fact that the semi-abelian model is unique.

The arithmetic in steps 2–4 and the constant comparison are checked in Lean (`ZInQ.HeightModelM.djsBostLower`, with `ZInQ.BostGR9.half_log_two_pi_sq_lt`).

## 5. Readings

Three independent readings (fidelity, skeptic, red team) were made from the page images, with an independent check of every quotation.

All three classify the composite statement of §1 as a **consequence** of the printed inputs through the named steps of §§3–4. Each input has the following status in the copies read.

| input | print | status in the copies read |
|---|---|---|
| (1.7) for principally polarized A, semistable over k | de Jong–Shokrieh p. 4 | stated, and proved from Theorem A (§15, pp. 29–30); the key formula is cited precisely as [Bos96b, Theorem 4.10(v)] |
| signs of the local terms | de Jong–Shokrieh pp. 2–3 | archimedean: proved (Jensen); finite: from the definitions (1.5)–(1.6), with details in §10.1 |
| h′_L(Θ) ≥ 0 | de Jong–Shokrieh p. 1 | stated without a pinpoint reference |
| normalization (12.1), height (13.2), independence of k | de Jong–Shokrieh pp. 24–26 | definitions; independence of k stated |
| (2.7) h(A × B) = h(A) + h(B) | Bost p. 119; GR1 p. 352 | stated without proof |
| Z(A) = A⁴ × Â⁴ principally polarized (Zarhin) | Bost p. 155 | stated without proof or reference |
| h(Â) = h(A) | Raynaud p. 207 (cited as [R2] in Bost p. 155, and precisely in GR1 p. 352) | proved from Théorème 2.1.1 |
| semistable reduction after a finite extension | Bost p. 118 (no reference given); the standard source is Grothendieck, SGA 7 I, exp. IX | stated |
| height independent of the semi-abelian model; uniqueness of that model | GR1 p. 351; Bost p. 118; Deligne p. 27; de Jong–Shokrieh p. 19 | stated without proof |
| h_Bost = h_F + (g/2) log π | GR1 p. 352; derived in §3 from (2.4) and (12.1) | stated, and checked |

Not read: SGA 7 I, exp. IX, and Bosch–Lütkebohmert–Raynaud, Néron Models, §7.4; a source for Zarhin's trick; Bost, Duke Math. J. 82 (1996); the proofs in de Jong–Shokrieh §10 and §14 beyond the pages cited; Raynaud §1 and the proof of Théorème 2.1.1.

## 6. Copies
- de Jong–Shokrieh: the publisher's version (CC BY 4.0), Compositio Math. 158 (2022) 1–32, DOI 10.1112/S0010437X21007661, from the Leiden University repository (hdl 1887/3567267); sha256 6bb8ad979ca4b0bbe58975adc60c5f526cec6d1eef60b6c4627df47777f37db4. The §1.3 Corollary and the display number (1.7) are read in this version of record. Printed page = PDF page − 2.
- Bost, Sém. Bourbaki exp. 795: numdam SB_1994-1995__37__115_0; sha256 13d2911a3b4460552d2ba649609f626a0342beae85966929940ab7df205b0edb. Printed page = PDF page + 113.
- Raynaud, Astérisque 127: numdam AST_1985__127__199_0; sha256 10986bbc73e59df94774dd5f686e4472986e97dfabd709bb127a332834b9d1e7. Printed page = PDF page + 197.
- Deligne, Sém. Bourbaki exp. 616: numdam SB_1983-1984__26__25_0; sha256 b0865c63f3c65e768c388e5d575a1395ab401c0edaf45a49305679fb16c73a77. Printed page = PDF page + 23.
- GR1: the publisher's file (EMS Press); sha256 5afec329530089fd62d686f5e75331c91fc97fbf775ad6c4b275fc514459f31e. Printed page = PDF page + 342.
