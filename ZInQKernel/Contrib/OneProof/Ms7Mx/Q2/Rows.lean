import ZInQKernel.Contrib.OneProof.RC.KummerMaps.Iota
import ZInQKernel.Contrib.RC53Assist.CentralKummer.RationalKummer
import ZInQKernel.Contrib.CloudB3E2Norm.H20DictFields

/-!
# Q2′, part 6: the two named rows of the no-chain comparison (statement level)

Lemma 8.8 (M: tex 2724–2727, 3413–3438, 3455–3463, 3470–3499) for the no-chain slots at `t = 0`.
The stage maps `ιₛ` of the comparison send the compact Kummer complex of the twist `W = E^{(h)}`
over `K` (support `S`) to the fibre `t = 0` of the stage complex `C_∅` (support `S₀(s)`, the
coefficients `M_s = (T₂E ⊗ A_s)(χ_h Ψ_s)`, the Kummer conditions of the local twists at the places
above `2N`, the full conditions elsewhere). Two facts they use are recorded here as named rows.

* `dictAt` (definition): the level-`2^s` reading of the Tate module of the twist at a place `v`,
  through the tree's local identifications: `x ↦ 1 ⊗ j_E⁻¹(φ_q(j_W(x_s)))`, with `x_s` the level-`s`
  component (`projLev`), `j_W`, `j_E` the comparisons of global and local torsion along the fixed
  embedding `K̄ → K̄_v` (`compTorsEquiv`; for `S ⊆ S₀` both are restrictions of the one embedding
  `decompEmb K v`), `φ_q` the twist identification of `twistK` at the local square root
  `q = j(√h)` of `h` (`twistTors`, coordinates `(x, y) ↦ (q⁻²x, q⁻³y − (a₁q⁻²x + a₃)/2)`), and
  `t ↦ 1 ⊗ t` into `(ℤ/2^s ⊗ E[2^s])(χ_h)` (`oneTmul`, `CoefMod`). This is the formula of the
  stage's Kummer coefficient map `kummerIotaBase` at `t = 0`.
* **`TwistDictionaryRow`** (the B + C dictionary; now a theorem, **`twistDictionaryRow_proved`**):
  the readings `dictAt v` at the places `v ∈ P` (the consumer: `P` = the places above `2N`) agree,
  and are `G_{K,S₀}`-equivariant for the action of `G_{K,S₀}` on the Tate module through
  `G_{K,S₀} → G_{K,S}` and on `(ℤ/2^s ⊗ E[2^s])(χ_h)` by `g • (a ⊗ t) = χ_h(g)a ⊗ gt`. Proof:
  `inclS_dictPt` (every reading is the global twist identification `φ_{√h}` on `K̄`-points, since
  `embS K S v` and `embS K S₀ v` are restrictions of the one embedding `decompEmb K v`), then
  `dictAt_indep` (N1) and `dictPt_smul` (N2: `twistPt_smul` with `twistSign_inclS`,
  `g(√h) = χ_h(g)√h`). Textbook content: Silverman AEC X.2, X.5; Milne EC2 IV Ex 7.12, Prop 7.13.
* `dictAt_tateOfLocal` (PROVED): the Kummer compatibility at the level of the coefficient map —
  on the Tate-module element of a compatible local tower, `dictAt v` is the formula of the stage's
  `kummerIotaBase` at `t = 0` on its level-`s` term.
* **`KummerSupportRow`** (row; the E-row): for `K` totally complex and `S ⊆ S'` finite with no
  place of `S' − S` above `2`, the compact Kummer complexes of `W` for the supports `S` and `S'`
  have isomorphic cohomology. Content: at `v ∈ S' − S` the Tate module is unramified (it is
  defined over `K_S`) and `v ∤ 2`, so the Kummer condition and the unramified condition have the
  same image (Néron–Ogg–Shafarevich and the Weil bound give `V^{G_v} = 0`; Kummer image `= H¹_ur`),
  and the unramified support change is a quasi-isomorphism (Nekovář 7.8.8(ii), the row
  `NekovarProp788ii` for finite coefficients, with Nekovář's limit step, Lemma 4.1.2). It costs
  nothing when `S' = S`.

Fidelity notes on `NekovarProp788ii` (from a reader's record): F1 — the second map of
Nekovář 7.8.8(i) is misprinted; it reads `(res, −inf)`; F2 — `Spec K_v^h` in the excision
triangle; F3 — "[Mi, p. 214]" is a page of the first edition.

Kinds: definitions, PROVED, and one row (`KummerSupportRow`, a hypothesis of its consumers, not
posited here).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.Q2

open NumberField IsDedekindDomain WeierstrassCurve
open ZInQ.Manuscript.RC.SelmerComplex (GKS inflMap)
open ZInQ.Manuscript.RC.CoefModules (KS TorsS TorsAlg CoefMod quadChar intUnitsTo FullTorsion)
open ZInQ.Manuscript.RC.TwistDictionary (twistK)
open ZInQ.Manuscript.RC.KummerMaps (localTwist localTwist_eq_baseChange localSqrt_sq
  localSqrt_ne_zero compTorsEquiv oneTmul twistTors)
open ZInQ.Manuscript.RC.LambdaCoef (TateS projLev)
open ZInQ.Manuscript.RC53Assist.CentralKummer (compactKummerComplex tateOfLocal)

variable {K : Type} [Field K] [NumberField K]

/-- Transport of torsion along an equality of curves. Definition. -/
def torsCast {F : Type} [Field F] {B B' : WeierstrassCurve F} (e : B = B') (m : ℕ) :
    TorsAlg F B m ≃+ TorsAlg F B' m := by
  subst e
  exact AddEquiv.refl _

/-- The quadratic character `χ_h` of `K_{S₀} ∋ √h`, with values in `(ℤ/2^s)ˣ`. Definition. -/
abbrev chiZ {S₀ : Set (HeightOneSpectrum (𝓞 K))} (s : ℕ) (sh : KS K S₀) {h : K}
    (hsh : sh ^ 2 = algebraMap K (KS K S₀) h) (hsh0 : sh ≠ 0) : GKS K S₀ →* (ZMod (2 ^ s))ˣ :=
  (intUnitsTo (ZMod (2 ^ s))).comp (quadChar sh hsh hsh0)

/-- **The level-`2^s` reading of the Tate module of the twist at a place `v`**:
`x ↦ 1 ⊗ j_E⁻¹(φ_q(j_W(x_s)))` (the formula of `kummerIotaBase` at `t = 0`). Definition. -/
def dictAt (E : WeierstrassCurve K) [E.IsElliptic] (h : K) [(twistK E h).IsElliptic]
    {S S₀ : Set (HeightOneSpectrum (𝓞 K))}
    (hFullW : ∀ n : ℕ, FullTorsion K S (twistK E h) (2 ^ n)) (s : ℕ)
    (hFullE : FullTorsion K S₀ E (2 ^ s)) (sh : KS K S₀)
    (hsh : sh ^ 2 = algebraMap K (KS K S₀) h) (hsh0 : sh ≠ 0) (v : HeightOneSpectrum (𝓞 K)) :
    TateS K S (twistK E h) →+
      CoefMod (ZMod (2 ^ s)) (chiZ s sh hsh hsh0) (TorsS K S₀ E ((2 ^ s : ℕ) : ℤ)) :=
  (oneTmul (ZMod (2 ^ s)) (chiZ s sh hsh hsh0) (TorsS K S₀ E ((2 ^ s : ℕ) : ℤ))).comp
    ((compTorsEquiv E (2 ^ s) hFullE v).symm.toAddMonoidHom.comp
      ((twistTors (E.baseChange (v.adicCompletion K)) (algebraMap K (v.adicCompletion K) h)
          two_ne_zero (localSqrt_ne_zero sh hsh0 v) (localSqrt_sq sh hsh v)
          (2 ^ s)).toAddMonoidHom.comp
        ((torsCast (localTwist_eq_baseChange E h v).symm (2 ^ s)).toAddMonoidHom.comp
          ((compTorsEquiv (twistK E h) (2 ^ s) (hFullW s) v).toAddMonoidHom.comp (projLev s)))))

/-- **The twist dictionary at level `2^s`** (B + C; tex 2724–2727, 3413–3438, 3455–3463), proved
below as `twistDictionaryRow_proved`. The readings `dictAt v` at the places `v ∈ P` agree, and
they are `G_{K,S₀}`-equivariant, with `G_{K,S₀}` acting on the Tate module of `W = twistK E h`
through `inflMap : G_{K,S₀} → G_{K,S}` and on `(ℤ/2^s ⊗ E[2^s])(χ_h)` by
`g • (a ⊗ t) = χ_h(g)a ⊗ gt`. Definition. -/
def TwistDictionaryRow (E : WeierstrassCurve K) [E.IsElliptic] (h : K) [(twistK E h).IsElliptic]
    {S S₀ : Set (HeightOneSpectrum (𝓞 K))} (hS : S ⊆ S₀) (P : Set (HeightOneSpectrum (𝓞 K)))
    (hFullW : ∀ n : ℕ, FullTorsion K S (twistK E h) (2 ^ n)) (s : ℕ)
    (hFullE : FullTorsion K S₀ E (2 ^ s)) (sh : KS K S₀)
    (hsh : sh ^ 2 = algebraMap K (KS K S₀) h) (hsh0 : sh ≠ 0) : Prop :=
  (∀ v ∈ P, ∀ w ∈ P, dictAt E h hFullW s hFullE sh hsh hsh0 v =
      dictAt E h hFullW s hFullE sh hsh hsh0 w) ∧
    ∀ v ∈ P, ∀ (g : GKS K S₀) (x : TateS K S (twistK E h)),
      dictAt E h hFullW s hFullE sh hsh hsh0 v (inflMap K hS g • x) =
        g • dictAt E h hFullW s hFullE sh hsh hsh0 v x

/-- **ROW (E): the Kummer support change** (tex 3470–3499 with 3413–3438). For `K` totally complex
and `S ⊆ S'` with `S'` finite and no place of `S' − S` above `2`, the compact Kummer complexes of
`W` for the supports `S` and `S'` have isomorphic cohomology in every degree (the Tate module is
defined over `K_S`, hence unramified at `S' − S`, through `hFull`). It costs nothing when
`S' = S`. Rated LEAF under L+T for totally complex `K` (by a reader). -/
def KummerSupportRow (W : WeierstrassCurve K) [W.IsElliptic] [NumberField.IsTotallyComplex K]
    {S S' : Set (HeightOneSpectrum (𝓞 K))} (_hSS : S ⊆ S')
    (hFull : ∀ n : ℕ, FullTorsion K S W (2 ^ n)) (hFull' : ∀ n : ℕ, FullTorsion K S' W (2 ^ n)) :
    Prop :=
  S'.Finite → (∀ v ∈ S' \ S, ((2 : ℤ) : 𝓞 K) ∉ v.asIdeal) →
    ∀ n : ℤ, Nonempty ((compactKummerComplex S W hFull).homology n ≃ₗ[ℤ_[2]]
      (compactKummerComplex S' W hFull').homology n)

/-! ### The dictionary row is a theorem -/

section Proof

open ZInQ.Manuscript.RC.KummerMaps (decompEmb embS compPt compPt_some compTors compTorsEquiv_apply
  coe_compTors some_eq_some twistPt twistPt_some' twistPt_smul twistSign twistSign_spec
  coe_twistTors smul_oneTmul)
open ZInQ.Manuscript.RC.CoefModules (inclS galS ptEquiv PtAlg quadChar_spec coe_smul_torsS
  smul_ptEquiv)
open ZInQ.Contrib.CloudB3RC53.RankCounts (resAbs resAbs_apply_coe)
open ZInQ.Contrib.CloudB3E2.NormCochain (liftAbs resAbs_liftAbs inflMap_apply_of_resAbs)
open ZInQ.Manuscript.RC.LambdaCoef (projLev_smul)

/-- Transport along an equality of curves keeps the coordinates of a point. PROVED. -/
theorem torsCast_coe_some {F : Type} [Field F] {B B' : WeierstrassCurve F} (e : B = B') (m : ℕ)
    (t : TorsAlg F B m) {x y : AlgebraicClosure F}
    (hxy : (B.baseChange (AlgebraicClosure F)).toAffine.Nonsingular x y)
    (ht : (t : PtAlg F B) = ptEquiv F B (.some x y hxy)) :
    ∃ hxy' : (B'.baseChange (AlgebraicClosure F)).toAffine.Nonsingular x y,
      ((torsCast e m t : TorsAlg F B' m) : PtAlg F B') = ptEquiv F B' (.some x y hxy') := by
  subst e
  exact ⟨hxy, ht⟩

/-- Transport along an equality of curves keeps the zero point. PROVED. -/
theorem torsCast_coe_zero {F : Type} [Field F] {B B' : WeierstrassCurve F} (e : B = B') (m : ℕ)
    (t : TorsAlg F B m) (ht : (t : PtAlg F B) = 0) :
    ((torsCast e m t : TorsAlg F B' m) : PtAlg F B') = 0 := by
  subst e
  exact ht

variable {S S₀ : Set (HeightOneSpectrum (𝓞 K))}

omit [NumberField K] in
/-- `√h ∈ K_{S₀}`, read in `K̄`, squares to `h`. PROVED. -/
theorem inclS_sqrt_sq (sh : KS K S₀) {h : K} (hsh : sh ^ 2 = algebraMap K (KS K S₀) h) :
    inclS K S₀ sh ^ 2 = algebraMap K (AlgebraicClosure K) h := by
  rw [← map_pow, hsh, AlgHom.commutes]

omit [NumberField K] in
/-- `√h ∈ K_{S₀}`, read in `K̄`, is nonzero. PROVED. -/
theorem inclS_sqrt_ne_zero (sh : KS K S₀) (hsh0 : sh ≠ 0) : inclS K S₀ sh ≠ 0 :=
  (map_ne_zero (inclS K S₀).toRingHom).2 hsh0

/-- **The global quadratic character is the sign of the global twist**: for `σ ∈ G_K` lifting
`g ∈ G_{K,S₀}`, `twistSign (√h) σ = χ_h(g)`. PROVED. -/
theorem twistSign_inclS (sh : KS K S₀) {h : K} (hsh : sh ^ 2 = algebraMap K (KS K S₀) h)
    (hsh0 : sh ≠ 0) (g : GKS K S₀) (σ : Field.absoluteGaloisGroup K) (hσ : resAbs K S₀ σ = g) :
    twistSign (inclS K S₀ sh) σ = quadChar sh hsh hsh0 g := by
  have h1 := twistSign_spec h (inclS_sqrt_sq sh hsh) σ
  have h2 : σ.toAlgHom (inclS K S₀ sh) =
      ((quadChar sh hsh hsh0 g : ℤˣ) : ℤ) • inclS K S₀ sh := by
    have e1 : ((galS K S₀ g sh : KS K S₀) : AlgebraicClosure K) =
        σ.toAlgHom (sh : AlgebraicClosure K) := by
      rw [← hσ]
      exact resAbs_apply_coe K S₀ σ sh
    rw [quadChar_spec sh hsh hsh0 g] at e1
    rw [← map_zsmul (inclS K S₀)]
    exact e1.symm
  rw [h1] at h2
  have hq := inclS_sqrt_ne_zero sh hsh0
  have h3 : (((twistSign (inclS K S₀ sh) σ : ℤˣ) : ℤ) : AlgebraicClosure K) =
      (((quadChar sh hsh hsh0 g : ℤˣ) : ℤ) : AlgebraicClosure K) := by
    rw [zsmul_eq_mul, zsmul_eq_mul] at h2
    exact mul_right_cancel₀ hq h2
  exact Units.ext (Int.cast_injective h3)

variable (E : WeierstrassCurve K) [E.IsElliptic] (h : K) [(twistK E h).IsElliptic]
  (hFullW : ∀ n : ℕ, FullTorsion K S (twistK E h) (2 ^ n)) (s : ℕ)
  (hFullE : FullTorsion K S₀ E (2 ^ s)) (sh : KS K S₀)
  (hsh : sh ^ 2 = algebraMap K (KS K S₀) h) (hsh0 : sh ≠ 0)

/-- The point `j_E⁻¹(φ_q(j_W(x_s)))` of `E(K_{S₀})[2^s]` read by `dictAt v`. Definition. -/
def dictPt (v : HeightOneSpectrum (𝓞 K)) (x : TateS K S (twistK E h)) :
    TorsS K S₀ E ((2 ^ s : ℕ) : ℤ) :=
  (compTorsEquiv E (2 ^ s) hFullE v).symm
    (twistTors (E.baseChange (v.adicCompletion K)) (algebraMap K (v.adicCompletion K) h)
      two_ne_zero (localSqrt_ne_zero sh hsh0 v) (localSqrt_sq sh hsh v) (2 ^ s)
      (torsCast (localTwist_eq_baseChange E h v).symm (2 ^ s)
        (compTorsEquiv (twistK E h) (2 ^ s) (hFullW s) v (projLev s x))))

theorem dictAt_apply (v : HeightOneSpectrum (𝓞 K)) (x : TateS K S (twistK E h)) :
    dictAt E h hFullW s hFullE sh hsh hsh0 v x =
      oneTmul (ZMod (2 ^ s)) (chiZ s sh hsh hsh0) (TorsS K S₀ E ((2 ^ s : ℕ) : ℤ))
        (dictPt E h hFullW s hFullE sh hsh hsh0 v x) :=
  rfl

open scoped Classical in
/-- **The local reading is the global twist** (the reader's N1): `j_E⁻¹ ∘ φ_{q_v} ∘ j_W` is the
global twist identification `φ_{√h}` on `K̄`-points, for every place `v`. PROVED. -/
theorem inclS_dictPt (v : HeightOneSpectrum (𝓞 K)) (x : TateS K S (twistK E h)) :
    Affine.Point.map (W' := E) (inclS K S₀)
        ((dictPt E h hFullW s hFullE sh hsh hsh0 v x : TorsS K S₀ E ((2 ^ s : ℕ) : ℤ)) :
          (E.baseChange (KS K S₀)).toAffine.Point) =
      (ptEquiv K E).symm (twistPt E h two_ne_zero (inclS_sqrt_ne_zero sh hsh0)
        (inclS_sqrt_sq sh hsh) (ptEquiv K (twistK E h) (Affine.Point.map (W' := twistK E h)
          (inclS K S) ((projLev s x : TorsS K S (twistK E h) ((2 ^ s : ℕ) : ℤ)) :
            ((twistK E h).baseChange (KS K S)).toAffine.Point)))) := by
  apply Affine.Point.map_injective (W' := E) (decompEmb K v)
  rw [Affine.Point.map_map]
  change (compTors E (2 ^ s) v (dictPt E h hFullW s hFullE sh hsh hsh0 v x) :
    PtAlg (v.adicCompletion K) (E.baseChange (v.adicCompletion K))) = _
  rw [← compTorsEquiv_apply E (2 ^ s) hFullE v, dictPt, AddEquiv.apply_symm_apply, coe_twistTors]
  generalize hP : ((projLev s x : TorsS K S (twistK E h) ((2 ^ s : ℕ) : ℤ)) :
    ((twistK E h).baseChange (KS K S)).toAffine.Point) = P
  have hc : ((compTorsEquiv (twistK E h) (2 ^ s) (hFullW s) v (projLev s x) :
      TorsAlg (v.adicCompletion K) ((twistK E h).baseChange (v.adicCompletion K)) (2 ^ s)) :
        PtAlg (v.adicCompletion K) ((twistK E h).baseChange (v.adicCompletion K))) =
      compPt (twistK E h) v P := by
    rw [compTorsEquiv_apply, coe_compTors, hP]
  rcases P with _ | ⟨a, b, hab⟩
  · rw [torsCast_coe_zero _ _ _ (hc.trans (map_zero _))]
    rw [← Affine.Point.zero_def, map_zero, map_zero, map_zero, map_zero, map_zero, map_zero]
    rfl
  · rw [compPt_some] at hc
    obtain ⟨hab', hc'⟩ := torsCast_coe_some (localTwist_eq_baseChange E h v).symm (2 ^ s) _ _ hc
    rw [hc', twistPt_some', Affine.Point.map_some, twistPt_some']
    simp only [AddEquiv.symm_apply_apply]
    rw [Affine.Point.map_some]
    apply some_eq_some
    · simp only [map_mul, map_pow, map_inv₀]
      rfl
    · simp only [map_add, map_mul, map_pow, map_inv₀, map_div₀, map_neg, map_ofNat,
        AlgHom.commutes, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
        WeierstrassCurve.map_a₃, ← IsScalarTower.algebraMap_apply]
      rfl

/-- **N1: the readings at any two places agree.** PROVED. -/
theorem dictAt_indep (v w : HeightOneSpectrum (𝓞 K)) :
    dictAt E h hFullW s hFullE sh hsh hsh0 v = dictAt E h hFullW s hFullE sh hsh hsh0 w := by
  refine AddMonoidHom.ext fun x => ?_
  rw [dictAt_apply, dictAt_apply]
  congr 1
  apply Subtype.ext
  apply Affine.Point.map_injective (W' := E) (inclS K S₀)
  rw [inclS_dictPt, inclS_dictPt]

/-- On `K_S`-points read in `K̄`, `g ∈ G_{K,S₀}` acting through `G_{K,S₀} → G_{K,S}` is any lift
`σ ∈ G_K`. PROVED. -/
theorem map_inclS_infl (hS : S ⊆ S₀) (W : WeierstrassCurve K) (g : GKS K S₀)
    (σ : Field.absoluteGaloisGroup K) (hσ : resAbs K S₀ σ = g)
    (P : (W.baseChange (KS K S)).toAffine.Point) :
    Affine.Point.map (W' := W) (inclS K S)
        (Affine.Point.map (W' := W) (galS K S (inflMap K hS g)).toAlgHom P) =
      Affine.Point.map (W' := W) σ.toAlgHom (Affine.Point.map (W' := W) (inclS K S) P) := by
  have e : (inclS K S).comp (galS K S (inflMap K hS g)).toAlgHom =
      σ.toAlgHom.comp (inclS K S) :=
    AlgHom.ext fun a => inflMap_apply_of_resAbs hS g σ hσ a
  rw [Affine.Point.map_map, Affine.Point.map_map, e]

omit [NumberField K] in
/-- On `K_{S₀}`-points read in `K̄`, `g ∈ G_{K,S₀}` is any lift `σ ∈ G_K`. PROVED. -/
theorem map_inclS_gal (W : WeierstrassCurve K) (g : GKS K S₀) (σ : Field.absoluteGaloisGroup K)
    (hσ : resAbs K S₀ σ = g) (Q : (W.baseChange (KS K S₀)).toAffine.Point) :
    Affine.Point.map (W' := W) (inclS K S₀)
        (Affine.Point.map (W' := W) (galS K S₀ g).toAlgHom Q) =
      Affine.Point.map (W' := W) σ.toAlgHom (Affine.Point.map (W' := W) (inclS K S₀) Q) := by
  subst hσ
  have e : (inclS K S₀).comp (galS K S₀ (resAbs K S₀ σ)).toAlgHom =
      σ.toAlgHom.comp (inclS K S₀) :=
    AlgHom.ext fun a => resAbs_apply_coe K S₀ σ a
  rw [Affine.Point.map_map, Affine.Point.map_map, e]

open scoped Classical in
/-- **N2 on points: the reading is `χ_h`-semilinear** for `G_{K,S₀}` acting on the Tate module of
the twist through `G_{K,S₀} → G_{K,S}` (`φ_{−q} = −φ_q`, `g(√h) = χ_h(g)√h`). PROVED. -/
theorem dictPt_smul (hS : S ⊆ S₀) (v : HeightOneSpectrum (𝓞 K)) (g : GKS K S₀)
    (x : TateS K S (twistK E h)) :
    dictPt E h hFullW s hFullE sh hsh hsh0 v (inflMap K hS g • x) =
      ((quadChar sh hsh hsh0 g : ℤˣ) : ℤ) • (g • dictPt E h hFullW s hFullE sh hsh hsh0 v x) := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Field.absoluteGaloisGroup K, resAbs K S₀ σ = g :=
    ⟨liftAbs g, resAbs_liftAbs g⟩
  apply Subtype.ext
  apply Affine.Point.map_injective (W' := E) (inclS K S₀)
  rw [inclS_dictPt, projLev_smul, coe_smul_torsS, map_inclS_infl hS _ g σ hσ, ← smul_ptEquiv,
    twistPt_smul, twistSign_inclS sh hsh hsh0 g σ hσ, AddSubgroup.coe_zsmul, map_zsmul,
    coe_smul_torsS, map_zsmul, map_inclS_gal E g σ hσ, inclS_dictPt]
  rfl

/-- **The dictionary row is a theorem** (a proved row in place of the LEAF row): the readings
agree at all places, and they are `G_{K,S₀}`-equivariant. PROVED. -/
theorem twistDictionaryRow_proved (hS : S ⊆ S₀) (P : Set (HeightOneSpectrum (𝓞 K))) :
    TwistDictionaryRow E h hS P hFullW s hFullE sh hsh hsh0 := by
  refine ⟨fun v _ w _ => dictAt_indep E h hFullW s hFullE sh hsh hsh0 v w, fun v _ g x => ?_⟩
  rw [dictAt_apply, dictAt_apply, dictPt_smul E h hFullW s hFullE sh hsh hsh0 hS v g x, map_zsmul,
    smul_oneTmul (ZMod (2 ^ s)) (chiZ s sh hsh hsh0) _ g _ (quadChar sh hsh hsh0 g) rfl]

/-- **The Kummer compatibility at the level of the coefficient map**: on the Tate-module element
of a compatible tower `t` of `2`-power torsion points of `W` over `K̄_v` (`tateOfLocal`, the
reading of the local Kummer cocycles of `C_K`), `dictAt v` is `1 ⊗ j_E⁻¹(φ_q(t_s))` — the formula
of the stage's Kummer coefficient map `kummerIotaBase` at `t = 0` on `t_s`, read on the local
twist. PROVED. -/
theorem dictAt_tateOfLocal (v : HeightOneSpectrum (𝓞 K))
    (t : ∀ n : ℕ, TorsAlg (v.adicCompletion K)
      ((twistK E h).baseChange (v.adicCompletion K)) (2 ^ n))
    (ht : ∀ n : ℕ, 2 • (t (n + 1) : PtAlg (v.adicCompletion K)
      ((twistK E h).baseChange (v.adicCompletion K))) = (t n : PtAlg _ _)) :
    dictAt E h hFullW s hFullE sh hsh hsh0 v (tateOfLocal (twistK E h) hFullW v t ht) =
      oneTmul (ZMod (2 ^ s)) (chiZ s sh hsh hsh0) (TorsS K S₀ E ((2 ^ s : ℕ) : ℤ))
        ((compTorsEquiv E (2 ^ s) hFullE v).symm
          (twistTors (E.baseChange (v.adicCompletion K)) (algebraMap K (v.adicCompletion K) h)
            two_ne_zero (localSqrt_ne_zero sh hsh0 v) (localSqrt_sq sh hsh v) (2 ^ s)
            (torsCast (localTwist_eq_baseChange E h v).symm (2 ^ s) (t s)))) := by
  rw [dictAt_apply, dictPt, show projLev s (tateOfLocal (twistK E h) hFullW v t ht) =
    (compTorsEquiv (twistK E h) (2 ^ s) (hFullW s) v).symm (t s) from rfl,
    AddEquiv.apply_symm_apply]

end Proof

end ZInQ.Contrib.OneProof.Ms7Mx.Q2
