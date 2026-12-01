import ZInQKernel.Contrib.RC53Assist.ResidualBounds.StageBounds

/-!
# The Euler characteristic and the `h¹ − h⁰` count of a Selmer cone

Manuscript `diophantine_zq.tex`, Lemma `ex:limits-residual-bound` (tex 4453–4648), the global and
local counts of the Selmer cone (4.3) (tex 4520–4575): the cone of `G ⊕ U → L` has, over a field,
the Euler characteristic `χ(G) + χ(U) − χ(L)`, and its first two cohomology ranks satisfy
`h¹ − h⁰ ≥ (h⁰(L) − h¹(L)) + (h¹(G) − h⁰(G)) + (h¹(U) − h⁰(U))`.

Both come from the long exact sequence of the short exact sequence of complexes
`0 → L[−1] → Cone(G ⊕ U → L)[−1] → G ⊕ U → 0` and rank–nullity; no connecting map needs to be
identified.

* `ses_middle`, `ses_left`, `ses_right` (PROVED): the rank identities along the long exact
  cohomology sequence of a short exact sequence of complexes over a field;
* `ses_euler`, `ses_h1_sub_h0` (PROVED): the Euler characteristic in degrees `[0, 3]` is additive,
  and the `h¹ − h⁰` inequality;
* `prodCx`, `finrank_prodCx_homology` (definition, PROVED): the product of two complexes and its
  cohomology ranks; `finrank_piCx_homology` (PROVED): the same for a finite product;
* `selMap`, `selAssoc` (definitions): `Cone(G ⊕ U → L)[−1]` is the Selmer complex `selCx`;
* **`selCx_euler`**, **`selCx_h1_sub_h0`** (PROVED): the two counts for the Selmer complex;
* **`residualSelCx_euler`**, **`residualSelCx_h1_sub_h0`** (PROVED): the same for the residual
  cohomology of a Selmer complex over a local ring.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.CommonCoordinateLeaf.StartShape

open CategoryTheory IsLocalRing
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Contrib.RC53Assist.ResidualBounds
open ZInQ.Contrib.RC53Assist.InnerLimitArith (gcxBaseChange)
open ZInQ.Manuscript.RC.Limits (subquotientOf residualCohomologyAt)

/-! ### Rank identities along a long exact sequence -/

section SES

variable {R : Type} [Field R] {S : ShortComplex (CochainComplex (ModuleCat.{0} R) ℤ)}
  (hS : S.ShortExact)

include hS in
/-- At the middle term: `hⁱ(X₂) = rk f + rk g`. Kind: PROVED. -/
theorem ses_middle (i : ℤ) [Module.Finite R (S.X₂.homology i)] :
    Module.finrank R (S.X₂.homology i) =
      Module.finrank R (LinearMap.range (HomologicalComplex.homologyMap S.f i).hom) +
      Module.finrank R (LinearMap.range (HomologicalComplex.homologyMap S.g i).hom) := by
  have h := (hS.homology_exact₂ i).moduleCat_range_eq_ker
  have rn := LinearMap.finrank_range_add_finrank_ker (HomologicalComplex.homologyMap S.g i).hom
  have e : Module.finrank R (LinearMap.ker (HomologicalComplex.homologyMap S.g i).hom) =
      Module.finrank R (LinearMap.range (HomologicalComplex.homologyMap S.f i).hom) :=
    (LinearEquiv.ofEq _ _ h).finrank_eq.symm
  omega

/-- At the left term: `hʲ(X₁) = rk δ + rk f`. Kind: PROVED. -/
theorem ses_left (i j : ℤ) (hij : (ComplexShape.up ℤ).Rel i j)
    [Module.Finite R (S.X₁.homology j)] :
    Module.finrank R (S.X₁.homology j) =
      Module.finrank R (LinearMap.range (hS.δ i j hij).hom) +
      Module.finrank R (LinearMap.range (HomologicalComplex.homologyMap S.f j).hom) := by
  have h := (hS.homology_exact₁ i j hij).moduleCat_range_eq_ker
  have rn := LinearMap.finrank_range_add_finrank_ker (HomologicalComplex.homologyMap S.f j).hom
  have e : Module.finrank R (LinearMap.ker (HomologicalComplex.homologyMap S.f j).hom) =
      Module.finrank R (LinearMap.range (hS.δ i j hij).hom) :=
    (LinearEquiv.ofEq _ _ h).finrank_eq.symm
  omega

/-- At the right term: `hⁱ(X₃) = rk g + rk δ`. Kind: PROVED. -/
theorem ses_right (i j : ℤ) (hij : (ComplexShape.up ℤ).Rel i j)
    [Module.Finite R (S.X₃.homology i)] :
    Module.finrank R (S.X₃.homology i) =
      Module.finrank R (LinearMap.range (HomologicalComplex.homologyMap S.g i).hom) +
      Module.finrank R (LinearMap.range (hS.δ i j hij).hom) := by
  have h := (hS.homology_exact₃ i j hij).moduleCat_range_eq_ker
  have rn := LinearMap.finrank_range_add_finrank_ker (hS.δ i j hij).hom
  have e : Module.finrank R (LinearMap.ker (hS.δ i j hij).hom) =
      Module.finrank R (LinearMap.range (HomologicalComplex.homologyMap S.g i).hom) :=
    (LinearEquiv.ofEq _ _ h).finrank_eq.symm
  omega

/-- The range of a map out of a zero space has rank zero. Kind: PROVED. -/
theorem finrank_range_of_subsingleton_dom {V W : Type} [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] [Subsingleton V] (f : V →ₗ[R] W) :
    Module.finrank R (LinearMap.range f) = 0 := by
  have : Module.finrank R V = 0 := Module.finrank_zero_of_subsingleton
  have := LinearMap.finrank_range_le f
  omega

/-- The range of a map into a zero space has rank zero. Kind: PROVED. -/
theorem finrank_range_of_subsingleton_cod {V W : Type} [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] [Subsingleton W] (f : V →ₗ[R] W) :
    Module.finrank R (LinearMap.range f) = 0 := by
  have : Subsingleton (LinearMap.range f) := inferInstance
  exact Module.finrank_zero_of_subsingleton

include hS in
/-- **The Euler characteristic in degrees `[0, 3]` is additive** along a short exact sequence,
when `H⁻¹(X₃) = 0` and `H⁴(X₁) = 0`. Kind: PROVED. -/
theorem ses_euler (h₁ : ∀ i, Module.Finite R (S.X₁.homology i))
    (h₂ : ∀ i, Module.Finite R (S.X₂.homology i)) (h₃ : ∀ i, Module.Finite R (S.X₃.homology i))
    (hlo : Subsingleton (S.X₃.homology (-1))) (hhi : Subsingleton (S.X₁.homology 4)) :
    (Module.finrank R (S.X₂.homology 0) : ℤ) - Module.finrank R (S.X₂.homology 1) +
        Module.finrank R (S.X₂.homology 2) - Module.finrank R (S.X₂.homology 3) =
      ((Module.finrank R (S.X₁.homology 0) : ℤ) - Module.finrank R (S.X₁.homology 1) +
        Module.finrank R (S.X₁.homology 2) - Module.finrank R (S.X₁.homology 3)) +
      ((Module.finrank R (S.X₃.homology 0) : ℤ) - Module.finrank R (S.X₃.homology 1) +
        Module.finrank R (S.X₃.homology 2) - Module.finrank R (S.X₃.homology 3)) := by
  have r0 : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
  have r1 : (ComplexShape.up ℤ).Rel 0 1 := by simp
  have r2 : (ComplexShape.up ℤ).Rel 1 2 := by simp
  have r3 : (ComplexShape.up ℤ).Rel 2 3 := by simp
  have r4 : (ComplexShape.up ℤ).Rel 3 4 := by simp
  have m0 := ses_middle hS 0
  have m1 := ses_middle hS 1
  have m2 := ses_middle hS 2
  have m3 := ses_middle hS 3
  have l0 := ses_left hS (-1) 0 r0
  have l1 := ses_left hS 0 1 r1
  have l2 := ses_left hS 1 2 r2
  have l3 := ses_left hS 2 3 r3
  have t0 := ses_right hS 0 1 r1
  have t1 := ses_right hS 1 2 r2
  have t2 := ses_right hS 2 3 r3
  have t3 := ses_right hS 3 4 r4
  have z0 := finrank_range_of_subsingleton_dom (hS.δ (-1) 0 r0).hom
  have z4 := finrank_range_of_subsingleton_cod (hS.δ 3 4 r4).hom
  omega

include hS in
/-- **The `h¹ − h⁰` inequality** along a short exact sequence with `H⁰(X₁) = 0`:
`h¹(X₂) − h⁰(X₂) ≥ h¹(X₁) − h²(X₁) + h¹(X₃) − h⁰(X₃)`. Kind: PROVED. -/
theorem ses_h1_sub_h0 (h₁ : ∀ i, Module.Finite R (S.X₁.homology i))
    (h₂ : ∀ i, Module.Finite R (S.X₂.homology i)) (h₃ : ∀ i, Module.Finite R (S.X₃.homology i))
    (hlo : Subsingleton (S.X₁.homology 0)) :
    (Module.finrank R (S.X₁.homology 1) : ℤ) - Module.finrank R (S.X₁.homology 2) +
        Module.finrank R (S.X₃.homology 1) - Module.finrank R (S.X₃.homology 0) ≤
      (Module.finrank R (S.X₂.homology 1) : ℤ) - Module.finrank R (S.X₂.homology 0) := by
  have r0 : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
  have r1 : (ComplexShape.up ℤ).Rel 0 1 := by simp
  have r2 : (ComplexShape.up ℤ).Rel 1 2 := by simp
  have m0 := ses_middle hS 0
  have m1 := ses_middle hS 1
  have l0 := ses_left hS (-1) 0 r0
  have l1 := ses_left hS 0 1 r1
  have l2 := ses_left hS 1 2 r2
  have t0 := ses_right hS 0 1 r1
  have t1 := ses_right hS 1 2 r2
  have z : Module.finrank R (S.X₁.homology 0) = 0 := Module.finrank_zero_of_subsingleton
  omega

end SES

/-! ### Subquotients of products -/

section Subquot

variable {R : Type} [CommRing R]

/-- **Cocycles modulo coboundaries of a product of two sequences** are the product of the
subquotients. Kind: definition (a linear equivalence). -/
def subquotProdEquiv {V₁ W₁ Z₁ V₂ W₂ Z₂ : Type} [AddCommGroup V₁] [Module R V₁]
    [AddCommGroup W₁] [Module R W₁] [AddCommGroup Z₁] [Module R Z₁] [AddCommGroup V₂]
    [Module R V₂] [AddCommGroup W₂] [Module R W₂] [AddCommGroup Z₂] [Module R Z₂]
    (a : V₁ →ₗ[R] W₁) (a' : W₁ →ₗ[R] Z₁) (b : V₂ →ₗ[R] W₂) (b' : W₂ →ₗ[R] Z₂) :
    subquotientOf (a.prodMap b) (a'.prodMap b') ≃ₗ[R] subquotientOf a a' × subquotientOf b b' := by
  let Kp := LinearMap.ker (a'.prodMap b')
  let c₁ : Kp →ₗ[R] LinearMap.ker a' := LinearMap.codRestrict _
    ((LinearMap.fst R W₁ W₂).comp Kp.subtype) (fun x => by
      have := congrArg Prod.fst (LinearMap.mem_ker.mp x.2)
      exact LinearMap.mem_ker.mpr this)
  let c₂ : Kp →ₗ[R] LinearMap.ker b' := LinearMap.codRestrict _
    ((LinearMap.snd R W₁ W₂).comp Kp.subtype) (fun x => by
      have := congrArg Prod.snd (LinearMap.mem_ker.mp x.2)
      exact LinearMap.mem_ker.mpr this)
  let Φ : Kp →ₗ[R] subquotientOf a a' × subquotientOf b b' :=
    (((LinearMap.range a).comap (LinearMap.ker a').subtype).mkQ.comp c₁).prod
      (((LinearMap.range b).comap (LinearMap.ker b').subtype).mkQ.comp c₂)
  have hsurj : Function.Surjective Φ := by
    rintro ⟨q₁, q₂⟩
    obtain ⟨z₁, rfl⟩ := Submodule.mkQ_surjective _ q₁
    obtain ⟨z₂, rfl⟩ := Submodule.mkQ_surjective _ q₂
    refine ⟨⟨(z₁.1, z₂.1), ?_⟩, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.prodMap_apply, LinearMap.mem_ker.mp z₁.2,
      LinearMap.mem_ker.mp z₂.2]
    rfl
  have hker : LinearMap.ker Φ = (LinearMap.range (a.prodMap b)).comap Kp.subtype := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_comap, LinearMap.range_prodMap, Submodule.mem_prod]
    constructor
    · intro hx
      have h1 := congrArg Prod.fst hx
      have h2 := congrArg Prod.snd hx
      change ((LinearMap.range a).comap (LinearMap.ker a').subtype).mkQ (c₁ x) = 0 at h1
      change ((LinearMap.range b).comap (LinearMap.ker b').subtype).mkQ (c₂ x) = 0 at h2
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h1 h2
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine Prod.ext ?_ ?_
      · change ((LinearMap.range a).comap (LinearMap.ker a').subtype).mkQ (c₁ x) = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
        exact h1
      · change ((LinearMap.range b).comap (LinearMap.ker b').subtype).mkQ (c₂ x) = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
        exact h2
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (Φ.quotKerEquivOfSurjective hsurj)

/-- **Cocycles modulo coboundaries of a product of a family of sequences** are the product of
the subquotients. Kind: definition (a linear equivalence). -/
def subquotPiEquiv {ι : Type} {V W Z : ι → Type} [∀ v, AddCommGroup (V v)] [∀ v, Module R (V v)]
    [∀ v, AddCommGroup (W v)] [∀ v, Module R (W v)] [∀ v, AddCommGroup (Z v)]
    [∀ v, Module R (Z v)] (a : ∀ v, V v →ₗ[R] W v) (a' : ∀ v, W v →ₗ[R] Z v) :
    subquotientOf (LinearMap.pi fun v => a v ∘ₗ LinearMap.proj v)
        (LinearMap.pi fun v => a' v ∘ₗ LinearMap.proj v) ≃ₗ[R]
      ∀ v, subquotientOf (a v) (a' v) := by
  let Kp := LinearMap.ker (LinearMap.pi fun v => a' v ∘ₗ LinearMap.proj (R := R) (φ := W) v)
  let c : ∀ v, Kp →ₗ[R] LinearMap.ker (a' v) := fun v => LinearMap.codRestrict _
    ((LinearMap.proj v).comp Kp.subtype) (fun x => by
      have := congrFun (LinearMap.mem_ker.mp x.2) v
      exact LinearMap.mem_ker.mpr this)
  let Φ : Kp →ₗ[R] ∀ v, subquotientOf (a v) (a' v) :=
    LinearMap.pi fun v => ((LinearMap.range (a v)).comap (LinearMap.ker (a' v)).subtype).mkQ.comp
      (c v)
  have hsurj : Function.Surjective Φ := by
    intro q
    have hq : ∀ v, ∃ z : LinearMap.ker (a' v),
        ((LinearMap.range (a v)).comap (LinearMap.ker (a' v)).subtype).mkQ z = q v :=
      fun v => Submodule.mkQ_surjective _ (q v)
    choose z hz using hq
    refine ⟨⟨fun v => (z v).1, ?_⟩, funext fun v => hz v⟩
    rw [LinearMap.mem_ker]
    funext v
    exact LinearMap.mem_ker.mp (z v).2
  have hker : LinearMap.ker Φ =
      (LinearMap.range (LinearMap.pi fun v => a v ∘ₗ LinearMap.proj (R := R) (φ := V) v)).comap
        Kp.subtype := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_comap]
    constructor
    · intro hx
      have hv : ∀ v, ∃ y : V v, a v y = (x : ∀ v, W v) v := by
        intro v
        have h := congrFun hx v
        change ((LinearMap.range (a v)).comap (LinearMap.ker (a' v)).subtype).mkQ (c v x) = 0 at h
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h
        exact h
      choose y hy using hv
      exact ⟨y, funext hy⟩
    · rintro ⟨y, hy⟩
      funext v
      change ((LinearMap.range (a v)).comap (LinearMap.ker (a' v)).subtype).mkQ (c v x) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
      exact ⟨y v, congrFun hy v⟩
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (Φ.quotKerEquivOfSurjective hsurj)

end Subquot

/-! ### Products of complexes -/

section Products

variable {R : Type} [CommRing R]

/-- **The product of two complexes.** Kind: definition. -/
def prodCx (A B : GCx R) : GCx R where
  X n := ModuleCat.of R (A.X n × B.X n)
  d i j h := (A.d i j h).prodMap (B.d i j h)
  d_d i j k hij hjk x := Prod.ext (A.d_d i j k hij hjk x.1) (B.d_d i j k hij hjk x.2)

/-- The cohomology of a product of two complexes. Kind: definition (a linear equivalence). -/
def prodCxHomologyEquiv (A B : GCx R) (n : ℤ) :
    (prodCx A B).toCC.homology n ≃ₗ[R] A.toCC.homology n × B.toCC.homology n :=
  ((homologySubquotEquiv (prodCx A B) n).trans
    (subquotProdEquiv (A.d (n - 1) n (by omega)) (A.d n (n + 1) rfl)
      (B.d (n - 1) n (by omega)) (B.d n (n + 1) rfl))).trans
    ((homologySubquotEquiv A n).symm.prodCongr (homologySubquotEquiv B n).symm)

/-- The cohomology of a finite product of complexes. Kind: definition (a linear equivalence). -/
def piCxHomologyEquiv {ι : Type} (Cs : ι → GCx R) (n : ℤ) :
    (ZInQ.Manuscript.RC.SelmerComplex.piCx Cs).toCC.homology n ≃ₗ[R]
      ∀ v, (Cs v).toCC.homology n :=
  ((homologySubquotEquiv (ZInQ.Manuscript.RC.SelmerComplex.piCx Cs) n).trans
    (subquotPiEquiv (fun v => (Cs v).d (n - 1) n (by omega))
      (fun v => (Cs v).d n (n + 1) rfl))).trans
    (LinearEquiv.piCongrRight fun v => (homologySubquotEquiv (Cs v) n).symm)

end Products

section ProductRanks

variable {R : Type} [Field R]

/-- **The cohomology ranks of a product of two complexes add.** Kind: PROVED. -/
theorem finrank_prodCx_homology (A B : GCx R) (n : ℤ) [Module.Finite R (A.toCC.homology n)]
    [Module.Finite R (B.toCC.homology n)] :
    Module.finrank R ((prodCx A B).toCC.homology n) =
      Module.finrank R (A.toCC.homology n) + Module.finrank R (B.toCC.homology n) := by
  rw [(prodCxHomologyEquiv A B n).finrank_eq, Module.finrank_prod]

/-- The cohomology of a product of two complexes with finite cohomology is finite.
Kind: PROVED. -/
theorem prodCx_homology_finite (A B : GCx R) (n : ℤ) [Module.Finite R (A.toCC.homology n)]
    [Module.Finite R (B.toCC.homology n)] :
    Module.Finite R ((prodCx A B).toCC.homology n) :=
  Module.Finite.equiv (prodCxHomologyEquiv A B n).symm

/-- **The cohomology ranks of a finite product of complexes add.** Kind: PROVED. -/
theorem finrank_piCx_homology {ι : Type} [Fintype ι] (Cs : ι → GCx R) (n : ℤ)
    (hC : ∀ v, Module.Finite R ((Cs v).toCC.homology n)) :
    Module.finrank R ((ZInQ.Manuscript.RC.SelmerComplex.piCx Cs).toCC.homology n) =
      ∑ v, Module.finrank R ((Cs v).toCC.homology n) := by
  rw [(piCxHomologyEquiv Cs n).finrank_eq, Module.finrank_pi_fintype]

/-- The cohomology of a finite product of complexes with finite cohomology is finite.
Kind: PROVED. -/
theorem piCx_homology_finite {ι : Type} [Finite ι] (Cs : ι → GCx R) (n : ℤ)
    (hC : ∀ v, Module.Finite R ((Cs v).toCC.homology n)) :
    Module.Finite R ((ZInQ.Manuscript.RC.SelmerComplex.piCx Cs).toCC.homology n) :=
  Module.Finite.equiv (piCxHomologyEquiv Cs n).symm

end ProductRanks

/-! ### The Selmer complex as a cone -/

section Cone

variable {R : Type} [CommRing R]

/-- The map `G ⊕ U → L`, `(a, u) ↦ res a − ι u`. Kind: definition. -/
def selMap (D : SelData R) : GHom (prodCx D.G D.U) D.L where
  f i j h := D.res.f i j h ∘ₗ LinearMap.fst R (D.G.X i) (D.U.X i) -
    D.ι.f i j h ∘ₗ LinearMap.snd R (D.G.X i) (D.U.X i)
  comm i i₁ j j₁ hij h₁ h₂ hj x := by
    obtain ⟨a, u⟩ := x
    change D.res.f i₁ j₁ hj (D.G.d i i₁ h₁ a) - D.ι.f i₁ j₁ hj (D.U.d i i₁ h₁ u) =
      D.L.d j j₁ h₂ (D.res.f i j hij a - D.ι.f i j hij u)
    rw [map_sub, D.res.comm i i₁ j j₁ hij h₁ h₂ hj a, D.ι.comm i i₁ j j₁ hij h₁ h₂ hj u]

/-- The reassociation `Cone(G ⊕ U → L)[−1] → selCx D`. Kind: definition. -/
def selAssoc (D : SelData R) : GHom (coneCx (selMap D)) (selCx D) where
  f i j h := h ▸ (LinearEquiv.prodAssoc R (D.G.X i) (D.U.X i) (D.L.X (i - 1))).toLinearMap
  comm i i₁ j j₁ hij h₁ h₂ hj x := by
    subst hij hj
    rfl

theorem selAssoc_bijective (D : SelData R) (n : ℤ) :
    Function.Bijective ((selAssoc D).f n n rfl) :=
  (LinearEquiv.prodAssoc R (D.G.X n) (D.U.X n) (D.L.X (n - 1))).bijective

/-- The cohomology of `Cone(G ⊕ U → L)[−1]` is that of `selCx D`. Kind: definition. -/
def selAssocHomology (D : SelData R) (n : ℤ) :
    (coneCx (selMap D)).toCC.homology n ≃ₗ[R] (selCx D).toCC.homology n :=
  (ZInQ.Contrib.RC53Assist.ResidualFiniteness.homologyIsoOfBijective (selAssoc D)
    (selAssoc_bijective D) n).toLinearEquiv

end Cone

/-! ### The two counts for a Selmer complex over a field -/

section SelField

variable {R : Type} [Field R] (D : SelData R)

/-- `H⁻¹` and `H³` of the local complex, `H⁻¹` of the global complex and of the conditions
vanish, and all cohomology is finite-dimensional: the hypotheses of the two counts.
Kind: definition (a proposition). -/
structure SelCountHyp : Prop where
  finG : ∀ n, Module.Finite R (D.G.toCC.homology n)
  finU : ∀ n, Module.Finite R (D.U.toCC.homology n)
  finL : ∀ n, Module.Finite R (D.L.toCC.homology n)
  G_neg : Subsingleton (D.G.toCC.homology (-1))
  U_neg : Subsingleton (D.U.toCC.homology (-1))
  L_neg : Subsingleton (D.L.toCC.homology (-1))
  L_three : Subsingleton (D.L.toCC.homology 3)

variable {D}

theorem SelCountHyp.finShift (h : SelCountHyp D) (n : ℤ) :
    Module.Finite R ((shiftDown D.L).toCC.homology n) :=
  haveI := h.finL (n - 1)
  Module.Finite.equiv (shiftDownHomologyEquiv D.L n).symm

theorem SelCountHyp.finProd (h : SelCountHyp D) (n : ℤ) :
    Module.Finite R ((prodCx D.G D.U).toCC.homology n) :=
  haveI := h.finG n
  haveI := h.finU n
  prodCx_homology_finite D.G D.U n

theorem SelCountHyp.finCone (h : SelCountHyp D) (n : ℤ) :
    Module.Finite R ((coneCx (selMap D)).toCC.homology n) := by
  have hE := (coneSES_shortExact (selMap D)).homology_exact₂ n
  exact exact_moduleFinite_middle hE (h.finShift n) (h.finProd n)

theorem finrank_shift (n m : ℤ) (hm : n - 1 = m) :
    Module.finrank R ((shiftDown D.L).toCC.homology n) =
      Module.finrank R (D.L.toCC.homology m) := by
  subst hm
  exact (shiftDownHomologyEquiv D.L n).finrank_eq

theorem subsingleton_shift (n m : ℤ) (hm : n - 1 = m) (h : Subsingleton (D.L.toCC.homology m)) :
    Subsingleton ((shiftDown D.L).toCC.homology n) := by
  subst hm
  exact (shiftDownHomologyEquiv D.L n).injective.subsingleton

/-- **The Euler characteristic of the Selmer complex**: `χ(selCx D) = χ(G) + χ(U) − χ(L)` in
degrees `[0, 3]`. Kind: PROVED. -/
theorem selCx_euler (h : SelCountHyp D) :
    (Module.finrank R ((selCx D).toCC.homology 0) : ℤ) -
        Module.finrank R ((selCx D).toCC.homology 1) +
        Module.finrank R ((selCx D).toCC.homology 2) -
        Module.finrank R ((selCx D).toCC.homology 3) =
      ((Module.finrank R (D.G.toCC.homology 0) : ℤ) - Module.finrank R (D.G.toCC.homology 1) +
        Module.finrank R (D.G.toCC.homology 2) - Module.finrank R (D.G.toCC.homology 3)) +
      ((Module.finrank R (D.U.toCC.homology 0) : ℤ) - Module.finrank R (D.U.toCC.homology 1) +
        Module.finrank R (D.U.toCC.homology 2) - Module.finrank R (D.U.toCC.homology 3)) -
      ((Module.finrank R (D.L.toCC.homology 0) : ℤ) - Module.finrank R (D.L.toCC.homology 1) +
        Module.finrank R (D.L.toCC.homology 2)) := by
  have hS := coneSES_shortExact (selMap D)
  have hlo : Subsingleton ((coneSES (selMap D)).X₃.homology (-1)) := by
    change Subsingleton ((prodCx D.G D.U).toCC.homology (-1))
    have := h.G_neg
    have := h.U_neg
    exact (prodCxHomologyEquiv D.G D.U (-1)).injective.subsingleton
  have hhi : Subsingleton ((coneSES (selMap D)).X₁.homology 4) := by
    exact subsingleton_shift 4 3 (by norm_num) h.L_three
  have e := ses_euler hS h.finShift h.finCone h.finProd hlo hhi
  change (Module.finrank R ((coneCx (selMap D)).toCC.homology 0) : ℤ) -
      Module.finrank R ((coneCx (selMap D)).toCC.homology 1) +
      Module.finrank R ((coneCx (selMap D)).toCC.homology 2) -
      Module.finrank R ((coneCx (selMap D)).toCC.homology 3) =
    ((Module.finrank R ((shiftDown D.L).toCC.homology 0) : ℤ) -
      Module.finrank R ((shiftDown D.L).toCC.homology 1) +
      Module.finrank R ((shiftDown D.L).toCC.homology 2) -
      Module.finrank R ((shiftDown D.L).toCC.homology 3)) +
    ((Module.finrank R ((prodCx D.G D.U).toCC.homology 0) : ℤ) -
      Module.finrank R ((prodCx D.G D.U).toCC.homology 1) +
      Module.finrank R ((prodCx D.G D.U).toCC.homology 2) -
      Module.finrank R ((prodCx D.G D.U).toCC.homology 3)) at e
  have := h.finG 0; have := h.finG 1; have := h.finG 2; have := h.finG 3
  have := h.finU 0; have := h.finU 1; have := h.finU 2; have := h.finU 3
  rw [(selAssocHomology D 0).finrank_eq, (selAssocHomology D 1).finrank_eq,
    (selAssocHomology D 2).finrank_eq, (selAssocHomology D 3).finrank_eq,
    finrank_shift 0 (-1) (by norm_num), finrank_shift 1 0 (by norm_num),
    finrank_shift 2 1 (by norm_num), finrank_shift 3 2 (by norm_num),
    finrank_prodCx_homology, finrank_prodCx_homology, finrank_prodCx_homology,
    finrank_prodCx_homology] at e
  have hm : Module.finrank R (D.L.toCC.homology (-1)) = 0 := by
    have := h.L_neg
    exact Module.finrank_zero_of_subsingleton
  push_cast at e
  omega

/-- **The `h¹ − h⁰` count of the Selmer complex**:
`h¹ − h⁰ ≥ (h⁰(L) − h¹(L)) + (h¹(G) − h⁰(G)) + (h¹(U) − h⁰(U))`. Kind: PROVED. -/
theorem selCx_h1_sub_h0 (h : SelCountHyp D) :
    ((Module.finrank R (D.L.toCC.homology 0) : ℤ) - Module.finrank R (D.L.toCC.homology 1)) +
        ((Module.finrank R (D.G.toCC.homology 1) : ℤ) - Module.finrank R (D.G.toCC.homology 0)) +
        ((Module.finrank R (D.U.toCC.homology 1) : ℤ) - Module.finrank R (D.U.toCC.homology 0)) ≤
      (Module.finrank R ((selCx D).toCC.homology 1) : ℤ) -
        Module.finrank R ((selCx D).toCC.homology 0) := by
  have hS := coneSES_shortExact (selMap D)
  have hlo : Subsingleton ((coneSES (selMap D)).X₁.homology 0) := by
    exact subsingleton_shift 0 (-1) (by norm_num) h.L_neg
  have e := ses_h1_sub_h0 hS h.finShift h.finCone h.finProd hlo
  change (Module.finrank R ((shiftDown D.L).toCC.homology 1) : ℤ) -
      Module.finrank R ((shiftDown D.L).toCC.homology 2) +
      Module.finrank R ((prodCx D.G D.U).toCC.homology 1) -
      Module.finrank R ((prodCx D.G D.U).toCC.homology 0) ≤
    (Module.finrank R ((coneCx (selMap D)).toCC.homology 1) : ℤ) -
      Module.finrank R ((coneCx (selMap D)).toCC.homology 0) at e
  have := h.finG 0; have := h.finG 1
  have := h.finU 0; have := h.finU 1
  rw [(selAssocHomology D 0).finrank_eq, (selAssocHomology D 1).finrank_eq,
    finrank_shift 1 0 (by norm_num), finrank_shift 2 1 (by norm_num), finrank_prodCx_homology,
    finrank_prodCx_homology] at e
  push_cast at e
  omega

end SelField

/-! ### Residual cohomology of a Selmer complex over a local ring -/

section Residual

variable {A : Type} [CommRing A] [IsLocalRing A]

open ZInQ.Contrib.RC53Assist.ResidualFiniteness in
/-- The residual cohomology of `selCx D` is the cohomology of the Selmer complex of the
residue-field base change. Kind: definition (a linear equivalence). -/
def residualSelEquiv (D : SelData A) (n : ℤ) :
    residualCohomologyAt (selCx D) n ≃ₗ[ResidueField A]
      (selCx (selDataBaseChange (ResidueField A) D)).toCC.homology n :=
  (residualHomologyEquiv (selCx D) n).symm.trans
    (homologyIsoOfBijective (selBaseChangeHom (ResidueField A) D)
      (selBaseChangeHom_bijective (ResidueField A) D) n).toLinearEquiv

end Residual

end ZInQ.Contrib.OneProof.CommonCoordinateLeaf.StartShape
