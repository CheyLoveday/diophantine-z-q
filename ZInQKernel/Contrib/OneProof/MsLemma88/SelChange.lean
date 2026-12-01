import ZInQKernel.Contrib.CloudB3RC53.SelmerDuality.Dual
import ZInQKernel.Contrib.OneProof.MsLemma88.Acyclic

/-!
# Changing the local conditions: the comparison of Selmer complexes

Manuscript `diophantine_zq.tex`, Lemma 8.8 (`ex:arith-central-specialization`, tex 3895–3986),
tex 3925–3957: the comparison `i : K₀ → R₀` keeps the global cochains, the full local complexes and
the restriction, and changes only the local conditions, at the active and moving places; at the
fixed old places "the Kummer maps and their duality homotopies are retained unchanged". The lemma
asserts that the comparison is a quasi-isomorphism "by the preceding local vanishing and the
unchanged old conditions".

On the Selmer complexes `selCx D = Cone(G ⊕ U → L)[−1]` of local-condition data
`D = (G --res--> L <--ι-- U)`, this file proves the homological step:

* `fibCx G L res` (definition): the complex `Cone(G → L)[−1]`, `(a, x) ↦ (da, res a − dx)`;
* `selIncl`, `selProj` (definitions): the degreewise split short exact sequence
  `0 → Cone(G → L)[−1] → selCx D → U → 0` (`selSES_shortExact`, PROVED);
* `selChange φ` (definition): for a map of local conditions `φ : U → U'` over `L`
  (`ι' ∘ φ = ι`), the comparison `selCx(G, U, L) → selCx(G, U', L)`, `(a, u, x) ↦ (a, φ u, x)`;
* **`quasiIso_selChange`** (PROVED): if `φ` is a quasi-isomorphism, so is the comparison of Selmer
  complexes (five lemma on the two short exact sequences, `quasiIso_τ₂`);
* **`quasiIso_selChange_of_acyclic`** (PROVED): in particular when both condition complexes are
  acyclic (the rationally acyclic Kummer and full conditions at the changed places, tex 3925–3936,
  in the case where all places of the condition complex are changed);
* **`quasiIso_selChange_of_acyclic_quotient`** (PROVED): the form of the text, where the
  conditions are unchanged at the old places and enlarged from the Kummer to the full local
  complexes at the changed places, so that `φ` is injective with cokernel the full/Kummer quotients
  at the changed places; if that quotient is acyclic ("the full/Kummer quotients are rationally
  acyclic as well", tex 3934–3935), the comparison is a quasi-isomorphism.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.MsLemma88

open CategoryTheory ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality

universe u

variable {S : Type u} [CommRing S]

/-- The local-condition data `G --res--> L <--ι-- U`. Definition. -/
abbrev selDataOf (G L : GCx S) (res : GHom G L) (U : GCx S) (ι : GHom U L) : SelData S :=
  ⟨G, U, L, res, ι⟩

/-! ### The fibre of the restriction -/

/-- The differential of `Cone(G → L)[−1]`: `(a, x) ↦ (da, res a − dx)`. -/
def fibD (G L : GCx S) (res : GHom G L) (i j : ℤ) (h : i + 1 = j) :
    (G.X i × L.X (i - 1)) →ₗ[S] (G.X j × L.X (j - 1)) where
  toFun c := (G.d i j h c.1, res.f i (j - 1) (by omega) c.1 - L.d (i - 1) (j - 1) (by omega) c.2)
  map_add' c c' := by
    refine Prod.ext ?_ ?_ <;> simp only [map_add, Prod.fst_add, Prod.snd_add] <;> abel
  map_smul' r c := by
    refine Prod.ext ?_ ?_ <;> simp only [map_smul, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply,
      smul_sub]

/-- **`Cone(G → L)[−1]`** (definition). -/
def fibCx (G L : GCx S) (res : GHom G L) : GCx S where
  X n := ModuleCat.of S (G.X n × L.X (n - 1))
  d := fibD G L res
  d_d i j k hij hjk c := by
    obtain ⟨a, x⟩ := c
    have e1 := res.comm i j (j - 1) (k - 1) (by omega) hij (by omega) (by omega) a
    have e3 := L.d_d (i - 1) (j - 1) (k - 1) (by omega) (by omega) x
    change (G.d j k hjk (G.d i j hij a),
      res.f j (k - 1) _ (G.d i j hij a) - L.d (j - 1) (k - 1) _ (res.f i (j - 1) _ a -
        L.d (i - 1) (j - 1) _ x)) = 0
    rw [G.d_d, e1, map_sub, e3]
    refine Prod.ext ?_ ?_ <;> simp

variable (G L : GCx S) (res : GHom G L) {U U' : GCx S} (ι : GHom U L) (ι' : GHom U' L)

/-- The inclusion `Cone(G → L)[−1] → selCx D`, `(a, x) ↦ (a, 0, x)`. Definition. -/
def selIncl : (fibCx G L res).toCC ⟶ (selCx (selDataOf G L res U ι)).toCC where
  f n := ModuleCat.ofHom
    { toFun := fun c => (c.1, 0, c.2)
      map_add' := fun c c' => by simp
      map_smul' := fun r c => by simp }
  comm' i j hij := by
    have h : i + 1 = j := hij
    ext ⟨a, x⟩
    change ((selCx (selDataOf G L res U ι)).toCC.d i j).hom (a, 0, x) =
      (fun c : G.X j × L.X (j - 1) => ((c.1, 0, c.2) : selT (selDataOf G L res U ι) j))
        (((fibCx G L res).toCC.d i j).hom (a, x))
    erw [GCx.toCC_d_hom _ _ _ h, GCx.toCC_d_hom _ _ _ h]
    change (G.d i j h a, U.d i j h 0, res.f i (j - 1) _ a - ι.f i (j - 1) _ 0 -
      L.d (i - 1) (j - 1) _ x) = (G.d i j h a, 0, res.f i (j - 1) _ a - L.d (i - 1) (j - 1) _ x)
    simp

/-- The projection `selCx D → U`, `(a, u, x) ↦ u`. Definition. -/
def selProj : (selCx (selDataOf G L res U ι)).toCC ⟶ U.toCC where
  f n := ModuleCat.ofHom
    { toFun := fun c => c.2.1
      map_add' := fun c c' => rfl
      map_smul' := fun r c => rfl }
  comm' i j hij := by
    have h : i + 1 = j := hij
    ext ⟨a, u, x⟩
    change (U.toCC.d i j).hom u =
      (((selCx (selDataOf G L res U ι)).toCC.d i j).hom (a, u, x)).2.1
    erw [GCx.toCC_d_hom _ _ _ h, GCx.toCC_d_hom _ _ _ h]
    rfl

/-- The short complex `0 → Cone(G → L)[−1] → selCx D → U → 0`. Definition. -/
def selSES : ShortComplex (CochainComplex (ModuleCat.{u} S) ℤ) :=
  ShortComplex.mk (selIncl G L res ι) (selProj G L res ι) (by
    ext n ⟨a, x⟩
    rfl)

/-- **The sequence `0 → Cone(G → L)[−1] → selCx D → U → 0` is short exact.** PROVED. -/
theorem selSES_shortExact : (selSES G L res ι).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => ?_
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff]
    rintro ⟨a, u, x⟩ (hu : u = 0)
    subst hu
    exact ⟨(a, x), rfl⟩
  · rw [ModuleCat.mono_iff_injective]
    rintro ⟨a, x⟩ ⟨a', x'⟩ h
    have h' : ((a, (0 : U.X n), x) : selT (selDataOf G L res U ι) n) = (a', 0, x') := h
    simp only [Prod.mk.injEq, true_and] at h'
    rw [h'.1, h'.2]
  · rw [ModuleCat.epi_iff_surjective]
    intro u
    exact ⟨((0 : G.X n), u, (0 : L.X (n - 1))), rfl⟩

/-! ### The comparison along a change of local conditions -/

variable {L ι ι'}

/-- **The comparison of Selmer complexes along a map of local conditions over `L`**
(tex 3953–3957): `(a, u, x) ↦ (a, φ u, x)`. Definition. -/
def selChange (φ : GHom U U') (hφ : ∀ (n m : ℤ) (h : n = m) (u : U.X n),
    ι'.f n m h (φ.f n n rfl u) = ι.f n m h u) :
    (selCx (selDataOf G L res U ι)).toCC ⟶ (selCx (selDataOf G L res U' ι')).toCC where
  f n := ModuleCat.ofHom
    { toFun := fun c => (c.1, φ.f n n rfl c.2.1, c.2.2)
      map_add' := fun c c' => by simp
      map_smul' := fun r c => by simp }
  comm' i j hij := by
    have h : i + 1 = j := hij
    ext ⟨a, u, x⟩
    change ((selCx (selDataOf G L res U' ι')).toCC.d i j).hom (a, φ.f i i rfl u, x) =
      (fun c : selT (selDataOf G L res U ι) j => ((c.1, φ.f j j rfl c.2.1, c.2.2) :
        selT (selDataOf G L res U' ι') j))
        (((selCx (selDataOf G L res U ι)).toCC.d i j).hom (a, u, x))
    erw [GCx.toCC_d_hom _ _ _ h, GCx.toCC_d_hom _ _ _ h]
    change (G.d i j h a, U'.d i j h (φ.f i i rfl u), res.f i (j - 1) _ a -
        ι'.f i (j - 1) _ (φ.f i i rfl u) - L.d (i - 1) (j - 1) _ x) =
      (G.d i j h a, φ.f j j rfl (U.d i j h u), res.f i (j - 1) _ a - ι.f i (j - 1) _ u -
        L.d (i - 1) (j - 1) _ x)
    rw [hφ, φ.comm i j i j rfl h h rfl u]

/-- The identity is a quasi-isomorphism. PROVED. -/
theorem quasiIso_id' {C : Type*} [Category C] [Abelian C] (X : CochainComplex C ℤ) :
    QuasiIso (𝟙 X) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap, HomologicalComplex.homologyMap_id]
  infer_instance

/-- The morphism of short exact sequences: identity on `Cone(G → L)[−1]`, the comparison in the
middle, `φ` on the conditions. Definition. -/
def selSESMap (φ : GHom U U') (hφ : ∀ (n m : ℤ) (h : n = m) (u : U.X n),
    ι'.f n m h (φ.f n n rfl u) = ι.f n m h u) : selSES G L res ι ⟶ selSES G L res ι' where
  τ₁ := 𝟙 _
  τ₂ := selChange G res φ hφ
  τ₃ := GHom.toCC φ
  comm₁₂ := by
    ext n ⟨a, x⟩
    change ((a, (0 : U'.X n), x) : selT (selDataOf G L res U' ι') n) = (a, φ.f n n rfl 0, x)
    rw [map_zero]
  comm₂₃ := by
    ext n ⟨a, u, x⟩
    rfl

/-- **The comparison of Selmer complexes along a quasi-isomorphism of local conditions is a
quasi-isomorphism** (tex 3953–3957). PROVED. -/
theorem quasiIso_selChange (φ : GHom U U') (hφ : ∀ (n m : ℤ) (h : n = m) (u : U.X n),
    ι'.f n m h (φ.f n n rfl u) = ι.f n m h u) (hq : QuasiIso (GHom.toCC φ)) :
    QuasiIso (selChange G res φ hφ) :=
  quasiIso_τ₂ (selSESMap G res φ hφ) (selSES_shortExact G L res ι) (selSES_shortExact G L res ι')
    (quasiIso_id' _) hq

/-- A map between acyclic complexes is a quasi-isomorphism. PROVED. -/
theorem quasiIso_of_acyclic {C : Type*} [Category C] [Abelian C] {X Y : CochainComplex C ℤ}
    (f : X ⟶ Y) (hX : X.Acyclic) (hY : Y.Acyclic) : QuasiIso f := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have h1 := (HomologicalComplex.exactAt_iff_isZero_homology _ _).mp (hX n)
  have h2 := (HomologicalComplex.exactAt_iff_isZero_homology _ _).mp (hY n)
  exact ⟨⟨0, h1.eq_of_src _ _, h2.eq_of_src _ _⟩⟩

/-- **Local vanishing gives the comparison** (tex 3925–3957): if both condition complexes are
acyclic, the comparison of Selmer complexes is a quasi-isomorphism. PROVED. -/
theorem quasiIso_selChange_of_acyclic (φ : GHom U U') (hφ : ∀ (n m : ℤ) (h : n = m) (u : U.X n),
    ι'.f n m h (φ.f n n rfl u) = ι.f n m h u) (hU : U.toCC.Acyclic) (hU' : U'.toCC.Acyclic) :
    QuasiIso (selChange G res φ hφ) :=
  quasiIso_selChange G res φ hφ (quasiIso_of_acyclic _ hU hU')

/-- **The full/Kummer quotients are acyclic, so the comparison is a quasi-isomorphism**
(tex 3925–3957): if `0 → U → U' → Q → 0` is short exact, with first map `φ`, and `Q` is acyclic,
the comparison of Selmer complexes is a quasi-isomorphism. PROVED. -/
theorem quasiIso_selChange_of_acyclic_quotient (φ : GHom U U')
    (hφ : ∀ (n m : ℤ) (h : n = m) (u : U.X n), ι'.f n m h (φ.f n n rfl u) = ι.f n m h u)
    {Q : CochainComplex (ModuleCat.{u} S) ℤ} (g : U'.toCC ⟶ Q) (hw : GHom.toCC φ ≫ g = 0)
    (hT : (ShortComplex.mk _ _ hw).ShortExact) (hQ : Q.Acyclic) :
    QuasiIso (selChange G res φ hφ) :=
  quasiIso_selChange G res φ hφ (quasiIso_f_of_acyclic_X₃ hT hQ)

end ZInQ.Contrib.OneProof.MsLemma88
