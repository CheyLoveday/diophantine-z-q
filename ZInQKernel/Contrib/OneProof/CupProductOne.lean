import ZInQKernel.Contrib.OneProof.GaloisRestrictionExt
import ZInQKernel.Contrib.OneProof.DiscreteModuleTensorHom

/-! # The cup product `H¹ × H^q → H^{q+1}` for discrete modules

Let `G` be a topological group and write `H^q(G, A) = Ext^q_{DiscMod G}(ℤ, A)`. For discrete
`G`-modules `A`, `B` with diagonal tensor product `A ⊗ B` (`tensObj`), we construct the cup
product in degrees `(1, q)` (Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields*, I §4;
Serre, *Galois Cohomology*, I.2.4)

  `cup₁ : H¹(G, A) × H^q(G, B) → H^{q+1}(G, A ⊗ B)`

and the pairing `pair₁₁ : H¹(G, A) × H¹(G, Hom(A, μ)) → H²(G, μ)` for `A` finitely generated.

## Construction (Yoneda, made choice-independent through cocycles)

A class `x ∈ Ext¹(ℤ, A)` is the class of an extension `0 → A → E → ℤ → 0`; since `ℤ` is free,
the extension splits over `ℤ`, so `0 → A ⊗ B → E ⊗ B → B → 0` stays exact, and
`δ_x ∈ Ext¹(B, A ⊗ B)` is its class; then `x ∪ y := y · δ_x` (Yoneda product). To see that
this is well defined and additive, we use the explicit models of these extensions:

* For a continuous crossed homomorphism `c : G → A` (`Cocycle A`:
  `c(gh) = c(g) + g c(h)`, `c = 0` on an open subgroup), `E_c = A × ℤ` with
  `g (a, n) = (g a + n c(g), n)` gives `κ(c) = [E_c] ∈ Ext¹(ℤ, A)` (`kappa`), and
  `E_c ⊗ B = (A ⊗ B) × B` with `g (t, b) = (g t + c(g) ⊗ g b, g b)` gives
  `δ(c, B) ∈ Ext¹(B, A ⊗ B)` (`deltaCls`). Both are special cases of one twisted-extension
  construction (`ExtData`).
* Comparison with an injective embedding `A ↪ I(A)` (`kappa_eq_of_lift`) shows that `κ` is
  onto (`kappa_surjective`) and that `κ(c) = κ(c')` forces `c - c'` to be a coboundary
  (`exists_cobdry_of_kappa_eq`); with `κ(g ↦ g a - a) = 0` (`kappa_cobdry`) this is
  `H¹(G, A) = Z¹/B¹`.
* `δ(−, B)` is additive (`deltaCls_add`, by naturality applied to `c ⊕ c' : G → A × A` and
  the sum map `A × A → A`) and kills coboundaries (the extension splits,
  `deltaCls_cobdry`); hence it descends to an additive map
  `deltaOne A B : Ext¹(ℤ, A) →+ Ext¹(B, A ⊗ B)` with `deltaOne (κ c) = δ(c, B)`
  (`deltaOne_kappa`). Then `cup₁ x y := y.comp (deltaOne A B x)`.

## Results

* biadditivity: `cup₁_add_left`, `cup₁_add_right`, bundled as `cupOne`;
* naturality: `cup₁_comp_mk₀_left`, `cup₁_comp_mk₀_right`, and
  `cup₁_extMap : f_* x ∪ k_* y = (f ⊗ k)_* (x ∪ y)`;
* restriction along a continuous homomorphism `φ : H →ₜ* G` (`resExt_cup₁`):
  `res (x ∪ y) = res x ∪ res y` through `φ^*(A ⊗ B) ≅ φ^* A ⊗ φ^* B` (`tensPullbackIso`);
* the pairing `pair₁₁ μ x y := ev_*(x ∪ y)` with `ev : A ⊗ Hom(A, μ) → μ` (`evalHom`),
  biadditive, and natural in `A` (`pair₁₁_extMap`): for `f : A ⟶ A'` and the dual map
  `f^D = ihomPre f : Hom(A', μ) → Hom(A, μ)`, `⟨f_* x, y'⟩ = ⟨x, (f^D)_* y'⟩`.

Graded commutativity is not treated here.
-/

universe w' u

open CategoryTheory Limits Abelian TensorProduct ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.HochschildSerre ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.ProcyclicCohomology
  ZInQ.Contrib.TopDegreeDescent

noncomputable section

namespace ZInQ.Contrib.GaloisPT

section ExtData

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Data of a twisted extension `0 → C → C × B → B → 0`: the action on `C × B` is
`g (t, b) = (g t + γ g b, g b)`. -/
structure ExtData (C B : DiscMod G) where
  /-- The twisting maps. -/
  γ : G → B.obj.V →+ C.obj.V
  map_mul : ∀ (g h : G) (b : B.obj.V),
    γ (g * h) b = γ g ((B.obj.ρ h).asHom.hom b) + (C.obj.ρ g).asHom.hom (γ h b)
  locally_zero : ∀ b : B.obj.V, ∃ H : Subgroup G, IsOpen (H : Set G) ∧ ∀ g ∈ H, γ g b = 0

namespace ExtData

variable {C B : DiscMod G} (D : ExtData C B)

omit [IsTopologicalGroup G] in
lemma γ_one (b : B.obj.V) : D.γ 1 b = 0 := by
  have h := D.map_mul 1 1 b
  rw [mul_one, rho_one_apply, rho_one_apply] at h
  have h' : D.γ 1 b + 0 = D.γ 1 b + D.γ 1 b := by rw [add_zero]; exact h
  exact (add_left_cancel h').symm

/-- The action of `g` on `C × B`. -/
def rhoHom (g : G) : C.obj.V × B.obj.V →+ C.obj.V × B.obj.V where
  toFun p := ((C.obj.ρ g).asHom.hom p.1 + D.γ g p.2, (B.obj.ρ g).asHom.hom p.2)
  map_zero' := by simp
  map_add' p q := Prod.ext (by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel)
    (by simp only [Prod.snd_add, map_add])

omit [IsTopologicalGroup G] in
lemma rhoHom_apply (g : G) (p : C.obj.V × B.obj.V) :
    D.rhoHom g p = ((C.obj.ρ g).asHom.hom p.1 + D.γ g p.2, (B.obj.ρ g).asHom.hom p.2) := rfl

/-- `C × B` with the twisted action. -/
def action : Action AddCommGrpCat.{u} G where
  V := AddCommGrpCat.of (C.obj.V × B.obj.V)
  ρ :=
    { toFun := fun g => End.of (AddCommGrpCat.ofHom (D.rhoHom g))
      map_one' := by
        have h : D.rhoHom 1 = AddMonoidHom.id _ := AddMonoidHom.ext fun p => by
          rw [rhoHom_apply, rho_one_apply, rho_one_apply, D.γ_one, add_zero]
          rfl
        rw [h]
        rfl
      map_mul' := fun a b => by
        have h : D.rhoHom (a * b) = (D.rhoHom a).comp (D.rhoHom b) := AddMonoidHom.ext fun p => by
          rw [AddMonoidHom.comp_apply, rhoHom_apply, rhoHom_apply, rhoHom_apply, rho_mul_apply,
            rho_mul_apply, D.map_mul, map_add]
          refine Prod.ext ?_ rfl
          change _ + (_ + _) = _ + _ + _
          abel
        rw [h]
        rfl }

omit [IsTopologicalGroup G] in
lemma action_ρ_apply (g : G) (p : C.obj.V × B.obj.V) :
    (D.action.ρ g).asHom.hom p = D.rhoHom g p := rfl

lemma action_isDiscrete : IsDiscreteAction G D.action := by
  intro (p : C.obj.V × B.obj.V)
  apply isOpen_stab_of_exists
  obtain ⟨H, hH, hγ⟩ := D.locally_zero p.2
  refine ⟨stabSubgroup C.obj p.1 ⊓ stabSubgroup B.obj p.2 ⊓ H,
    exists_open_inf (exists_open_inf (C.isOpen_stab p.1) (B.isOpen_stab p.2)) hH,
    fun g hg => ?_⟩
  change D.rhoHom g p = p
  rw [rhoHom_apply, hγ g hg.2, add_zero,
    show (C.obj.ρ g).asHom.hom p.1 = p.1 from hg.1.1,
    show (B.obj.ρ g).asHom.hom p.2 = p.2 from hg.1.2]

/-- The middle term `C × B` of the extension, as a discrete module. -/
def mid : DiscMod G := DiscMod.mk _ D.action_isDiscrete

/-- The inclusion `C → C × B`. -/
def inl : C ⟶ D.mid :=
  DiscMod.homMk
    { hom := AddCommGrpCat.ofHom (AddMonoidHom.inl _ _)
      comm := fun g => by
        ext t
        change ((C.obj.ρ g).asHom.hom t, 0) = D.rhoHom g (t, 0)
        rw [rhoHom_apply, map_zero, map_zero, add_zero] }

/-- The projection `C × B → B`. -/
def snd : D.mid ⟶ B :=
  DiscMod.homMk
    { hom := AddCommGrpCat.ofHom (AddMonoidHom.snd _ _)
      comm := fun _ => rfl }

lemma inl_apply (t : C.obj.V) : D.inl.hom.hom.hom t = (t, 0) := rfl

lemma snd_apply (p : D.mid.obj.V) : D.snd.hom.hom.hom p = (show C.obj.V × B.obj.V from p).2 :=
  rfl

/-- The short complex `C → C × B → B`. -/
def sc : ShortComplex (DiscMod G) :=
  ShortComplex.mk D.inl D.snd (by ext t; rfl)

lemma sc_shortExact : D.sc.ShortExact where
  exact := by
    rw [← ShortComplex.exact_map_iff_of_faithful _ (forgetDisc G), ShortComplex.ab_exact_iff]
    intro p hp
    exact ⟨(show C.obj.V × B.obj.V from p).1, Prod.ext rfl hp.symm⟩
  mono_f := (forgetDisc G).mono_of_mono_map
    ((AddCommGrpCat.mono_iff_injective _).2 (fun a b h => congrArg Prod.fst h))
  epi_g := (forgetDisc G).epi_of_epi_map
    ((AddCommGrpCat.epi_iff_surjective _).2 (fun b => ⟨((0 : C.obj.V), b), rfl⟩))

/-- The extension class `[C × B] ∈ Ext¹(B, C)`. -/
def cls [HasExt.{w'} (DiscMod G)] : Ext.{w'} B C 1 := D.sc_shortExact.extClass

/-- A section of `C × B → B` kills the extension class. -/
lemma cls_eq_zero_of_section [HasExt.{w'} (DiscMod G)] (s : B ⟶ D.mid) (hs : s ≫ D.snd = 𝟙 B) :
    (D.cls : Ext.{w'} B C 1) = 0 := by
  have h0 : (Ext.mk₀ D.sc.g).comp D.sc_shortExact.extClass (zero_add 1) = 0 :=
    D.sc_shortExact.comp_extClass
  have h1 : (Ext.mk₀ (s ≫ D.snd)).comp (D.cls : Ext.{w'} B C 1) (zero_add 1) = 0 := by
    rw [← Ext.mk₀_comp_mk₀_assoc]
    change (Ext.mk₀ s).comp ((Ext.mk₀ D.sc.g).comp D.sc_shortExact.extClass (zero_add 1))
      (zero_add 1) = 0
    rw [h0]
    exact Ext.comp_zero _ _ _ _ _
  rw [hs, Ext.mk₀_id_comp] at h1
  exact h1

variable {C' B' : DiscMod G} {D}

/-- The map of middle terms induced by compatible maps `f : C ⟶ C'`, `k : B ⟶ B'`. -/
def midMap (D' : ExtData C' B') (f : C ⟶ C') (k : B ⟶ B')
    (hfk : ∀ g b, f.hom.hom.hom (D.γ g b) = D'.γ g (k.hom.hom.hom b)) : D.mid ⟶ D'.mid :=
  DiscMod.homMk
    { hom := AddCommGrpCat.ofHom (AddMonoidHom.prodMap f.hom.hom.hom k.hom.hom.hom)
      comm := fun g => by
        ext p
        change AddMonoidHom.prodMap f.hom.hom.hom k.hom.hom.hom (D.rhoHom g p) =
          D'.rhoHom g (AddMonoidHom.prodMap f.hom.hom.hom k.hom.hom.hom p)
        refine Prod.ext ?_ ?_
        · change f.hom.hom.hom ((C.obj.ρ g).asHom.hom (show C.obj.V × B.obj.V from p).1 +
              D.γ g (show C.obj.V × B.obj.V from p).2) =
            (C'.obj.ρ g).asHom.hom (f.hom.hom.hom (show C.obj.V × B.obj.V from p).1) +
              D'.γ g (k.hom.hom.hom (show C.obj.V × B.obj.V from p).2)
          rw [map_add, hom_ρ_apply f.hom, hfk]
        · exact hom_ρ_apply k.hom g _ }

/-- The morphism of short complexes induced by compatible maps. -/
def scMap (D' : ExtData C' B') (f : C ⟶ C') (k : B ⟶ B')
    (hfk : ∀ g b, f.hom.hom.hom (D.γ g b) = D'.γ g (k.hom.hom.hom b)) : D.sc ⟶ D'.sc where
  τ₁ := f
  τ₂ := midMap D' f k hfk
  τ₃ := k
  comm₁₂ := by
    ext t
    exact Prod.ext rfl (map_zero k.hom.hom.hom).symm
  comm₂₃ := by
    ext p
    rfl

/-- Naturality of the extension class. -/
lemma cls_naturality [HasExt.{w'} (DiscMod G)] (D' : ExtData C' B') (f : C ⟶ C') (k : B ⟶ B')
    (hfk : ∀ g b, f.hom.hom.hom (D.γ g b) = D'.γ g (k.hom.hom.hom b)) :
    (D.cls : Ext.{w'} B C 1).comp (Ext.mk₀ f) (add_zero 1) =
      (Ext.mk₀ k).comp D'.cls (zero_add 1) :=
  ShortComplex.ShortExact.extClass_naturality _ _ (scMap D' f k hfk)

end ExtData

end ExtData

section Cocycles

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A continuous `1`-cocycle (crossed homomorphism) `c : G → A`, `c(gh) = c(g) + g c(h)`,
vanishing on an open subgroup. -/
structure Cocycle (A : DiscMod G) where
  /-- The underlying function. -/
  toFun : G → A.obj.V
  map_mul : ∀ g h : G, toFun (g * h) = toFun g + (A.obj.ρ g).asHom.hom (toFun h)
  locally_zero : ∃ H : Subgroup G, IsOpen (H : Set G) ∧ ∀ g ∈ H, toFun g = 0

namespace Cocycle

variable {A A' : DiscMod G}

omit [IsTopologicalGroup G] in
lemma ext' {c c' : Cocycle A} (h : ∀ g, c.toFun g = c'.toFun g) : c = c' := by
  cases c
  cases c'
  congr
  exact funext h

/-- The sum of two cocycles. -/
def add (c c' : Cocycle A) : Cocycle A where
  toFun g := c.toFun g + c'.toFun g
  map_mul g h := by
    rw [c.map_mul, c'.map_mul, map_add]
    abel
  locally_zero := by
    obtain ⟨H, hH, hc⟩ := c.locally_zero
    obtain ⟨H', hH', hc'⟩ := c'.locally_zero
    exact ⟨H ⊓ H', exists_open_inf hH hH', fun g hg => by rw [hc g hg.1, hc' g hg.2, add_zero]⟩

/-- The image `f ∘ c` of a cocycle under a morphism `f : A ⟶ A'`. -/
def map (c : Cocycle A) (f : A ⟶ A') : Cocycle A' where
  toFun g := f.hom.hom.hom (c.toFun g)
  map_mul g h := by rw [c.map_mul, map_add, hom_ρ_apply f.hom]
  locally_zero := by
    obtain ⟨H, hH, hc⟩ := c.locally_zero
    exact ⟨H, hH, fun g hg => by rw [hc g hg, map_zero]⟩

/-- The coboundary `g ↦ g a - a`. -/
def cobdry (a : A.obj.V) : Cocycle A where
  toFun g := (A.obj.ρ g).asHom.hom a - a
  map_mul g h := by
    rw [rho_mul_apply, map_sub]
    abel
  locally_zero := ⟨stabSubgroup A.obj a, A.isOpen_stab a,
    fun g hg => by rw [show (A.obj.ρ g).asHom.hom a = a from hg, sub_self]⟩

end Cocycle

end Cocycles

section Data

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The map `M ⊗ k : M ⊗ X ⟶ M ⊗ Y`. -/
def tensMapR (M : DiscMod G) {X Y : DiscMod G} (k : X ⟶ Y) : tensObj M X ⟶ tensObj M Y :=
  DiscMod.homMk
    { hom := AddCommGrpCat.ofHom (k.hom.hom.hom.toIntLinearMap.lTensor M.obj.V).toAddMonoidHom
      comm := fun g => tens_hom_ext (A := M.obj.V) (B := X.obj.V) (fun m x => by
        change (M.obj.ρ g).asHom.hom m ⊗ₜ k.hom.hom.hom ((X.obj.ρ g).asHom.hom x) =
          (M.obj.ρ g).asHom.hom m ⊗ₜ (Y.obj.ρ g).asHom.hom (k.hom.hom.hom x)
        rw [hom_ρ_apply k.hom g x]) }

lemma tensMapR_tmul (M : DiscMod G) {X Y : DiscMod G} (k : X ⟶ Y) (m : M.obj.V) (x : X.obj.V) :
    (tensMapR M k).hom.hom.hom (m ⊗ₜ x) = m ⊗ₜ k.hom.hom.hom x := rfl

/-- The tensor product `f ⊗ k : A ⊗ B ⟶ A' ⊗ B'` of two morphisms. -/
def tensHom {A A' B B' : DiscMod G} (f : A ⟶ A') (k : B ⟶ B') : tensObj A B ⟶ tensObj A' B' :=
  tensMapR A k ≫ tensMap f B'

lemma tensHom_tmul {A A' B B' : DiscMod G} (f : A ⟶ A') (k : B ⟶ B') (a : A.obj.V)
    (b : B.obj.V) : (tensHom f k).hom.hom.hom (a ⊗ₜ b) = f.hom.hom.hom a ⊗ₜ k.hom.hom.hom b :=
  rfl

lemma tensHom_eq' {A A' B B' : DiscMod G} (f : A ⟶ A') (k : B ⟶ B') :
    tensHom f k = tensMap f B ≫ tensMapR A' k :=
  tensObj_hom_ext (fun _ _ => rfl)

variable {A : DiscMod G}

/-- The extension `E_c = A × ℤ` of `ℤ` by `A` attached to a cocycle `c`:
`g (a, n) = (g a + n c(g), n)`. -/
def kappaData (c : Cocycle A) : ExtData A (trivialZDisc G) where
  γ g := (zmultiplesHom A.obj.V (c.toFun g)).comp AddEquiv.ulift.toAddMonoidHom
  map_mul g h n := by
    change n.down • c.toFun (g * h) = n.down • c.toFun g + (A.obj.ρ g).asHom.hom (n.down • c.toFun h)
    rw [c.map_mul, smul_add, map_zsmul]
  locally_zero n := by
    obtain ⟨H, hH, hc⟩ := c.locally_zero
    refine ⟨H, hH, fun g hg => ?_⟩
    change n.down • c.toFun g = 0
    rw [hc g hg, smul_zero]

omit [IsTopologicalGroup G] in
lemma kappaData_γ (c : Cocycle A) (g : G) (n : ULift.{u} ℤ) :
    (kappaData c).γ g n = n.down • c.toFun g := rfl

/-- The extension `0 → A ⊗ B → (A ⊗ B) × B → B → 0` attached to a cocycle `c`:
`g (t, b) = (g t + c(g) ⊗ g b, g b)`; it is `E_c ⊗ B`. -/
def deltaData (c : Cocycle A) (B : DiscMod G) : ExtData (tensObj A B) B where
  γ g := (TensorProduct.mk ℤ A.obj.V B.obj.V (c.toFun g)).toAddMonoidHom.comp
    (B.obj.ρ g).asHom.hom
  map_mul g h b := by
    change c.toFun (g * h) ⊗ₜ (B.obj.ρ (g * h)).asHom.hom b =
      c.toFun g ⊗ₜ (B.obj.ρ g).asHom.hom ((B.obj.ρ h).asHom.hom b) +
        (A.obj.ρ g).asHom.hom (c.toFun h) ⊗ₜ (B.obj.ρ g).asHom.hom ((B.obj.ρ h).asHom.hom b)
    rw [c.map_mul, rho_mul_apply, add_tmul]
    rfl
  locally_zero b := by
    obtain ⟨H, hH, hc⟩ := c.locally_zero
    refine ⟨H, hH, fun g hg => ?_⟩
    change c.toFun g ⊗ₜ (B.obj.ρ g).asHom.hom b = 0
    rw [hc g hg, zero_tmul]

lemma deltaData_γ (c : Cocycle A) (B : DiscMod G) (g : G) (b : B.obj.V) :
    (deltaData c B).γ g b = c.toFun g ⊗ₜ (B.obj.ρ g).asHom.hom b := rfl

/-- The product `A × A'` with the diagonal action (the untwisted extension). -/
def zeroData (A A' : DiscMod G) : ExtData A A' where
  γ _ := 0
  map_mul _ _ _ := by simp
  locally_zero _ := ⟨⊤, isOpen_univ, fun _ _ => rfl⟩

/-- The first projection `A × A' ⟶ A`. -/
def prodFst (A A' : DiscMod G) : (zeroData A A').mid ⟶ A :=
  DiscMod.homMk
    { hom := AddCommGrpCat.ofHom (AddMonoidHom.fst _ _)
      comm := fun g => by
        ext p
        change ((A.obj.ρ g).asHom.hom (show A.obj.V × A'.obj.V from p).1 + 0) = _
        rw [add_zero]
        rfl }

/-- The pair `(c, c')` as a cocycle with values in `A × A`. -/
def Cocycle.pair (c c' : Cocycle A) : Cocycle (zeroData A A).mid where
  toFun g := ((c.toFun g, c'.toFun g) : A.obj.V × A.obj.V)
  map_mul g h := by
    change ((c.toFun (g * h), c'.toFun (g * h)) : A.obj.V × A.obj.V) =
      (c.toFun g + ((A.obj.ρ g).asHom.hom (c.toFun h) + 0), c'.toFun g +
        (A.obj.ρ g).asHom.hom (c'.toFun h))
    rw [add_zero, c.map_mul, c'.map_mul]
  locally_zero := by
    obtain ⟨H, hH, hc⟩ := c.locally_zero
    obtain ⟨H', hH', hc'⟩ := c'.locally_zero
    exact ⟨H ⊓ H', exists_open_inf hH hH', fun g hg => by
      change ((c.toFun g, c'.toFun g) : A.obj.V × A.obj.V) = (0, 0)
      rw [hc g hg.1, hc' g hg.2]⟩

lemma Cocycle.pair_map_fst (c c' : Cocycle A) : (c.pair c').map (prodFst A A) = c :=
  Cocycle.ext' (fun _ => rfl)

lemma Cocycle.pair_map_snd (c c' : Cocycle A) : (c.pair c').map (zeroData A A).snd = c' :=
  Cocycle.ext' (fun _ => rfl)

lemma Cocycle.pair_map_add (c c' : Cocycle A) :
    (c.pair c').map (prodFst A A + (zeroData A A).snd) = c.add c' :=
  Cocycle.ext' (fun _ => rfl)

end Data

section Classes

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [HasExt.{w'} (DiscMod G)] {A A' : DiscMod G}

/-- The class `κ(c) = [E_c] ∈ Ext¹(ℤ, A) = H¹(G, A)` of a cocycle. -/
def kappa (c : Cocycle A) : Ext.{w'} (trivialZDisc G) A 1 := (kappaData c).cls

/-- The class `δ(c, B) = [E_c ⊗ B] ∈ Ext¹(B, A ⊗ B)` of a cocycle. -/
def deltaCls (c : Cocycle A) (B : DiscMod G) : Ext.{w'} B (tensObj A B) 1 := (deltaData c B).cls

/-- `κ(f ∘ c) = f_* κ(c)`. -/
lemma kappa_map (c : Cocycle A) (f : A ⟶ A') :
    (kappa (c.map f) : Ext.{w'} _ _ 1) = (kappa c).comp (Ext.mk₀ f) (add_zero 1) :=
  ((ExtData.cls_naturality (D := kappaData c) (kappaData (c.map f)) f (𝟙 _) (fun g n =>
    map_zsmul f.hom.hom.hom n.down (c.toFun g))).trans (Ext.mk₀_id_comp _)).symm

/-- `δ(f ∘ c, B) = (f ⊗ B)_* δ(c, B)`. -/
lemma deltaCls_map (c : Cocycle A) (f : A ⟶ A') (B : DiscMod G) :
    (deltaCls (c.map f) B : Ext.{w'} _ _ 1) =
      (deltaCls c B).comp (Ext.mk₀ (tensMap f B)) (add_zero 1) :=
  ((ExtData.cls_naturality (D := deltaData c B) (deltaData (c.map f) B) (tensMap f B) (𝟙 _)
    (fun _ _ => rfl)).trans (Ext.mk₀_id_comp _)).symm

/-- `k^* δ(c, B') = (A ⊗ k)_* δ(c, B)` for `k : B ⟶ B'`. -/
lemma deltaCls_mapR (c : Cocycle A) {B B' : DiscMod G} (k : B ⟶ B') :
    (Ext.mk₀ k).comp (deltaCls c B' : Ext.{w'} _ _ 1) (zero_add 1) =
      (deltaCls c B).comp (Ext.mk₀ (tensMapR A k)) (add_zero 1) :=
  (ExtData.cls_naturality (D := deltaData c B) (deltaData c B') (tensMapR A k) k
    (fun g b => by rw [deltaData_γ, deltaData_γ, tensMapR_tmul, hom_ρ_apply k.hom])).symm

/-- Additivity of `κ`. -/
lemma kappa_add (c c' : Cocycle A) :
    (kappa (c.add c') : Ext.{w'} _ _ 1) = kappa c + kappa c' := by
  rw [← Cocycle.pair_map_add c c', kappa_map, Ext.mk₀_add, Ext.comp_add, ← kappa_map,
    ← kappa_map, Cocycle.pair_map_fst, Cocycle.pair_map_snd]

/-- Additivity of `δ(−, B)`. -/
lemma deltaCls_add (c c' : Cocycle A) (B : DiscMod G) :
    (deltaCls (c.add c') B : Ext.{w'} _ _ 1) = deltaCls c B + deltaCls c' B := by
  rw [← Cocycle.pair_map_add c c', deltaCls_map,
    show tensMap (prodFst A A + (zeroData A A).snd) B =
      tensMap (prodFst A A) B + tensMap (zeroData A A).snd B from (tensFunctor B).map_add,
    Ext.mk₀_add, Ext.comp_add, ← deltaCls_map, ← deltaCls_map, Cocycle.pair_map_fst,
    Cocycle.pair_map_snd]

/-- The splitting `b ↦ (-(a ⊗ b), b)` of the extension attached to a coboundary. -/
def cobdrySection (a : A.obj.V) (B : DiscMod G) : B ⟶ (deltaData (Cocycle.cobdry a) B).mid :=
  DiscMod.homMk
    { hom := AddCommGrpCat.ofHom (AddMonoidHom.prod
        (-(TensorProduct.mk ℤ A.obj.V B.obj.V a).toAddMonoidHom) (AddMonoidHom.id _))
      comm := fun g => by
        ext b
        refine Prod.ext ?_ rfl
        change -(a ⊗ₜ[ℤ] (B.obj.ρ g).asHom.hom b) =
          ((deltaData (Cocycle.cobdry a) B).rhoHom g (-(a ⊗ₜ[ℤ] b), b)).1
        rw [ExtData.rhoHom_apply, deltaData_γ]
        dsimp only
        erw [map_neg]
        change -(a ⊗ₜ[ℤ] (B.obj.ρ g).asHom.hom b) =
          -((A.obj.ρ g).asHom.hom a ⊗ₜ[ℤ] (B.obj.ρ g).asHom.hom b) +
            ((A.obj.ρ g).asHom.hom a - a) ⊗ₜ (B.obj.ρ g).asHom.hom b
        rw [sub_tmul]
        abel }

/-- Coboundaries give split extensions: `δ(g ↦ g a - a, B) = 0`. -/
lemma deltaCls_cobdry (a : A.obj.V) (B : DiscMod G) :
    (deltaCls (Cocycle.cobdry a) B : Ext.{w'} _ _ 1) = 0 :=
  ExtData.cls_eq_zero_of_section _ (cobdrySection a B) (by ext b; rfl)

/-- The splitting `n ↦ (-n a, n)` of `E_c` for a coboundary `c = (g ↦ g a - a)`. -/
def cobdrySectionK (a : A.obj.V) : trivialZDisc G ⟶ (kappaData (Cocycle.cobdry a)).mid :=
  DiscMod.homMk
    { hom := AddCommGrpCat.ofHom (AddMonoidHom.prod
        (-((zmultiplesHom A.obj.V a).comp AddEquiv.ulift.toAddMonoidHom)) (AddMonoidHom.id _))
      comm := fun g => by
        ext n
        refine Prod.ext ?_ rfl
        change -(n.down • a) = (A.obj.ρ g).asHom.hom (-(n.down • a)) +
          n.down • ((A.obj.ρ g).asHom.hom a - a)
        rw [map_neg, map_zsmul, smul_sub]
        abel }

/-- Coboundaries have trivial class: `κ(g ↦ g a - a) = 0`. -/
lemma kappa_cobdry (a : A.obj.V) : (kappa (Cocycle.cobdry a) : Ext.{w'} _ _ 1) = 0 :=
  ExtData.cls_eq_zero_of_section _ (cobdrySectionK a) (by ext n; rfl)

end Classes

section Comparison

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [HasExt.{w'} (DiscMod G)] (A : DiscMod G)

/-- `0 → A → I(A) → I(A)/A → 0`, with `I(A)` injective. -/
abbrev injSC : ShortComplex (DiscMod G) :=
  ShortComplex.mk (Injective.ι A) (cokernel.π (Injective.ι A)) (cokernel.condition _)

omit [HasExt.{w'} (DiscMod G)] in
lemma injSC_shortExact : (injSC A).ShortExact :=
  { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }

variable {A}

/-- The map `ℤ → M`, `n ↦ n m`, for a `G`-invariant `m`. -/
def ofInv {M : DiscMod G} (m : M.obj.V) (hm : ∀ σ : G, (M.obj.ρ σ).asHom.hom m = m) :
    trivialZDisc G ⟶ M :=
  DiscMod.homMk
    { hom := AddCommGrpCat.ofHom ((zmultiplesHom M.obj.V m).comp AddEquiv.ulift.toAddMonoidHom)
      comm := fun σ => by
        ext ⟨k⟩
        change (k • m : M.obj.V) = (M.obj.ρ σ).asHom.hom (k • m)
        rw [map_zsmul, hm σ] }

omit [IsTopologicalGroup G] [HasExt.{w'} (DiscMod G)] in
/-- Maps out of `ℤ` are determined by the image of `1`. -/
lemma trivial_hom_ext {M : DiscMod G} {f f' : trivialZDisc G ⟶ M}
    (h : f.hom.hom.hom (ULift.up 1) = f'.hom.hom.hom (ULift.up 1)) : f = f' := by
  ext ⟨k⟩
  have e : (ULift.up k : ULift.{u} ℤ) = k • ULift.up 1 := by
    ext
    simp
  change f.hom.hom.hom (ULift.up k) = f'.hom.hom.hom (ULift.up k)
  rw [e]
  exact (map_zsmul f.hom.hom.hom k _).trans
    ((congrArg (k • ·) h).trans (map_zsmul f'.hom.hom.hom k _).symm)

omit [IsTopologicalGroup G] [HasExt.{w'} (DiscMod G)] in
lemma ofInv_apply {M : DiscMod G} (m : M.obj.V) (hm : ∀ σ : G, (M.obj.ρ σ).asHom.hom m = m)
    (n : ULift.{u} ℤ) : (ofInv m hm).hom.hom.hom n = n.down • m := rfl

omit [HasExt.{w'} (DiscMod G)] in
lemma π_ι_apply (a : A.obj.V) :
    (cokernel.π (Injective.ι A)).hom.hom.hom ((Injective.ι A).hom.hom.hom a) = 0 :=
  discMod_comp_apply (S := injSC A) a

omit [HasExt.{w'} (DiscMod G)] in
lemma π_inv_of_lift (c : Cocycle A) (i : (Injective.under A).obj.V)
    (hi : ∀ σ, ((Injective.under A).obj.ρ σ).asHom.hom i =
      (Injective.ι A).hom.hom.hom (c.toFun σ) + i) (σ : G) :
    ((cokernel (Injective.ι A)).obj.ρ σ).asHom.hom ((cokernel.π (Injective.ι A)).hom.hom.hom i) =
      (cokernel.π (Injective.ι A)).hom.hom.hom i := by
  rw [← hom_ρ_apply (cokernel.π (Injective.ι A)).hom, hi, map_add, π_ι_apply, zero_add]

/-- The map `E_c → I(A)`, `(a, n) ↦ a + n i`, for `i` with `g i - i = c(g)`. -/
def liftMid (c : Cocycle A) (i : (Injective.under A).obj.V)
    (hi : ∀ σ, ((Injective.under A).obj.ρ σ).asHom.hom i =
      (Injective.ι A).hom.hom.hom (c.toFun σ) + i) :
    (kappaData c).mid ⟶ Injective.under A :=
  DiscMod.homMk
    { hom := AddCommGrpCat.ofHom (AddMonoidHom.coprod (Injective.ι A).hom.hom.hom
        ((zmultiplesHom _ i).comp AddEquiv.ulift.toAddMonoidHom))
      comm := fun σ => by
        ext p
        change (Injective.ι A).hom.hom.hom ((A.obj.ρ σ).asHom.hom
            (show A.obj.V × ULift.{u} ℤ from p).1 +
              (show A.obj.V × ULift.{u} ℤ from p).2.down • c.toFun σ) +
            (show A.obj.V × ULift.{u} ℤ from p).2.down • i =
          ((Injective.under A).obj.ρ σ).asHom.hom ((Injective.ι A).hom.hom.hom
            (show A.obj.V × ULift.{u} ℤ from p).1 + (show A.obj.V × ULift.{u} ℤ from p).2.down • i)
        rw [map_add, map_zsmul, hom_ρ_apply (Injective.ι A).hom, map_add, map_zsmul, hi, smul_add]
        abel }

/-- **Comparison with the injective embedding**: if `g i - i = c(g)` in `I(A)`, then
`κ(c) = δ(π i)` where `δ : H⁰(I(A)/A) → H¹(A)` is the connecting map. -/
lemma kappa_eq_of_lift (c : Cocycle A) (i : (Injective.under A).obj.V)
    (hi : ∀ σ, ((Injective.under A).obj.ρ σ).asHom.hom i =
      (Injective.ι A).hom.hom.hom (c.toFun σ) + i) :
    (kappa c : Ext.{w'} _ _ 1) =
      (Ext.mk₀ (ofInv _ (π_inv_of_lift c i hi))).comp (injSC_shortExact A).extClass
        (zero_add 1) := by
  let φ : (kappaData c).sc ⟶ injSC A :=
    { τ₁ := 𝟙 A
      τ₂ := liftMid c i hi
      τ₃ := ofInv _ (π_inv_of_lift c i hi)
      comm₁₂ := by
        ext a
        change (Injective.ι A).hom.hom.hom a =
          (Injective.ι A).hom.hom.hom a + (0 : ULift.{u} ℤ).down • i
        simp
      comm₂₃ := by
        ext p
        change (cokernel.π (Injective.ι A)).hom.hom.hom ((Injective.ι A).hom.hom.hom
            (show A.obj.V × ULift.{u} ℤ from p).1 + (show A.obj.V × ULift.{u} ℤ from p).2.down • i) =
          (show A.obj.V × ULift.{u} ℤ from p).2.down • (cokernel.π (Injective.ι A)).hom.hom.hom i
        rw [map_add, map_zsmul, π_ι_apply, zero_add] }
  have h := ShortComplex.ShortExact.extClass_naturality (kappaData c).sc_shortExact
    (injSC_shortExact A) φ
  exact (Ext.comp_mk₀_id _).symm.trans h

omit [HasExt.{w'} (DiscMod G)] in
/-- Every cocycle has a lift `i ∈ I(A)` with `g i - i = c(g)` (injectivity of `I(A)`). -/
lemma exists_lift (c : Cocycle A) : ∃ i : (Injective.under A).obj.V, ∀ σ,
    ((Injective.under A).obj.ρ σ).asHom.hom i = (Injective.ι A).hom.hom.hom (c.toFun σ) + i := by
  have : Mono (kappaData c).inl := (kappaData c).sc_shortExact.mono_f
  let φ := Injective.factorThru (Injective.ι A) (kappaData c).inl
  have hφ : (kappaData c).inl ≫ φ = Injective.ι A := Injective.comp_factorThru _ _
  let p0 : (kappaData c).mid.obj.V := ((0 : A.obj.V), ULift.up (1 : ℤ))
  refine ⟨φ.hom.hom.hom p0, fun σ => ?_⟩
  have key : ((kappaData c).mid.obj.ρ σ).asHom.hom p0 =
      (kappaData c).inl.hom.hom.hom (c.toFun σ) + p0 := by
    refine Prod.ext ?_ ?_
    · change (A.obj.ρ σ).asHom.hom 0 + (1 : ℤ) • c.toFun σ = c.toFun σ + 0
      rw [map_zero, one_zsmul, zero_add, add_zero]
    · exact (zero_add _).symm
  have e := hom_ρ_apply φ.hom σ p0
  rw [← e, key, map_add]
  congr 1
  exact congrArg (fun k => k.hom.hom.hom (c.toFun σ)) hφ

omit [HasExt.{w'} (DiscMod G)] in
lemma ι_injective : Function.Injective (Injective.ι A).hom.hom.hom :=
  discMod_injective_of_mono' (Injective.ι A)

variable (A) in
/-- **Every class in `H¹(G, A) = Ext¹(ℤ, A)` is the class of a cocycle extension.** -/
theorem kappa_surjective (x : Ext.{w'} (trivialZDisc G) A 1) : ∃ c : Cocycle A, kappa c = x := by
  have hx : x.comp (Ext.mk₀ (injSC A).f) (add_zero 1) = 0 := Ext.eq_zero_of_injective _
  obtain ⟨x₃, hx₃⟩ := Ext.covariant_sequence_exact₁ (trivialZDisc G) (injSC_shortExact A) x hx
    (zero_add 1)
  let g₀ : trivialZDisc G ⟶ cokernel (Injective.ι A) := Ext.homEquiv₀ x₃
  have hq₀ : ∀ σ, ((cokernel (Injective.ι A)).obj.ρ σ).asHom.hom (g₀.hom.hom.hom (ULift.up 1)) =
      g₀.hom.hom.hom (ULift.up 1) := fun σ => (hom_ρ_apply g₀.hom σ (ULift.up 1)).symm
  obtain ⟨i, hi⟩ := discMod_surjective_of_epi (cokernel.π (Injective.ι A))
    (g₀.hom.hom.hom (ULift.up 1))
  have hd : ∀ σ, (cokernel.π (Injective.ι A)).hom.hom.hom
      (((Injective.under A).obj.ρ σ).asHom.hom i - i) = 0 := fun σ => by
    rw [map_sub, hom_ρ_apply (cokernel.π (Injective.ι A)).hom, hi, hq₀, sub_self]
  choose cf hcf using fun σ => discMod_exact_apply (injSC_shortExact A).exact _ (hd σ)
  let c : Cocycle A :=
    { toFun := cf
      map_mul := fun g h => ι_injective (by
        change (Injective.ι A).hom.hom.hom (cf (g * h)) =
          (Injective.ι A).hom.hom.hom (cf g + (A.obj.ρ g).asHom.hom (cf h))
        rw [map_add, hom_ρ_apply (Injective.ι A).hom]
        change (Injective.ι A).hom.hom.hom (cf (g * h)) = (Injective.ι A).hom.hom.hom (cf g) +
          ((Injective.under A).obj.ρ g).asHom.hom ((Injective.ι A).hom.hom.hom (cf h))
        rw [hcf, hcf, hcf, map_sub, rho_mul_apply]
        abel)
      locally_zero := ⟨stabSubgroup _ i, (Injective.under A).isOpen_stab i, fun σ hσ =>
        ι_injective (by
          change (Injective.ι A).hom.hom.hom (cf σ) = (Injective.ι A).hom.hom.hom 0
          rw [hcf, map_zero, show ((Injective.under A).obj.ρ σ).asHom.hom i = i from hσ,
            sub_self])⟩ }
  have hlift : ∀ σ, ((Injective.under A).obj.ρ σ).asHom.hom i =
      (Injective.ι A).hom.hom.hom (c.toFun σ) + i := fun σ => by
    change _ = (Injective.ι A).hom.hom.hom (cf σ) + i
    rw [hcf, sub_add_cancel]
  refine ⟨c, ?_⟩
  rw [kappa_eq_of_lift c i hlift, ← hx₃]
  have hg : ofInv _ (π_inv_of_lift c i hlift) = g₀ := by
    refine trivial_hom_ext ?_
    rw [ofInv_apply]
    exact (one_zsmul _).trans hi
  rw [hg]
  exact congrArg (fun y => y.comp (injSC_shortExact A).extClass (zero_add 1))
    (Ext.mk₀_homEquiv₀_apply x₃)

/-- **Cocycles with the same class differ by a coboundary.** -/
theorem exists_cobdry_of_kappa_eq (c c' : Cocycle A)
    (h : (kappa c : Ext.{w'} _ _ 1) = kappa c') : ∃ a, c = c'.add (Cocycle.cobdry a) := by
  obtain ⟨i, hi⟩ := exists_lift c
  obtain ⟨i', hi'⟩ := exists_lift c'
  rw [kappa_eq_of_lift c i hi, kappa_eq_of_lift c' i' hi'] at h
  have h0 : (Ext.mk₀ (ofInv _ (π_inv_of_lift c i hi) - ofInv _ (π_inv_of_lift c' i' hi'))).comp
      ((injSC_shortExact A).extClass : Ext.{w'} _ _ 1) (zero_add 1) = 0 := by
    rw [sub_eq_add_neg, Ext.mk₀_add, Ext.mk₀_neg, Ext.add_comp, Ext.neg_comp, h, add_neg_cancel]
  obtain ⟨x₂, hx₂⟩ := Ext.covariant_sequence_exact₃ (trivialZDisc G) (injSC_shortExact A) _
    (zero_add 1) h0
  let h₀ : trivialZDisc G ⟶ Injective.under A := Ext.homEquiv₀ x₂
  have hh : h₀ ≫ cokernel.π (Injective.ι A) =
      ofInv _ (π_inv_of_lift c i hi) - ofInv _ (π_inv_of_lift c' i' hi') := by
    apply (Ext.mk₀_bijective _ _).1
    rw [← Ext.mk₀_comp_mk₀, ← hx₂]
    exact congrArg (fun y => y.comp (Ext.mk₀ (injSC A).g) (add_zero 0))
      (Ext.mk₀_homEquiv₀_apply x₂)
  let j := h₀.hom.hom.hom (ULift.up 1)
  have hj : ∀ σ, ((Injective.under A).obj.ρ σ).asHom.hom j = j :=
    fun σ => (hom_ρ_apply h₀.hom σ (ULift.up 1)).symm
  have hπ : (cokernel.π (Injective.ι A)).hom.hom.hom (i - i' - j) = 0 := by
    have e := congrArg (fun k => k.hom.hom.hom (ULift.up (1 : ℤ))) hh
    change (cokernel.π (Injective.ι A)).hom.hom.hom j =
      (1 : ℤ) • (cokernel.π (Injective.ι A)).hom.hom.hom i -
        (1 : ℤ) • (cokernel.π (Injective.ι A)).hom.hom.hom i' at e
    rw [one_zsmul, one_zsmul] at e
    rw [map_sub, map_sub, e]
    abel
  obtain ⟨a, ha⟩ := discMod_exact_apply (injSC_shortExact A).exact _ hπ
  refine ⟨a, Cocycle.ext' (fun σ => ι_injective ?_)⟩
  change (Injective.ι A).hom.hom.hom (c.toFun σ) =
    (Injective.ι A).hom.hom.hom (c'.toFun σ + ((A.obj.ρ σ).asHom.hom a - a))
  rw [map_add, map_sub, hom_ρ_apply (Injective.ι A).hom]
  change _ = _ + (((Injective.under A).obj.ρ σ).asHom.hom ((injSC A).f.hom.hom.hom a) -
    (injSC A).f.hom.hom.hom a)
  rw [ha, map_sub, map_sub, hi, hi', hj]
  abel

variable (B : DiscMod G)

/-- `δ(c, B)` depends only on the class `κ(c)`. -/
lemma deltaCls_eq_of_kappa_eq (c c' : Cocycle A) (h : (kappa c : Ext.{w'} _ _ 1) = kappa c') :
    (deltaCls c B : Ext.{w'} _ _ 1) = deltaCls c' B := by
  obtain ⟨a, rfl⟩ := exists_cobdry_of_kappa_eq c c' h
  rw [deltaCls_add, deltaCls_cobdry, add_zero]

end Comparison

section Cup

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [HasExt.{w'} (DiscMod G)]

/-- **The class `δ_x = x ⊗ B ∈ Ext¹(B, A ⊗ B)`** of `x ∈ H¹(G, A)`: for any cocycle `c` with
`κ(c) = x`, the class of `0 → A ⊗ B → E_c ⊗ B → B → 0`. Additive in `x`. -/
def deltaOne (A B : DiscMod G) : Ext.{w'} (trivialZDisc G) A 1 →+ Ext.{w'} B (tensObj A B) 1 :=
  AddMonoidHom.mk' (fun x => deltaCls (kappa_surjective A x).choose B) (fun x y => by
    rw [← deltaCls_add]
    apply deltaCls_eq_of_kappa_eq
    rw [kappa_add, (kappa_surjective A x).choose_spec, (kappa_surjective A y).choose_spec,
      (kappa_surjective A (x + y)).choose_spec])

variable {A A' B B' : DiscMod G}

lemma deltaOne_kappa (c : Cocycle A) (B : DiscMod G) :
    deltaOne A B (kappa c : Ext.{w'} _ _ 1) = deltaCls c B :=
  deltaCls_eq_of_kappa_eq B _ _ (kappa_surjective A (kappa c)).choose_spec

/-- Naturality of `δ_x` in `A`: `δ_{f_* x} = (f ⊗ B)_* δ_x`. -/
lemma deltaOne_comp_mk₀ (f : A ⟶ A') (x : Ext.{w'} (trivialZDisc G) A 1) :
    deltaOne A' B (x.comp (Ext.mk₀ f) (add_zero 1)) =
      (deltaOne A B x).comp (Ext.mk₀ (tensMap f B)) (add_zero 1) := by
  obtain ⟨c, rfl⟩ := kappa_surjective A x
  rw [← kappa_map, deltaOne_kappa, deltaOne_kappa, deltaCls_map]

/-- Naturality of `δ_x` in `B`: `k^* δ_x = (A ⊗ k)_* δ_x` for `k : B ⟶ B'`. -/
lemma mk₀_comp_deltaOne (k : B ⟶ B') (x : Ext.{w'} (trivialZDisc G) A 1) :
    (Ext.mk₀ k).comp (deltaOne A B' x) (zero_add 1) =
      (deltaOne A B x).comp (Ext.mk₀ (tensMapR A k)) (add_zero 1) := by
  obtain ⟨c, rfl⟩ := kappa_surjective A x
  rw [deltaOne_kappa, deltaOne_kappa, deltaCls_mapR]

/-- **The cup product** `∪ : H¹(G, A) × H^q(G, B) → H^{q+1}(G, A ⊗ B)`,
`x ∪ y = y · δ_x` (Yoneda product with `δ_x ∈ Ext¹(B, A ⊗ B)`). -/
def cup₁ {q : ℕ} (x : Ext.{w'} (trivialZDisc G) A 1) (y : Ext.{w'} (trivialZDisc G) B q) :
    Ext.{w'} (trivialZDisc G) (tensObj A B) (q + 1) :=
  y.comp (deltaOne A B x) rfl

lemma cup₁_kappa {q : ℕ} (c : Cocycle A) (y : Ext.{w'} (trivialZDisc G) B q) :
    cup₁ (kappa c) y = y.comp (deltaCls c B) rfl := by
  rw [cup₁, deltaOne_kappa]

lemma cup₁_add_left {q : ℕ} (x x' : Ext.{w'} (trivialZDisc G) A 1)
    (y : Ext.{w'} (trivialZDisc G) B q) : cup₁ (x + x') y = cup₁ x y + cup₁ x' y := by
  rw [cup₁, cup₁, cup₁, map_add, Ext.comp_add]

lemma cup₁_add_right {q : ℕ} (x : Ext.{w'} (trivialZDisc G) A 1)
    (y y' : Ext.{w'} (trivialZDisc G) B q) : cup₁ x (y + y') = cup₁ x y + cup₁ x y' := by
  rw [cup₁, cup₁, cup₁, Ext.add_comp]

variable (A B) in
/-- The cup product as a biadditive map. -/
def cupOne (q : ℕ) :
    Ext.{w'} (trivialZDisc G) A 1 →+ Ext.{w'} (trivialZDisc G) B q →+
      Ext.{w'} (trivialZDisc G) (tensObj A B) (q + 1) :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => cup₁ x y) (cup₁_add_right x))
    (fun x x' => AddMonoidHom.ext (fun y => cup₁_add_left x x' y))

lemma cupOne_apply (q : ℕ) (x : Ext.{w'} (trivialZDisc G) A 1)
    (y : Ext.{w'} (trivialZDisc G) B q) : cupOne A B q x y = cup₁ x y := rfl

/-- Naturality in the first variable. -/
lemma cup₁_comp_mk₀_left {q : ℕ} (f : A ⟶ A') (x : Ext.{w'} (trivialZDisc G) A 1)
    (y : Ext.{w'} (trivialZDisc G) B q) :
    cup₁ (x.comp (Ext.mk₀ f) (add_zero 1)) y =
      (cup₁ x y).comp (Ext.mk₀ (tensMap f B)) (add_zero (q + 1)) := by
  rw [cup₁, cup₁, deltaOne_comp_mk₀]
  exact (Ext.comp_assoc_of_third_deg_zero _ _ _ _).symm

/-- Naturality in the second variable. -/
lemma cup₁_comp_mk₀_right {q : ℕ} (k : B ⟶ B') (x : Ext.{w'} (trivialZDisc G) A 1)
    (y : Ext.{w'} (trivialZDisc G) B q) :
    cup₁ x (y.comp (Ext.mk₀ k) (add_zero q)) =
      (cup₁ x y).comp (Ext.mk₀ (tensMapR A k)) (add_zero (q + 1)) := by
  rw [cup₁, cup₁, Ext.comp_assoc_of_second_deg_zero, mk₀_comp_deltaOne]
  exact (Ext.comp_assoc_of_third_deg_zero _ _ _ _).symm

/-- **Naturality of the cup product**: `f_* x ∪ k_* y = (f ⊗ k)_* (x ∪ y)`. -/
theorem cup₁_extMap {q : ℕ} (f : A ⟶ A') (k : B ⟶ B') (x : Ext.{w'} (trivialZDisc G) A 1)
    (y : Ext.{w'} (trivialZDisc G) B q) :
    cup₁ (extMap (trivialZDisc G) 1 f x) (extMap (trivialZDisc G) q k y) =
      extMap (trivialZDisc G) (q + 1) (tensHom f k) (cup₁ x y) := by
  rw [extMap_apply, extMap_apply, extMap_apply, cup₁_comp_mk₀_left, cup₁_comp_mk₀_right,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
  rfl

end Cup

section Restriction

variable {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- The pullback `c ∘ φ` of a cocycle along a continuous homomorphism `φ : H →ₜ* G`. -/
def Cocycle.pullback {A : DiscMod G} (c : Cocycle A) (φ : H →ₜ* G) :
    Cocycle ((pullbackDisc φ).obj A) where
  toFun h := c.toFun (φ h)
  map_mul h h' := by
    change c.toFun (φ (h * h')) = c.toFun (φ h) + (A.obj.ρ (φ h)).asHom.hom (c.toFun (φ h'))
    rw [show φ (h * h') = φ h * φ h' from _root_.map_mul φ h h', c.map_mul]
  locally_zero := by
    obtain ⟨K, hK, hc⟩ := c.locally_zero
    exact ⟨K.comap φ.toMonoidHom, hK.preimage φ.continuous, fun h hh => hc _ hh⟩

/-- `φ^*(A ⊗ B) ≅ φ^* A ⊗ φ^* B` (the identity of `A ⊗ B`). -/
def tensPullbackIso (φ : H →ₜ* G) (A B : DiscMod G) :
    (pullbackDisc φ).obj (tensObj A B) ≅ tensObj ((pullbackDisc φ).obj A) ((pullbackDisc φ).obj B) :=
  ObjectProperty.isoMk _ (Action.mkIso (Iso.refl _) (fun _ => by ext; rfl))

lemma tensPullbackIso_hom_apply (φ : H →ₜ* G) (A B : DiscMod G)
    (t : ((pullbackDisc φ).obj (tensObj A B)).obj.V) :
    (tensPullbackIso φ A B).hom.hom.hom.hom t = t := rfl

variable [HasExt.{w'} (DiscMod G)] [HasExt.{w'} (DiscMod H)] {A B : DiscMod G}

/-- Restriction of a cocycle class: `res κ(c) = κ(c ∘ φ)`. -/
lemma resExt_kappa (φ : H →ₜ* G) (c : Cocycle A) :
    resExt φ A 1 (kappa c : Ext.{w'} _ _ 1) = kappa (c.pullback φ) := by
  let ψ : (kappaData c).sc.map (pullbackDisc φ) ⟶ (kappaData (c.pullback φ)).sc :=
    { τ₁ := 𝟙 _
      τ₂ := DiscMod.homMk
        { hom := AddCommGrpCat.ofHom (AddMonoidHom.id _)
          comm := fun _ => by ext; rfl }
      τ₃ := (pullbackTrivialIso φ).hom
      comm₁₂ := by ext; rfl
      comm₂₃ := by ext; rfl }
  have h := ShortComplex.ShortExact.extClass_naturality
    ((kappaData c).sc_shortExact.map_of_exact (pullbackDisc φ))
    (kappaData (c.pullback φ)).sc_shortExact ψ
  have h' : (((kappaData c).sc_shortExact.map_of_exact (pullbackDisc φ)).extClass :
      Ext.{w'} _ _ 1) = (Ext.mk₀ (pullbackTrivialIso φ).hom).comp (kappa (c.pullback φ))
        (zero_add 1) := (Ext.comp_mk₀_id _).symm.trans h
  rw [resExt_apply]
  erw [Ext.mapExactFunctor_extClass (pullbackDisc φ) (kappaData c).sc_shortExact]
  rw [h', Ext.mk₀_comp_mk₀_assoc, Iso.inv_hom_id, Ext.mk₀_id_comp]

/-- `φ^* δ(c, B) = δ(c ∘ φ, φ^* B)` (through `φ^*(A ⊗ B) ≅ φ^* A ⊗ φ^* B`). -/
lemma deltaCls_mapExactFunctor (φ : H →ₜ* G) (c : Cocycle A) (B : DiscMod G) :
    ((deltaCls c B : Ext.{w'} _ _ 1).mapExactFunctor (pullbackDisc φ)).comp
        (Ext.mk₀ (tensPullbackIso φ A B).hom) (add_zero 1) =
      (deltaCls (c.pullback φ) ((pullbackDisc φ).obj B) : Ext.{w'} _ _ 1) := by
  let ψ : (deltaData c B).sc.map (pullbackDisc φ) ⟶
      (deltaData (c.pullback φ) ((pullbackDisc φ).obj B)).sc :=
    { τ₁ := (tensPullbackIso φ A B).hom
      τ₂ := DiscMod.homMk
        { hom := AddCommGrpCat.ofHom (AddMonoidHom.id _)
          comm := fun _ => by ext; rfl }
      τ₃ := 𝟙 _
      comm₁₂ := by ext; rfl
      comm₂₃ := by ext; rfl }
  have h := ShortComplex.ShortExact.extClass_naturality
    ((deltaData c B).sc_shortExact.map_of_exact (pullbackDisc φ))
    (deltaData (c.pullback φ) ((pullbackDisc φ).obj B)).sc_shortExact ψ
  erw [Ext.mapExactFunctor_extClass (pullbackDisc φ) (deltaData c B).sc_shortExact]
  exact h.trans (Ext.mk₀_id_comp _)

/-- **Compatibility of the cup product with restriction** along `φ : H →ₜ* G`:
`res (x ∪ y) = res x ∪ res y`, through `φ^*(A ⊗ B) ≅ φ^* A ⊗ φ^* B`. -/
theorem resExt_cup₁ (φ : H →ₜ* G) {q : ℕ} (x : Ext.{w'} (trivialZDisc G) A 1)
    (y : Ext.{w'} (trivialZDisc G) B q) :
    (resExt φ (tensObj A B) (q + 1) (cup₁ x y)).comp (Ext.mk₀ (tensPullbackIso φ A B).hom)
        (add_zero (q + 1)) =
      cup₁ (resExt φ A 1 x) (resExt φ B q y) := by
  obtain ⟨c, rfl⟩ := kappa_surjective A x
  rw [cup₁_kappa, resExt_comp, resExt_kappa, cup₁_kappa, Ext.comp_assoc_of_third_deg_zero,
    deltaCls_mapExactFunctor]

end Restriction

section Pairing

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (μ : DiscMod G)

/-- The evaluation pairing `A × Hom(A, μ) → μ`, `(a, φ) ↦ φ(a)`, as a bilinear map. -/
def evBil (A : DiscMod G) [Module.Finite ℤ A.obj.V] :
    A.obj.V →ₗ[ℤ] (ihomObj A μ).obj.V →ₗ[ℤ] μ.obj.V :=
  LinearMap.mk₂ ℤ (fun (a : A.obj.V) (φ : (ihomObj A μ).obj.V) => ihomEv φ a)
    (fun a a' φ => map_add (ihomEv φ) a a') (fun n a φ => map_zsmul (ihomEv φ) n a)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)

/-- **The evaluation** `ev : A ⊗ Hom(A, μ) → μ`, `a ⊗ φ ↦ φ(a)` (a map of discrete
modules: `(gφ)(ga) = g φ(a)`). -/
def evalHom (A : DiscMod G) [Module.Finite ℤ A.obj.V] : tensObj A (ihomObj A μ) ⟶ μ :=
  DiscMod.homMk
    { hom := AddCommGrpCat.ofHom (TensorProduct.lift (evBil μ A)).toAddMonoidHom
      comm := fun g => tens_hom_ext (A := A.obj.V) (B := (ihomObj A μ).obj.V) (fun a φ => by
        change TensorProduct.lift (evBil μ A)
            ((A.obj.ρ g).asHom.hom a ⊗ₜ ((ihomObj A μ).obj.ρ g).asHom.hom φ) =
          (μ.obj.ρ g).asHom.hom (TensorProduct.lift (evBil μ A) (a ⊗ₜ φ))
        rw [TensorProduct.lift.tmul, TensorProduct.lift.tmul]
        change (μ.obj.ρ g).asHom.hom
            (ihomEv φ ((A.obj.ρ g⁻¹).asHom.hom ((A.obj.ρ g).asHom.hom a))) =
          (μ.obj.ρ g).asHom.hom (ihomEv φ a)
        rw [← rho_mul_apply, inv_mul_cancel, rho_one_apply]) }

lemma evalHom_tmul (A : DiscMod G) [Module.Finite ℤ A.obj.V] (a : A.obj.V)
    (φ : (ihomObj A μ).obj.V) : (evalHom μ A).hom.hom.hom (a ⊗ₜ φ) = ihomEv φ a := by
  change TensorProduct.lift (evBil μ A) (a ⊗ₜ φ) = _
  rw [TensorProduct.lift.tmul]
  rfl

variable {μ}

/-- The dual map `f^D : Hom(A', μ) → Hom(A, μ)`, `ψ ↦ ψ ∘ f`. -/
def ihomPre {A A' : DiscMod G} [Module.Finite ℤ A.obj.V] [Module.Finite ℤ A'.obj.V]
    (f : A ⟶ A') : ihomObj A' μ ⟶ ihomObj A μ :=
  DiscMod.homMk
    { hom := AddCommGrpCat.ofHom
        (AddMonoidHom.mk' (fun ψ => (ihomEv (X := A'.obj) (M := μ.obj) ψ).comp
          f.hom.hom.hom.toIntLinearMap) (fun _ _ => LinearMap.ext fun _ => rfl))
      comm := fun g => by
        ext ψ
        apply ihom_ext
        intro x
        change (μ.obj.ρ g).asHom.hom (ihomEv ψ ((A'.obj.ρ g⁻¹).asHom.hom (f.hom.hom.hom x))) =
          (μ.obj.ρ g).asHom.hom (ihomEv ψ (f.hom.hom.hom ((A.obj.ρ g⁻¹).asHom.hom x)))
        rw [hom_ρ_apply f.hom] }

lemma ihomPre_apply {A A' : DiscMod G} [Module.Finite ℤ A.obj.V] [Module.Finite ℤ A'.obj.V]
    (f : A ⟶ A') (ψ : (ihomObj A' μ).obj.V) (x : A.obj.V) :
    ihomEv ((ihomPre (μ := μ) f).hom.hom.hom ψ) x = ihomEv ψ (f.hom.hom.hom x) := rfl

/-- `ev_{A'} ∘ (f ⊗ 1) = ev_A ∘ (1 ⊗ f^D)` on `A ⊗ Hom(A', μ)`. -/
lemma tensMap_evalHom {A A' : DiscMod G} [Module.Finite ℤ A.obj.V] [Module.Finite ℤ A'.obj.V]
    (f : A ⟶ A') :
    tensMap f (ihomObj A' μ) ≫ evalHom μ A' = tensMapR A (ihomPre (μ := μ) f) ≫ evalHom μ A :=
  tensObj_hom_ext (fun a ψ => by
    change (evalHom μ A').hom.hom.hom (f.hom.hom.hom a ⊗ₜ ψ) =
      (evalHom μ A).hom.hom.hom (a ⊗ₜ (ihomPre (μ := μ) f).hom.hom.hom ψ)
    rw [evalHom_tmul, evalHom_tmul, ihomPre_apply])

variable [HasExt.{w'} (DiscMod G)] (μ)

/-- **The cup-product pairing** `H¹(G, A) × H¹(G, Hom(A, μ)) → H²(G, μ)`,
`(x, y) ↦ ev_*(x ∪ y)`. -/
def pair₁₁ {A : DiscMod G} [Module.Finite ℤ A.obj.V] (x : Ext.{w'} (trivialZDisc G) A 1)
    (y : Ext.{w'} (trivialZDisc G) (ihomObj A μ) 1) : Ext.{w'} (trivialZDisc G) μ 2 :=
  (cup₁ x y).comp (Ext.mk₀ (evalHom μ A)) (add_zero 2)

variable {μ}

lemma pair₁₁_add_left {A : DiscMod G} [Module.Finite ℤ A.obj.V]
    (x x' : Ext.{w'} (trivialZDisc G) A 1) (y : Ext.{w'} (trivialZDisc G) (ihomObj A μ) 1) :
    pair₁₁ μ (x + x') y = pair₁₁ μ x y + pair₁₁ μ x' y := by
  rw [pair₁₁, pair₁₁, pair₁₁, cup₁_add_left, Ext.add_comp]

lemma pair₁₁_add_right {A : DiscMod G} [Module.Finite ℤ A.obj.V]
    (x : Ext.{w'} (trivialZDisc G) A 1) (y y' : Ext.{w'} (trivialZDisc G) (ihomObj A μ) 1) :
    pair₁₁ μ x (y + y') = pair₁₁ μ x y + pair₁₁ μ x y' := by
  rw [pair₁₁, pair₁₁, pair₁₁, cup₁_add_right, Ext.add_comp]

/-- **Naturality of the pairing in `A`**: for `f : A ⟶ A'`,
`⟨f_* x, y'⟩ = ⟨x, (f^D)_* y'⟩`. -/
theorem pair₁₁_extMap {A A' : DiscMod G} [Module.Finite ℤ A.obj.V] [Module.Finite ℤ A'.obj.V]
    (f : A ⟶ A') (x : Ext.{w'} (trivialZDisc G) A 1)
    (y' : Ext.{w'} (trivialZDisc G) (ihomObj A' μ) 1) :
    pair₁₁ μ (extMap (trivialZDisc G) 1 f x) y' =
      pair₁₁ μ x (extMap (trivialZDisc G) 1 (ihomPre (μ := μ) f) y') := by
  rw [extMap_apply, extMap_apply, pair₁₁, pair₁₁, cup₁_comp_mk₀_left, cup₁_comp_mk₀_right,
    Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    Ext.mk₀_comp_mk₀, tensMap_evalHom]

end Pairing

end ZInQ.Contrib.GaloisPT
