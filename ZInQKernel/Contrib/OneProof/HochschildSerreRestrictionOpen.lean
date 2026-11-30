module

public import ZInQKernel.Contrib.OneProof.HochschildSerreRestriction
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Restriction to an open subgroup preserves injective discrete modules

Let `D` be a compact topological group and `U ≤ D` an open subgroup, so that `U` has
finite index. Restriction `DiscMod D ⥤ DiscMod U` then sends injective objects to
injective objects (Serre, *Galois Cohomology*, I.2.5; Neukirch–Schmidt–Wingberg,
*Cohomology of Number Fields*, I.5–I.6: restriction to an open subgroup has an exact left
adjoint, since induction and coinduction agree for finite index).

We give an elementary proof using coinduction.

* `coindFunctor U hU : DiscMod U ⥤ DiscMod D` sends `N` to the module of functions
  `φ : D → N` with `φ (x * u) = u⁻¹ • φ x` for `u ∈ U`, with `(d • φ) x = φ (d⁻¹ * x)`.
  For finite index every such function has an open stabilizer, and the functor preserves
  monomorphisms.
* For `f : A ⟶ res J`, the transfer `coindTransfer f : Coind A ⟶ J`,
  `φ ↦ ∑_{xU ∈ D ⧸ U} x • f (φ x)`, is `D`-equivariant.
* The unit `coindUnit B : B ⟶ res (Coind B)`, `b ↦ (x ↦ x⁻¹ • b` if `x ∈ U`, else `0)`,
  is `U`-equivariant, and the transfer of `coindUnit A a` is `f a`.

Given a monomorphism `i : A ⟶ B` of discrete `U`-modules and `f : A ⟶ res J` with `J`
injective, extend `coindTransfer f` along `Coind i` to `G : Coind B ⟶ J`; then
`coindUnit B ≫ res G` extends `f` along `i`.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Limits ZInQ.Contrib.EtaleFieldGalois

namespace ZInQ.Contrib.HochschildSerre

section Coinduction

section Rho

variable {G : Type u} [Group G]

lemma rho_rho_inv_apply (M : Action AddCommGrpCat.{u} G) (g : G) (y : M.V) :
    (M.ρ g).asHom.hom ((M.ρ g⁻¹).asHom.hom y) = y := by
  rw [← rho_mul_apply, mul_inv_cancel, rho_one_apply]

lemma rho_apply_eq_rho_rho_apply (M : Action AddCommGrpCat.{u} G) (g x : G) (y : M.V) :
    (M.ρ x).asHom.hom y = (M.ρ g).asHom.hom ((M.ρ (g⁻¹ * x)).asHom.hom y) := by
  rw [← rho_mul_apply, mul_inv_cancel_left]

end Rho

variable {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] (U : Subgroup D)

/-- The functions `φ : D → N` with `φ (x * u) = u⁻¹ • φ x` for all `u ∈ U`. -/
def coindSubgroup (N : DiscMod U) : AddSubgroup (D → N.obj.V) where
  carrier := {φ | ∀ (x : D) (u : U), φ (x * u) = (N.obj.ρ u⁻¹).asHom.hom (φ x)}
  zero_mem' := fun x u => by simp
  add_mem' {a b} ha hb := fun x u => by
    simp only [Pi.add_apply, ha x u, hb x u, map_add]
  neg_mem' {a} ha := fun x u => by
    simp only [Pi.neg_apply, ha x u, map_neg]

variable {U}

omit [IsTopologicalGroup D] in
lemma coindSubgroup_apply_mul {N : DiscMod U} (φ : coindSubgroup U N) (x : D) (u : U) :
    φ.1 (x * u) = (N.obj.ρ u⁻¹).asHom.hom (φ.1 x) := by
  have h : ∀ (x : D) (u : U), φ.1 (x * u) = (N.obj.ρ u⁻¹).asHom.hom (φ.1 x) := φ.2
  exact h x u

variable (U)

/-- Left translation of coinduced functions: `(d • φ) x = φ (d⁻¹ * x)`. -/
def coindTranslate (N : DiscMod U) (d : D) : coindSubgroup U N →+ coindSubgroup U N where
  toFun φ := ⟨fun x => φ.1 (d⁻¹ * x), fun x u => by
    change φ.1 (d⁻¹ * (x * u)) = _
    rw [← mul_assoc]
    exact coindSubgroup_apply_mul φ _ u⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The coinduced `D`-module of a discrete `U`-module. -/
def coindAction (N : DiscMod U) : Action AddCommGrpCat.{u} D where
  V := AddCommGrpCat.of (coindSubgroup U N)
  ρ :=
    { toFun := fun d => End.of (AddCommGrpCat.ofHom (coindTranslate U N d))
      map_one' := by
        ext φ x
        change φ.1 (1⁻¹ * x) = φ.1 x
        rw [inv_one, one_mul]
      map_mul' := fun a b => by
        ext φ x
        change φ.1 ((a * b)⁻¹ * x) = φ.1 (b⁻¹ * (a⁻¹ * x))
        rw [mul_inv_rev, mul_assoc] }

omit [IsTopologicalGroup D] in
lemma coindAction_rho_apply (N : DiscMod U) (d : D) (φ : coindSubgroup U N) (x : D) :
    Subtype.val (((coindAction U N).ρ d).asHom.hom φ) x = φ.1 (d⁻¹ * x) := rfl

variable {U}

/-- For finite index, coinduced functions have open stabilizers: `d` fixes `φ` as soon as
`r⁻¹ d⁻¹ r` fixes `φ r` for each of finitely many coset representatives `r`. -/
lemma coindAction_isDiscrete [Finite (D ⧸ U)] (hU : IsOpen (U : Set D)) (N : DiscMod U) :
    IsDiscreteAction D (coindAction U N) := by
  intro φ
  change IsOpen (stabSubgroup (coindAction U N) φ : Set D)
  let W : Set D := ⋂ q : D ⧸ U, (fun d : D => q.out⁻¹ * d⁻¹ * q.out) ⁻¹'
    (Subtype.val '' {w : U | (N.obj.ρ w).asHom.hom (φ.1 q.out) = φ.1 q.out})
  have hWo : IsOpen W := by
    refine isOpen_iInter_of_finite fun q => ?_
    exact (hU.isOpenMap_subtype_val _ (N.isOpen_stab _)).preimage (by fun_prop)
  have hW1 : (1 : D) ∈ W := by
    refine Set.mem_iInter.2 fun q => ⟨1, rho_one_apply _ _, ?_⟩
    simp
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset (hWo.mem_nhds hW1) ?_)
  intro d hd
  change ((coindAction U N).ρ d).asHom.hom φ = φ
  apply Subtype.ext
  funext x
  change φ.1 (d⁻¹ * x) = φ.1 x
  have hdq := Set.mem_iInter.1 hd (x : D ⧸ U)
  obtain ⟨r, hr⟩ : ∃ r, r = (x : D ⧸ U).out := ⟨_, rfl⟩
  rw [← hr] at hdq
  obtain ⟨w, hw, hwd⟩ := hdq
  have hwd' : (w : D) = r⁻¹ * d⁻¹ * r := hwd
  have hw' : (N.obj.ρ w).asHom.hom (φ.1 r) = φ.1 r := hw
  have hu : r⁻¹ * x ∈ U := by
    rw [hr]
    exact QuotientGroup.eq.1 (QuotientGroup.out_eq' (x : D ⧸ U))
  let v : U := ⟨r⁻¹ * x, hu⟩
  have hv : (v : D) = r⁻¹ * x := rfl
  have hx : x = r * v := by rw [hv, mul_inv_cancel_left]
  have hdx : d⁻¹ * x = r * w * v := by
    rw [hwd', hv]
    simp only [mul_assoc, mul_inv_cancel_left]
  have hwinv : (N.obj.ρ w⁻¹).asHom.hom (φ.1 r) = φ.1 r :=
    (rho_inv_apply_eq_iff N.obj w (φ.1 r) (φ.1 r)).2 hw'.symm
  calc φ.1 (d⁻¹ * x) = φ.1 (r * w * v) := by rw [hdx]
    _ = (N.obj.ρ v⁻¹).asHom.hom (φ.1 (r * w)) := coindSubgroup_apply_mul φ _ v
    _ = (N.obj.ρ v⁻¹).asHom.hom (φ.1 r) := by rw [coindSubgroup_apply_mul φ r w, hwinv]
    _ = φ.1 (r * v) := (coindSubgroup_apply_mul φ r v).symm
    _ = φ.1 x := by rw [← hx]

variable (U)

/-- The map of coinduced functions induced by a morphism of `U`-modules. -/
def coindMapHom {M N : DiscMod U} (f : M ⟶ N) : coindSubgroup U M →+ coindSubgroup U N where
  toFun φ := ⟨fun x => f.hom.hom.hom (φ.1 x), fun x u => by
    change f.hom.hom.hom (φ.1 (x * u)) = _
    rw [coindSubgroup_apply_mul φ x u]
    exact hom_ρ_apply f.hom u⁻¹ (φ.1 x)⟩
  map_zero' := by
    apply Subtype.ext
    funext x
    exact map_zero f.hom.hom.hom
  map_add' φ ψ := by
    apply Subtype.ext
    funext x
    exact map_add f.hom.hom.hom (φ.1 x) (ψ.1 x)

omit [IsTopologicalGroup D] in
lemma coindMapHom_apply {M N : DiscMod U} (f : M ⟶ N) (φ : coindSubgroup U M) (x : D) :
    (coindMapHom U f φ).1 x = f.hom.hom.hom (φ.1 x) := rfl

/-- **Coinduction** `DiscMod U ⥤ DiscMod D` for a finite-index open subgroup `U`
(Serre, *Galois Cohomology*, I.2.5; NSW I.5). -/
def coindFunctor [Finite (D ⧸ U)] (hU : IsOpen (U : Set D)) : DiscMod U ⥤ DiscMod D where
  obj N := DiscMod.mk (coindAction U N) (coindAction_isDiscrete hU N)
  map f := DiscMod.homMk
    { hom := AddCommGrpCat.ofHom (coindMapHom U f)
      comm := fun d => by
        ext φ
        rfl }
  map_id N := by
    ext φ
    rfl
  map_comp f g := by
    ext φ
    rfl

/-- Coinduction preserves monomorphisms. -/
instance coindFunctor_map_mono [Finite (D ⧸ U)] (hU : IsOpen (U : Set D)) {M N : DiscMod U}
    (f : M ⟶ N) [Mono f] : Mono ((coindFunctor U hU).map f) := by
  have hinj : Function.Injective f.hom.hom.hom := injective_of_mono ((DiscMod.ι U).map f)
  apply (DiscMod.ι D).mono_of_mono_map
  apply mono_of_injective
  intro φ ψ h
  apply Subtype.ext
  funext x
  apply hinj
  exact congrFun (congrArg Subtype.val h) x

section Transfer

variable {U} [Fintype (D ⧸ U)] {A : DiscMod U} {J : DiscMod D}

/-- The transfer `φ ↦ ∑_{xU ∈ D ⧸ U} x • f (φ x)` attached to `f : A ⟶ res J`. -/
def coindTransferHom (f : A ⟶ (resFunctor U).obj J) : coindSubgroup U A →+ J.obj.V where
  toFun φ := ∑ q : D ⧸ U, (J.obj.ρ q.out).asHom.hom (f.hom.hom.hom (φ.1 q.out))
  map_zero' := Finset.sum_eq_zero fun _ _ =>
    (congrArg _ (map_zero f.hom.hom.hom)).trans (map_zero _)
  map_add' _ _ := (Finset.sum_congr rfl fun _ _ =>
    (congrArg _ (map_add f.hom.hom.hom _ _)).trans (map_add _ _ _)).trans Finset.sum_add_distrib

omit [Fintype (D ⧸ U)] [IsTopologicalGroup D] in
/-- The summand `x • f (φ x)` depends only on the coset `xU`. -/
lemma coindTransfer_term_eq (f : A ⟶ (resFunctor U).obj J) (φ : coindSubgroup U A) {x y : D}
    (h : (x : D ⧸ U) = y) :
    (J.obj.ρ x).asHom.hom (f.hom.hom.hom (φ.1 x)) =
      (J.obj.ρ y).asHom.hom (f.hom.hom.hom (φ.1 y)) := by
  have hu : x⁻¹ * y ∈ U := QuotientGroup.eq.1 h
  obtain ⟨v, rfl⟩ : ∃ v : U, y = x * v := ⟨⟨x⁻¹ * y, hu⟩, by simp⟩
  rw [coindSubgroup_apply_mul φ x v, hom_ρ_apply f.hom v⁻¹]
  exact (congrArg (J.obj.ρ x).asHom.hom
    (rho_rho_inv_apply J.obj (v : D) (f.hom.hom.hom (φ.1 x)))).symm.trans
    (rho_mul_apply J.obj x v _).symm

omit [IsTopologicalGroup D] in
lemma coindTransferHom_comm (f : A ⟶ (resFunctor U).obj J) (d : D) (φ : coindSubgroup U A) :
    coindTransferHom f (((coindAction U A).ρ d).asHom.hom φ) =
      (J.obj.ρ d).asHom.hom (coindTransferHom f φ) := by
  have h : ∀ q : D ⧸ U, ((d⁻¹ * q.out : D) : D ⧸ U) = ((d⁻¹ • q).out : D) := fun q =>
    (congrArg (d⁻¹ • ·) (QuotientGroup.out_eq' q)).trans (QuotientGroup.out_eq' _).symm
  calc coindTransferHom f (((coindAction U A).ρ d).asHom.hom φ)
      = ∑ q : D ⧸ U, (J.obj.ρ q.out).asHom.hom (f.hom.hom.hom (φ.1 (d⁻¹ * q.out))) := rfl
    _ = ∑ q : D ⧸ U, (J.obj.ρ d).asHom.hom ((J.obj.ρ (d⁻¹ • q).out).asHom.hom
          (f.hom.hom.hom (φ.1 (d⁻¹ • q).out))) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        exact (rho_apply_eq_rho_rho_apply J.obj d q.out _).trans
          (congrArg (J.obj.ρ d).asHom.hom (coindTransfer_term_eq f φ (h q)))
    _ = ∑ q : D ⧸ U, (J.obj.ρ d).asHom.hom ((J.obj.ρ q.out).asHom.hom
          (f.hom.hom.hom (φ.1 q.out))) :=
        Fintype.sum_bijective (d⁻¹ • · : D ⧸ U → D ⧸ U) (MulAction.bijective d⁻¹)
          (fun q => (J.obj.ρ d).asHom.hom ((J.obj.ρ (d⁻¹ • q).out).asHom.hom
            (f.hom.hom.hom (φ.1 (d⁻¹ • q).out))))
          (fun q => (J.obj.ρ d).asHom.hom ((J.obj.ρ q.out).asHom.hom
            (f.hom.hom.hom (φ.1 q.out)))) (fun _ => rfl)
    _ = (J.obj.ρ d).asHom.hom (coindTransferHom f φ) :=
        (map_sum (J.obj.ρ d).asHom.hom (fun q : D ⧸ U => (J.obj.ρ q.out).asHom.hom
          (f.hom.hom.hom (φ.1 q.out))) Finset.univ).symm


variable [Finite (D ⧸ U)]

/-- The transfer as a morphism of discrete `D`-modules `Coind A ⟶ J`. -/
def coindTransfer (hU : IsOpen (U : Set D)) (f : A ⟶ (resFunctor U).obj J) :
    (coindFunctor U hU).obj A ⟶ J :=
  DiscMod.homMk
    { hom := AddCommGrpCat.ofHom (coindTransferHom f)
      comm := fun d => by
        ext φ
        exact coindTransferHom_comm f d φ }

end Transfer

section Unit

open scoped Classical in
/-- The unit `b ↦ (x ↦ x⁻¹ • b` if `x ∈ U`, else `0)`. -/
def coindUnitHom (B : DiscMod U) : B.obj.V →+ coindSubgroup U B where
  toFun b := ⟨fun x => if h : x ∈ U then (B.obj.ρ (⟨x, h⟩ : U)⁻¹).asHom.hom b else 0,
    fun x u => by
      by_cases hx : x ∈ U
      · have hxu : x * u ∈ U := U.mul_mem hx u.2
        simp only [hx, hxu, ↓reduceDIte]
        rw [← rho_mul_apply, show (⟨x * u, hxu⟩ : U)⁻¹ = u⁻¹ * (⟨x, hx⟩ : U)⁻¹ from by
          ext; simp]
      · have hxu : x * u ∉ U := fun h => hx (by simpa using U.mul_mem h (U.inv_mem u.2))
        simp only [hx, hxu, ↓reduceDIte, map_zero]⟩
  map_zero' := by
    apply Subtype.ext
    funext x
    simp
  map_add' a b := by
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ U <;> simp [hx]

omit [IsTopologicalGroup D] in
lemma coindUnitHom_apply_of_mem (B : DiscMod U) (b : B.obj.V) {x : D} (hx : x ∈ U) :
    (coindUnitHom U B b).1 x = (B.obj.ρ (⟨x, hx⟩ : U)⁻¹).asHom.hom b :=
  dite_eq_left hx

omit [IsTopologicalGroup D] in
lemma coindUnitHom_apply_of_notMem (B : DiscMod U) (b : B.obj.V) {x : D} (hx : x ∉ U) :
    (coindUnitHom U B b).1 x = 0 :=
  dite_eq_right hx

omit [IsTopologicalGroup D] in
lemma coindUnitHom_comm (B : DiscMod U) (v : U) (b : B.obj.V) :
    coindUnitHom U B ((B.obj.ρ v).asHom.hom b) =
      ((coindAction U B).ρ (v : D)).asHom.hom (coindUnitHom U B b) := by
  apply Subtype.ext
  funext x
  rw [coindAction_rho_apply]
  by_cases hx : x ∈ U
  · have hvx : (v : D)⁻¹ * x ∈ U := U.mul_mem (U.inv_mem v.2) hx
    rw [coindUnitHom_apply_of_mem U B _ hx, coindUnitHom_apply_of_mem U B _ hvx,
      ← rho_mul_apply, show (⟨x, hx⟩ : U)⁻¹ * v = (⟨(v : D)⁻¹ * x, hvx⟩ : U)⁻¹ from by
        ext; simp]
  · have hvx : (v : D)⁻¹ * x ∉ U := fun h => hx (by simpa using U.mul_mem v.2 h)
    rw [coindUnitHom_apply_of_notMem U B _ hx, coindUnitHom_apply_of_notMem U B _ hvx]

/-- The unit `B ⟶ res (Coind B)` as a morphism of discrete `U`-modules. -/
def coindUnit [Finite (D ⧸ U)] (hU : IsOpen (U : Set D)) (B : DiscMod U) :
    B ⟶ (resFunctor U).obj ((coindFunctor U hU).obj B) :=
  DiscMod.homMk
    { hom := AddCommGrpCat.ofHom (coindUnitHom U B)
      comm := fun v => by
        ext b
        exact coindUnitHom_comm U B v b }

omit [IsTopologicalGroup D] in
lemma coindUnitHom_naturality {A B : DiscMod U} (i : A ⟶ B) (a : A.obj.V) :
    coindUnitHom U B (i.hom.hom.hom a) = coindMapHom U i (coindUnitHom U A a) := by
  apply Subtype.ext
  funext x
  rw [coindMapHom_apply]
  by_cases hx : x ∈ U
  · rw [coindUnitHom_apply_of_mem U B _ hx, coindUnitHom_apply_of_mem U A _ hx,
      hom_ρ_apply i.hom]
  · rw [coindUnitHom_apply_of_notMem U B _ hx, coindUnitHom_apply_of_notMem U A _ hx,
      map_zero]

omit [IsTopologicalGroup D] in
/-- Only the coset `U` contributes to the transfer of `coindUnit A a`. -/
lemma coindTransferHom_unit [Fintype (D ⧸ U)] {A : DiscMod U} {J : DiscMod D}
    (f : A ⟶ (resFunctor U).obj J) (a : A.obj.V) :
    coindTransferHom f (coindUnitHom U A a) = f.hom.hom.hom a := by
  change ∑ q : D ⧸ U, (J.obj.ρ q.out).asHom.hom
    (f.hom.hom.hom ((coindUnitHom U A a).1 q.out)) = _
  rw [Finset.sum_eq_single ((1 : D) : D ⧸ U)]
  · have hr : ((1 : D) : D ⧸ U).out ∈ U := by
      have := QuotientGroup.eq.1 (QuotientGroup.out_eq' ((1 : D) : D ⧸ U))
      simpa using this
    rw [coindUnitHom_apply_of_mem U A _ hr, hom_ρ_apply f.hom]
    exact rho_rho_inv_apply J.obj _ (f.hom.hom.hom a)
  · intro q _ hq
    have hq' : q.out ∉ U := fun h => hq (by
      rw [← QuotientGroup.out_eq' q]
      exact QuotientGroup.eq.2 (by simpa using h))
    rw [coindUnitHom_apply_of_notMem U A _ hq']
    exact (congrArg _ (map_zero f.hom.hom.hom)).trans (map_zero _)
  · intro h
    exact absurd (Finset.mem_univ _) h

end Unit

end Coinduction

/-- **Restriction to an open subgroup of a compact group preserves injectives**
(Serre, *Galois Cohomology*, I.2.5; NSW I.5–I.6). -/
theorem resFunctor_injective_of_isOpen {D : Type u} [Group D] [TopologicalSpace D]
    [IsTopologicalGroup D] [CompactSpace D] (U : Subgroup D) (hU : IsOpen (U : Set D))
    (J : DiscMod D) (hJ : Injective J) : Injective ((resFunctor U).obj J) := by
  have : Finite (D ⧸ U) := Subgroup.quotient_finite_of_isOpen U hU
  let : Fintype (D ⧸ U) := Fintype.ofFinite _
  refine ⟨fun {A B} f i _ => ?_⟩
  let G : (coindFunctor U hU).obj B ⟶ J :=
    Injective.factorThru (coindTransfer hU f) ((coindFunctor U hU).map i)
  have hG : (coindFunctor U hU).map i ≫ G = coindTransfer hU f :=
    Injective.comp_factorThru _ _
  refine ⟨coindUnit U hU B ≫ (resFunctor U).map G, ?_⟩
  ext a
  exact (congrArg G.hom.hom.hom (coindUnitHom_naturality U i a)).trans
    ((congrArg (fun h => h.hom.hom.hom (coindUnitHom U A a)) hG).trans
      (coindTransferHom_unit U f a))

end ZInQ.Contrib.HochschildSerre
