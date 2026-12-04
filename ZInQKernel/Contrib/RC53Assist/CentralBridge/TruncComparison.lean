import ZInQKernel.Contrib.RC53Assist.CentralUniversal.DiscreteSelmer
import Mathlib.Algebra.Homology.Embedding.CochainComplex

/-!
# The truncation of a complex compared with a subgroup cocycle complex

For a map `Φ : X ⟶ C^•_cont(G, M)` of cochain complexes of abelian groups, `cycleClass Φ x hx` is
the class in `H¹(G, M)` of the cocycle `Φ¹ x` attached to a one-cycle `x` of `X`. If these classes
lie in a subgroup `L`, then `Φ` on the truncation `τ^{≤ 1} X` factors through the cocycle complex
of `L` (`truncComparison`, with `truncComparison_comp_ι`). The factorization is a
quasi-isomorphism when `X` vanishes in negative degrees, `Φ⁰` is bijective on zero-cocycles and the
classes identify `H¹(X)` with `L` (`quasiIso_truncComparison`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC53Assist.CentralBridge

open CategoryTheory Limits
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality
open TauCeti TauCeti.ContCohomology
open ZInQ.Manuscript.RC53Assist.CentralUniversal

/-! ### Factoring a chain map through a degreewise injective chain map -/

section Lift

variable {A B C : CochainComplex (ModuleCat.{0} ℤ) ℤ}

/-- The degree-`i` component of the factorization of `f` through a degreewise injective `g`. -/
def liftOfInjectiveF (g : B ⟶ C) (f : A ⟶ C) (hg : ∀ i, Function.Injective (g.f i).hom)
    (hf : ∀ i a, ∃ b, (g.f i).hom b = (f.f i).hom a) (i : ℤ) : A.X i →ₗ[ℤ] B.X i where
  toFun a := (hf i a).choose
  map_add' a b := by
    have key : ∀ a, (g.f i).hom (hf i a).choose = (f.f i).hom a := fun a => (hf i a).choose_spec
    apply hg i
    exact (key (a + b)).trans (((f.f i).hom.map_add a b).trans
      ((congrArg₂ (· + ·) (key a).symm (key b).symm).trans ((g.f i).hom.map_add _ _).symm))
  map_smul' r a := by
    have key : ∀ a, (g.f i).hom (hf i a).choose = (f.f i).hom a := fun a => (hf i a).choose_spec
    apply hg i
    rw [key, RingHom.id_apply, LinearMap.map_smul, LinearMap.map_smul, key]

theorem liftOfInjectiveF_spec (g : B ⟶ C) (f : A ⟶ C) (hg : ∀ i, Function.Injective (g.f i).hom)
    (hf : ∀ i a, ∃ b, (g.f i).hom b = (f.f i).hom a) (i : ℤ) (a : A.X i) :
    (g.f i).hom (liftOfInjectiveF g f hg hf i a) = (f.f i).hom a :=
  (hf i a).choose_spec

/-- The factorization of a chain map `f` through a degreewise injective chain map `g`, when every
component of `f` takes values in the image of the corresponding component of `g`. -/
def liftOfInjective (g : B ⟶ C) (f : A ⟶ C) (hg : ∀ i, Function.Injective (g.f i).hom)
    (hf : ∀ i a, ∃ b, (g.f i).hom b = (f.f i).hom a) : A ⟶ B where
  f i := ModuleCat.ofHom (liftOfInjectiveF g f hg hf i)
  comm' i j _ := by
    ext a
    apply hg j
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom]
    rw [liftOfInjectiveF_spec]
    have h1 := congrArg (fun φ => φ.hom (liftOfInjectiveF g f hg hf i a)) (g.comm i j)
    have h2 := congrArg (fun φ => φ.hom a) (f.comm i j)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1 h2
    rw [← h1, liftOfInjectiveF_spec, h2]

theorem liftOfInjective_comp (g : B ⟶ C) (f : A ⟶ C) (hg : ∀ i, Function.Injective (g.f i).hom)
    (hf : ∀ i a, ∃ b, (g.f i).hom b = (f.f i).hom a) : liftOfInjective g f hg hf ≫ g = f := by
  ext i a
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  exact liftOfInjectiveF_spec g f hg hf i a

end Lift

/-! ### Recognizing the homology of a complex of abelian groups -/

/-- The homology in degree `j` of a complex `K` of abelian groups is `Q`, given a surjective additive
map `ψ` from the `j`-cocycles to `Q` whose kernel is the image of the incoming differential. -/
def homologyAddEquivZ (K : CochainComplex (ModuleCat.{0} ℤ) ℤ) (i j l : ℤ)
    (hi : (ComplexShape.up ℤ).prev j = i) (hl : (ComplexShape.up ℤ).next j = l)
    {Q : Type} [AddCommGroup Q] (ψ : LinearMap.ker (K.d j l).hom →+ Q)
    (hψ : Function.Surjective ψ)
    (hker : ∀ x, ψ x = 0 ↔ ∃ y : K.X i, (K.d i j).hom y = (x : K.X j)) : K.homology j ≃+ Q :=
  (K.homologyIsoSc' i j l hi hl).toLinearEquiv.toAddEquiv.trans
    (shortComplexHomologyAddEquiv (K.sc' i j l) ψ hψ hker)

/-- `homologyAddEquivZ` sends the class of a cycle `c` to `ψ` of its underlying cocycle. -/
theorem homologyAddEquivZ_homologyπ (K : CochainComplex (ModuleCat.{0} ℤ) ℤ) (i j l : ℤ)
    (hi : (ComplexShape.up ℤ).prev j = i) (hl : (ComplexShape.up ℤ).next j = l)
    {Q : Type} [AddCommGroup Q] (ψ : LinearMap.ker (K.d j l).hom →+ Q)
    (hψ : Function.Surjective ψ)
    (hker : ∀ x, ψ x = 0 ↔ ∃ y : K.X i, (K.d i j).hom y = (x : K.X j)) (c : K.cycles j) :
    homologyAddEquivZ K i j l hi hl ψ hψ hker ((K.homologyπ j).hom c) =
      ψ ⟨(K.iCycles j).hom c, by
        rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, K.iCycles_d]
        rfl⟩ := by
  have h1 := congr($(K.π_homologyIsoSc'_hom i j l hi hl).hom c)
  have h2 := congr($(K.cyclesIsoSc'_hom_iCycles i j l hi hl).hom c)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1 h2
  change shortComplexHomologyAddEquiv (K.sc' i j l) ψ hψ hker
    ((K.homologyIsoSc' i j l hi hl).hom.hom ((K.homologyπ j).hom c)) = _
  rw [h1, shortComplexHomologyAddEquiv_homologyπ]
  congr 1
  exact Subtype.ext h2

/-- If the term in degree `-1` vanishes, the zero-cocycles are the homology in degree zero. -/
theorem id_eq_zero_iff_of_subsingleton (K : CochainComplex (ModuleCat.{0} ℤ) ℤ)
    (h : Subsingleton (K.X (-1))) (x : LinearMap.ker (K.d 0 1).hom) :
    AddMonoidHom.id _ x = 0 ↔ ∃ y : K.X (-1), (K.d (-1) 0).hom y = (x : K.X 0) := by
  refine ⟨fun hx => ⟨0, (map_zero _).trans (congrArg Subtype.val hx).symm⟩, fun ⟨y, hy⟩ => ?_⟩
  rw [Subsingleton.elim y 0, map_zero] at hy
  exact Subtype.ext hy.symm

/-! ### The continuous cochains and the cocycle complex of a subgroup -/

section Setting

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [DistribMulAction G M] [TopologicalSpace M]
  [DiscreteTopology M] [ContinuousSMul G M]

variable (G M) in
/-- The continuous cochain complex `C^•_cont(G, M)`, indexed by `ℤ`, zero in negative degrees. -/
abbrev contCochainCx : CochainComplex (ModuleCat.{0} ℤ) ℤ := (natCx (contCochains ℤ G M)).toCC

/-- The inclusion of the cocycle complex of `L` into the continuous cochain complex. -/
abbrev subgroupCocycleι (L : AddSubgroup (H1 G M)) :
    subgroupCocycleComplex L ⟶ contCochainCx G M :=
  GHom.toCC (cocycleConditionι (subgroupCocycleSub L) (subgroupCocycleSub_d_zero L))

theorem contCochainCx_d01 (y : (contCochainCx G M).X 0) :
    ((contCochainCx G M).d 0 1).hom y = contD ℤ G M 0 y :=
  (GCx.toCC_d_hom (natCx (contCochains ℤ G M)) 0 1 rfl y).trans
    (natCx_d (contCochains ℤ G M) 0 y)

theorem contCochainCx_d12 (y : (contCochainCx G M).X 1) :
    ((contCochainCx G M).d 1 2).hom y = contD ℤ G M 1 y :=
  (GCx.toCC_d_hom (natCx (contCochains ℤ G M)) 1 2 rfl y).trans
    (natCx_d (contCochains ℤ G M) 1 y)

theorem contCochainCx_subsingleton (i : ℤ) (hi : i < 0) :
    Subsingleton ((contCochainCx G M).X i) := by
  obtain ⟨m, rfl⟩ := Int.eq_negSucc_of_lt_zero hi
  change Subsingleton PUnit
  infer_instance

/-- The cocycle complex of `L` vanishes outside degrees zero and one. -/
theorem subgroupCocycleComplex_subsingleton (L : AddSubgroup (H1 G M)) (i : ℤ)
    (hi : i < 0 ∨ 1 < i) : Subsingleton ((subgroupCocycleComplex L).X i) := by
  rcases hi with hi | hi
  · obtain ⟨m, rfl⟩ := Int.eq_negSucc_of_lt_zero hi
    change Subsingleton PUnit
    infer_instance
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = ((n + 2 : ℕ) : ℤ) := ⟨(i - 2).toNat, by omega⟩
    change Subsingleton (⊥ : Submodule ℤ (contCochain ℤ G M (n + 2)))
    infer_instance

/-- A continuous one-cocycle whose class lies in `L` belongs to the span of the cocycles
representing `L`: it is the cocycle attached to a crossed homomorphism with class in `L`. -/
theorem mem_subgroupCocycleSub_of_class_mem (L : AddSubgroup (H1 G M))
    (z : LinearMap.ker ((contCochains ℤ G M).d 1 2).hom) (h : kerToH1 (k := ℤ) z ∈ L) :
    (z : (contCochains ℤ G M).X 1) ∈ subgroupCocycleSub L := by
  let c : Z1 G M := ⟨fun g => contFun (z : (contCochains ℤ G M).X 1) (fun _ => g),
    mem_Z1_of_d_eq_zero _ z.2⟩
  have hc : (cocycleCochain c : (contCochains ℤ G M).X 1) = (z : (contCochains ℤ G M).X 1) := by
    refine contCochains_ext (k := ℤ) (n := 1) fun v => ?_
    change contFun (z : (contCochains ℤ G M).X 1) (fun _ => v 0) =
      contFun (z : (contCochains ℤ G M).X 1) v
    rw [show (fun _ : Fin 1 => v 0) = v from funext fun i => by rw [Subsingleton.elim i 0]]
  rw [← hc]
  exact Submodule.subset_span ⟨c, h, rfl⟩

variable {X : CochainComplex (ModuleCat.{0} ℤ) ℤ} (Φ : X ⟶ contCochainCx G M)

theorem phi_f_one_mem_ker (x : X.X 1) (hx : (X.d 1 2).hom x = 0) :
    (Φ.f 1).hom x ∈ LinearMap.ker ((contCochains ℤ G M).d 1 2).hom := by
  have h := congrArg (fun φ => φ.hom x) (Φ.comm 1 2)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, hx, map_zero] at h
  rw [contCochainCx_d12] at h
  exact h

/-- The class in `H¹(G, M)` of the continuous cocycle `Φ¹ x`, for a one-cycle `x` of `X`. -/
def cycleClass (x : X.X 1) (hx : (X.d 1 2).hom x = 0) : H1 G M :=
  kerToH1 (k := ℤ) ⟨(Φ.f 1).hom x, phi_f_one_mem_ker Φ x hx⟩

theorem phi_f_zero_mem_ker (x : X.X 0) (hx : (X.d 0 1).hom x = 0) :
    (Φ.f 0).hom x ∈ LinearMap.ker ((contCochainCx G M).d 0 1).hom := by
  have h := congrArg (fun φ => φ.hom x) (Φ.comm 0 1)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, hx, map_zero] at h
  exact h

/-- The map induced by `Φ⁰` from the zero-cocycles of `X` to the continuous zero-cocycles. -/
def cycleMap0 (x : {x : X.X 0 // (X.d 0 1).hom x = 0}) :
    {c : contCochain ℤ G M 0 // contD ℤ G M 0 c = 0} :=
  ⟨(Φ.f 0).hom x.1, (contCochainCx_d01 _).symm.trans (phi_f_zero_mem_ker Φ x.1 x.2)⟩

/-- The inclusion of the truncation lands in the one-cycles of `X`. -/
theorem ιTruncLE_f_one_d (t : (X.truncLE 1).X 1) :
    (X.d 1 2).hom (((X.ιTruncLE 1).f 1).hom t) = 0 := by
  have h := congrArg (fun φ => φ.hom t) ((X.ιTruncLE 1).comm 1 2)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  rw [h]
  have hz : Subsingleton ((X.truncLE 1).X 2) :=
    ModuleCat.isZero_iff_subsingleton.mp (CochainComplex.isZero_of_isStrictlyLE _ 1 2 (by omega))
  rw [Subsingleton.elim (((X.truncLE 1).d 1 2).hom t) 0, map_zero]

variable {L : AddSubgroup (H1 G M)}

theorem truncComparison_exists (hL : ∀ x hx, cycleClass Φ x hx ∈ L) (i : ℤ)
    (a : (X.truncLE 1).X i) : ∃ b, ((subgroupCocycleι L).f i).hom b =
      ((X.ιTruncLE 1 ≫ Φ).f i).hom a := by
  rcases lt_or_ge i 0 with hi | hi
  · have := contCochainCx_subsingleton (G := G) (M := M) i hi
    exact ⟨0, Subsingleton.elim _ _⟩
  rcases (show i = 0 ∨ i = 1 ∨ 1 < i by omega) with rfl | rfl | hi2
  · exact ⟨ofCondZero (subgroupCocycleSub L) (subgroupCocycleSub_d_zero L)
      ((Φ.f 0).hom (((X.ιTruncLE 1).f 0).hom a)), rfl⟩
  · have hmem := mem_subgroupCocycleSub_of_class_mem L _ (hL _ (ιTruncLE_f_one_d a))
    exact ⟨ofCondOne (subgroupCocycleSub L) (subgroupCocycleSub_d_zero L)
      ⟨(Φ.f 1).hom (((X.ιTruncLE 1).f 1).hom a), Submodule.mem_sup_left hmem⟩, rfl⟩
  · have hz : Subsingleton ((X.truncLE 1).X i) :=
      ModuleCat.isZero_iff_subsingleton.mp (CochainComplex.isZero_of_isStrictlyLE _ 1 i hi2)
    refine ⟨0, ?_⟩
    rw [map_zero, Subsingleton.elim a 0, map_zero]

/-- **The comparison map** `τ^{≤ 1} X ⟶ subgroupCocycleComplex L`: `Φ⁰` in degree zero and `Φ¹` on
one-cycles in degree one. -/
def truncComparison (hL : ∀ x hx, cycleClass Φ x hx ∈ L) :
    X.truncLE 1 ⟶ subgroupCocycleComplex L :=
  liftOfInjective (subgroupCocycleι L) (X.ιTruncLE 1 ≫ Φ)
    (fun i => (ModuleCat.mono_iff_injective _).1 (cocycleConditionι_mono _ _ i))
    (truncComparison_exists Φ hL)

/-- Followed by the inclusion into `C^•_cont(G, M)`, the comparison map is
`τ^{≤ 1} X ⟶ X ⟶ C^•_cont(G, M)`. -/
theorem truncComparison_comp_ι (hL : ∀ x hx, cycleClass Φ x hx ∈ L) :
    truncComparison Φ hL ≫ subgroupCocycleι L = X.ιTruncLE 1 ≫ Φ :=
  liftOfInjective_comp _ _ _ _

/-- Degree one: the underlying cochain of the image of `t` is `Φ¹` of the cycle `t`. -/
theorem truncComparison_f_one_apply (hL : ∀ x hx, cycleClass Φ x hx ∈ L)
    (t : (X.truncLE 1).X 1) :
    (condOne (subgroupCocycleSub L) (subgroupCocycleSub_d_zero L)
      (((truncComparison Φ hL).f 1).hom t) : contCochain ℤ G M 1) =
      (Φ.f 1).hom (((X.ιTruncLE 1).f 1).hom t) :=
  congrArg (fun φ => φ.hom t) (HomologicalComplex.congr_hom (truncComparison_comp_ι Φ hL) 1)

/-- Degree zero: the comparison map is `Φ⁰`. -/
theorem truncComparison_f_zero_apply (hL : ∀ x hx, cycleClass Φ x hx ∈ L)
    (t : (X.truncLE 1).X 0) :
    ((truncComparison Φ hL).f 0).hom t = ofCondZero (subgroupCocycleSub L)
      (subgroupCocycleSub_d_zero L) ((Φ.f 0).hom (((X.ιTruncLE 1).f 0).hom t)) := by
  apply (ModuleCat.mono_iff_injective _).1 (cocycleConditionι_mono _ _ 0)
  exact congrArg (fun φ => φ.hom t) (HomologicalComplex.congr_hom (truncComparison_comp_ι Φ hL) 0)

theorem cycleClass_congr {x y : X.X 1} (hx : (X.d 1 2).hom x = 0) (hy : (X.d 1 2).hom y = 0)
    (h : x = y) : cycleClass Φ x hx = cycleClass Φ y hy := by
  subst h
  rfl

/-- Boundaries have trivial class. -/
theorem cycleClass_eq_zero_of_boundary (y : X.X 0) (x : X.X 1) (hx : (X.d 1 2).hom x = 0)
    (hxy : (X.d 0 1).hom y = x) : cycleClass Φ x hx = 0 := by
  unfold cycleClass
  rw [kerToH1_eq_zero_iff]
  refine ⟨(Φ.f 0).hom y, ?_⟩
  have h := congrArg (fun φ => φ.hom y) (Φ.comm 0 1)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, hxy] at h
  rw [contCochainCx_d01] at h
  exact h

theorem cycleClass_add (x y : X.X 1) (hx : (X.d 1 2).hom x = 0) (hy : (X.d 1 2).hom y = 0)
    (hxy : (X.d 1 2).hom (x + y) = 0) :
    cycleClass Φ (x + y) hxy = cycleClass Φ x hx + cycleClass Φ y hy := by
  unfold cycleClass
  rw [← map_add]
  congr 1
  exact Subtype.ext (map_add _ _ _)

/-- The class map on one-cycles, as an additive map into `L`. -/
def cycleClassHom (hL : ∀ x hx, cycleClass Φ x hx ∈ L) : LinearMap.ker (X.d 1 2).hom →+ L where
  toFun x := ⟨cycleClass Φ x.1 x.2, hL x.1 x.2⟩
  map_zero' := Subtype.ext (cycleClass_eq_zero_of_boundary Φ 0 _
    (0 : LinearMap.ker (X.d 1 2).hom).2 (map_zero _))
  map_add' x y := Subtype.ext (cycleClass_add Φ x.1 y.1 x.2 y.2 (x + y).2)

theorem cycleClassHom_apply (hL : ∀ x hx, cycleClass Φ x hx ∈ L)
    (x : LinearMap.ker (X.d 1 2).hom) :
    (cycleClassHom Φ hL x : H1 G M) = cycleClass Φ x.1 x.2 := rfl

theorem cycleClassHom_surjective (hL : ∀ x hx, cycleClass Φ x hx ∈ L)
    (h1surj : ∀ s ∈ L, ∃ x hx, cycleClass Φ x hx = s) :
    Function.Surjective (cycleClassHom Φ hL) := by
  rintro ⟨s, hs⟩
  obtain ⟨x, hx, rfl⟩ := h1surj s hs
  exact ⟨⟨x, hx⟩, Subtype.ext (cycleClassHom_apply Φ hL ⟨x, hx⟩)⟩

theorem cycleClassHom_eq_zero_iff (hL : ∀ x hx, cycleClass Φ x hx ∈ L)
    (h1inj : ∀ x hx, cycleClass Φ x hx = 0 → ∃ y : X.X 0, (X.d 0 1).hom y = x)
    (x : LinearMap.ker (X.d 1 2).hom) :
    cycleClassHom Φ hL x = 0 ↔ ∃ y : X.X 0, (X.d 0 1).hom y = (x : X.X 1) := by
  rw [← Subtype.coe_inj, cycleClassHom_apply, ZeroMemClass.coe_zero]
  exact ⟨h1inj x.1 x.2, fun ⟨y, hy⟩ => cycleClass_eq_zero_of_boundary Φ y x.1 x.2 hy⟩

/-- The class map on the one-cocycles of the cocycle complex of `L`. -/
def subgroupKerClass (L : AddSubgroup (H1 G M)) :
    LinearMap.ker ((subgroupCocycleComplex L).d 1 2).hom →+ L :=
  (subgroupClass L).comp
    (LinearMap.ker ((subgroupCocycleComplex L).d 1 2).hom).subtype.toAddMonoidHom

theorem subgroupKerClass_apply (x : LinearMap.ker ((subgroupCocycleComplex L).d 1 2).hom) :
    subgroupKerClass L x = subgroupClass L x.1 := rfl

theorem subgroupKerClass_surjective : Function.Surjective (subgroupKerClass L) := by
  intro s
  obtain ⟨x, rfl⟩ := subgroupClass_surjective L s
  exact ⟨⟨x, cocycleCondition_toCC_d₁ _ _ x⟩, subgroupKerClass_apply _⟩

theorem subgroupKerClass_eq_zero_iff
    (x : LinearMap.ker ((subgroupCocycleComplex L).d 1 2).hom) :
    subgroupKerClass L x = 0 ↔ ∃ y : (subgroupCocycleComplex L).X 0,
      ((subgroupCocycleComplex L).d 0 1).hom y = (x : (subgroupCocycleComplex L).X 1) := by
  rw [subgroupKerClass_apply, subgroupClass_zero_iff]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨ofCondZero (subgroupCocycleSub L) (subgroupCocycleSub_d_zero L) c,
      Subtype.ext ((cocycleCondition_toCC_d₀ (subgroupCocycleSub L)
        (subgroupCocycleSub_d_zero L) _).trans hc)⟩
  · rintro ⟨y, hy⟩
    exact ⟨_, (cocycleCondition_toCC_d₀ (subgroupCocycleSub L) (subgroupCocycleSub_d_zero L)
      y).symm.trans (congrArg (fun v => (condOne (subgroupCocycleSub L)
        (subgroupCocycleSub_d_zero L) v : contCochain ℤ G M 1)) hy)⟩

/-- On a degree-one element of the truncation, the class of its image is the class of `Φ¹ t`. -/
theorem subgroupClass_truncComparison (hL : ∀ x hx, cycleClass Φ x hx ∈ L)
    (t : (X.truncLE 1).X 1) :
    (subgroupClass L (((truncComparison Φ hL).f 1).hom t) : H1 G M) =
      cycleClass Φ (((X.ιTruncLE 1).f 1).hom t) (ιTruncLE_f_one_d t) := by
  change kerToH1 (k := ℤ) (subgroupCycle L _) = kerToH1 (k := ℤ) _
  congr 1
  exact Subtype.ext (truncComparison_f_one_apply Φ hL t)

/-- Degree one: the comparison map is an isomorphism on `H¹`. -/
theorem isIso_homologyMap_one (hL : ∀ x hx, cycleClass Φ x hx ∈ L)
    (h1inj : ∀ x hx, cycleClass Φ x hx = 0 → ∃ y : X.X 0, (X.d 0 1).hom y = x)
    (h1surj : ∀ s ∈ L, ∃ x hx, cycleClass Φ x hx = s) :
    IsIso (HomologicalComplex.homologyMap (truncComparison Φ hL) 1) := by
  let eX := homologyAddEquivZ X 0 1 2 (by simp) (by simp) (cycleClassHom Φ hL)
    (cycleClassHom_surjective Φ hL h1surj) (cycleClassHom_eq_zero_iff Φ hL h1inj)
  let eY := homologyAddEquivZ (subgroupCocycleComplex L) 0 1 2 (by simp) (by simp)
    (subgroupKerClass L) subgroupKerClass_surjective subgroupKerClass_eq_zero_iff
  have hcompat : ∀ h, eY ((HomologicalComplex.homologyMap (truncComparison Φ hL) 1).hom h) =
      eX ((HomologicalComplex.homologyMap (X.ιTruncLE 1) 1).hom h) := by
    intro h
    obtain ⟨t, rfl⟩ := (ModuleCat.epi_iff_surjective _).1
      (inferInstance : Epi ((X.truncLE 1).homologyπ 1)) h
    have e1 := congr($(HomologicalComplex.homologyπ_naturality (truncComparison Φ hL) 1).hom t)
    have e2 := congr($(HomologicalComplex.homologyπ_naturality (X.ιTruncLE 1) 1).hom t)
    have e3 := congr($(HomologicalComplex.cyclesMap_i (truncComparison Φ hL) 1).hom t)
    have e4 := congr($(HomologicalComplex.cyclesMap_i (X.ιTruncLE 1) 1).hom t)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e1 e2 e3 e4
    rw [e1, e2, homologyAddEquivZ_homologyπ, homologyAddEquivZ_homologyπ]
    apply Subtype.ext
    rw [subgroupKerClass_apply, cycleClassHom_apply]
    change (subgroupClass L ((HomologicalComplex.iCycles (subgroupCocycleComplex L) 1).hom
      ((HomologicalComplex.cyclesMap (truncComparison Φ hL) 1).hom t)) : H1 G M) = _
    rw [e3, subgroupClass_truncComparison]
    exact cycleClass_congr Φ _ _ e4.symm
  have hι : Function.Bijective (HomologicalComplex.homologyMap (X.ιTruncLE 1) 1).hom := by
    have : IsIso (HomologicalComplex.homologyMap (X.ιTruncLE 1) 1) :=
      (quasiIsoAt_iff_isIso_homologyMap _ _).1 (CochainComplex.quasiIsoAt_ιTruncLE X 1 1 le_rfl)
    exact (ConcreteCategory.isIso_iff_bijective _).1 this
  have heq : (HomologicalComplex.homologyMap (truncComparison Φ hL) 1).hom =
      eY.symm ∘ eX ∘ (HomologicalComplex.homologyMap (X.ιTruncLE 1) 1).hom := by
    funext h
    simp only [Function.comp_apply, ← hcompat, AddEquiv.symm_apply_apply]
  apply (ConcreteCategory.isIso_iff_bijective _).2
  change Function.Bijective (HomologicalComplex.homologyMap (truncComparison Φ hL) 1).hom
  rw [heq]
  exact eY.symm.bijective.comp (eX.bijective.comp hι)

/-- Degree zero: `Φ` is an isomorphism on `H⁰` when `X` vanishes in negative degrees and `Φ⁰` is
bijective on zero-cocycles. -/
theorem isIso_homologyMap_zero_of (hX : ∀ i < 0, Subsingleton (X.X i))
    (h0 : Function.Bijective (cycleMap0 Φ)) : IsIso (HomologicalComplex.homologyMap Φ 0) := by
  let eX := homologyAddEquivZ X (-1) 0 1 (by simp) (by simp) (AddMonoidHom.id _)
    Function.surjective_id (id_eq_zero_iff_of_subsingleton X (hX (-1) (by norm_num)))
  let eY := homologyAddEquivZ (contCochainCx G M) (-1) 0 1 (by simp) (by simp) (AddMonoidHom.id _)
    Function.surjective_id (id_eq_zero_iff_of_subsingleton _ (contCochainCx_subsingleton (-1)
      (by norm_num)))
  let r : LinearMap.ker (X.d 0 1).hom → LinearMap.ker ((contCochainCx G M).d 0 1).hom :=
    fun x => ⟨(Φ.f 0).hom x.1, phi_f_zero_mem_ker Φ x.1 x.2⟩
  have hcompat : ∀ h, eY ((HomologicalComplex.homologyMap Φ 0).hom h) = r (eX h) := by
    intro h
    obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective _).1
      (inferInstance : Epi (X.homologyπ 0)) h
    have e1 := congr($(HomologicalComplex.homologyπ_naturality Φ 0).hom c)
    have e3 := congr($(HomologicalComplex.cyclesMap_i Φ 0).hom c)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e1 e3
    rw [e1, homologyAddEquivZ_homologyπ, homologyAddEquivZ_homologyπ]
    exact Subtype.ext e3
  have hr : Function.Bijective r := by
    constructor
    · intro a b hab
      have h1 : cycleMap0 Φ ⟨a.1, a.2⟩ = cycleMap0 Φ ⟨b.1, b.2⟩ :=
        Subtype.ext (congrArg Subtype.val hab)
      exact Subtype.ext (congrArg Subtype.val (h0.1 h1))
    · intro c
      obtain ⟨x, hx⟩ := h0.2 ⟨c.1, (contCochainCx_d01 _).symm.trans c.2⟩
      exact ⟨⟨x.1, x.2⟩, Subtype.ext (congrArg Subtype.val hx)⟩
  have heq : (HomologicalComplex.homologyMap Φ 0).hom = eY.symm ∘ r ∘ eX := by
    funext h
    simp only [Function.comp_apply, ← hcompat, AddEquiv.symm_apply_apply]
  apply (ConcreteCategory.isIso_iff_bijective _).2
  change Function.Bijective (HomologicalComplex.homologyMap Φ 0).hom
  rw [heq]
  exact eY.symm.bijective.comp (hr.comp eX.bijective)

/-- **The comparison map is a quasi-isomorphism** when `X` vanishes in negative degrees, `Φ⁰` is
bijective on zero-cocycles, a one-cycle with trivial class is a boundary, and every element of
`L` is the class of a one-cycle. -/
theorem quasiIso_truncComparison (hL : ∀ x hx, cycleClass Φ x hx ∈ L)
    (hX : ∀ i < 0, Subsingleton (X.X i)) (h0 : Function.Bijective (cycleMap0 Φ))
    (h1inj : ∀ x hx, cycleClass Φ x hx = 0 → ∃ y : X.X 0, (X.d 0 1).hom y = x)
    (h1surj : ∀ s ∈ L, ∃ x hx, cycleClass Φ x hx = s) :
    QuasiIso (truncComparison Φ hL) := by
  rw [quasiIso_iff]
  intro i
  rcases lt_or_ge i 0 with hi | hi
  · have hXe : X.ExactAt i := by
      have := hX i hi
      exact ShortComplex.exact_of_isZero_X₂ _ (ModuleCat.isZero_of_subsingleton (X.X i))
    have hT : (X.truncLE 1).ExactAt i :=
      (quasiIsoAt_iff_exactAt' (X.ιTruncLE 1) i hXe).1
        (CochainComplex.quasiIsoAt_ιTruncLE X 1 i (by omega))
    have hY : (subgroupCocycleComplex L).ExactAt i := by
      have := subgroupCocycleComplex_subsingleton L i (Or.inl hi)
      exact ShortComplex.exact_of_isZero_X₂ _
        (ModuleCat.isZero_of_subsingleton ((subgroupCocycleComplex L).X i))
    exact (quasiIsoAt_iff_exactAt _ i hT).2 hY
  rcases (show i = 0 ∨ i = 1 ∨ 1 < i by omega) with rfl | rfl | hi2
  · rw [quasiIsoAt_iff_isIso_homologyMap]
    have key : HomologicalComplex.homologyMap (truncComparison Φ hL) 0 ≫
        HomologicalComplex.homologyMap (subgroupCocycleι L) 0 =
        HomologicalComplex.homologyMap (X.ιTruncLE 1) 0 ≫ HomologicalComplex.homologyMap Φ 0 := by
      rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
        truncComparison_comp_ι]
    have : IsIso (HomologicalComplex.homologyMap (subgroupCocycleι L) 0) :=
      cocycleCondition_isIso_homologyMap_zero _ _
    have : IsIso (HomologicalComplex.homologyMap (X.ιTruncLE 1) 0) :=
      (quasiIsoAt_iff_isIso_homologyMap _ _).1 (CochainComplex.quasiIsoAt_ιTruncLE X 1 0 (by omega))
    have : IsIso (HomologicalComplex.homologyMap Φ 0) := isIso_homologyMap_zero_of Φ hX h0
    have : IsIso (HomologicalComplex.homologyMap (truncComparison Φ hL) 0 ≫
        HomologicalComplex.homologyMap (subgroupCocycleι L) 0) := by
      rw [key]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (HomologicalComplex.homologyMap (subgroupCocycleι L) 0)
  · rw [quasiIsoAt_iff_isIso_homologyMap]
    exact isIso_homologyMap_one Φ hL h1inj h1surj
  · have hT : (X.truncLE 1).ExactAt i :=
      ShortComplex.exact_of_isZero_X₂ _
        (CochainComplex.isZero_of_isStrictlyLE (X.truncLE 1) 1 i hi2)
    have hY : (subgroupCocycleComplex L).ExactAt i := by
      have := subgroupCocycleComplex_subsingleton L i (Or.inr hi2)
      exact ShortComplex.exact_of_isZero_X₂ _
        (ModuleCat.isZero_of_subsingleton ((subgroupCocycleComplex L).X i))
    exact (quasiIsoAt_iff_exactAt _ i hT).2 hY

end Setting

end ZInQ.Manuscript.RC53Assist.CentralBridge
