import ZInQKernel.Contrib.OneProof.K16InertiaH1
import ZInQKernel.Contrib.OneProof.HochschildSerreExt
import ZInQKernel.Contrib.OneProof.HochschildSerreRestriction

/-!
# Continuous-cochain `H¹` agrees with derived-functor `H¹` for discrete modules

Let `G` be a topological group and `M` a discrete `G`-module (an object of `DiscMod G`).
The degree-one cohomology computed with locally constant inhomogeneous cochains,
`contH1 G M` (lane L4b), agrees with the derived-functor cohomology `groupCoh G 1 M`
(`H¹(RΓ(G, M[0]))`) and with `Ext¹_{DiscMod G}(ℤ, M)`.

This is the classical dimension-shifting comparison (Serre, *Galois Cohomology*, I.2.2;
Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields*, I.2 and II.1):

* (`mem_contCoboundaries1_of_injective`) for an injective discrete module `J`, every
  continuous 1-cocycle `f` is a coboundary: the extension `J × ℤ` with
  `g • (j, n) = (g • j + n • f g, n)` is discrete because `f` is locally constant,
  injectivity of `J` gives a retraction `r`, and `f g = g • j₀ - j₀` for `j₀ = r (0, 1)`;
* for a short exact sequence `0 → M → J → C → 0` of discrete modules with `J`
  injective, both `contH1 G M` and `Ext¹(ℤ, M)` are the quotient of
  `P = {j ∈ J | image of j in C is G-invariant}` by `J^G + M`
  (`contH1EquivExtOfShortExact`); on the cochain side `j ↦ [g ↦ g • j - j]`, on the
  `Ext` side `j ↦ δ(image of j)` with `δ` the connecting map of the covariant long exact
  `Ext` sequence (`Ext¹(ℤ, J) = 0`);
* applied to an injective hull (`EnoughInjectives (DiscMod G)`) this gives
  `contH1EquivExt : contH1 G M ≃+ Ext¹(ℤ, M)` and, through `groupCohExtEquiv`,
  `contH1EquivGroupCoh : contH1 G M ≃+ groupCoh G 1 M`.
-/

universe u w w'

noncomputable section

namespace ZInQ.Contrib.K16LocalCone

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre

section ActionInstance

variable {G : Type u} [Group G]

/-- The action of `G` on the underlying abelian group of a `G`-module. -/
instance actionDistribMulAction (M : Action AddCommGrpCat.{u} G) : DistribMulAction G M.V where
  smul g x := (M.ρ g).asHom.hom x
  one_smul x := rho_one_apply M x
  mul_smul a b x := rho_mul_apply M a b x
  smul_zero g := map_zero (M.ρ g).asHom.hom
  smul_add g x y := map_add (M.ρ g).asHom.hom x y

lemma action_smul_def (M : Action AddCommGrpCat.{u} G) (g : G) (x : M.V) :
    g • x = (M.ρ g).asHom.hom x := rfl

lemma hom_smul {M N : Action AddCommGrpCat.{u} G} (f : M ⟶ N) (g : G) (x : M.V) :
    f.hom.hom (g • x) = g • f.hom.hom x :=
  hom_ρ_apply f g x

end ActionInstance

section Twist

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The twisted endomorphism `(j, n) ↦ (g • j + n • f g, n)` of `J × ℤ`. -/
def twistHom (J : Action AddCommGrpCat.{u} G) (f : G → J.V) (g : G) :
    (J.V × ULift.{u} ℤ) →+ (J.V × ULift.{u} ℤ) :=
  AddMonoidHom.mk' (fun p => (g • p.1 + p.2.down • f g, p.2)) (fun p q => by
    refine Prod.ext ?_ rfl
    show g • (p.1 + q.1) + (p.2.down + q.2.down) • f g =
      (g • p.1 + p.2.down • f g) + (g • q.1 + q.2.down • f g)
    rw [smul_add, add_zsmul]
    abel)

omit [TopologicalSpace G] in
lemma twistHom_apply (J : Action AddCommGrpCat.{u} G) (f : G → J.V) (g : G)
    (p : J.V × ULift.{u} ℤ) : twistHom J f g p = (g • p.1 + p.2.down • f g, p.2) := rfl

/-- The extension of `ℤ` by `J` attached to a continuous cocycle `f`. -/
def twistAction (J : Action AddCommGrpCat.{u} G) (f : contCocycles1 G J.V) :
    Action AddCommGrpCat.{u} G where
  V := AddCommGrpCat.of (J.V × ULift.{u} ℤ)
  ρ :=
    { toFun := fun g => End.of (AddCommGrpCat.ofHom (twistHom J f g))
      map_one' := by
        refine End.ext (AddCommGrpCat.ext fun p => Prod.ext ?_ rfl)
        show (1 : G) • p.1 + p.2.down • (f : G → J.V) 1 = p.1
        rw [one_smul, cocycle_one f.2.2, zsmul_zero, add_zero]
      map_mul' := fun a b => by
        refine End.ext (AddCommGrpCat.ext fun p => Prod.ext ?_ rfl)
        show (a * b) • p.1 + p.2.down • (f : G → J.V) (a * b) =
          a • (b • p.1 + p.2.down • (f : G → J.V) b) + p.2.down • (f : G → J.V) a
        have hc : a • (p.2.down • (f : G → J.V) b) = p.2.down • (a • (f : G → J.V) b) :=
          map_zsmul (J.ρ a).asHom.hom _ _
        rw [f.2.2, mul_smul, zsmul_add, smul_add a, hc]
        abel }

lemma twistAction_smul (J : Action AddCommGrpCat.{u} G) (f : contCocycles1 G J.V) (g : G)
    (p : (twistAction J f).V) :
    g • p = ((g • (p : J.V × ULift.{u} ℤ).1 + (p : J.V × ULift.{u} ℤ).2.down •
      (f : G → J.V) g, (p : J.V × ULift.{u} ℤ).2) : J.V × ULift.{u} ℤ) := rfl

variable [IsTopologicalGroup G]

lemma twistAction_isDiscrete (J : DiscMod G) (f : contCocycles1 G J.obj.V) :
    IsDiscreteAction G (twistAction J.obj f) := by
  intro p
  let H : Subgroup G := stabSubgroup J.obj (p : J.obj.V × ULift.{u} ℤ).1 ⊓
    zeroSubgroup ⊤ (f : G → J.obj.V) f.2.2
  have hH : IsOpen (H : Set G) := by
    rw [Subgroup.coe_inf]
    exact (J.isOpen_stab _).inter
      (isOpen_zeroSubgroup (by rw [Subgroup.coe_top]; exact isOpen_univ) f.2.1 f.2.2)
  refine isOpen_stab_of_le hH ?_
  rintro g ⟨hg1, hg2⟩
  have hg1' : g • (p : J.obj.V × ULift.{u} ℤ).1 = (p : J.obj.V × ULift.{u} ℤ).1 := hg1
  change g • p = p
  rw [twistAction_smul, hg1', (mem_zeroSubgroup.1 hg2).2, zsmul_zero, add_zero]
  rfl

/-- The extension `J × ℤ` as a discrete module. -/
abbrev twistDisc (J : DiscMod G) (f : contCocycles1 G J.obj.V) : DiscMod G :=
  DiscMod.mk (twistAction J.obj f) (twistAction_isDiscrete J f)

/-- The inclusion `J → J × ℤ`. -/
def twistIncl (J : DiscMod G) (f : contCocycles1 G J.obj.V) : J ⟶ twistDisc J f :=
  DiscMod.homMk
    { hom := AddCommGrpCat.ofHom (AddMonoidHom.inl J.obj.V (ULift.{u} ℤ))
      comm := fun g => by
        refine AddCommGrpCat.ext fun x => Prod.ext ?_ rfl
        show g • x = g • x + (0 : ℤ) • (f : G → J.obj.V) g
        rw [zero_zsmul, add_zero] }

instance twistIncl_mono (J : DiscMod G) (f : contCocycles1 G J.obj.V) :
    Mono (twistIncl J f) := by
  have h : Mono ((DiscMod.ι G).map (twistIncl J f)) :=
    mono_of_injective _ (fun x y hxy => congrArg Prod.fst hxy)
  exact (DiscMod.ι G).mono_of_mono_map h

/-- **Injective discrete modules have no continuous `H¹`.** -/
theorem mem_contCoboundaries1_of_injective (J : DiscMod G) [Injective J]
    (f : contCocycles1 G J.obj.V) : f ∈ contCoboundaries1 G J.obj.V := by
  let r : twistDisc J f ⟶ J := Injective.factorThru (𝟙 J) (twistIncl J f)
  have hr : ∀ x : J.obj.V, r.hom.hom.hom ((twistIncl J f).hom.hom.hom x) = x := fun x =>
    congrArg (fun φ : J ⟶ J => φ.hom.hom.hom x) (Injective.comp_factorThru (𝟙 J) (twistIncl J f))
  let p0 : (twistAction J.obj f).V := ((0, ⟨1⟩) : J.obj.V × ULift.{u} ℤ)
  refine ⟨r.hom.hom.hom p0, fun g => ?_⟩
  have h1 := hom_smul r.hom g p0
  have h2 : g • p0 = (twistIncl J f).hom.hom.hom ((f : G → J.obj.V) g) + p0 := by
    refine Prod.ext ?_ ?_
    · show g • (0 : J.obj.V) + (1 : ℤ) • (f : G → J.obj.V) g = (f : G → J.obj.V) g + 0
      rw [smul_zero, one_zsmul, zero_add, add_zero]
    · show (⟨1⟩ : ULift.{u} ℤ) = 0 + ⟨1⟩
      rw [zero_add]
  rw [h2, map_add, hr] at h1
  rw [← h1]
  abel

end Twist

section DimensionShift

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

lemma isLocallyConstant_smul (M : DiscMod G) (x : M.obj.V) :
    IsLocallyConstant (fun g : G => g • x) := by
  rw [IsLocallyConstant.iff_isOpen_fiber]
  intro v
  rw [isOpen_iff_forall_mem_open]
  intro g hg
  refine ⟨(fun h : G => g⁻¹ * h) ⁻¹' {k : G | (M.obj.ρ k).asHom.hom x = x}, ?_,
    (M.isOpen_stab x).preimage (by fun_prop), ?_⟩
  · intro h hh
    have hh' : (g⁻¹ * h) • x = x := hh
    have hg' : g • x = v := hg
    show h • x = v
    calc h • x = g • ((g⁻¹ * h) • x) := by rw [← mul_smul, mul_inv_cancel_left]
      _ = g • x := by rw [hh']
      _ = v := hg'
  · show (g⁻¹ * g) • x = x
    rw [inv_mul_cancel, one_smul]

/-- A morphism `ℤ → N` from a `G`-invariant element of `N`. -/
def homOfInvariant (N : DiscMod G) (x : N.obj.V) (hx : ∀ g : G, g • x = x) :
    trivialZDisc G ⟶ N :=
  DiscMod.homMk
    { hom := AddCommGrpCat.ofHom ((zmultiplesHom N.obj.V x).comp
        AddEquiv.ulift.toAddMonoidHom)
      comm := fun g => by
        ext ⟨k⟩
        change (k • x : N.obj.V) = (N.obj.ρ g).asHom.hom (k • x)
        rw [map_zsmul]
        exact congrArg (k • ·) (hx g).symm }

omit [IsTopologicalGroup G] in
lemma evalOne_homOfInvariant (N : DiscMod G) (x : N.obj.V) (hx : ∀ g : G, g • x = x) :
    (homOfInvariant N x hx).hom.hom.hom (ULift.up 1) = x :=
  one_zsmul x

omit [IsTopologicalGroup G] in
lemma hom_ext_trivialZ {N : DiscMod G} {φ ψ : trivialZDisc G ⟶ N}
    (h : φ.hom.hom.hom (ULift.up 1) = ψ.hom.hom.hom (ULift.up 1)) : φ = ψ := by
  apply DiscMod.hom_ext
  rintro ⟨k⟩
  have hk : (k • (ULift.up 1 : ULift.{u} ℤ)) = ULift.up k := by
    ext
    simp
  have e1 := (map_zsmul φ.hom.hom.hom k (ULift.up 1)).symm.trans (congrArg φ.hom.hom.hom hk)
  have e2 := (map_zsmul ψ.hom.hom.hom k (ULift.up 1)).symm.trans (congrArg ψ.hom.hom.hom hk)
  change φ.hom.hom.hom (ULift.up k) = ψ.hom.hom.hom (ULift.up k)
  rw [← e1, ← e2]
  exact congrArg (k • ·) h

omit [IsTopologicalGroup G] in
lemma evalOne_invariant {N : DiscMod G} (φ : trivialZDisc G ⟶ N) (g : G) :
    g • φ.hom.hom.hom (ULift.up 1) = φ.hom.hom.hom (ULift.up 1) :=
  (hom_smul φ.hom g (ULift.up 1)).symm

variable (S : ShortComplex (DiscMod G)) (hS : S.ShortExact)

include hS in
lemma forget_shortExact : (S.map (forgetDisc G)).ShortExact :=
  haveI := Functor.preservesFiniteLimits_of_preservesHomology (forgetDisc G)
  haveI := Functor.preservesFiniteColimits_of_preservesHomology (forgetDisc G)
  hS.map_of_exact _

include hS in
lemma sf_injective : Function.Injective S.f.hom.hom.hom :=
  (AddCommGrpCat.mono_iff_injective _).1 (forget_shortExact S hS).mono_f

include hS in
lemma sg_surjective : Function.Surjective S.g.hom.hom.hom :=
  (AddCommGrpCat.epi_iff_surjective _).1 (forget_shortExact S hS).epi_g

include hS in
lemma sg_eq_zero_iff (x : S.X₂.obj.V) :
    S.g.hom.hom.hom x = 0 ↔ ∃ m : S.X₁.obj.V, S.f.hom.hom.hom m = x := by
  constructor
  · exact ShortComplex.ab_exact_iff _ |>.1 (forget_shortExact S hS).exact x
  · rintro ⟨m, rfl⟩
    exact congrArg (fun φ : S.X₁ ⟶ S.X₃ => φ.hom.hom.hom m) S.zero

/-- Elements of `J` whose image in `C` is `G`-invariant. -/
def liftSubgroup : AddSubgroup S.X₂.obj.V :=
  (invariants S.X₃.obj ⊤).comap S.g.hom.hom.hom

lemma mem_liftSubgroup {j : S.X₂.obj.V} :
    j ∈ liftSubgroup S ↔ ∀ g : G, g • S.g.hom.hom.hom j = S.g.hom.hom.hom j :=
  ⟨fun h g => h g (Subgroup.mem_top g), fun h g _ => h g⟩

lemma sg_smul_sub (j : liftSubgroup S) (g : G) :
    S.g.hom.hom.hom (g • (j : S.X₂.obj.V) - j) = 0 := by
  rw [map_sub, hom_smul, (mem_liftSubgroup S).1 j.2 g, sub_self]

include hS in
/-- The `M`-valued function `g ↦ g • j - j` (for `j` with invariant image in `C`). -/
def cobFun (j : liftSubgroup S) (g : G) : S.X₁.obj.V :=
  Classical.choose ((sg_eq_zero_iff S hS _).1 (sg_smul_sub S j g))

lemma sf_cobFun (j : liftSubgroup S) (g : G) :
    S.f.hom.hom.hom (cobFun S hS j g) = g • (j : S.X₂.obj.V) - j :=
  Classical.choose_spec ((sg_eq_zero_iff S hS _).1 (sg_smul_sub S j g))

lemma cobFun_mem (j : liftSubgroup S) : cobFun S hS j ∈ contCocycles1 G S.X₁.obj.V := by
  refine ⟨IsLocallyConstant.desc _ S.f.hom.hom.hom ?_ (sf_injective S hS), fun g h => ?_⟩
  · have he : S.f.hom.hom.hom ∘ cobFun S hS j = fun g : G => g • (j : S.X₂.obj.V) - j := by
      funext g
      exact sf_cobFun S hS j g
    rw [he]
    exact (isLocallyConstant_smul S.X₂ _).sub (IsLocallyConstant.const _)
  · apply sf_injective S hS
    rw [map_add, hom_smul, sf_cobFun, sf_cobFun, sf_cobFun, smul_sub, mul_smul]
    abel

include hS in
/-- `j ↦ (g ↦ g • j - j)` as a homomorphism to continuous cocycles of `M`. -/
def cobCocycle : liftSubgroup S →+ contCocycles1 G S.X₁.obj.V where
  toFun j := ⟨cobFun S hS j, cobFun_mem S hS j⟩
  map_zero' := by
    apply Subtype.ext
    funext g
    apply sf_injective S hS
    rw [sf_cobFun]
    simp
  map_add' j k := by
    apply Subtype.ext
    funext g
    apply sf_injective S hS
    show S.f.hom.hom.hom (cobFun S hS (j + k) g) =
      S.f.hom.hom.hom (cobFun S hS j g + cobFun S hS k g)
    rw [map_add, sf_cobFun, sf_cobFun, sf_cobFun]
    simp only [AddSubgroup.coe_add, smul_add]
    abel

include hS in
/-- The cochain-side map `P → H¹_cont(G, M)`. -/
def alphaMap : liftSubgroup S →+ contH1 G S.X₁.obj.V :=
  (QuotientAddGroup.mk' _).comp (cobCocycle S hS)

lemma alphaMap_surjective [Injective S.X₂] : Function.Surjective (alphaMap S hS) := by
  intro x
  induction x using QuotientAddGroup.induction_on with
  | H f =>
  let F : contCocycles1 G S.X₂.obj.V :=
    ⟨fun g => S.f.hom.hom.hom ((f : G → S.X₁.obj.V) g),
      f.2.1.comp _, fun g h => by
        show S.f.hom.hom.hom ((f : G → S.X₁.obj.V) (g * h)) =
          S.f.hom.hom.hom ((f : G → S.X₁.obj.V) g) + g • S.f.hom.hom.hom ((f : G → S.X₁.obj.V) h)
        rw [f.2.2, map_add, hom_smul]⟩
  obtain ⟨j, hj⟩ := mem_contCoboundaries1_of_injective S.X₂ F
  have hjP : j ∈ liftSubgroup S := by
    rw [mem_liftSubgroup]
    intro g
    have h0 : S.g.hom.hom.hom (g • j - j) = 0 := by
      rw [← hj g]
      exact (sg_eq_zero_iff S hS _).2 ⟨_, rfl⟩
    rw [map_sub, sub_eq_zero, hom_smul] at h0
    exact h0
  refine ⟨⟨j, hjP⟩, ?_⟩
  show QuotientAddGroup.mk (cobCocycle S hS ⟨j, hjP⟩) = QuotientAddGroup.mk f
  congr 1
  apply Subtype.ext
  funext g
  apply sf_injective S hS
  show S.f.hom.hom.hom (cobFun S hS ⟨j, hjP⟩ g) = _
  rw [sf_cobFun]
  exact (hj g).symm

lemma alphaMap_eq_zero_iff (j : liftSubgroup S) :
    alphaMap S hS j = 0 ↔
      ∃ m : S.X₁.obj.V, ∀ g : G, g • ((j : S.X₂.obj.V) - S.f.hom.hom.hom m) =
        (j : S.X₂.obj.V) - S.f.hom.hom.hom m := by
  change (QuotientAddGroup.mk (cobCocycle S hS j) : contH1 G S.X₁.obj.V) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, fun g => ?_⟩
    have h := congrArg S.f.hom.hom.hom (hm g)
    change S.f.hom.hom.hom (cobFun S hS j g) = _ at h
    rw [sf_cobFun, map_sub, hom_smul] at h
    rw [smul_sub, sub_eq_sub_iff_sub_eq_sub]
    exact h
  · rintro ⟨m, hm⟩
    refine ⟨m, fun g => ?_⟩
    apply sf_injective S hS
    change S.f.hom.hom.hom (cobFun S hS j g) = _
    rw [sf_cobFun, map_sub, hom_smul]
    have h := hm g
    rw [smul_sub, sub_eq_sub_iff_sub_eq_sub] at h
    exact h

/-- The morphism `ℤ → C` attached to `j ∈ P` (it sends `1` to the image of `j`). -/
def liftHom : liftSubgroup S →+ (trivialZDisc G ⟶ S.X₃) :=
  AddMonoidHom.mk' (fun j => homOfInvariant S.X₃ (S.g.hom.hom.hom j) ((mem_liftSubgroup S).1 j.2))
    (fun j k => by
      apply hom_ext_trivialZ
      refine (evalOne_homOfInvariant _ _ _).trans (Eq.trans ?_ (DiscMod.add_apply _ _ _).symm)
      rw [evalOne_homOfInvariant, evalOne_homOfInvariant]
      exact map_add S.g.hom.hom.hom (j : S.X₂.obj.V) k)

lemma evalOne_liftHom (j : liftSubgroup S) :
    (liftHom S j).hom.hom.hom (ULift.up 1) = S.g.hom.hom.hom j :=
  evalOne_homOfInvariant S.X₃ _ ((mem_liftSubgroup S).1 j.2)

variable [HasExt.{w'} (DiscMod G)]

include hS in
/-- The `Ext`-side map `P → Ext¹(ℤ, M)`, `j ↦ δ(1 ↦ image of j)`. -/
def betaMap : liftSubgroup S →+ Ext.{w'} (trivialZDisc G) S.X₁ 1 :=
  AddMonoidHom.mk' (fun j => (Ext.mk₀ (liftHom S j)).comp hS.extClass (zero_add 1))
    (fun j k => by rw [map_add, Ext.mk₀_add, Ext.add_comp])

lemma betaMap_surjective [Injective S.X₂] : Function.Surjective (betaMap S hS) := by
  intro x
  obtain ⟨x₃, hx₃⟩ := Ext.covariant_sequence_exact₁ (trivialZDisc G) hS x
    (Ext.eq_zero_of_injective (n := 0) _) (zero_add 1)
  let φ := Ext.homEquiv₀ x₃
  obtain ⟨j, hj⟩ := sg_surjective S hS (φ.hom.hom.hom (ULift.up 1))
  have hjP : j ∈ liftSubgroup S := by
    rw [mem_liftSubgroup, hj]
    exact evalOne_invariant φ
  refine ⟨⟨j, hjP⟩, ?_⟩
  have he : liftHom S ⟨j, hjP⟩ = φ := by
    apply hom_ext_trivialZ
    rw [evalOne_liftHom]
    exact hj
  show (Ext.mk₀ (liftHom S ⟨j, hjP⟩)).comp hS.extClass (zero_add 1) = x
  rw [he, Ext.mk₀_homEquiv₀_apply, hx₃]

lemma betaMap_eq_zero_iff (j : liftSubgroup S) :
    betaMap S hS j = 0 ↔
      ∃ m : S.X₁.obj.V, ∀ g : G, g • ((j : S.X₂.obj.V) - S.f.hom.hom.hom m) =
        (j : S.X₂.obj.V) - S.f.hom.hom.hom m := by
  constructor
  · intro h
    obtain ⟨x₂, hx₂⟩ := Ext.covariant_sequence_exact₃ (trivialZDisc G) hS
      (Ext.mk₀ (liftHom S j)) (zero_add 1) h
    let ψ := Ext.homEquiv₀ x₂
    have hψ : ψ ≫ S.g = liftHom S j := by
      apply (Ext.mk₀_bijective _ _).1
      rw [← Ext.mk₀_comp_mk₀, Ext.mk₀_homEquiv₀_apply, hx₂]
    let j' := ψ.hom.hom.hom (ULift.up 1)
    have hj' : S.g.hom.hom.hom j' = S.g.hom.hom.hom j := by
      rw [← evalOne_liftHom, ← hψ]
      rfl
    obtain ⟨m, hm⟩ := (sg_eq_zero_iff S hS ((j : S.X₂.obj.V) - j')).1
      (by rw [map_sub, hj', sub_self])
    refine ⟨m, fun g => ?_⟩
    rw [hm, sub_sub_cancel]
    exact evalOne_invariant ψ g
  · rintro ⟨m, hm⟩
    let ψ := homOfInvariant S.X₂ ((j : S.X₂.obj.V) - S.f.hom.hom.hom m) hm
    have hψ : ψ ≫ S.g = liftHom S j := by
      apply hom_ext_trivialZ
      rw [evalOne_liftHom]
      change S.g.hom.hom.hom (ψ.hom.hom.hom (ULift.up 1)) = _
      rw [evalOne_homOfInvariant, map_sub, (sg_eq_zero_iff S hS _).2 ⟨m, rfl⟩, sub_zero]
    show (Ext.mk₀ (liftHom S j)).comp hS.extClass (zero_add 1) = 0
    rw [← hψ, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass,
      Ext.comp_zero]

lemma ker_alphaMap_eq_ker_betaMap :
    (alphaMap S hS).ker = (betaMap S hS).ker := by
  ext j
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, alphaMap_eq_zero_iff, betaMap_eq_zero_iff]

include hS in
/-- **Dimension shifting**: for a short exact sequence `0 → M → J → C → 0` of discrete
modules with `J` injective, `H¹_cont(G, M) ≃+ Ext¹(ℤ, M)`. -/
def contH1EquivExtOfShortExact [Injective S.X₂] :
    contH1 G S.X₁.obj.V ≃+ Ext.{w'} (trivialZDisc G) S.X₁ 1 :=
  (QuotientAddGroup.quotientKerEquivOfSurjective _ (alphaMap_surjective S hS)).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq (ker_alphaMap_eq_ker_betaMap S hS)).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective _ (betaMap_surjective S hS)))

/-- The comparison sends the class of `g ↦ g • j - j` (computed in `M`) to `δ(1 ↦ image
of j)`. -/
lemma contH1EquivExtOfShortExact_alphaMap [Injective S.X₂] (j : liftSubgroup S) :
    contH1EquivExtOfShortExact S hS (alphaMap S hS j) = betaMap S hS j := by
  have h : (QuotientAddGroup.quotientKerEquivOfSurjective _ (alphaMap_surjective S hS)).symm
      (alphaMap S hS j) = (QuotientAddGroup.mk j : liftSubgroup S ⧸ (alphaMap S hS).ker) := by
    rw [AddEquiv.symm_apply_eq]
    rfl
  simp only [contH1EquivExtOfShortExact, AddEquiv.trans_apply, h]
  rfl

end DimensionShift

section Main

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The short exact sequence `0 → M → J(M) → J(M)/M → 0` with `J(M)` the chosen
injective of `EnoughInjectives (DiscMod G)`. -/
def injHullShortComplex (M : DiscMod G) : ShortComplex (DiscMod G) :=
  ShortComplex.mk (Injective.ι M) (cokernel.π (Injective.ι M)) (cokernel.condition _)

lemma injHullShortComplex_shortExact (M : DiscMod G) : (injHullShortComplex M).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel (Injective.ι M))
    (by dsimp [injHullShortComplex]; infer_instance)
    (by dsimp [injHullShortComplex]; infer_instance)

instance injHullShortComplex_injective (M : DiscMod G) :
    Injective (injHullShortComplex M).X₂ :=
  inferInstanceAs (Injective (Injective.under M))

/-- **Continuous `H¹` is `Ext¹(ℤ, −)`** in the abelian category of discrete modules. -/
def contH1EquivExt [HasExt.{w'} (DiscMod G)] (M : DiscMod G) :
    contH1 G M.obj.V ≃+ Ext.{w'} (trivialZDisc G) M 1 :=
  contH1EquivExtOfShortExact (injHullShortComplex M) (injHullShortComplex_shortExact M)

/-- **Continuous `H¹` is derived-functor `H¹`**: `contH1 G M ≃+ groupCoh G 1 M`, where
`groupCoh G 1 M = H¹(RΓ(G, M[0]))` is the Hochschild–Serre package's convention
(the intermediate `Ext` is taken in universe `u`, via `hasExt_discMod`). -/
def contH1EquivGroupCoh [HasDerivedCategory.{w} AddCommGrpCat.{u}] (M : DiscMod G) :
    contH1 G M.obj.V ≃+ groupCoh G 1 M :=
  letI := hasExt_discMod G
  (contH1EquivExt.{u, u} M).trans (groupCohExtEquiv G M 1)

end Main

end ZInQ.Contrib.K16LocalCone
