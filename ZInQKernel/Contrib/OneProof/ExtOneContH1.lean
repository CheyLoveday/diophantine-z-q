import ZInQKernel.Contrib.OneProof.DiscModTau
import ZInQKernel.Contrib.OneProof.CoindFiniteSubgroup

/-! # `Ext¹` of discrete modules is explicit continuous `H¹`

Let `G` be a profinite group and `A` a discrete `G`-module. We identify the derived-functor
group `Ext¹_{DiscMod G}(ℤ, A)` with the explicit continuous cohomology
`H¹(G, A) = Z¹(G, A) / B¹(G, A)` of continuous crossed homomorphisms modulo principal ones
(`ext1Equiv`), naturally in `A` (`ext1Equiv_extMap`) and compatibly with restriction along
continuous homomorphisms of profinite groups (`ext1Equiv_resExt`).

## The comparison

Let `C = CoInd_1^G A` be the coinduced module from the trivial subgroup: the locally constant
functions `F : G → A` with `(σ • F)(x) = F(x σ)`, and let `ι : A → C`, `ι(a)(x) = x • a`, be the
unit, with cokernel `π : C → Q` (the unit sequence `0 → A → C → Q → 0`, `uSES`).

* A continuous cocycle `c` is itself an element of `C` (`cocCoind`): it is continuous with
  values in a discrete group, hence vanishes near `1`, and `c(x σ) = c(x) + x • c(σ)` shows that
  its right stabilizer contains `{σ | c(σ) = 0}`. The same identity says `σ • c - c = ι(c(σ))`,
  so `π(c)` is `G`-invariant (`cocQ`).
* For an invariant `q ∈ Q^G` let `δ(q) ∈ Ext¹(ℤ, A)` be the Yoneda product of the morphism
  `ℤ → Q`, `1 ↦ q`, with the extension class of the unit sequence (`connQ`), i.e. the connecting
  map of the long exact `Ext` sequence. The class of `c` is sent to `δ(π(c))` (`h1Ext`).
  A coboundary `c(σ) = σ • a - a` equals `ι(a) - a` as an element of `C` (with `a` the constant
  function), so `π(c) = π(-a)` comes from the invariant constant function and `δ` kills it.
* **Surjectivity.** `Ext¹(ℤ, C) = 0`: by Shapiro's lemma (`shapiroFinExt`) it is `Ext¹` over the
  trivial group, which vanishes since `ℤ` is projective there (`projective_trivialZDisc_bot`,
  `ext1_bot_eq_zero`). Hence every
  `x ∈ Ext¹(ℤ, A)` is `δ(q)` for an invariant `q = π(F)`. Since `π(σ • F - F) = 0`, the
  difference `σ • F - F` is `ι(a)`, and evaluating at `1` gives `a = F(σ) - F(1)`. Therefore
  `c(σ) = F(σ) - F(1)` is a continuous cocycle, `c = F - F(1)` in `C`, and `δ(π(c)) = δ(q) = x`.
* **Injectivity.** If `δ(π(c)) = 0`, exactness of the `Ext` sequence gives an invariant
  `F ∈ C^G` with `π(F) = π(c)`; an invariant function is constant, `F = b`, and `c - b = ι(a)`.
  Evaluating at `1` gives `b = -a`, so `c(x) = x • a - a` is a coboundary.

Naturality in `A` is the naturality of extension classes for the morphism of unit sequences
induced by `f : A → B`. For restriction along `φ : H → G`, the pullback of the unit sequence of
`A` maps to the unit sequence of `φ^* A` by `F ↦ F ∘ φ` (identity on `A`); `resExt` commutes with
Yoneda products with extension classes, and the extension classes are compatible along this
morphism of short exact sequences.

References: Serre, *Galois Cohomology*, I.2.2; Neukirch–Schmidt–Wingberg, *Cohomology of Number
Fields*, I.2 and II.1.
-/

noncomputable section

namespace ZInQ.Contrib.GaloisPT

open CategoryTheory Limits Abelian ZInQ.Contrib.HochschildSerre ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.TopDegreeDescent ZInQ.Contrib.ProcyclicCohomology TauCeti.ContCohomology

section TrivHom

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The morphism `ℤ ⟶ X`, `1 ↦ x`, attached to a `G`-invariant element `x` of a discrete
module. -/
def trivHom (X : DiscMod G) (x : X.obj.V) (hx : ∀ g : G, (X.obj.ρ g).asHom.hom x = x) :
    trivialZDisc G ⟶ X :=
  DiscMod.homMk
    { hom := AddCommGrpCat.ofHom ((zmultiplesHom X.obj.V x).comp
        AddEquiv.ulift.toAddMonoidHom)
      comm := fun σ => by
        ext ⟨k⟩
        change (k • x : X.obj.V) = (X.obj.ρ σ).asHom.hom (k • x)
        erw [map_zsmul, hx σ] }

omit [IsTopologicalGroup G] in
/-- `trivHom X x` sends `1` to `x`. -/
lemma trivHom_apply (X : DiscMod G) (x : X.obj.V) (hx : ∀ g : G, (X.obj.ρ g).asHom.hom x = x) :
    (trivHom X x hx).hom.hom.hom (ULift.up 1 : ULift.{0} ℤ) = x :=
  one_zsmul x

omit [IsTopologicalGroup G] in
/-- A morphism out of `ℤ` is determined by the image of `1`. -/
lemma trivHom_ext {X : DiscMod G} {f g : trivialZDisc G ⟶ X}
    (h : f.hom.hom.hom (ULift.up 1 : ULift.{0} ℤ) = g.hom.hom.hom (ULift.up 1 : ULift.{0} ℤ)) :
    f = g := by
  apply DiscMod.hom_ext
  rintro ⟨k⟩
  have hk : (k • (ULift.up 1 : ULift.{0} ℤ)) = ULift.up k := by
    ext
    simp
  change f.hom.hom.hom (ULift.up k : ULift.{0} ℤ) = g.hom.hom.hom (ULift.up k : ULift.{0} ℤ)
  erw [← hk]
  exact (map_zsmul f.hom.hom.hom k _).trans ((congrArg (k • ·) h).trans
    (map_zsmul g.hom.hom.hom k _).symm)

omit [IsTopologicalGroup G] in
/-- The image of `1` under a morphism out of `ℤ` is invariant. -/
lemma hom_trivial_inv {X : DiscMod G} (f : trivialZDisc G ⟶ X) (g : G) :
    (X.obj.ρ g).asHom.hom (f.hom.hom.hom (ULift.up 1 : ULift.{0} ℤ)) =
      f.hom.hom.hom (ULift.up 1 : ULift.{0} ℤ) :=
  (homTrivialEquivInvariants X f).2 g (Subgroup.mem_top g)

omit [IsTopologicalGroup G] in
/-- Composing `trivHom X x` with a morphism `p` gives `trivHom Y (p x)`. -/
lemma trivHom_comp {X Y : DiscMod G} (x : X.obj.V) (hx : ∀ g : G, (X.obj.ρ g).asHom.hom x = x)
    (p : X ⟶ Y) :
    trivHom X x hx ≫ p = trivHom Y (p.hom.hom.hom x) (fun g => by erw [← hom_ρ_apply, hx]) :=
  trivHom_ext ((congrArg p.hom.hom.hom (trivHom_apply X x hx)).trans (trivHom_apply _ _ _).symm)

/-- Over the trivial group, `ℤ` is projective: lift the image of `1` along the epimorphism. -/
theorem projective_trivialZDisc_bot : Projective (trivialZDisc (⊥ : Subgroup G)) where
  factors {E X} f e _ := by
    obtain ⟨z, hz⟩ := discMod_surjective_of_epi e (f.hom.hom.hom (ULift.up 1 : ULift.{0} ℤ))
    have hzi : ∀ h : (⊥ : Subgroup G), (E.obj.ρ h).asHom.hom z = z := fun h => by
      erw [show h = 1 from Subtype.ext (Subgroup.mem_bot.1 h.2), rho_one_apply]
    refine ⟨trivHom E z hzi, trivHom_ext ?_⟩
    change e.hom.hom.hom ((trivHom E z hzi).hom.hom.hom (ULift.up 1 : ULift.{0} ℤ)) = _
    erw [trivHom_apply, hz]

end TrivHom

section UnitSequence

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The unit sequence `0 → A → CoInd_1^G A → CoInd_1^G A / A → 0` for the trivial subgroup:
`CoInd_1^G A` is the module of locally constant functions `G → A` with
`(σ • F)(x) = F(x σ)`, and the first map is `a ↦ (x ↦ x • a)`. -/
abbrev uSES (A : DiscMod G) : ShortComplex (DiscMod G) := coindSESObj (⊥ : Subgroup G) A

/-- The unit sequence is short exact. -/
lemma uSES_shortExact (A : DiscMod G) : (uSES A).ShortExact := coindSESObj_shortExact _ A

omit [IsTopologicalGroup G] in
/-- Every function is equivariant for the trivial subgroup. -/
lemma bot_equivariant (A : DiscMod G) (F : G → A.obj.V) (h : (⊥ : Subgroup G)) (g : G) :
    F ((h : G) * g) =
      (((pullbackDisc (subgroupIncl (⊥ : Subgroup G))).obj A).obj.ρ h).asHom.hom (F g) := by
  have h1 : (h : G) = 1 := Subgroup.mem_bot.1 h.2
  change F ((h : G) * g) = (A.obj.ρ (h : G)).asHom.hom (F g)
  erw [h1, one_mul, rho_one_apply]

/-- The constant function with value `a`, an element of `CoInd_1^G A`. -/
def constC (A : DiscMod G) (a : A.obj.V) : (uSES A).X₂.obj.V :=
  ⟨fun _ => a, bot_equivariant A (fun _ => a), Filter.univ_mem' fun _ _ => rfl⟩

/-- Constant functions are invariant. -/
lemma constC_inv (A : DiscMod G) (a : A.obj.V) (σ : G) :
    ((uSES A).X₂.obj.ρ σ).asHom.hom (constC A a) = constC A a := rfl

/-- A continuous `1`-cocycle, viewed as an element of `CoInd_1^G A`: it vanishes on an open
neighbourhood of `1`, and `c(x σ) = c(x) + x • c(σ)`, so it is right-invariant under that
neighbourhood. -/
def cocCoind (A : DiscMod G) : Z1 G (DiscMod.tauV A) →+ (uSES A).X₂.obj.V where
  toFun c := ⟨fun x => (c : G → DiscMod.tauV A) x,
    bot_equivariant A (fun x => (c : G → DiscMod.tauV A) x), by
    obtain ⟨hc, hcoc⟩ := mem_Z1_iff.1 c.2
    have ho : IsOpen ((c : G → DiscMod.tauV A) ⁻¹' {0}) := (isOpen_discrete _).preimage hc
    refine Filter.mem_of_superset (ho.mem_nhds (groupCohomology.map_one_of_isCocycle₁ hcoc))
      fun σ hσ x => ?_
    have hσ' : (c : G → DiscMod.tauV A) σ = 0 := hσ
    change (c : G → DiscMod.tauV A) (x * σ) = (c : G → DiscMod.tauV A) x
    erw [hcoc x σ, hσ', smul_zero, zero_add]⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- For a cocycle `c`, `σ • c = c + ι(c(σ))` in `CoInd_1^G A`. -/
lemma cocCoind_smul (A : DiscMod G) (c : Z1 G (DiscMod.tauV A)) (σ : G) :
    ((uSES A).X₂.obj.ρ σ).asHom.hom (cocCoind A c) =
      cocCoind A c + (uSES A).f.hom.hom.hom ((c : G → DiscMod.tauV A) σ) := by
  apply Subtype.ext
  funext x
  change (c : G → DiscMod.tauV A) (x * σ) =
    (c : G → DiscMod.tauV A) x + x • (c : G → DiscMod.tauV A) σ
  erw [(mem_Z1_iff.1 c.2).2 x σ, add_comm]

/-- The invariant `π(c) ∈ (CoInd_1^G A / A)^G` attached to a continuous cocycle `c`. -/
def cocQ (A : DiscMod G) : Z1 G (DiscMod.tauV A) →+ invariants (uSES A).X₃.obj ⊤ :=
  AddMonoidHom.mk' (fun c => ⟨(uSES A).g.hom.hom.hom (cocCoind A c), fun σ _ => by
      erw [← hom_ρ_apply (uSES A).g.hom σ, cocCoind_smul, map_add, discMod_comp_apply, add_zero]⟩)
    fun c d => Subtype.ext ((congrArg (uSES A).g.hom.hom.hom (map_add _ c d)).trans
      (map_add _ _ _))

lemma cocQ_coe (A : DiscMod G) (c : Z1 G (DiscMod.tauV A)) :
    (cocQ A c).1 = (uSES A).g.hom.hom.hom (cocCoind A c) := rfl

variable [HasExt.{0} (DiscMod G)]

/-- The connecting map `δ : (CoInd_1^G A / A)^G → Ext¹(ℤ, A)`: the morphism `ℤ → Q`, `1 ↦ q`,
followed by the extension class of the unit sequence. -/
def connQFun (A : DiscMod G) (q : invariants (uSES A).X₃.obj ⊤) :
    Ext.{0} (trivialZDisc G) A 1 :=
  (Ext.mk₀ (trivHom _ q.1 fun g => q.2 g (Subgroup.mem_top g))).comp
    (uSES_shortExact A).extClass (zero_add 1)

lemma connQFun_add (A : DiscMod G) (q r : invariants (uSES A).X₃.obj ⊤) :
    connQFun A (q + r) = connQFun A q + connQFun A r := by
  have h : trivHom _ (q + r).1 (fun g => (q + r).2 g (Subgroup.mem_top g)) =
      trivHom _ q.1 (fun g => q.2 g (Subgroup.mem_top g)) +
        trivHom _ r.1 (fun g => r.2 g (Subgroup.mem_top g)) := by
    apply trivHom_ext
    refine (trivHom_apply _ _ _).trans ?_
    exact congrArg₂ (· + ·) (trivHom_apply _ q.1 (fun g => q.2 g (Subgroup.mem_top g))).symm
      (trivHom_apply _ r.1 (fun g => r.2 g (Subgroup.mem_top g))).symm
  unfold connQFun
  erw [h, Ext.mk₀_add, Ext.add_comp]
  rfl

/-- The connecting map `δ` as an additive map. -/
def connQ (A : DiscMod G) : invariants (uSES A).X₃.obj ⊤ →+ Ext.{0} (trivialZDisc G) A 1 :=
  AddMonoidHom.mk' (connQFun A) (connQFun_add A)

lemma connQ_apply (A : DiscMod G) (q : invariants (uSES A).X₃.obj ⊤) :
    connQ A q = (Ext.mk₀ (trivHom _ q.1 fun g => q.2 g (Subgroup.mem_top g))).comp
      (uSES_shortExact A).extClass (zero_add 1) := rfl

/-- `δ` vanishes on the image of an invariant element of `CoInd_1^G A`. -/
lemma connQ_eq_zero (A : DiscMod G) (q : invariants (uSES A).X₃.obj ⊤) (F : (uSES A).X₂.obj.V)
    (hF : ∀ σ : G, ((uSES A).X₂.obj.ρ σ).asHom.hom F = F)
    (hq : q.1 = (uSES A).g.hom.hom.hom F) : connQ A q = 0 := by
  have h : trivHom _ q.1 (fun g => q.2 g (Subgroup.mem_top g)) =
      trivHom (uSES A).X₂ F hF ≫ (uSES A).g := by
    erw [trivHom_comp]
    apply trivHom_ext
    erw [trivHom_apply, trivHom_apply, hq]
  erw [connQ_apply, h, ← Ext.mk₀_comp_mk₀_assoc, (uSES_shortExact A).comp_extClass, Ext.comp_zero]
  rfl

/-- The cocycle-level map `Z¹(G, A) → Ext¹(ℤ, A)`, `c ↦ δ(π(c))`. -/
def cocExt (A : DiscMod G) : Z1 G (DiscMod.tauV A) →+ Ext.{0} (trivialZDisc G) A 1 :=
  (connQ A).comp (cocQ A)

lemma cocExt_apply (A : DiscMod G) (c : Z1 G (DiscMod.tauV A)) :
    cocExt A c = connQ A (cocQ A c) := rfl

/-- Coboundaries go to zero: `σ ↦ σ • a - a` is `ι(a) - a` in `CoInd_1^G A`. -/
lemma cocExt_eq_zero_of_mem_B1 (A : DiscMod G) (c : Z1 G (DiscMod.tauV A))
    (hc : (c : G → DiscMod.tauV A) ∈ B1 G (DiscMod.tauV A)) : cocExt A c = 0 := by
  obtain ⟨a, ha⟩ := AddMonoidHom.mem_range.1 hc
  refine connQ_eq_zero A _ (-constC A a)
    (fun σ => (map_neg _ _).trans (congrArg Neg.neg (constC_inv A a σ))) ?_
  have hcc : cocCoind A c = (uSES A).f.hom.hom.hom a + -constC A a := by
    apply Subtype.ext
    funext x
    exact (congrFun ha x).symm.trans (sub_eq_add_neg _ _)
  erw [cocQ_coe, hcc, map_add, discMod_comp_apply, zero_add]

/-- The map `H¹(G, A) → Ext¹(ℤ, A)` induced by `cocExt`. -/
def h1Ext (A : DiscMod G) : DiscMod.H1 A →+ Ext.{0} (trivialZDisc G) A 1 :=
  QuotientAddGroup.lift _ (cocExt A) fun c hc =>
    (cocExt A).mem_ker.2 (cocExt_eq_zero_of_mem_B1 A c (AddSubgroup.mem_addSubgroupOf.1 hc))

lemma h1Ext_mk (A : DiscMod G) (c : Z1 G (DiscMod.tauV A)) :
    h1Ext A (QuotientAddGroup.mk c : DiscMod.H1 A) = cocExt A c := rfl

/-- `h1Ext` is injective: if `δ(π(c)) = 0` then `π(c)` is the image of an invariant (hence
constant) function `b`, and `c - b = ι(a)` forces `b = -a` and `c(x) = x • a - a`. -/
theorem h1Ext_injective (A : DiscMod G) : Function.Injective (h1Ext A) := by
  erw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective y
  have hS := uSES_shortExact A
  have hy' : (Ext.mk₀ (trivHom _ (cocQ A c).1 fun g => (cocQ A c).2 g (Subgroup.mem_top g))).comp
      hS.extClass (zero_add 1) = 0 := hy
  obtain ⟨x₂, hx₂⟩ := Ext.covariant_sequence_exact₃ (trivialZDisc G) hS _ (zero_add 1) hy'
  obtain ⟨F₀, rfl⟩ := (Ext.mk₀_bijective _ _).2 x₂
  erw [Ext.mk₀_comp_mk₀] at hx₂
  have hF := (Ext.mk₀_bijective _ _).1 hx₂
  have hv : (uSES A).g.hom.hom.hom (F₀.hom.hom.hom (ULift.up 1 : ULift.{0} ℤ)) =
      (uSES A).g.hom.hom.hom (cocCoind A c) :=
    (congrArg (fun t : trivialZDisc G ⟶ (uSES A).X₃ => t.hom.hom.hom (ULift.up 1 : ULift.{0} ℤ))
      hF).trans (trivHom_apply _ _ _)
  have hFv := hom_trivial_inv F₀
  obtain ⟨a, ha⟩ := discMod_exact_apply hS.exact
    (cocCoind A c - F₀.hom.hom.hom (ULift.up 1 : ULift.{0} ℤ)) (by erw [map_sub, hv, sub_self])
  let cA : G → A.obj.V := c.1
  let aA : A.obj.V := a
  let Fv : G → A.obj.V := (F₀.hom.hom.hom (ULift.up 1 : ULift.{0} ℤ)).1
  have hval : ∀ x : G, (A.obj.ρ x).asHom.hom a = cA x - Fv x :=
    fun x => congrArg (fun F : (uSES A).X₂.obj.V => F.1 x) ha
  have hconst : ∀ x : G, Fv x = Fv 1 := fun x => by
    have h := congrArg (fun F : (uSES A).X₂.obj.V => F.1 1) (hFv x)
    change Fv (1 * x) = Fv 1 at h
    erw [one_mul] at h
    exact h
  have hc1' := groupCohomology.map_one_of_isCocycle₁ (mem_Z1_iff.1 c.2).2
  have hc1 : cA 1 = 0 := hc1'
  have hb : Fv 1 = -a := by
    have h := hval 1
    erw [rho_one_apply, hc1, zero_sub] at h
    erw [h, neg_neg]
  apply (QuotientAddGroup.eq_zero_iff c).2
  erw [AddSubgroup.mem_addSubgroupOf]
  refine ⟨a, funext fun x => ?_⟩
  have h := hval x
  erw [hconst x, hb, sub_neg_eq_add] at h
  have h2 : (A.obj.ρ x).asHom.hom a - aA = cA x := sub_eq_iff_eq_add.2 h
  exact h2

variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

omit [HasExt (DiscMod G)] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
/-- Over the trivial group, `Ext¹(ℤ, M) = 0`: embed `M` into an injective `I`. Then
`Ext¹(ℤ, I) = 0`, so every class is `δ` of a map `ℤ → I/M`, and such a map lifts to `I` because
`ℤ` is projective; hence its `δ` vanishes. -/
theorem ext1_bot_eq_zero [HasExt.{0} (DiscMod (⊥ : Subgroup G))] (M : DiscMod (⊥ : Subgroup G))
    (x : Ext.{0} (trivialZDisc (⊥ : Subgroup G)) M 1) : x = 0 := by
  have hP := projective_trivialZDisc_bot (G := G)
  have hS : (ShortComplex.mk (Injective.ι M) (cokernel.π (Injective.ι M))
      (cokernel.condition _)).ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
      mono_f := Injective.ι_mono M
      epi_g := coequalizer.π_epi }
  have hI : Injective (Injective.under M) := Injective.injective_under M
  obtain ⟨x₃, hx₃⟩ := Ext.covariant_sequence_exact₁ (trivialZDisc _) hS x
    (Ext.eq_zero_of_injective _) (zero_add 1)
  obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 x₃
  have he : Epi (cokernel.π (Injective.ι M)) := coequalizer.π_epi
  obtain ⟨g', hg'⟩ := Projective.factors g (cokernel.π (Injective.ι M))
  subst hx₃
  subst hg'
  exact (Ext.mk₀_comp_mk₀_assoc _ _ _).symm.trans
    ((congrArg (fun E => (Ext.mk₀ g').comp E (zero_add 1)) hS.comp_extClass).trans
      (Ext.comp_zero _ _ _ _ _))

/-- `Ext¹(ℤ, CoInd_1^G A) = 0`: by Shapiro's lemma it is `Ext¹` over the trivial group. -/
theorem ext1_coind_eq_zero (A : DiscMod G) (y : Ext.{0} (trivialZDisc G) (uSES A).X₂ 1) :
    y = 0 := by
  have : HasExt.{0} (DiscMod (⊥ : Subgroup G)) := hasExt_discMod _
  obtain ⟨z, rfl⟩ := (shapiroFinExt (⊥ : Subgroup G)
    ((pullbackDisc (subgroupIncl (⊥ : Subgroup G))).obj A) 1).surjective y
  rw [ext1_bot_eq_zero _ z]
  exact map_zero _

/-- `h1Ext` is surjective: every `x ∈ Ext¹(ℤ, A)` is `δ(π(F))` for some `F` with `π(F)`
invariant, and `σ ↦ F(σ) - F(1)` is a continuous cocycle with the same image. -/
theorem h1Ext_surjective (A : DiscMod G) : Function.Surjective (h1Ext A) := by
  intro x
  have hS := uSES_shortExact A
  have := hS.epi_g
  obtain ⟨x₃, hx₃⟩ := Ext.covariant_sequence_exact₁ (trivialZDisc G) hS x
    (ext1_coind_eq_zero A _) (zero_add 1)
  obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 x₃
  have hq := hom_trivial_inv g
  obtain ⟨f, hf⟩ := discMod_surjective_of_epi (uSES A).g
    (g.hom.hom.hom (ULift.up 1 : ULift.{0} ℤ))
  let fA : G → A.obj.V := f.1
  have key : ∀ σ x : G, fA (x * σ) - fA x = (A.obj.ρ x).asHom.hom (fA σ - fA 1) := by
    intro σ
    obtain ⟨a, ha⟩ := discMod_exact_apply hS.exact
      (((uSES A).X₂.obj.ρ σ).asHom.hom f - f)
      (by erw [map_sub, hom_ρ_apply (uSES A).g.hom σ, hf, hq σ, sub_self])
    have hval : ∀ x : G, (A.obj.ρ x).asHom.hom a = fA (x * σ) - fA x :=
      fun x => congrArg (fun F : (uSES A).X₂.obj.V => F.1 x) ha
    have ha1 : a = fA σ - fA 1 := by
      have h := hval 1
      erw [rho_one_apply, one_mul] at h
      exact h
    intro x
    erw [← ha1, hval x]
  let c0 : G → A.obj.V := fun σ => fA σ - fA 1
  have hc0 : c0 ∈ Z1 G (DiscMod.tauV A) := by
    erw [mem_Z1_iff]
    refine ⟨?_, fun g h => ?_⟩
    · have hlc := ((mem_coindFinSubgroup_iff (⊥ : Subgroup G) _ f.1).1 f.2).2
      exact IsLocallyConstant.continuous (Y := DiscMod.tauV A) (hlc.comp fun v => v - f.1 1)
    · change fA (g * h) - fA 1 = (A.obj.ρ g).asHom.hom (fA h - fA 1) + (fA g - fA 1)
      erw [← key h g]
      abel
  refine ⟨QuotientAddGroup.mk ⟨c0, hc0⟩, ?_⟩
  have hcc : cocCoind A ⟨c0, hc0⟩ = f + -constC A (f.1 1) := by
    apply Subtype.ext
    funext y
    exact sub_eq_add_neg _ _
  have hneg : ∀ σ : G, ((uSES A).X₂.obj.ρ σ).asHom.hom (-constC A (f.1 1)) = -constC A (f.1 1) :=
    fun σ => (map_neg _ _).trans (congrArg Neg.neg (constC_inv A _ σ))
  have hinv : ∀ σ ∈ (⊤ : Subgroup G),
      ((uSES A).X₃.obj.ρ σ).asHom.hom ((uSES A).g.hom.hom.hom (-constC A (f.1 1))) =
        (uSES A).g.hom.hom.hom (-constC A (f.1 1)) := fun σ _ =>
    (hom_ρ_apply (uSES A).g.hom σ _).symm.trans (congrArg (uSES A).g.hom.hom.hom (hneg σ))
  have hsplit : cocQ A ⟨c0, hc0⟩ =
      ⟨g.hom.hom.hom (ULift.up 1 : ULift.{0} ℤ), fun σ _ => hq σ⟩ +
        ⟨(uSES A).g.hom.hom.hom (-constC A (f.1 1)), hinv⟩ := by
    apply Subtype.ext
    change (uSES A).g.hom.hom.hom (cocCoind A ⟨c0, hc0⟩) =
      g.hom.hom.hom (ULift.up 1 : ULift.{0} ℤ) + (uSES A).g.hom.hom.hom (-constC A (f.1 1))
    rw [hcc, map_add, hf]
  have hz : connQ A ⟨(uSES A).g.hom.hom.hom (-constC A (f.1 1)), hinv⟩ = 0 :=
    connQ_eq_zero A _ (-constC A (f.1 1)) hneg rfl
  have hg : connQ A ⟨g.hom.hom.hom (ULift.up 1 : ULift.{0} ℤ), fun σ _ => hq σ⟩ =
      (Ext.mk₀ g).comp hS.extClass (zero_add 1) :=
    congrArg (fun u => (Ext.mk₀ u).comp hS.extClass (zero_add 1))
      (trivHom_ext (trivHom_apply _ _ _))
  calc h1Ext A (QuotientAddGroup.mk ⟨c0, hc0⟩) = connQ A (cocQ A ⟨c0, hc0⟩) := rfl
    _ = connQ A ⟨g.hom.hom.hom (ULift.up 1 : ULift.{0} ℤ), fun σ _ => hq σ⟩ +
        connQ A ⟨(uSES A).g.hom.hom.hom (-constC A (f.1 1)), hinv⟩ :=
      (congrArg (connQ A) hsplit).trans (map_add _ _ _)
    _ = x := (congrArg₂ (· + ·) hg hz).trans ((add_zero _).trans hx₃)

variable (G) in
/-- **`Ext¹_{DiscMod G}(ℤ, A) ≅ H¹(G, A)`** for a profinite group `G`: the derived-functor
`Ext¹` is the explicit continuous `H¹` of continuous cocycles modulo coboundaries. The inverse
sends the class of a cocycle `c` to `δ(π(c))`, where `c` is viewed in `CoInd_1^G A`. -/
def ext1Equiv (A : DiscMod G) : Ext.{0} (trivialZDisc G) A 1 ≃+ DiscMod.H1 A :=
  (AddEquiv.ofBijective (h1Ext A) ⟨h1Ext_injective A, h1Ext_surjective A⟩).symm

lemma ext1Equiv_symm_apply (A : DiscMod G) (y : DiscMod.H1 A) :
    (ext1Equiv G A).symm y = h1Ext A y := rfl

end UnitSequence

section Naturality

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [HasExt.{0} (DiscMod G)]

/-- Naturality of `δ`: `f_* ∘ δ_A = δ_B ∘ (CoInd f / f)`. -/
lemma connQ_extMap {A B : DiscMod G} (f : A ⟶ B) (q : invariants (uSES A).X₃.obj ⊤) :
    extMap (trivialZDisc G) 1 f (connQ A q) =
      connQ B ⟨(coindQuotMap (⊥ : Subgroup G) f).hom.hom.hom q.1, fun σ _ =>
        (hom_ρ_apply (coindQuotMap (⊥ : Subgroup G) f).hom σ q.1).symm.trans
          (congrArg _ (q.2 σ (Subgroup.mem_top σ)))⟩ := by
  have hnat : (uSES_shortExact A).extClass.comp (Ext.mk₀ f) (add_zero 1) =
      (Ext.mk₀ (coindQuotMap (⊥ : Subgroup G) f)).comp (uSES_shortExact B).extClass
        (zero_add 1) :=
    ShortComplex.ShortExact.extClass_naturality (uSES_shortExact A) (uSES_shortExact B)
      ((coindSES (⊥ : Subgroup G)).map f)
  change ((Ext.mk₀ (trivHom _ q.1 fun g => q.2 g (Subgroup.mem_top g))).comp
      (uSES_shortExact A).extClass (zero_add 1)).comp (Ext.mk₀ f) (add_zero 1) = _
  refine (Ext.comp_assoc_of_third_deg_zero _ _ _ _).trans ?_
  refine (congrArg (fun E => (Ext.mk₀ (trivHom _ q.1 fun g => q.2 g (Subgroup.mem_top g))).comp E
    (zero_add 1)) hnat).trans ?_
  refine (Ext.mk₀_comp_mk₀_assoc _ _ _).trans ?_
  exact congrArg (fun u => (Ext.mk₀ u).comp (uSES_shortExact B).extClass (zero_add 1))
    (trivHom_comp _ _ _)

/-- The cocycle map `c ↦ f ∘ c` induced by a morphism of discrete modules. -/
def cocMap {A B : DiscMod G} (f : A ⟶ B) : Z1 G (DiscMod.tauV A) →+ Z1 G (DiscMod.tauV B) :=
  cocyclesMap1 G (DiscMod.tauV A) G (DiscMod.tauV B) (ContinuousMonoidHom.id G)
    (DiscMod.tauMap f) continuous_of_discreteTopology (fun g m => (DiscMod.tauMap f).map_smul g m)

omit [HasExt (DiscMod G)] in
lemma H1Map_mk {A B : DiscMod G} (f : A ⟶ B) (c : Z1 G (DiscMod.tauV A)) :
    DiscMod.H1Map f (QuotientAddGroup.mk c : DiscMod.H1 A) =
      (QuotientAddGroup.mk (cocMap f c) : DiscMod.H1 B) :=
  explicitCoeff1_mk _ _ _ _ c

omit [HasExt (DiscMod G)] in
lemma cocQ_cocMap {A B : DiscMod G} (f : A ⟶ B) (c : Z1 G (DiscMod.tauV A)) :
    (cocQ B (cocMap f c)).1 = (coindQuotMap (⊥ : Subgroup G) f).hom.hom.hom (cocQ A c).1 :=
  (congrArg (fun t : (uSES A).X₂ ⟶ (uSES B).X₃ => t.hom.hom.hom (cocCoind A c))
    (coindQuotπ_naturality (⊥ : Subgroup G) f)).symm

/-- Naturality of `h1Ext` in the module. -/
theorem h1Ext_naturality {A B : DiscMod G} (f : A ⟶ B) (y : DiscMod.H1 A) :
    h1Ext B (DiscMod.H1Map f y) = extMap (trivialZDisc G) 1 f (h1Ext A y) := by
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective y
  calc h1Ext B (DiscMod.H1Map f (QuotientAddGroup.mk c))
      = connQ B (cocQ B (cocMap f c)) := congrArg (h1Ext B) (H1Map_mk f c)
    _ = connQ B ⟨(coindQuotMap (⊥ : Subgroup G) f).hom.hom.hom (cocQ A c).1, fun σ _ =>
          (hom_ρ_apply (coindQuotMap (⊥ : Subgroup G) f).hom σ (cocQ A c).1).symm.trans
            (congrArg _ ((cocQ A c).2 σ (Subgroup.mem_top σ)))⟩ :=
      congrArg (connQ B) (Subtype.ext (cocQ_cocMap f c))
    _ = extMap (trivialZDisc G) 1 f (connQ A (cocQ A c)) := (connQ_extMap f (cocQ A c)).symm

variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- **Naturality of `ext1Equiv`**: `ext1Equiv B ∘ f_* = H¹(f) ∘ ext1Equiv A` for `f : A ⟶ B`. -/
theorem ext1Equiv_extMap {A B : DiscMod G} (f : A ⟶ B) (x : Ext.{0} (trivialZDisc G) A 1) :
    ext1Equiv G B (extMap (trivialZDisc G) 1 f x) = DiscMod.H1Map f (ext1Equiv G A x) := by
  apply (ext1Equiv G B).symm.injective
  erw [AddEquiv.symm_apply_apply, ext1Equiv_symm_apply, h1Ext_naturality, ← ext1Equiv_symm_apply,
    AddEquiv.symm_apply_apply]

end Naturality

section Restriction

variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- Restriction of functions along `φ : H → G`, `F ↦ F ∘ φ`, from `CoInd_1^G A` to
`CoInd_1^H (φ^* A)`: the right stabilizer of `F ∘ φ` contains the preimage of that of `F`. -/
def resCoindFun (φ : H →ₜ* G) (A : DiscMod G) (F : (uSES A).X₂.obj.V) :
    (uSES ((pullbackDisc φ).obj A)).X₂.obj.V :=
  ⟨fun x => F.1 (φ x), bot_equivariant ((pullbackDisc φ).obj A) (fun x => F.1 (φ x)), by
    have h1 : rightStab F.1 ∈ nhds (φ 1) := by
      erw [map_one]
      exact F.2.2
    refine Filter.mem_of_superset (φ.continuous.continuousAt.preimage_mem_nhds h1)
      fun τ hτ x => ?_
    change F.1 (φ (x * τ)) = F.1 (φ x)
    erw [map_mul]
    exact hτ (φ x)⟩

/-- Restriction of functions as a morphism of discrete `H`-modules
`φ^* CoInd_1^G A ⟶ CoInd_1^H (φ^* A)`. -/
def resCoind (φ : H →ₜ* G) (A : DiscMod G) :
    (pullbackDisc φ).obj (uSES A).X₂ ⟶ (uSES ((pullbackDisc φ).obj A)).X₂ :=
  DiscMod.homMk
    { hom := AddCommGrpCat.ofHom
        { toFun := resCoindFun φ A
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      comm := fun h => by
        ext F
        apply Subtype.ext
        funext x
        change F.1 (φ x * φ h) = F.1 (φ (x * h))
        erw [map_mul] }

lemma resCoind_comm (φ : H →ₜ* G) (A : DiscMod G) :
    ((uSES A).map (pullbackDisc φ)).f ≫ resCoind φ A = (uSES ((pullbackDisc φ).obj A)).f :=
  DiscMod.hom_ext fun _ => Subtype.ext (funext fun _ => rfl)

/-- The induced map on cokernels `φ^*(CoInd_1^G A / A) ⟶ CoInd_1^H (φ^* A) / φ^* A`. -/
def resQuot (φ : H →ₜ* G) (A : DiscMod G) :
    (pullbackDisc φ).obj (uSES A).X₃ ⟶ (uSES ((pullbackDisc φ).obj A)).X₃ :=
  haveI := ((uSES_shortExact A).map_of_exact (pullbackDisc φ)).epi_g
  (CokernelCofork.IsColimit.desc'
    ((uSES_shortExact A).map_of_exact (pullbackDisc φ)).exact.gIsCokernel
    (resCoind φ A ≫ (uSES ((pullbackDisc φ).obj A)).g)
    (by erw [← Category.assoc, resCoind_comm]; exact (uSES _).zero)).1

lemma resQuot_spec (φ : H →ₜ* G) (A : DiscMod G) :
    ((uSES A).map (pullbackDisc φ)).g ≫ resQuot φ A =
      resCoind φ A ≫ (uSES ((pullbackDisc φ).obj A)).g :=
  haveI := ((uSES_shortExact A).map_of_exact (pullbackDisc φ)).epi_g
  (CokernelCofork.IsColimit.desc'
    ((uSES_shortExact A).map_of_exact (pullbackDisc φ)).exact.gIsCokernel
    (resCoind φ A ≫ (uSES ((pullbackDisc φ).obj A)).g)
    (by erw [← Category.assoc, resCoind_comm]; exact (uSES _).zero)).2

/-- The morphism from the pulled-back unit sequence of `A` to the unit sequence of `φ^* A`:
identity on `A`, restriction of functions in the middle. -/
def resSESHom (φ : H →ₜ* G) (A : DiscMod G) :
    (uSES A).map (pullbackDisc φ) ⟶ uSES ((pullbackDisc φ).obj A) where
  τ₁ := 𝟙 _
  τ₂ := resCoind φ A
  τ₃ := resQuot φ A
  comm₁₂ := (Category.id_comp _).trans (resCoind_comm φ A).symm
  comm₂₃ := (resQuot_spec φ A).symm

variable [HasExt.{0} (DiscMod G)] [HasExt.{0} (DiscMod H)]

/-- Restriction commutes with `δ`: `res ∘ δ_G = δ_H ∘ (restriction of functions)`. -/
lemma connQ_resExt (φ : H →ₜ* G) (A : DiscMod G) (q : invariants (uSES A).X₃.obj ⊤) :
    resExt φ A 1 (connQ A q) =
      connQ ((pullbackDisc φ).obj A) ⟨(resQuot φ A).hom.hom.hom q.1, fun σ _ =>
        (hom_ρ_apply (resQuot φ A).hom σ q.1).symm.trans
          (congrArg (resQuot φ A).hom.hom.hom (q.2 (φ σ) (Subgroup.mem_top _)))⟩ := by
  have hS := uSES_shortExact A
  have h1 := resExt_comp_extClass φ hS
    (Ext.mk₀ (trivHom _ q.1 fun g => q.2 g (Subgroup.mem_top g))) (zero_add 1)
  have h0 : resExt φ (uSES A).X₃ 0 (Ext.mk₀ (trivHom _ q.1 fun g => q.2 g (Subgroup.mem_top g))) =
      Ext.mk₀ ((pullbackTrivialIso φ).inv ≫
        (pullbackDisc φ).map (trivHom _ q.1 fun g => q.2 g (Subgroup.mem_top g))) := by
    rw [resExt_apply, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀]
  have hnat' : (hS.map_of_exact (pullbackDisc φ)).extClass =
      (Ext.mk₀ (resQuot φ A)).comp (uSES_shortExact ((pullbackDisc φ).obj A)).extClass
        (zero_add 1) :=
    (Ext.comp_mk₀_id _).symm.trans
      (ShortComplex.ShortExact.extClass_naturality (hS.map_of_exact (pullbackDisc φ))
        (uSES_shortExact ((pullbackDisc φ).obj A)) (resSESHom φ A))
  refine h1.trans ?_
  refine (congrArg (fun z => z.comp (hS.map_of_exact (pullbackDisc φ)).extClass (zero_add 1))
    h0).trans ?_
  refine (congrArg (fun E => (Ext.mk₀ ((pullbackTrivialIso φ).inv ≫
    (pullbackDisc φ).map (trivHom _ q.1 fun g => q.2 g (Subgroup.mem_top g)))).comp E
      (zero_add 1)) hnat').trans ?_
  refine (Ext.mk₀_comp_mk₀_assoc _ _ _).trans ?_
  exact congrArg (fun u => (Ext.mk₀ u).comp
      (uSES_shortExact ((pullbackDisc φ).obj A)).extClass (zero_add 1))
    (trivHom_ext ((congrArg (resQuot φ A).hom.hom.hom
      (trivHom_apply _ q.1 fun g => q.2 g (Subgroup.mem_top g))).trans
      (trivHom_apply _ _ _).symm))

/-- The cocycle map `c ↦ c ∘ φ` of restriction. -/
def cocRes (φ : H →ₜ* G) (A : DiscMod G) :
    Z1 G (DiscMod.tauV A) →+ Z1 H (DiscMod.tauV ((pullbackDisc φ).obj A)) :=
  cocyclesMap1 G (DiscMod.tauV A) H (DiscMod.tauV ((pullbackDisc φ).obj A)) φ
    (AddMonoidHom.id _) continuous_of_discreteTopology fun _ _ => rfl

omit [HasExt (DiscMod G)] [HasExt (DiscMod H)] in
lemma H1Res_mk (φ : H →ₜ* G) (A : DiscMod G) (c : Z1 G (DiscMod.tauV A)) :
    DiscMod.H1Res φ A (QuotientAddGroup.mk c : DiscMod.H1 A) =
      (QuotientAddGroup.mk (cocRes φ A c) : DiscMod.H1 ((pullbackDisc φ).obj A)) :=
  explicitMap1_mk _ _ _ _ _ _ _ _ c

omit [HasExt (DiscMod G)] [HasExt (DiscMod H)] in
lemma cocQ_cocRes (φ : H →ₜ* G) (A : DiscMod G) (c : Z1 G (DiscMod.tauV A)) :
    (cocQ ((pullbackDisc φ).obj A) (cocRes φ A c)).1 = (resQuot φ A).hom.hom.hom (cocQ A c).1 :=
  (congrArg (fun t : (pullbackDisc φ).obj (uSES A).X₂ ⟶
      (uSES ((pullbackDisc φ).obj A)).X₃ => t.hom.hom.hom (cocCoind A c))
    (resQuot_spec φ A)).symm

/-- Compatibility of `h1Ext` with restriction. -/
theorem h1Ext_res (φ : H →ₜ* G) (A : DiscMod G) (y : DiscMod.H1 A) :
    h1Ext ((pullbackDisc φ).obj A) (DiscMod.H1Res φ A y) = resExt φ A 1 (h1Ext A y) := by
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective y
  calc h1Ext ((pullbackDisc φ).obj A) (DiscMod.H1Res φ A (QuotientAddGroup.mk c))
      = connQ ((pullbackDisc φ).obj A) (cocQ ((pullbackDisc φ).obj A) (cocRes φ A c)) :=
        congrArg (h1Ext ((pullbackDisc φ).obj A)) (H1Res_mk φ A c)
    _ = connQ ((pullbackDisc φ).obj A) ⟨(resQuot φ A).hom.hom.hom (cocQ A c).1, fun σ _ =>
          (hom_ρ_apply (resQuot φ A).hom σ (cocQ A c).1).symm.trans
            (congrArg (resQuot φ A).hom.hom.hom ((cocQ A c).2 (φ σ) (Subgroup.mem_top _)))⟩ :=
      congrArg (connQ ((pullbackDisc φ).obj A)) (Subtype.ext (cocQ_cocRes φ A c))
    _ = resExt φ A 1 (connQ A (cocQ A c)) := (connQ_resExt φ A (cocQ A c)).symm

variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]

/-- **Compatibility of `ext1Equiv` with restriction** along a continuous homomorphism
`φ : H → G` of profinite groups: `ext1Equiv H ∘ resExt φ = H1Res φ ∘ ext1Equiv G`, where on the
explicit side restriction sends the class of `c` to the class of `c ∘ φ`. -/
theorem ext1Equiv_resExt (φ : H →ₜ* G) (A : DiscMod G) (x : Ext.{0} (trivialZDisc G) A 1) :
    ext1Equiv H ((pullbackDisc φ).obj A) (resExt φ A 1 x) = DiscMod.H1Res φ A (ext1Equiv G A x) := by
  apply (ext1Equiv H ((pullbackDisc φ).obj A)).symm.injective
  erw [AddEquiv.symm_apply_apply, ext1Equiv_symm_apply, h1Ext_res, ← ext1Equiv_symm_apply,
    AddEquiv.symm_apply_apply]

end Restriction

end ZInQ.Contrib.GaloisPT
