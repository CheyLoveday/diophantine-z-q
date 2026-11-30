import ZInQKernel.Contrib.OneProof.ExtOneContH1
import ZInQKernel.Contrib.TauCeti.RepresentationTheory.Homological.ContCohomology.LongExact

/-! # `Ext²` of discrete modules is explicit continuous `H²`

Let `G` be a profinite group and `A` a discrete `G`-module. We identify the derived-functor
group `Ext²_{DiscMod G}(ℤ, A)` with the explicit continuous cohomology
`H²(G, A) = Z²(G, A) / B²(G, A)` of continuous `2`-cocycles modulo coboundaries of continuous
`1`-cochains (`ext2Equiv`), naturally in `A` (`ext2Equiv_extMap`), compatibly with restriction
along continuous homomorphisms of profinite groups (`ext2Equiv_resExt`), and compatibly with the
connecting maps of the unit sequence (`ext2Equiv_comp_extClass`).

## The comparison: dimension shifting along the unit sequence

Let `0 → A →ι C →π Q → 0` be the unit sequence (`uSES A`): `C = CoInd_1^G A` is the module of
locally constant functions `F : G → A` with `(σ • F)(x) = F(x σ)`, `ι(a)(x) = x • a`, and `Q` is
the cokernel.

* **`Ext` side.** `Ext¹(ℤ, C) = 0` and `Ext²(ℤ, C) = 0`: by Shapiro's lemma these are `Ext` groups
  over the trivial group, where `ℤ` is projective (`ext2_bot_eq_zero`, `ext2_coind_eq_zero`).
  The long exact `Ext` sequence therefore makes the Yoneda product with the extension class of
  the unit sequence, `Ext¹(ℤ, Q) → Ext²(ℤ, A)`, an isomorphism (`extConn_bijective`).
* **Explicit side.** The explicit connecting map `δ : H¹(G, Q) → H²(G, A)` (`DiscMod.connH2`)
  lifts a continuous cocycle `q` of `Q` to a continuous cochain `e : G → C`, takes its coboundary
  `(d e)(g, h) = g • e(h) - e(g h) + e(g)`, which lies in `ι(A)`, and returns the class of
  `ι⁻¹(d e)`. It is injective because `H¹(G, C) = 0` (this follows from `Ext¹(ℤ, C) = 0` and the
  degree-one comparison) and the explicit long exact sequence is exact at `H¹(G, Q)`. It is
  surjective by an explicit formula: for a continuous `2`-cocycle `z` of `A`, the cochain
  `e(σ) = (x ↦ z(x, σ))` takes values in `C` and is continuous (by compactness of `G`, a tube
  lemma argument), and the cocycle identity
  `x • z(g, h) = z(x g, h) - z(x, g h) + z(x, g)` says exactly `d e = ι ∘ z`. So `π ∘ e` is a
  continuous cocycle of `Q` with `δ(π ∘ e) = [z]` (`connH2_surjective`).
* **The comparison** `ext2Equiv` is the composite
  `Ext²(ℤ, A) ≅ Ext¹(ℤ, Q) ≅ H¹(G, Q) ≅ H²(G, A)` of the inverse `Ext` connecting map, the
  degree-one comparison `ext1Equiv`, and `δ`. By construction it carries the `Ext` connecting map
  of the unit sequence to the explicit one (`ext2Equiv_comp_extClass`).

Naturality and compatibility with restriction reduce, through the morphisms of unit sequences
induced by `f : A ⟶ B` and by `F ↦ F ∘ φ`, to the corresponding properties of `ext1Equiv`, of
extension classes, and of the explicit connecting map; the latter is checked on representatives
for an arbitrary morphism of short exact sequences of discrete modules along a continuous
homomorphism (`explicitDelta1_compat`).

References: Serre, *Galois Cohomology*, I.2.2; Neukirch–Schmidt–Wingberg, *Cohomology of Number
Fields*, (1.3.2), (1.3.7), (1.6.4) and II.1.
-/

noncomputable section

namespace ZInQ.Contrib.GaloisPT

open CategoryTheory Limits Abelian ZInQ.Contrib.HochschildSerre ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.TopDegreeDescent ZInQ.Contrib.ProcyclicCohomology TauCeti.ContCohomology

section H2Def

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Explicit continuous `H²(G, A)`** of a discrete module: continuous `2`-cocycles
`z : G × G → A` modulo the coboundaries `(g, h) ↦ g • c(h) - c(g h) + c(g)` of continuous
`1`-cochains `c`. -/
abbrev DiscMod.H2 (A : DiscMod G) : Type := TauCeti.ContCohomology.H2 G (DiscMod.tauV A)

/-- The map on explicit `H²` induced by a morphism `f` of discrete modules: `[z] ↦ [f ∘ z]`. -/
def DiscMod.H2Map {A B : DiscMod G} (f : A ⟶ B) : DiscMod.H2 A →+ DiscMod.H2 B :=
  explicitCoeff2 G (DiscMod.tauV A) (DiscMod.tauMap f) continuous_of_discreteTopology

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- **Restriction on explicit `H²`** along a continuous homomorphism `φ : H → G`: the class of a
cocycle `z` goes to the class of `(g, h) ↦ z(φ g, φ h)`, with values in `A = φ^* A`. -/
def DiscMod.H2Res (φ : H →ₜ* G) (A : DiscMod G) :
    DiscMod.H2 A →+ DiscMod.H2 ((pullbackDisc φ).obj A) :=
  explicitMap2 G (DiscMod.tauV A) H (DiscMod.tauV ((pullbackDisc φ).obj A))
    φ (AddMonoidHom.id _) continuous_of_discreteTopology fun _ _ => rfl

end H2Def

section Compat

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {A₁ : Type*} [AddCommGroup A₁] [TopologicalSpace A₁] [DiscreteTopology A₁]
    [DistribMulAction G A₁] [ContinuousSMul G A₁]
  {B₁ : Type*} [AddCommGroup B₁] [TopologicalSpace B₁] [DiscreteTopology B₁]
    [DistribMulAction G B₁] [ContinuousSMul G B₁]
  {C₁ : Type*} [AddCommGroup C₁] [TopologicalSpace C₁] [DiscreteTopology C₁]
    [DistribMulAction G C₁] [ContinuousSMul G C₁]
  {A₂ : Type*} [AddCommGroup A₂] [TopologicalSpace A₂] [DiscreteTopology A₂]
    [DistribMulAction H A₂] [ContinuousSMul H A₂]
  {B₂ : Type*} [AddCommGroup B₂] [TopologicalSpace B₂] [DiscreteTopology B₂]
    [DistribMulAction H B₂] [ContinuousSMul H B₂]
  {C₂ : Type*} [AddCommGroup C₂] [TopologicalSpace C₂] [DiscreteTopology C₂]
    [DistribMulAction H C₂] [ContinuousSMul H C₂]

/-- **Compatibility of the explicit connecting map with morphisms of short exact sequences.**
Let `S₁ : 0 → A₁ → B₁ → C₁ → 0` be a short exact sequence of discrete `G`-modules,
`S₂ : 0 → A₂ → B₂ → C₂ → 0` one of discrete `H`-modules, `φ : H → G` continuous, and
`(α, β, γ)` a map of sequences which is `φ`-semilinear. If `q'` is the cocycle `γ ∘ q ∘ φ`, then
`δ₂[q'] = φ^*α_*(δ₁[q])`: a continuous lift `e` of `q` gives the continuous lift `β ∘ e ∘ φ` of
`q'`, whose coboundary is `β ∘ (d e) ∘ (φ × φ)`. -/
theorem explicitDelta1_compat (S₁ : DiscreteShortExact G A₁ B₁ C₁)
    (S₂ : DiscreteShortExact H A₂ B₂ C₂) (φ : H →ₜ* G) (α : A₁ →+ A₂) (β : B₁ →+ B₂)
    (γ : C₁ →+ C₂) (hα : ∀ (h : H) (a : A₁), α (φ h • a) = h • α a)
    (hβ : ∀ (h : H) (b : B₁), β (φ h • b) = h • β b)
    (h₁₂ : ∀ a : A₁, S₂.incl (α a) = β (S₁.incl a))
    (h₂₃ : ∀ b : B₁, S₂.proj (β b) = γ (S₁.proj b))
    (q : Z1 G C₁) (q' : Z1 H C₂) (hq : ∀ h : H, (q' : H → C₂) h = γ ((q : G → C₁) (φ h))) :
    S₂.explicitDelta1 (H1pi H C₂ q') =
      explicitMap2 G A₁ H A₂ φ α continuous_of_discreteTopology hα
        (S₁.explicitDelta1 (H1pi G C₁ q)) := by
  obtain ⟨e, hec, he⟩ := TauCeti.exists_continuous_lift S₁.proj_surjective (mem_Z1_iff.1 q.2).1
  obtain ⟨a, -, haincl⟩ := S₁.exists_continuous_incl_comp_eq (continuous_d1_apply hec)
    (DiscreteShortExact.proj_d1_eq_zero he (mem_Z1_iff.1 q.2).2)
  have hae : ∀ g h : G, S₁.incl (a (g, h)) = g • e h - e (g * h) + e g := fun g h =>
    (haincl (g, h)).trans (d1_apply e g h)
  have hec' : Continuous fun h : H => β (e (φ h)) :=
    continuous_of_discreteTopology.comp (hec.comp φ.continuous)
  have he' : ∀ h : H, S₂.proj (β (e (φ h))) = (q' : H → C₂) h := fun h => by
    rw [h₂₃, he, hq]
  have hae' : ∀ g h : H, S₂.incl ((fun p : H × H => α (a (φ p.1, φ p.2))) (g, h)) =
      g • β (e (φ h)) - β (e (φ (g * h))) + β (e (φ g)) := fun g h => by
    change S₂.incl (α (a (φ g, φ h))) = _
    rw [h₁₂, hae, map_add, map_sub, hβ, map_mul]
  rw [S₁.explicitDelta1_apply q hec he hae,
    S₂.explicitDelta1_apply q' hec' he' (a := fun p : H × H => α (a (φ p.1, φ p.2))) hae']
  erw [explicitMap2_mk]
  rfl

end Compat

section UnitSequence

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The unit sequence `0 → A → CoInd_1^G A → Q → 0` as a short exact sequence of discrete
modules in the sense of the explicit long exact sequence. -/
def unitDSE (A : DiscMod G) :
    DiscreteShortExact G (DiscMod.tauV A) (DiscMod.tauV (uSES A).X₂)
      (DiscMod.tauV (uSES A).X₃) where
  incl := (DiscMod.tauMap (uSES A).f).toAddMonoidHom
  proj := (DiscMod.tauMap (uSES A).g).toAddMonoidHom
  incl_equivariant g a := (DiscMod.tauMap (uSES A).f).map_smul g a
  proj_equivariant g b := (DiscMod.tauMap (uSES A).g).map_smul g b
  incl_injective := coindUnit_injective (⊥ : Subgroup G) A
  proj_surjective :=
    haveI := (uSES_shortExact A).epi_g
    discMod_surjective_of_epi (uSES A).g
  exact b := ⟨fun hb => discMod_exact_apply (uSES_shortExact A).exact b hb, by
    rintro ⟨a, rfl⟩
    exact discMod_comp_apply (S := uSES A) a⟩

lemma unitDSE_incl (A : DiscMod G) (a : A.obj.V) :
    (unitDSE A).incl a = (uSES A).f.hom.hom.hom a := rfl

lemma unitDSE_proj (A : DiscMod G) (b : (uSES A).X₂.obj.V) :
    (unitDSE A).proj b = (uSES A).g.hom.hom.hom b := rfl

/-- **The explicit connecting map** `δ : H¹(G, Q) → H²(G, A)` of the unit sequence
`0 → A → CoInd_1^G A → Q → 0`: lift a continuous cocycle `q` of `Q` to a continuous cochain
`e : G → CoInd_1^G A`; its coboundary `(g, h) ↦ g • e(h) - e(g h) + e(g)` takes values in `A`,
and `δ[q]` is its class (`connH2_apply`). -/
def DiscMod.connH2 (A : DiscMod G) : DiscMod.H1 (uSES A).X₃ →+ DiscMod.H2 A :=
  (unitDSE A).explicitDelta1

/-- `δ` on representatives: for any continuous lift `e` of the cocycle `q` and any `a` with
`ι ∘ a = d e`, `δ[q] = [a]`. -/
theorem connH2_apply (A : DiscMod G) (q : Z1 G (DiscMod.tauV (uSES A).X₃))
    {e : G → DiscMod.tauV (uSES A).X₂} (hc : Continuous e)
    (he : ∀ g, (uSES A).g.hom.hom.hom (e g) = (q : G → DiscMod.tauV (uSES A).X₃) g)
    {a : G × G → DiscMod.tauV A}
    (hae : ∀ g h : G, (uSES A).f.hom.hom.hom (a (g, h)) = g • e h - e (g * h) + e g) :
    DiscMod.connH2 A (QuotientAddGroup.mk q : DiscMod.H1 (uSES A).X₃) =
      (QuotientAddGroup.mk (⟨a, mem_Z2_of_injective_comp_eq_d1 (unitDSE A).incl_injective
        (unitDSE A).incl_equivariant hc hae⟩ : Z2 G (DiscMod.tauV A)) : DiscMod.H2 A) :=
  (unitDSE A).explicitDelta1_apply q hc he hae

variable [CompactSpace G]

omit [Group G] [IsTopologicalGroup G] in
/-- For a continuous `2`-cochain `z` with discrete values on a compact group, the slices
`x ↦ z(x, σ')` agree with `x ↦ z(x, σ)` for all `σ'` near `σ` (tube lemma). -/
lemma eventually_slice_eq {M : Type*} [TopologicalSpace M] [DiscreteTopology M]
    (z : G × G → M) (hz : Continuous z) (σ : G) :
    ∀ᶠ σ' in nhds σ, ∀ x : G, z (x, σ') = z (x, σ) := by
  have hc : Continuous fun p : G × G => z (p.2, p.1) := hz.comp continuous_swap
  have hc' : Continuous fun p : G × G => z (p.2, σ) :=
    hz.comp (continuous_snd.prodMk continuous_const)
  have h := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := σ)
    (P := fun σ' x => z (x, σ') = z (x, σ)) fun x _ => by
      have h1 : ∀ᶠ p in nhds (σ, x), z (p.2, p.1) = z (x, σ) :=
        (hc.continuousAt (x := (σ, x))).preimage_mem_nhds
          ((isOpen_discrete {z (x, σ)}).mem_nhds rfl)
      have h2 : ∀ᶠ p in nhds (σ, x), z (p.2, σ) = z (x, σ) :=
        (hc'.continuousAt (x := (σ, x))).preimage_mem_nhds
          ((isOpen_discrete {z (x, σ)}).mem_nhds rfl)
      exact (h1.and h2).mono fun p hp => hp.1.trans hp.2.symm
  exact h.mono fun σ' hσ' x => hσ' x (Set.mem_univ x)

/-- The slice `x ↦ z(x, σ)` of a continuous `2`-cochain, an element of `CoInd_1^G A` (it is
locally constant since `z` is continuous with discrete values). -/
def sliceC (A : DiscMod G) (z : G × G → DiscMod.tauV A) (hz : Continuous z) (σ : G) :
    DiscMod.tauV (uSES A).X₂ :=
  ⟨fun x => z (x, σ), (mem_coindFinSubgroup_iff (⊥ : Subgroup G) _ _).2
    ⟨bot_equivariant A (fun x => z (x, σ)), (IsLocallyConstant.iff_continuous (fun x => z (x, σ))).2
      (hz.comp (continuous_id.prodMk continuous_const))⟩⟩

lemma sliceC_apply (A : DiscMod G) (z : G × G → DiscMod.tauV A) (hz : Continuous z)
    (σ x : G) : (sliceC A z hz σ).1 x = z (x, σ) := rfl

/-- The cochain `σ ↦ (x ↦ z(x, σ))` is continuous: it is locally constant by
`eventually_slice_eq`. -/
lemma continuous_sliceC (A : DiscMod G) (z : G × G → DiscMod.tauV A) (hz : Continuous z) :
    Continuous (sliceC A z hz) :=
  (IsLocallyConstant.iff_continuous _).1 ((IsLocallyConstant.iff_eventually_eq _).2 fun σ =>
    (eventually_slice_eq z hz σ).mono fun _ h => Subtype.ext (funext h))

/-- For a `2`-cocycle `z`, the coboundary of the slice cochain is `ι ∘ z`: evaluated at `x`,
`z(x g, h) - z(x, g h) + z(x, g) = x • z(g, h)` is the cocycle identity. -/
lemma sliceC_d1 (A : DiscMod G) (z : G × G → DiscMod.tauV A) (hz : Continuous z)
    (hz2 : groupCohomology.IsCocycle₂ z) (g h : G) :
    (uSES A).f.hom.hom.hom (z (g, h)) =
      g • sliceC A z hz h - sliceC A z hz (g * h) + sliceC A z hz g := by
  apply Subtype.ext
  funext x
  change x • z (g, h) = z (x * g, h) - z (x, g * h) + z (x, g)
  have h' : x • z (g, h) + z (x, g * h) = z (x * g, h) + z (x, g) := (hz2 x g h).symm
  calc x • z (g, h) = (x • z (g, h) + z (x, g * h)) - z (x, g * h) :=
        (add_sub_cancel_right _ _).symm
    _ = (z (x * g, h) + z (x, g)) - z (x, g * h) := by rw [h']
    _ = z (x * g, h) - z (x, g * h) + z (x, g) := by abel

/-- **`δ` is surjective**: a continuous `2`-cocycle `z` of `A` is `δ` of the class of `π ∘ e`
for the slice cochain `e(σ) = (x ↦ z(x, σ))` of `CoInd_1^G A`. -/
theorem connH2_surjective (A : DiscMod G) : Function.Surjective (DiscMod.connH2 A) := by
  intro y
  induction y using QuotientAddGroup.induction_on with
  | _ z =>
    obtain ⟨hzc, hz2⟩ := mem_Z2_iff.1 z.2
    let e := sliceC A (z : G × G → DiscMod.tauV A) hzc
    have hae : ∀ g h : G, (unitDSE A).incl ((z : G × G → DiscMod.tauV A) (g, h)) =
        g • e h - e (g * h) + e g := sliceC_d1 A _ hzc hz2
    have hmem : (fun g => (unitDSE A).proj (e g)) ∈ Z1 G (DiscMod.tauV (uSES A).X₃) :=
      mem_Z1_iff.2 ⟨continuous_of_discreteTopology.comp (continuous_sliceC A _ hzc),
        fun g h => by
          have h₀ := congrArg (unitDSE A).proj (hae g h)
          rw [(unitDSE A).proj_incl, map_add, map_sub, (unitDSE A).proj_equivariant] at h₀
          have h₁ : g • (unitDSE A).proj (e h) + (unitDSE A).proj (e g) -
              (unitDSE A).proj (e (g * h)) = 0 := by
            rw [h₀]
            abel
          exact (sub_eq_zero.1 h₁).symm⟩
    exact ⟨H1pi G _ ⟨_, hmem⟩, (unitDSE A).explicitDelta1_apply ⟨_, hmem⟩
      (continuous_sliceC A _ hzc) (fun _ => rfl) hae⟩

variable [T2Space G] [TotallyDisconnectedSpace G] [HasExt.{0} (DiscMod G)]

/-- `H¹(G, CoInd_1^G A) = 0`, from `Ext¹(ℤ, CoInd_1^G A) = 0` and the degree-one comparison. -/
lemma h1_coind_eq_zero (A : DiscMod G) (y : DiscMod.H1 (uSES A).X₂) : y = 0 := by
  rw [← (ext1Equiv G (uSES A).X₂).apply_symm_apply y,
    ext1_coind_eq_zero A ((ext1Equiv G (uSES A).X₂).symm y), map_zero]

/-- **`δ` is injective**: its kernel is the image of `H¹(G, CoInd_1^G A) = 0`. -/
theorem connH2_injective (A : DiscMod G) : Function.Injective (DiscMod.connH2 A) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have hx' : x ∈ (unitDSE A).explicitDelta1.ker := hx
  rw [← (unitDSE A).explicitLongExact_H1C] at hx'
  obtain ⟨y, rfl⟩ := hx'
  rw [h1_coind_eq_zero A y, map_zero]

/-- The explicit dimension shift `H¹(G, Q) ≅ H²(G, A)` along the unit sequence. -/
def connH2Equiv (A : DiscMod G) : DiscMod.H1 (uSES A).X₃ ≃+ DiscMod.H2 A :=
  AddEquiv.ofBijective (DiscMod.connH2 A) ⟨connH2_injective A, connH2_surjective A⟩

omit [HasExt (DiscMod G)] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
/-- Over the trivial group, `Ext²(ℤ, M) = 0`: embed `M` into an injective `I`; then every class
is the connecting image of a class in `Ext¹(ℤ, I/M) = 0`. -/
theorem ext2_bot_eq_zero [HasExt.{0} (DiscMod (⊥ : Subgroup G))] (M : DiscMod (⊥ : Subgroup G))
    (x : Ext.{0} (trivialZDisc (⊥ : Subgroup G)) M 2) : x = 0 := by
  have hS : (ShortComplex.mk (Injective.ι M) (cokernel.π (Injective.ι M))
      (cokernel.condition _)).ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
      mono_f := Injective.ι_mono M
      epi_g := coequalizer.π_epi }
  have hI : Injective (Injective.under M) := Injective.injective_under M
  obtain ⟨x₃, hx₃⟩ := Ext.covariant_sequence_exact₁ (trivialZDisc _) hS x
    (Ext.eq_zero_of_injective _) (show 1 + 1 = 2 from rfl)
  rw [← hx₃, ext1_bot_eq_zero _ x₃, Ext.zero_comp]

/-- `Ext²(ℤ, CoInd_1^G A) = 0`: by Shapiro's lemma it is `Ext²` over the trivial group. -/
theorem ext2_coind_eq_zero (A : DiscMod G) (y : Ext.{0} (trivialZDisc G) (uSES A).X₂ 2) :
    y = 0 := by
  have : HasExt.{0} (DiscMod (⊥ : Subgroup G)) := hasExt_discMod _
  obtain ⟨z, rfl⟩ := (shapiroFinExt (⊥ : Subgroup G)
    ((pullbackDisc (subgroupIncl (⊥ : Subgroup G))).obj A) 2).surjective y
  rw [ext2_bot_eq_zero _ z]
  exact map_zero _

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
/-- The `Ext` connecting map `Ext¹(ℤ, Q) → Ext²(ℤ, A)` of the unit sequence: Yoneda product with
its extension class. -/
def extConn (A : DiscMod G) :
    Ext.{0} (trivialZDisc G) (uSES A).X₃ 1 →+ Ext.{0} (trivialZDisc G) A 2 :=
  AddMonoidHom.mk' (fun x => x.comp (uSES_shortExact A).extClass (show 1 + 1 = 2 from rfl))
    fun x y => Ext.add_comp x y _ _

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
lemma extConn_apply (A : DiscMod G) (x : Ext.{0} (trivialZDisc G) (uSES A).X₃ 1) :
    extConn A x = x.comp (uSES_shortExact A).extClass (show 1 + 1 = 2 from rfl) := rfl

/-- **The `Ext` connecting map of the unit sequence is bijective**, since
`Ext¹(ℤ, CoInd_1^G A) = 0 = Ext²(ℤ, CoInd_1^G A)`. -/
theorem extConn_bijective (A : DiscMod G) : Function.Bijective (extConn A) := by
  have hS := uSES_shortExact A
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun x => ?_⟩
  · obtain ⟨x₂, hx₂⟩ := Ext.covariant_sequence_exact₃ (trivialZDisc G) hS x
      (show 1 + 1 = 2 from rfl) hx
    rw [← hx₂, ext1_coind_eq_zero A x₂, Ext.zero_comp]
  · obtain ⟨x₃, hx₃⟩ := Ext.covariant_sequence_exact₁ (trivialZDisc G) hS x
      (ext2_coind_eq_zero A _) (show 1 + 1 = 2 from rfl)
    exact ⟨x₃, hx₃⟩

variable (G) in
/-- **`Ext²_{DiscMod G}(ℤ, A) ≅ H²(G, A)`** for a profinite group `G`: the derived-functor
`Ext²` is the explicit continuous `H²` of continuous `2`-cocycles modulo coboundaries. It is the
composite of the inverse of the `Ext` connecting map `Ext¹(ℤ, Q) ≅ Ext²(ℤ, A)` of the unit
sequence, the degree-one comparison `Ext¹(ℤ, Q) ≅ H¹(G, Q)`, and the explicit connecting map
`H¹(G, Q) ≅ H²(G, A)`. -/
def ext2Equiv (A : DiscMod G) : Ext.{0} (trivialZDisc G) A 2 ≃+ DiscMod.H2 A :=
  ((AddEquiv.ofBijective (extConn A) (extConn_bijective A)).symm.trans
    (ext1Equiv G (uSES A).X₃)).trans (connH2Equiv A)

/-- `ext2Equiv` on the image of the `Ext` connecting map. -/
lemma ext2Equiv_extConn (A : DiscMod G) (x : Ext.{0} (trivialZDisc G) (uSES A).X₃ 1) :
    ext2Equiv G A (extConn A x) = DiscMod.connH2 A (ext1Equiv G (uSES A).X₃ x) := by
  change connH2Equiv A (ext1Equiv G (uSES A).X₃
    ((AddEquiv.ofBijective (extConn A) (extConn_bijective A)).symm
      (AddEquiv.ofBijective (extConn A) (extConn_bijective A) x))) = _
  rw [AddEquiv.symm_apply_apply]
  rfl

/-- **Compatibility with the connecting maps of the unit sequence**: the square
```
Ext¹(ℤ, Q) --(· ∘ extClass)--> Ext²(ℤ, A)
    | ext1Equiv                    | ext2Equiv
    v                              v
 H¹(G, Q)  -------- δ -------->  H²(G, A)
```
commutes, where `δ` is the explicit connecting map (`DiscMod.connH2`, `connH2_apply`). -/
theorem ext2Equiv_comp_extClass (A : DiscMod G) (x : Ext.{0} (trivialZDisc G) (uSES A).X₃ 1) :
    ext2Equiv G A (x.comp (uSES_shortExact A).extClass (show 1 + 1 = 2 from rfl)) =
      DiscMod.connH2 A (ext1Equiv G (uSES A).X₃ x) :=
  ext2Equiv_extConn A x

end UnitSequence

section Naturality

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Naturality of the explicit connecting map: `δ_B ∘ H¹(CoInd f / f) = H²(f) ∘ δ_A`. -/
theorem connH2_naturality {A B : DiscMod G} (f : A ⟶ B) (y : DiscMod.H1 (uSES A).X₃) :
    DiscMod.connH2 B (DiscMod.H1Map (coindQuotMap (⊥ : Subgroup G) f) y) =
      DiscMod.H2Map f (DiscMod.connH2 A y) := by
  induction y using QuotientAddGroup.induction_on with
  | _ q =>
    refine (congrArg (DiscMod.connH2 B) (H1Map_mk (coindQuotMap (⊥ : Subgroup G) f) q)).trans ?_
    exact explicitDelta1_compat (unitDSE A) (unitDSE B) (ContinuousMonoidHom.id G)
      (DiscMod.tauMap f).toAddMonoidHom
      (DiscMod.tauMap ((coindFin (⊥ : Subgroup G)).map
        ((pullbackDisc (subgroupIncl (⊥ : Subgroup G))).map f))).toAddMonoidHom
      (DiscMod.tauMap (coindQuotMap (⊥ : Subgroup G) f)).toAddMonoidHom
      (fun g a => (DiscMod.tauMap f).map_smul g a)
      (fun g b => (DiscMod.tauMap ((coindFin (⊥ : Subgroup G)).map
        ((pullbackDisc (subgroupIncl (⊥ : Subgroup G))).map f))).map_smul g b)
      (fun a => congrArg (fun t : A ⟶ (uSES B).X₂ => t.hom.hom.hom a)
        (coindUnit_naturality (⊥ : Subgroup G) f))
      (fun b => (congrArg (fun t : (uSES A).X₂ ⟶ (uSES B).X₃ => t.hom.hom.hom b)
        (coindQuotπ_naturality (⊥ : Subgroup G) f)).symm)
      q _ fun _ => rfl

variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [HasExt.{0} (DiscMod G)]

/-- **Naturality of `ext2Equiv`**: `ext2Equiv B ∘ f_* = H²(f) ∘ ext2Equiv A` for `f : A ⟶ B`. -/
theorem ext2Equiv_extMap {A B : DiscMod G} (f : A ⟶ B) (x : Ext.{0} (trivialZDisc G) A 2) :
    ext2Equiv G B (extMap (trivialZDisc G) 2 f x) = DiscMod.H2Map f (ext2Equiv G A x) := by
  obtain ⟨x₁, rfl⟩ := (extConn_bijective A).2 x
  have hnat : (uSES_shortExact A).extClass.comp (Ext.mk₀ f) (add_zero 1) =
      (Ext.mk₀ (coindQuotMap (⊥ : Subgroup G) f)).comp (uSES_shortExact B).extClass
        (zero_add 1) :=
    ShortComplex.ShortExact.extClass_naturality (uSES_shortExact A) (uSES_shortExact B)
      ((coindSES (⊥ : Subgroup G)).map f)
  have h : extMap (trivialZDisc G) 2 f (extConn A x₁) =
      extConn B (extMap (trivialZDisc G) 1 (coindQuotMap (⊥ : Subgroup G) f) x₁) := by
    change (x₁.comp (uSES_shortExact A).extClass (show 1 + 1 = 2 from rfl)).comp (Ext.mk₀ f)
        (add_zero 2) =
      (x₁.comp (Ext.mk₀ (coindQuotMap (⊥ : Subgroup G) f)) (add_zero 1)).comp
        (uSES_shortExact B).extClass (show 1 + 1 = 2 from rfl)
    rw [Ext.comp_assoc_of_third_deg_zero, hnat]
    exact (Ext.comp_assoc_of_second_deg_zero _ _ _ _).symm
  rw [h]
  refine (ext2Equiv_extConn B _).trans ?_
  refine (congrArg (DiscMod.connH2 B) (ext1Equiv_extMap (coindQuotMap (⊥ : Subgroup G) f) x₁)).trans ?_
  refine (connH2_naturality f _).trans ?_
  exact congrArg (DiscMod.H2Map f) (ext2Equiv_extConn A x₁).symm

end Naturality

section Restriction

variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- Restriction commutes with the explicit connecting maps:
`δ_{φ^* A} ∘ H¹(restriction of functions) ∘ res = res ∘ δ_A`. -/
theorem connH2_res (φ : H →ₜ* G) (A : DiscMod G) (y : DiscMod.H1 (uSES A).X₃) :
    DiscMod.connH2 ((pullbackDisc φ).obj A)
        (DiscMod.H1Map (resQuot φ A) (DiscMod.H1Res φ (uSES A).X₃ y)) =
      DiscMod.H2Res φ A (DiscMod.connH2 A y) := by
  induction y using QuotientAddGroup.induction_on with
  | _ q =>
    refine (congrArg (fun t => DiscMod.connH2 ((pullbackDisc φ).obj A)
      (DiscMod.H1Map (resQuot φ A) t)) (H1Res_mk φ (uSES A).X₃ q)).trans ?_
    refine (congrArg (DiscMod.connH2 ((pullbackDisc φ).obj A))
      (H1Map_mk (resQuot φ A) (cocRes φ (uSES A).X₃ q))).trans ?_
    exact explicitDelta1_compat (unitDSE A) (unitDSE ((pullbackDisc φ).obj A)) φ
      (AddMonoidHom.id _) (DiscMod.tauMap (resCoind φ A)).toAddMonoidHom
      (DiscMod.tauMap (resQuot φ A)).toAddMonoidHom
      (fun _ _ => rfl) (fun h b => (DiscMod.tauMap (resCoind φ A)).map_smul h b)
      (fun a => (congrArg (fun t => t.hom.hom.hom a) (resCoind_comm φ A)).symm)
      (fun b => (congrArg (fun t => t.hom.hom.hom b) (resQuot_spec φ A)).symm)
      q _ fun _ => rfl

variable [HasExt.{0} (DiscMod G)] [HasExt.{0} (DiscMod H)]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]

/-- **Compatibility of `ext2Equiv` with restriction** along a continuous homomorphism
`φ : H → G` of profinite groups: `ext2Equiv H ∘ resExt φ = H2Res φ ∘ ext2Equiv G`, where on the
explicit side restriction sends the class of `z` to the class of `z ∘ (φ × φ)`. -/
theorem ext2Equiv_resExt (φ : H →ₜ* G) (A : DiscMod G) (x : Ext.{0} (trivialZDisc G) A 2) :
    ext2Equiv H ((pullbackDisc φ).obj A) (resExt φ A 2 x) =
      DiscMod.H2Res φ A (ext2Equiv G A x) := by
  obtain ⟨x₁, rfl⟩ := (extConn_bijective A).2 x
  have hS := uSES_shortExact A
  have hnat' : (hS.map_of_exact (pullbackDisc φ)).extClass =
      (Ext.mk₀ (resQuot φ A)).comp (uSES_shortExact ((pullbackDisc φ).obj A)).extClass
        (zero_add 1) :=
    (Ext.comp_mk₀_id _).symm.trans
      (ShortComplex.ShortExact.extClass_naturality (hS.map_of_exact (pullbackDisc φ))
        (uSES_shortExact ((pullbackDisc φ).obj A)) (resSESHom φ A))
  have h : resExt φ A 2 (extConn A x₁) = extConn ((pullbackDisc φ).obj A)
      (extMap (trivialZDisc H) 1 (resQuot φ A) (resExt φ (uSES A).X₃ 1 x₁)) := by
    refine (resExt_comp_extClass φ hS x₁ (show 1 + 1 = 2 from rfl)).trans ?_
    rw [hnat']
    exact (Ext.comp_assoc_of_second_deg_zero _ _ _ _).symm
  rw [h]
  refine (ext2Equiv_extConn ((pullbackDisc φ).obj A) _).trans ?_
  refine (congrArg (DiscMod.connH2 ((pullbackDisc φ).obj A))
    (ext1Equiv_extMap (resQuot φ A) (resExt φ (uSES A).X₃ 1 x₁))).trans ?_
  refine (congrArg (fun t => DiscMod.connH2 ((pullbackDisc φ).obj A)
    (DiscMod.H1Map (resQuot φ A) t)) (ext1Equiv_resExt φ (uSES A).X₃ x₁)).trans ?_
  refine (connH2_res φ A _).trans ?_
  exact congrArg (DiscMod.H2Res φ A) (ext2Equiv_extConn A x₁).symm

end Restriction

end ZInQ.Contrib.GaloisPT
