import ZInQKernel.Contrib.OneProof.TopDegreeShapiro

/-! # Cohomology of a finite group with finite coefficients is finite

Let `H` be a finite group with the discrete topology and `A` a discrete `H`-module
(an object of `DiscMod H`) whose underlying group is finite. Then
`Ext^n_{DiscMod H}(ℤ, A)` is finite for every `n` (`ext_finite`), hence
`H^q(H, A) = groupCoh H q A` is finite for every `q : ℤ` (`groupCoh_finite`).

**Method (dimension shifting).** For an abelian group `X` write
`Map(H, X)` for the coinduced module (`coindDisc X`, with `(g • f)(h) = f(h g)`); for
discrete `H` every function is smooth.

1. `Map(H, −)` is exact on short exact sequences of abelian groups
   (`coindDisc_shortExact`), and `Map(H, I)` is injective for an injective group `I`
   (`coindDisc_injective`).
2. *Coinduced modules are acyclic*: `Ext^{k+1}(ℤ, Map(H, B)) = 0` for every abelian
   group `B` (`ext_coindDisc_eq_zero`). Embed `B ↪ I` with `I` injective and put
   `Q = I / B`. In degree one, an invariant of `Map(H, Q)` is a constant function,
   which lifts to a constant (hence invariant) function in `Map(H, I)`, so the
   connecting map `H⁰(Map(H, Q)) → H¹(Map(H, B))` is zero and `H¹(Map(H, B)) = 0`;
   in higher degree `H^{k+2}(Map(H, B))` is a quotient of `H^{k+1}(Map(H, Q)) = 0`.
   (This is the case of the trivial subgroup in Shapiro's lemma, NSW, *Cohomology of
   Number Fields*, (1.6.4); Serre, *Galois Cohomology*, I.2.5.)
3. For finite `A`, the embedding `A ↪ Map(H, A)`, `a ↦ (h ↦ h • a)`, has finite
   cokernel `C`, and `H^{n+1}(A)` is a quotient of `H^n(C)`; `H⁰(A) = A^H` is finite.
   Induction on `n` gives finiteness in every degree.

**The real place** (`complexAut_*`). The Krull topology on `Gal(ℂ/ℝ) = ℂ ≃ₐ[ℝ] ℂ` is
discrete (`ℂ / ℝ` is finite), the group is finite of order `2`, and every element is the
identity or complex conjugation. Hence `H^q(Gal(ℂ/ℝ), A)` is finite for finite `A`
(`complexAut_groupCoh_finite`).

**Exponent.** For `q ≥ 1`, `H^q(H, A)` is killed by `|H|` for every discrete
`H`-module `A` (`ext_nsmul_card_eq_zero`, `groupCoh_nsmul_card_eq_zero`); in degree one
this is the norm argument for crossed homomorphisms (Serre, *Local Fields*, VIII §2,
Cor. 1), and in higher degree it follows by the same dimension shifting. For the real
place, `H^q(Gal(ℂ/ℝ), A)` is killed by `2` for `q ≥ 1`.
-/

universe w w' u

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.ProcyclicCohomology ZInQ.Contrib.TopDegreeDescent

noncomputable section

namespace ZInQ.Contrib.GaloisPT

section Coind

variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- Postcomposition `Map(H, X) → Map(H, Y)` with a group homomorphism `X → Y`. -/
def coindActionMap {X Y : AddCommGrpCat.{u}} (p : X ⟶ Y) :
    coindAction (G := H) X ⟶ coindAction Y where
  hom := AddCommGrpCat.ofHom (AddMonoidHom.compLeft p.hom H)
  comm _ := rfl

/-- The induced map `Map_sm(H, X) → Map_sm(H, Y)` of smooth coinduced modules. -/
def coindDiscMap {X Y : AddCommGrpCat.{u}} (p : X ⟶ Y) : coindDisc (G := H) X ⟶ coindDisc Y :=
  (smooth H).map (coindActionMap p)

lemma coindDiscMap_apply {X Y : AddCommGrpCat.{u}} (p : X ⟶ Y)
    (x : (coindDisc (G := H) X).obj.V) (h : H) :
    ((coindDiscMap p).hom.hom.hom x).1 h = p.hom (x.1 h) := rfl

variable [DiscreteTopology H]

/-- Over a discrete group every element of a module has open stabilizer. -/
lemma mem_smoothSubgroup_of_discrete (M : Action AddCommGrpCat.{u} H) (x : M.V) :
    x ∈ smoothSubgroup M :=
  isOpen_discrete _

/-- Over a discrete group, every function `H → X` is an element of `Map_sm(H, X)`. -/
def coindDiscMk (X : AddCommGrpCat.{u}) (f : H → X) : (coindDisc (G := H) X).obj.V :=
  ⟨f, mem_smoothSubgroup_of_discrete (coindAction X) f⟩

lemma coindDiscMk_val (X : AddCommGrpCat.{u}) (f : H → X) :
    (coindDiscMk (H := H) X f).1 = f := rfl

/-- **`Map(H, −)` is exact** (for discrete `H`): a short exact sequence of abelian groups
`0 → B → I → Q → 0` gives a short exact sequence
`0 → Map(H, B) → Map(H, I) → Map(H, Q) → 0` of discrete `H`-modules. -/
lemma coindDisc_shortExact {B I Q : AddCommGrpCat.{u}} (i : B ⟶ I) (p : I ⟶ Q)
    (hip : i ≫ p = 0) (hi : Function.Injective i.hom) (hp : Function.Surjective p.hom)
    (hex : ∀ y, p.hom y = 0 → ∃ x, i.hom x = y) :
    (ShortComplex.mk (coindDiscMap (H := H) i) (coindDiscMap p) (by
      apply DiscMod.hom_ext
      intro x
      apply Subtype.ext
      funext h
      change p.hom (i.hom (x.1 h)) = 0
      rw [← ConcreteCategory.comp_apply, hip]
      rfl)).ShortExact where
  exact := discMod_exact_of_apply fun x hx => by
    have hx' : ∀ h, p.hom (x.1 h) = 0 := fun h => congrFun (congrArg Subtype.val hx) h
    refine ⟨coindDiscMk B (fun h => (hex _ (hx' h)).choose), ?_⟩
    apply Subtype.ext
    funext h
    exact (hex _ (hx' h)).choose_spec
  mono_f := discMod_mono_of_injective _ fun x y hxy =>
    Subtype.ext (funext fun h => hi (congrFun (congrArg Subtype.val hxy) h))
  epi_g := discMod_epi_of_surjective _ fun y =>
    ⟨coindDiscMk I (fun h => (hp (y.1 h)).choose),
      Subtype.ext (funext fun h => (hp (y.1 h)).choose_spec)⟩

omit [DiscreteTopology H] in
/-- An invariant of `Map(H, Q)` is a constant function. -/
lemma coindDisc_invariant_const {Q : AddCommGrpCat.{u}} (c : (coindDisc (G := H) Q).obj.V)
    (hc : c ∈ invariants (coindDisc (G := H) Q).obj ⊤) (h : H) : c.1 h = c.1 1 := by
  have := congrFun (congrArg Subtype.val (hc h (Subgroup.mem_top h))) 1
  rw [coindDisc_ρ_apply, one_mul] at this
  exact this

/-- **Invariants lift along `Map(H, I) → Map(H, Q)`** for surjective `I → Q`: a map from
the trivial module `ℤ` to `Map(H, Q)` (a constant function) lifts to `Map(H, I)`. -/
lemma coindDisc_lift_invariant {I Q : AddCommGrpCat.{u}} (p : I ⟶ Q)
    (hp : Function.Surjective p.hom) (φ : trivialZDisc H ⟶ coindDisc Q) :
    ∃ ψ : trivialZDisc H ⟶ coindDisc I, ψ ≫ coindDiscMap p = φ := by
  let e₂ := homTrivialEquivInvariants (G := H) (show DiscreteGMod H from coindDisc (G := H) I)
  let e₃ := homTrivialEquivInvariants (G := H) (show DiscreteGMod H from coindDisc (G := H) Q)
  set c := e₃ φ with hc
  obtain ⟨i₀, hi₀⟩ := hp (c.1.1 1)
  let j : (coindDisc (G := H) I).obj.V := coindDiscMk I (fun _ => i₀)
  have hj : j ∈ invariants (coindDisc (G := H) I).obj ⊤ := fun _ _ => rfl
  let ψ : trivialZDisc H ⟶ coindDisc I := e₂.symm ⟨j, hj⟩
  refine ⟨ψ, ?_⟩
  have hj1 : ψ.hom.hom.hom (ULift.up 1) = j := congrArg Subtype.val (e₂.apply_symm_apply ⟨j, hj⟩)
  apply e₃.injective
  apply Subtype.ext
  change (coindDiscMap p).hom.hom.hom (ψ.hom.hom.hom (ULift.up 1)) = c.1
  rw [hj1]
  apply Subtype.ext
  funext h
  rw [coindDiscMap_apply, coindDisc_invariant_const c.1 c.2 h]
  exact hi₀

/-- The data of the embedding `B ↪ I` into an injective group with cokernel `Q`. -/
lemma injective_embedding_data (B : AddCommGrpCat.{u}) :
    Function.Injective (Injective.ι B).hom ∧
      Function.Surjective (cokernel.π (Injective.ι B)).hom ∧
      ∀ y, (cokernel.π (Injective.ι B)).hom y = 0 → ∃ x, (Injective.ι B).hom x = y := by
  refine ⟨(AddCommGrpCat.mono_iff_injective _).1 inferInstance,
    (AddCommGrpCat.epi_iff_surjective _).1 inferInstance, fun y hy => ?_⟩
  have hS := ShortComplex.exact_of_g_is_cokernel
    (ShortComplex.mk (Injective.ι B) (cokernel.π (Injective.ι B)) (cokernel.condition _))
    (cokernelIsCokernel _)
  exact (ShortComplex.ab_exact_iff _).1 hS y hy

variable [HasExt.{w'} (DiscMod H)]

/-- **Coinduced modules are acyclic**: `Ext^{k+1}_{DiscMod H}(ℤ, Map(H, B)) = 0` for every
abelian group `B` and every `k`, for a discrete group `H`. -/
theorem ext_coindDisc_eq_zero (k : ℕ) :
    ∀ (B : AddCommGrpCat.{u}) (x : Ext.{w'} (trivialZDisc H) (coindDisc (G := H) B) (k + 1)),
      x = 0 := by
  induction k with
  | zero =>
    intro B x
    obtain ⟨hi, hp, hex⟩ := injective_embedding_data B
    have hS := coindDisc_shortExact (H := H) _ _ (cokernel.condition _) hi hp hex
    obtain ⟨x₃, hx₃⟩ := Ext.covariant_sequence_exact₁ (trivialZDisc H) hS x
      (Ext.eq_zero_of_injective _) (zero_add 1)
    obtain ⟨ψ, hψ⟩ := coindDisc_lift_invariant (H := H) _ hp (Ext.homEquiv₀ x₃)
    have hφ : x₃ = Ext.mk₀ (Ext.homEquiv₀ x₃) := (Ext.mk₀_homEquiv₀_apply x₃).symm
    rw [← hx₃, hφ, ← hψ, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero,
      hS.comp_extClass, Ext.comp_zero]
  | succ k ih =>
    intro B x
    obtain ⟨hi, hp, hex⟩ := injective_embedding_data B
    have hS := coindDisc_shortExact (H := H) _ _ (cokernel.condition _) hi hp hex
    obtain ⟨x₃, hx₃⟩ := Ext.covariant_sequence_exact₁ (trivialZDisc H) hS x
      (Ext.eq_zero_of_injective _) (rfl : k + 1 + 1 = k + 2)
    rw [← hx₃, ih _ x₃, Ext.zero_comp]

end Coind

section Finite

variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [DiscreteTopology H]
  [Finite H]

omit [DiscreteTopology H] in
/-- `Map(H, X)` is finite for finite `H` and `X`. -/
lemma coindDisc_finite (X : AddCommGrpCat.{u}) (hX : Finite X) :
    Finite (coindDisc (G := H) X).obj.V :=
  Finite.of_injective (β := H → X) (fun x => x.1) (fun _ _ h => Subtype.ext h)

/-- The embedding `A ↪ Map(H, A)`, `a ↦ (h ↦ h • a)`, with its cokernel. -/
abbrev coindSeq (A : DiscMod H) : ShortComplex (DiscMod H) :=
  ShortComplex.mk _ _ (cokernel.condition (coindEmb A (𝟙 A.obj.V)))

omit [DiscreteTopology H] [Finite H] in
lemma coindSeq_shortExact (A : DiscMod H) : (coindSeq A).ShortExact :=
  haveI : Mono (coindEmb A (𝟙 A.obj.V)) := coindEmb_mono A (𝟙 A.obj.V) (fun _ _ h => h)
  { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }

omit [DiscreteTopology H] [Finite H] in
/-- `H⁰(H, A) = Hom(ℤ, A)` embeds in `A`. -/
lemma ext_zero_finite [HasExt.{w'} (DiscMod H)] (A : DiscMod H) (hA : Finite A.obj.V) :
    Finite (Ext.{w'} (trivialZDisc H) A 0) := by
  let e := homTrivialEquivInvariants (G := H) (show DiscreteGMod H from A)
  let f : Ext.{w'} (trivialZDisc H) A 0 ≃ (trivialZDisc H ⟶ A) := Ext.homEquiv₀
  exact Finite.of_injective (fun x => (e (f x)).1)
    (fun a b hab => f.injective (e.injective (Subtype.ext hab)))

/-- **`Ext^n_{DiscMod H}(ℤ, A)` is finite** for a finite discrete group `H`, a discrete
`H`-module `A` with finite underlying group, and every `n`. -/
theorem ext_finite [HasExt.{w'} (DiscMod H)] (n : ℕ) :
    ∀ (A : DiscMod H), Finite A.obj.V → Finite (Ext.{w'} (trivialZDisc H) A n) := by
  induction n with
  | zero => exact ext_zero_finite
  | succ n ih =>
    intro A hA
    have hS := coindSeq_shortExact A
    have := hS.epi_g
    have h₂ : Finite (coindSeq A).X₂.obj.V := coindDisc_finite (H := H) A.obj.V hA
    have h₃ : Finite (coindSeq A).X₃.obj.V :=
      Finite.of_surjective _ (discMod_surjective_of_epi (coindSeq A).g)
    have := ih _ h₃
    refine Finite.of_surjective
      (fun x₃ : Ext.{w'} (trivialZDisc H) (coindSeq A).X₃ n => x₃.comp hS.extClass rfl)
      (fun x => ?_)
    exact Ext.covariant_sequence_exact₁ (trivialZDisc H) hS x
      (ext_coindDisc_eq_zero (H := H) n A.obj.V _) rfl

/-- **`H^q(H, A)` is finite** for a finite discrete group `H`, a discrete `H`-module `A` with
finite underlying group, and every `q : ℤ` (zero for `q < 0`). -/
theorem groupCoh_finite [HasDerivedCategory.{w} AddCommGrpCat.{u}] (A : DiscMod H)
    (hA : Finite A.obj.V) (q : ℤ) : Finite (groupCoh H q A) := by
  rcases lt_or_ge q 0 with hq | hq
  · have := AddCommGrpCat.isZero_iff_subsingleton.1 (groupCoh_isZero_of_neg H A q hq)
    exact Finite.of_subsingleton
  · let := hasExt_discMod H
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, q = (n : ℤ) := ⟨q.toNat, by omega⟩
    have := ext_finite (H := H) n A hA
    exact Finite.of_equiv _ (groupCohExtEquiv H A n).toEquiv

/-- Finite coefficients of `2`-power order give finite cohomology. -/
theorem groupCoh_finite_of_isFinTwo [HasDerivedCategory.{w} AddCommGrpCat.{u}] (A : DiscMod H)
    (hA : IsFinTwo A) (q : ℤ) : Finite (groupCoh H q A) :=
  groupCoh_finite A hA.1 q

end Finite

section Exponent

variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [DiscreteTopology H]
  [Finite H]

/-- **Norm argument.** For the sequence `0 → A → Map(H, A) → C → 0`, `|H|` times any map
`ℤ → C` lifts to `Map(H, A)`. If `c = π(j₀)` is invariant, then
`j₀(h σ) - j₀(h) = h • a_σ` for some `a_σ ∈ A`, and the constant function `∑_g j₀(g)`
differs from `|H| • j₀` by the image of `∑_σ a_σ`. -/
lemma nsmul_card_lift (A : DiscMod H) (φ : trivialZDisc H ⟶ (coindSeq A).X₃) :
    ∃ ψ : trivialZDisc H ⟶ (coindSeq A).X₂, ψ ≫ (coindSeq A).g = Nat.card H • φ := by
  classical
  let := Fintype.ofFinite H
  have hS := coindSeq_shortExact A
  have := hS.epi_g
  let S := coindSeq A
  let e₂ := homTrivialEquivInvariants (G := H) (show DiscreteGMod H from S.X₂)
  let e₃ := homTrivialEquivInvariants (G := H) (show DiscreteGMod H from S.X₃)
  set c := e₃ φ with hc
  obtain ⟨j₀, hj₀⟩ := discMod_surjective_of_epi S.g c.1
  have hd : ∀ σ : H, S.g.hom.hom.hom ((S.X₂.obj.ρ σ).asHom.hom j₀ - j₀) = 0 := fun σ => by
    rw [map_sub, hom_ρ_apply S.g.hom, hj₀, c.2 σ (Subgroup.mem_top σ), sub_self]
  choose a ha using fun σ => discMod_exact_apply hS.exact _ (hd σ)
  have hpt : ∀ σ h : H, j₀.1 (h * σ) - j₀.1 h = (A.obj.ρ h).asHom.hom (a σ) := fun σ h => by
    have := congrFun (congrArg Subtype.val (ha σ)) h
    exact this.symm
  let j : S.X₂.obj.V := coindDiscMk A.obj.V (fun _ => ∑ g, j₀.1 g)
  have hj : j ∈ invariants S.X₂.obj ⊤ := fun _ _ => rfl
  have hjeq : j = Nat.card H • j₀ + S.f.hom.hom.hom (∑ σ, a σ) := by
    apply Subtype.ext
    funext h
    change ∑ g, j₀.1 g = Nat.card H • j₀.1 h + (A.obj.ρ h).asHom.hom (∑ σ, a σ)
    rw [map_sum, Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.sum_const,
      ← Finset.sum_add_distrib,
      ← Fintype.sum_equiv (Equiv.mulLeft h) (fun σ => j₀.1 (h * σ)) _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← hpt σ h]
    abel
  let ψ : trivialZDisc H ⟶ S.X₂ := e₂.symm ⟨j, hj⟩
  refine ⟨ψ, ?_⟩
  have hj1 : ψ.hom.hom.hom (ULift.up 1) = j := congrArg Subtype.val (e₂.apply_symm_apply ⟨j, hj⟩)
  apply e₃.injective
  refine Eq.trans ?_ (map_nsmul e₃ (Nat.card H) φ).symm
  apply Subtype.ext
  change S.g.hom.hom.hom (ψ.hom.hom.hom (ULift.up 1)) = Nat.card H • c.1
  rw [hj1, hjeq, map_add, map_nsmul, hj₀, discMod_comp_apply, add_zero]

omit [DiscreteTopology H] [Finite H] in
lemma ext_nsmul_comp [HasExt.{w'} (DiscMod H)] {X Y Z : DiscMod H} {a b c : ℕ}
    (α : Ext.{w'} X Y a) (β : Ext.{w'} Y Z b) (h : a + b = c) (n : ℕ) :
    (n • α).comp β h = n • α.comp β h := by
  induction n with
  | zero => rw [zero_smul, zero_smul, Ext.zero_comp]
  | succ n ih => rw [succ_nsmul, succ_nsmul, Ext.add_comp, ih]

/-- **`H^q(H, A)` is killed by `|H|` for `q ≥ 1`**, for a finite discrete group `H` and any
discrete `H`-module `A` (in `Ext` form). -/
theorem ext_nsmul_card_eq_zero [HasExt.{w'} (DiscMod H)] (k : ℕ) :
    ∀ (A : DiscMod H) (x : Ext.{w'} (trivialZDisc H) A (k + 1)), Nat.card H • x = 0 := by
  induction k with
  | zero =>
    intro A x
    have hS := coindSeq_shortExact A
    obtain ⟨x₃, hx₃⟩ := Ext.covariant_sequence_exact₁ (trivialZDisc H) hS x
      (ext_coindDisc_eq_zero (H := H) 0 A.obj.V _) (zero_add 1)
    obtain ⟨ψ, hψ⟩ := nsmul_card_lift A (Ext.addEquiv₀ x₃)
    have hφ : Nat.card H • x₃ = (Ext.mk₀ ψ).comp (Ext.mk₀ (coindSeq A).g) (zero_add 0) := by
      rw [Ext.mk₀_comp_mk₀, hψ, ← Ext.addEquiv₀_symm_apply, map_nsmul,
        AddEquiv.symm_apply_apply]
    rw [← hx₃, ← ext_nsmul_comp, hφ, Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass,
      Ext.comp_zero]
  | succ k ih =>
    intro A x
    have hS := coindSeq_shortExact A
    obtain ⟨x₃, hx₃⟩ := Ext.covariant_sequence_exact₁ (trivialZDisc H) hS x
      (ext_coindDisc_eq_zero (H := H) (k + 1) A.obj.V _) (rfl : k + 1 + 1 = k + 2)
    rw [← hx₃, ← ext_nsmul_comp, ih _ x₃, Ext.zero_comp]

/-- **`H^q(H, A)` is killed by `|H|` for `q ≥ 1`** (derived-functor form). -/
theorem groupCoh_nsmul_card_eq_zero [HasDerivedCategory.{w} AddCommGrpCat.{u}] (A : DiscMod H)
    (q : ℤ) (hq : 1 ≤ q) (y : groupCoh H q A) : Nat.card H • y = 0 := by
  let := hasExt_discMod H
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, q = ((k + 1 : ℕ) : ℤ) := ⟨q.toNat - 1, by omega⟩
  obtain ⟨x, rfl⟩ := (groupCohExtEquiv H A (k + 1)).surjective y
  rw [← map_nsmul, ext_nsmul_card_eq_zero k A x, map_zero]

end Exponent

section RealPlace

/-- The Krull topology on `Gal(ℂ/ℝ)` is discrete (`ℂ / ℝ` is finite). -/
theorem complexAut_discreteTopology : DiscreteTopology (ℂ ≃ₐ[ℝ] ℂ) :=
  krullTopology_discreteTopology_of_finiteDimensional ℝ ℂ

/-- `Gal(ℂ/ℝ)` is finite. -/
theorem complexAut_finite : Finite (ℂ ≃ₐ[ℝ] ℂ) := Finite.algEquiv

/-- Every `ℝ`-automorphism of `ℂ` is the identity or complex conjugation. -/
theorem complexAut_eq_one_or_conj (e : ℂ ≃ₐ[ℝ] ℂ) : e = 1 ∨ e = Complex.conjAe := by
  rcases Complex.real_algHom_eq_id_or_conj e.toAlgHom with h | h
  · exact Or.inl (AlgEquiv.ext fun z => congrArg (fun f : ℂ →ₐ[ℝ] ℂ => f z) h)
  · exact Or.inr (AlgEquiv.ext fun z => congrArg (fun f : ℂ →ₐ[ℝ] ℂ => f z) h)

/-- Complex conjugation is not the identity. -/
theorem complexAut_conj_ne_one : (Complex.conjAe : ℂ ≃ₐ[ℝ] ℂ) ≠ 1 := by
  intro h
  have h1 := congrArg (fun e : ℂ ≃ₐ[ℝ] ℂ => (e Complex.I).im) h
  norm_num at h1

/-- **`Gal(ℂ/ℝ)` has order `2`**, generated by complex conjugation. -/
theorem complexAut_card : Nat.card (ℂ ≃ₐ[ℝ] ℂ) = 2 := by
  rw [Nat.card_eq_two_iff]
  refine ⟨1, Complex.conjAe, complexAut_conj_ne_one.symm, ?_⟩
  ext e
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  exact complexAut_eq_one_or_conj e

/-- **Finite cohomology at the real place**: for a discrete `Gal(ℂ/ℝ)`-module `A` with finite
underlying group, `H^q(Gal(ℂ/ℝ), A)` is finite for every `q`. -/
theorem complexAut_groupCoh_finite [HasDerivedCategory.{w} AddCommGrpCat.{0}]
    (A : DiscMod (ℂ ≃ₐ[ℝ] ℂ)) (hA : Finite A.obj.V) (q : ℤ) :
    Finite (groupCoh (ℂ ≃ₐ[ℝ] ℂ) q A) :=
  haveI := complexAut_discreteTopology
  haveI := complexAut_finite
  groupCoh_finite A hA q

/-- `Ext` form at the real place. -/
theorem complexAut_ext_finite [HasExt.{w'} (DiscMod (ℂ ≃ₐ[ℝ] ℂ))]
    (A : DiscMod (ℂ ≃ₐ[ℝ] ℂ)) (hA : Finite A.obj.V) (n : ℕ) :
    Finite (Ext.{w'} (trivialZDisc (ℂ ≃ₐ[ℝ] ℂ)) A n) :=
  haveI := complexAut_discreteTopology
  haveI := complexAut_finite
  ext_finite n A hA

/-- **At the real place, `H^q` is killed by `2` for `q ≥ 1`.** -/
theorem complexAut_groupCoh_two_nsmul_eq_zero [HasDerivedCategory.{w} AddCommGrpCat.{0}]
    (A : DiscMod (ℂ ≃ₐ[ℝ] ℂ)) (q : ℤ) (hq : 1 ≤ q) (y : groupCoh (ℂ ≃ₐ[ℝ] ℂ) q A) :
    2 • y = 0 := by
  have := complexAut_discreteTopology
  have := complexAut_finite
  rw [← complexAut_card]
  exact groupCoh_nsmul_card_eq_zero A q hq y

end RealPlace

end ZInQ.Contrib.GaloisPT
