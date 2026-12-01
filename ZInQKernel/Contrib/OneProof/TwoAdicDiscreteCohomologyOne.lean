module

public import ZInQKernel.Contrib.OneProof.TwoAdicDiscreteCohomology

/-! # Degree one under a two-adic Frobenius hypothesis: torsion and finiteness

Let `G` be a compact topological group with `HasTwoAdicFrobenius N F` and `M` a `2`-primary
discrete `G`-module. Embed `M` into the injective smooth coinduced module `J = Map_sm(G, A)`
(`A` the `2`-primary divisible hull) with cokernel `C`, so that
`H¹(G, M) = coker (J^G → C^G)`. For `c ∈ C^G` choose an `N`-invariant lift `j ∈ J`
(averaging over `N`); then `F j - j` lies in `M`, and two invariants of `C` with the same
value of `F j - j` differ by the image of a `G`-invariant of `J`. Hence `H¹(G, M)` is the image
of a map out of `M`; more precisely it injects into `M^N / (F - 1) M^N`, the inflation of the
pro-cyclic quotient (Serre, *Galois Cohomology*, I.2.6 and I.3.3; Neukirch–Schmidt–Wingberg,
I.6 and I.3).

* `ext_one_twoPrimary`, `groupCoh_one_twoPrimary`: `H¹(G, M)` is `2`-primary (in particular
  torsion), since it is a quotient of the `2`-primary group `C^G`;
* `ext_one_finite`, `groupCoh_one_finite`: `H¹(G, M)` is finite when `M` is finite.
-/

@[expose] public noncomputable section

universe w w' u

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.ProcyclicCohomology

namespace ZInQ.Contrib.TwoAdicCohomology

section Invariants

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {N : Subgroup G}
  {F : G}

omit [IsTopologicalGroup G] in
/-- An element of a discrete module fixed by `N` and by `F` is fixed by `G`. -/
lemma mem_invariants_of_fixed (hq : HasTwoAdicFrobenius N F) (X : DiscMod G) (j : X.obj.V)
    (hjN : ∀ n ∈ N, (X.obj.ρ n).asHom.hom j = j) (hjF : (X.obj.ρ F).asHom.hom j = j) :
    j ∈ invariants X.obj ⊤ := by
  intro σ _
  obtain ⟨V, -, -, hVU, -, -, hcos⟩ := hq.quot (stabSubgroup X.obj j) (X.isOpen_stab j) 0
  obtain ⟨k, hk⟩ := hcos σ
  have hle : N ⊔ V ≤ stabSubgroup X.obj j := sup_le (fun n hn => hjN n hn) hVU
  have hF' : F ∈ stabSubgroup X.obj j := hjF
  have hσ := Subgroup.mul_mem _ (Subgroup.pow_mem _ hF' k) (hle hk)
  rw [mul_inv_cancel_left] at hσ
  exact hσ

end Invariants

section ExtOne

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {N : Subgroup G} {F : G} [HasExt.{w'} (DiscMod G)]

/-- **Presentation of `H¹`.** There are a discrete module `C`, a surjective additive map
`δ : Hom(ℤ, C) → Ext¹(ℤ, M)` from a `2`-primary group, and a function `ψ : Hom(ℤ, C) → M`
such that `ψ a = ψ b` forces `δ a = δ b`. -/
lemma exists_ext_one_presentation (hq : HasTwoAdicFrobenius N F) (M : DiscMod G)
    (hM : IsTwoPrimaryDisc M) :
    ∃ (C : DiscMod G) (ψ : (trivialZDisc G ⟶ C) → M.obj.V)
      (δ : (trivialZDisc G ⟶ C) →+ Ext.{w'} (trivialZDisc G) M 1),
      Function.Surjective δ ∧ (∀ a b, ψ a = ψ b → δ a = δ b) ∧
        ∀ a : trivialZDisc G ⟶ C, ∃ k : ℕ, 2 ^ k • a = 0 := by
  classical
  let A := AddCommGrpCat.of (twoHull M.obj.V)
  let i : M.obj.V ⟶ A := AddCommGrpCat.ofHom (twoHullEmb M.obj.V hM)
  have hmono : Mono (coindEmb M i) := coindEmb_mono M i (twoHullEmb_injective _ hM)
  have hinj : Injective A := AddCommGrpCat.injective_of_divisible _
  let S := ShortComplex.mk _ _ (cokernel.condition (coindEmb M i))
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel S.f) }
  have hepi := hS.epi_g
  have hAt : IsTwoPrimary A := twoHull_isTwoPrimary _
  have hJ : IsTwoPrimaryDisc S.X₂ := coindDisc_isTwoPrimary (G := G) A hAt
  have htwo : IsTwoPrimaryDisc S.X₃ := fun c => by
    obtain ⟨j, rfl⟩ := discMod_surjective_of_epi S.g c
    obtain ⟨l, hl⟩ := hJ j
    exact ⟨l, by rw [← map_nsmul, hl, map_zero]⟩
  let e₂ := homTrivialEquivInvariants (G := G) (show DiscreteGMod G from S.X₂)
  let e₃ := homTrivialEquivInvariants (G := G) (show DiscreteGMod G from S.X₃)
  let δ : (trivialZDisc G ⟶ S.X₃) →+ Ext.{w'} (trivialZDisc G) M 1 :=
    { toFun := fun a => (Ext.mk₀ a).comp hS.extClass (zero_add 1)
      map_zero' := by rw [Ext.mk₀_zero, Ext.zero_comp]
      map_add' := fun a b => by rw [Ext.mk₀_add, Ext.add_comp] }
  have hl : ∀ a : trivialZDisc G ⟶ S.X₃, ∃ j : S.X₂.obj.V,
      S.g.hom.hom.hom j = (e₃ a).1 ∧ ∀ n ∈ N, (S.X₂.obj.ρ n).asHom.hom j = j := fun a =>
    exists_invariant_lift hq hS hM (e₃ a).1 (fun n _ => (e₃ a).2 n (Subgroup.mem_top n))
  choose jl hjl hjN using hl
  have hm : ∀ a : trivialZDisc G ⟶ S.X₃, ∃ y : M.obj.V,
      S.f.hom.hom.hom y = (S.X₂.obj.ρ F).asHom.hom (jl a) - jl a := fun a =>
    discMod_exact_apply hS.exact _ (by
      rw [map_sub, hom_ρ_apply S.g.hom, hjl a, (e₃ a).2 F (Subgroup.mem_top F), sub_self])
  choose ψ hψ using hm
  refine ⟨S.X₃, ψ, δ, fun x => ?_, fun a b hab => ?_, fun a => ?_⟩
  · obtain ⟨x₃, hx₃⟩ := Ext.covariant_sequence_exact₁ (trivialZDisc G) hS x
      (Ext.eq_zero_of_injective _) (zero_add 1)
    refine ⟨Ext.homEquiv₀ x₃, ?_⟩
    change (Ext.mk₀ (Ext.homEquiv₀ x₃)).comp hS.extClass (zero_add 1) = x
    rw [Ext.mk₀_homEquiv₀_apply, hx₃]
  · set j := jl a - jl b with hj
    have hjN' : ∀ n ∈ N, (S.X₂.obj.ρ n).asHom.hom j = j := fun n hn => by
      rw [hj, map_sub, hjN a n hn, hjN b n hn]
    have hjF : (S.X₂.obj.ρ F).asHom.hom j = j := by
      have h1 : (S.X₂.obj.ρ F).asHom.hom j - j =
          S.f.hom.hom.hom (ψ a) - S.f.hom.hom.hom (ψ b) := by
        rw [hψ a, hψ b, hj, map_sub]
        abel
      rw [hab, sub_self] at h1
      exact sub_eq_zero.1 h1
    have hjG := mem_invariants_of_fixed hq S.X₂ j hjN' hjF
    let φ₀ : trivialZDisc G ⟶ S.X₂ := e₂.symm ⟨j, hjG⟩
    have hφ₀ : φ₀.hom.hom.hom (ULift.up 1) = j :=
      congrArg Subtype.val (e₂.apply_symm_apply ⟨j, hjG⟩)
    have hfac : φ₀ ≫ S.g = a - b := by
      apply e₃.injective
      refine Eq.trans ?_ (map_sub e₃ a b).symm
      apply Subtype.ext
      change S.g.hom.hom.hom (φ₀.hom.hom.hom (ULift.up 1)) = (e₃ a).1 - (e₃ b).1
      rw [hφ₀, hj, map_sub, hjl a, hjl b]
    have hδ : δ (a - b) = 0 := by
      change (Ext.mk₀ (a - b)).comp hS.extClass (zero_add 1) = 0
      rw [← hfac, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass,
        Ext.comp_zero]
    rw [map_sub] at hδ
    exact sub_eq_zero.1 hδ
  · obtain ⟨k, hk⟩ := htwo (e₃ a).1
    refine ⟨k, e₃.injective ?_⟩
    refine (map_nsmul e₃ (2 ^ k) a).trans (Eq.trans ?_ (map_zero e₃).symm)
    exact Subtype.ext hk

/-- **`H¹(G, M)` is `2`-primary** for `M` `2`-primary (in particular it is torsion). -/
theorem ext_one_twoPrimary (hq : HasTwoAdicFrobenius N F) (M : DiscMod G)
    (hM : IsTwoPrimaryDisc M) (x : Ext.{w'} (trivialZDisc G) M 1) : ∃ k : ℕ, 2 ^ k • x = 0 := by
  obtain ⟨C, ψ, δ, hsurj, -, htors⟩ := exists_ext_one_presentation hq M hM
  obtain ⟨a, rfl⟩ := hsurj x
  obtain ⟨k, hk⟩ := htors a
  exact ⟨k, by rw [← map_nsmul, hk, map_zero]⟩

/-- **`H¹(G, M)` is finite** for `M` finite and `2`-primary. -/
theorem ext_one_finite (hq : HasTwoAdicFrobenius N F) (M : DiscMod G) (hM : IsTwoPrimaryDisc M)
    [Finite M.obj.V] : Finite (Ext.{w'} (trivialZDisc G) M 1) := by
  classical
  obtain ⟨C, ψ, δ, hsurj, hψ, -⟩ := exists_ext_one_presentation hq M hM
  let h : M.obj.V → Ext.{w'} (trivialZDisc G) M 1 := fun m =>
    if hm : ∃ a, ψ a = m then δ hm.choose else 0
  refine Finite.of_surjective h fun x => ?_
  obtain ⟨a, rfl⟩ := hsurj x
  have hm : ∃ a', ψ a' = ψ a := ⟨a, rfl⟩
  refine ⟨ψ a, ?_⟩
  simp only [h, hm, ↓reduceDIte]
  exact hψ _ _ hm.choose_spec

end ExtOne

section GroupCoh

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {N : Subgroup G} {F : G} [HasDerivedCategory.{w} AddCommGrpCat.{u}]

/-- **`H¹(G, M)` is `2`-primary** for `M` `2`-primary, in the convention
`groupCoh G 1 M = H¹(RΓ(G, M[0]))`. -/
theorem groupCoh_one_twoPrimary (hq : HasTwoAdicFrobenius N F) (M : DiscMod G)
    (hM : IsTwoPrimaryDisc M) (x : groupCoh G 1 M) : ∃ k : ℕ, 2 ^ k • x = 0 := by
  let hext := hasExt_discMod G
  let e := groupCohExtEquiv G M 1
  obtain ⟨y, rfl⟩ := e.surjective x
  obtain ⟨k, hk⟩ := ext_one_twoPrimary hq M hM y
  exact ⟨k, by rw [← map_nsmul, hk, map_zero]⟩

/-- **`H¹(G, M)` is finite** for `M` finite and `2`-primary. -/
theorem groupCoh_one_finite (hq : HasTwoAdicFrobenius N F) (M : DiscMod G)
    (hM : IsTwoPrimaryDisc M) [Finite M.obj.V] : Finite (groupCoh G 1 M) := by
  let hext := hasExt_discMod G
  have hfin := ext_one_finite hq M hM
  exact Finite.of_equiv _ (groupCohExtEquiv G M 1).toEquiv

end GroupCoh

end ZInQ.Contrib.TwoAdicCohomology
