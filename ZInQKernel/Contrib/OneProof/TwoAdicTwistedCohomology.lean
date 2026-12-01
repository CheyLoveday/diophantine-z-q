import ZInQKernel.Contrib.OneProof.TwoAdicInertiaCohomology

universe w w' u

/-! # Cohomology of a sign-twisted `2`-primary module under a two-adic Frobenius

Let `G` be a topological group with `HasTwoAdicFrobenius N F` and let `M` be a `2`-primary
discrete `G`-module on which every element of `N` acts trivially and `F` acts by `-1`.

* `ext_one_two_nsmul_eq_zero`: every element of `Ext¹(ℤ, M)` is killed by `2`;
* `groupCoh_one_two_nsmul_eq_zero`, `groupCoh_one_two_nsmul_id`: the same for
  `H¹(G, M) = groupCoh G 1 M` (via `groupCohExtEquiv`);
* `groupCoh_zero_two_nsmul_id`: `H⁰(G, M)` is killed by `2` (an invariant is `F`-fixed, so
  `m = -m`; via `groupCohZeroIso`).

The proof of the `Ext¹` statement follows `ext_one_eq_zero`: for
`0 → M → J → C → 0` with `J` injective, an invariant `c ∈ C^G` lifts to `j₁ ∈ J^N`, and
`F j₁ - j₁ = f(c₁)` with `c₁ ∈ M`. Then `j := 2 j₁ + f(c₁)` is `F`-fixed (as `F c₁ = -c₁`)
and `N`-fixed (as `N` is trivial on `M`), hence `G`-fixed, and it lifts `2 c`.

Instances for the inertia group of a strictly henselian discretely valued field
(`InertiaValuationData`, residue characteristic `≠ 2`), with `α = kummerRoot … 1` a square root
of the uniformizer:

* `hasTwoAdicFrobenius_of_neg_root`: for every `F` with `F α = -α`, the pair
  `(kummerN, F)` satisfies the two-adic Frobenius hypothesis (proof copied from
  `exists_kummerFrobenius`, where `F` is hidden behind an existential);
* `HasTwoAdicFrobenius.map_continuousMulEquiv`: transport along an isomorphism of
  topological groups;
* `galois_groupCoh_one_two_nsmul_id`, `galois_groupCoh_zero_two_nsmul_id`: the quadratic
  character case for `Gal(Ω/K)`.
-/


open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.ProcyclicCohomology

noncomputable section

namespace ZInQ.Contrib.TwoAdicCohomology

section Twisted

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {N : Subgroup G}
  {F : G}

/-- In `0 → C → J → C' → 0` with `C` `2`-primary, `N` acting trivially on `C` and `F` by `-1`,
twice every map `ℤ → C'` lifts to `J`. -/
lemma lift_two_of_signTwisted (hq : HasTwoAdicFrobenius N F) {S : ShortComplex (DiscMod G)}
    (hS : S.ShortExact) (hC : IsTwoPrimaryDisc S.X₁)
    (hCN : ∀ n ∈ N, ∀ m : S.X₁.obj.V, (S.X₁.obj.ρ n).asHom.hom m = m)
    (hCF : ∀ m : S.X₁.obj.V, (S.X₁.obj.ρ F).asHom.hom m = -m)
    (φ : trivialZDisc G ⟶ S.X₃) : ∃ ψ : trivialZDisc G ⟶ S.X₂, ψ ≫ S.g = φ + φ := by
  set c' := homTrivialEquivInvariants (G := G) S.X₃ φ with hc'
  obtain ⟨j₁, hj₁, hj₁N⟩ := exists_invariant_lift hq hS hC c'.1
    (fun n _ => c'.2 n (Subgroup.mem_top n))
  have hd : S.g.hom.hom.hom ((S.X₂.obj.ρ F).asHom.hom j₁ - j₁) = 0 := by
    rw [map_sub, hom_ρ_apply S.g.hom, hj₁, c'.2 F (Subgroup.mem_top F), sub_self]
  obtain ⟨c, hc⟩ := discMod_exact_apply hS.exact _ hd
  have hFj : (S.X₂.obj.ρ F).asHom.hom j₁ = j₁ + S.f.hom.hom.hom c := by
    rw [hc]
    abel
  set j := j₁ + j₁ + S.f.hom.hom.hom c with hj
  have hjF : (S.X₂.obj.ρ F).asHom.hom j = j := by
    rw [hj, map_add, map_add, ← hom_ρ_apply S.f.hom, hCF, map_neg, hFj]
    abel
  have hjN : ∀ n ∈ N, (S.X₂.obj.ρ n).asHom.hom j = j := by
    intro n hn
    rw [hj, map_add, map_add, ← hom_ρ_apply S.f.hom, hCN n hn, hj₁N n hn]
  have hjG : j ∈ invariants S.X₂.obj ⊤ := by
    intro σ _
    obtain ⟨V, -, -, hVU, -, -, hcos⟩ :=
      hq.quot (stabSubgroup S.X₂.obj j) (S.X₂.isOpen_stab j) 0
    obtain ⟨k, hk⟩ := hcos σ
    have hle : N ⊔ V ≤ stabSubgroup S.X₂.obj j := sup_le (fun n hn => hjN n hn) hVU
    have hF' : F ∈ stabSubgroup S.X₂.obj j := hjF
    have := Subgroup.mul_mem _ (Subgroup.pow_mem _ hF' k) (hle hk)
    rw [mul_inv_cancel_left] at this
    exact this
  let e₂ := homTrivialEquivInvariants (G := G) (show DiscreteGMod G from S.X₂)
  let e₃ := homTrivialEquivInvariants (G := G) (show DiscreteGMod G from S.X₃)
  let ψ : trivialZDisc G ⟶ S.X₂ := e₂.symm ⟨j, hjG⟩
  refine ⟨ψ, ?_⟩
  have hj1 : ψ.hom.hom.hom (ULift.up 1) = j := congrArg Subtype.val (e₂.apply_symm_apply ⟨j, hjG⟩)
  have key : (e₃ (ψ ≫ S.g)).1 = (e₃ (φ + φ)).1 := by
    change S.g.hom.hom.hom (ψ.hom.hom.hom (ULift.up 1)) = c'.1 + c'.1
    rw [hj1, hj, map_add, map_add, hj₁, discMod_comp_apply, add_zero]
  exact e₃.injective (Subtype.ext key)

variable [HasExt.{w'} (DiscMod G)]

/-- **`Ext¹(ℤ, M)` is killed by `2`** for `M` `2`-primary, `N` trivial on `M`, `F` acting
by `-1`. -/
lemma ext_one_two_nsmul_eq_zero (hq : HasTwoAdicFrobenius N F) (C : DiscMod G)
    (hC : IsTwoPrimaryDisc C) (hCN : ∀ n ∈ N, ∀ m : C.obj.V, (C.obj.ρ n).asHom.hom m = m)
    (hCF : ∀ m : C.obj.V, (C.obj.ρ F).asHom.hom m = -m)
    (x : Ext.{w'} (trivialZDisc G) C 1) : 2 • x = 0 := by
  let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι C))
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel S.f) }
  obtain ⟨x₃, hx₃⟩ := Ext.covariant_sequence_exact₁ (trivialZDisc G) hS x
    (Ext.eq_zero_of_injective _) (zero_add 1)
  obtain ⟨ψ, hψ⟩ := lift_two_of_signTwisted hq hS hC hCN hCF (Ext.homEquiv₀ x₃)
  have hφ : x₃ = Ext.mk₀ (Ext.homEquiv₀ x₃) := (Ext.mk₀_homEquiv₀_apply x₃).symm
  rw [two_nsmul, ← hx₃, ← Ext.add_comp, hφ, ← Ext.mk₀_add, ← hψ, ← Ext.mk₀_comp_mk₀,
    Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero]

end Twisted

section Helpers

/-- An abelian group all of whose elements are killed by `n` has `n • 𝟙 = 0`. -/
lemma addCommGrp_nsmul_id_eq_zero (X : AddCommGrpCat.{u}) (n : ℕ) (h : ∀ x : X, n • x = 0) :
    n • 𝟙 X = 0 := by
  ext x
  exact h x

/-- `n • 𝟙 X = 0` transports along isomorphisms in a preadditive category. -/
lemma nsmul_id_eq_zero_of_iso {C : Type*} [Category C] [Preadditive C] {X Y : C} (e : X ≅ Y)
    (n : ℕ) (h : n • 𝟙 Y = 0) : n • 𝟙 X = 0 := by
  have h1 : 𝟙 X = e.hom ≫ 𝟙 Y ≫ e.inv := by simp
  rw [h1, ← Preadditive.comp_nsmul, ← Preadditive.nsmul_comp, h, zero_comp, comp_zero]

end Helpers

section GroupCoh

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {N : Subgroup G}
  {F : G} [HasDerivedCategory.{w} AddCommGrpCat.{u}]

/-- **`H¹(G, M)` is killed by `2`** (elementwise). -/
theorem groupCoh_one_two_nsmul_eq_zero (hq : HasTwoAdicFrobenius N F) (M : DiscMod G)
    (hM : IsTwoPrimaryDisc M) (hMN : ∀ n ∈ N, ∀ m : M.obj.V, (M.obj.ρ n).asHom.hom m = m)
    (hMF : ∀ m : M.obj.V, (M.obj.ρ F).asHom.hom m = -m) (y : groupCoh G 1 M) : 2 • y = 0 := by
  have _hext : HasExt.{u} (DiscMod G) := hasExt_discMod G
  obtain ⟨x, rfl⟩ := (groupCohExtEquiv G M 1).surjective y
  rw [← map_nsmul, ext_one_two_nsmul_eq_zero hq M hM hMN hMF x, map_zero]

/-- **`2 • 𝟙 H¹(G, M) = 0`.** -/
theorem groupCoh_one_two_nsmul_id (hq : HasTwoAdicFrobenius N F) (M : DiscMod G)
    (hM : IsTwoPrimaryDisc M) (hMN : ∀ n ∈ N, ∀ m : M.obj.V, (M.obj.ρ n).asHom.hom m = m)
    (hMF : ∀ m : M.obj.V, (M.obj.ρ F).asHom.hom m = -m) : 2 • 𝟙 (groupCoh G 1 M) = 0 :=
  addCommGrp_nsmul_id_eq_zero _ 2 (groupCoh_one_two_nsmul_eq_zero hq M hM hMN hMF)

/-- **`2 • 𝟙 H⁰(G, M) = 0`** as soon as some element `F` acts by `-1`. -/
theorem groupCoh_zero_two_nsmul_id (M : DiscMod G) (F : G)
    (hMF : ∀ m : M.obj.V, (M.obj.ρ F).asHom.hom m = -m) : 2 • 𝟙 (groupCoh G 0 M) = 0 := by
  refine nsmul_id_eq_zero_of_iso (groupCohZeroIso G M) 2 (addCommGrp_nsmul_id_eq_zero _ 2 ?_)
  intro x
  apply Subtype.ext
  have hx : (M.obj.ρ F).asHom.hom x.1 = x.1 := x.2 F (Subgroup.mem_top F)
  rw [hMF] at hx
  change 2 • x.1 = 0
  rw [two_nsmul]
  nth_rewrite 1 [← hx]
  exact neg_add_cancel x.1

/-- **`H⁰(G, M)` is killed by `2`** (elementwise). -/
theorem groupCoh_zero_two_nsmul_eq_zero (M : DiscMod G) (F : G)
    (hMF : ∀ m : M.obj.V, (M.obj.ρ F).asHom.hom m = -m) (y : groupCoh G 0 M) : 2 • y = 0 := by
  have h := groupCoh_zero_two_nsmul_id M F hMF
  have h2 := congrArg (fun f => f.hom y) h
  simpa using h2

end GroupCoh

section Transport

/-- **Transport of the two-adic Frobenius hypothesis** along an isomorphism of topological
groups. -/
theorem HasTwoAdicFrobenius.map_continuousMulEquiv {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (e : G ≃ₜ* H) {N : Subgroup G} {F : G}
    (hq : HasTwoAdicFrobenius N F) :
    HasTwoAdicFrobenius (N.map e.toMulEquiv.toMonoidHom) (e F) := by
  have hsurj : Function.Surjective e.toMulEquiv.toMonoidHom := e.surjective
  have hinj : Function.Injective e.toMulEquiv.toMonoidHom := e.injective
  have hopen : ∀ U : Subgroup H, IsOpen (U : Set H) →
      IsOpen ((U.comap e.toMulEquiv.toMonoidHom : Subgroup G) : Set G) := fun U hU =>
    hU.preimage e.continuous
  refine ⟨hq.normal.map _ hsurj, fun U hU => ?_, fun U hU k => ?_⟩
  · have h := hq.odd_index _ (hopen U hU)
    let φ : N →* N.map e.toMulEquiv.toMonoidHom :=
      (N.equivMapOfInjective _ hinj).toMonoidHom
    have hφ : Function.Surjective φ := (N.equivMapOfInjective _ hinj).surjective
    have hcomap : (U.subgroupOf (N.map e.toMulEquiv.toMonoidHom)).comap φ =
        (U.comap e.toMulEquiv.toMonoidHom).subgroupOf N := by
      ext x
      rfl
    rw [← Subgroup.index_comap_of_surjective _ hφ, hcomap]
    exact h
  · obtain ⟨V, hVn, hVo, hVU, ⟨M, hM⟩, hdiv, hcos⟩ := hq.quot _ (hopen U hU) k
    have hmap : ∀ g : G, e g ∈ N.map e.toMulEquiv.toMonoidHom ⊔ V.map e.toMulEquiv.toMonoidHom ↔
        g ∈ N ⊔ V := fun g => by
      rw [← Subgroup.map_sup]
      exact Subgroup.mem_map_iff_mem hinj
    refine ⟨V.map e.toMulEquiv.toMonoidHom, hVn.map _ hsurj, ?_, ?_, ⟨M, ?_⟩, fun j hj => ?_,
      fun σ => ?_⟩
    · rw [Subgroup.coe_map]
      exact e.toHomeomorph.isOpenMap _ hVo
    · rintro _ ⟨g, hg, rfl⟩
      exact hVU hg
    · rw [← map_pow]
      exact (hmap _).2 hM
    · rw [← map_pow] at hj
      exact hdiv j ((hmap _).1 hj)
    · obtain ⟨j, hj⟩ := hcos (e.symm σ)
      refine ⟨j, ?_⟩
      have h1 : (e F ^ j)⁻¹ * σ = e ((F ^ j)⁻¹ * e.symm σ) := by
        rw [map_mul, map_inv, map_pow, e.apply_symm_apply]
      rw [h1]
      exact (hmap _).2 hj

end Transport

end ZInQ.Contrib.TwoAdicCohomology

namespace ZInQ.Contrib.TwoAdicInertia

open ZInQ.Contrib.TwoAdicCohomology

attribute [local instance] IsSepClosure.sep_closed

variable {K : Type u} {Ω : Type u} [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  {O : ValuationSubring Ω} {ϖ : K}

/-- **The two-adic Frobenius hypothesis for a given `F` negating `√ϖ`.** The proof body is
that of `exists_kummerFrobenius` (where `F` is produced by `Frobenius.exists_neg_root` and
hidden behind an existential). -/
theorem hasTwoAdicFrobenius_of_neg_root (h : InertiaValuationData K Ω O ϖ) (F : Ω ≃ₐ[K] Ω)
    (hF : F (kummerRoot K Ω ϖ h.two_ne_zero 1) = -kummerRoot K Ω ϖ h.two_ne_zero 1) :
    HasTwoAdicFrobenius (kummerN K Ω ϖ h.two_ne_zero) F := by
  refine ⟨kummerN_normal h, fun U hU => kummerN_odd_index h U hU, fun U hU k => ?_⟩
  -- from here on: the proof of `exists_kummerFrobenius`
  obtain ⟨V₀, hV₀⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one
    ⟨Subgroup.isClosed_of_isOpen U hU, hU⟩ U.one_mem
  have hVopen : IsOpen ((V₀.toSubgroup ⊓ kummerStab K Ω ϖ h.two_ne_zero k :
      Subgroup (Ω ≃ₐ[K] Ω)) : Set (Ω ≃ₐ[K] Ω)) := by
    rw [Subgroup.coe_inf]
    exact V₀.isOpen'.inter (Frobenius.stab_isOpen h.two_ne_zero k)
  have hW : IsOpen ((kummerN K Ω ϖ h.two_ne_zero ⊔
      (V₀.toSubgroup ⊓ kummerStab K Ω ϖ h.two_ne_zero k) : Subgroup (Ω ≃ₐ[K] Ω)) :
        Set (Ω ≃ₐ[K] Ω)) :=
    Subgroup.isOpen_mono le_sup_right hVopen
  obtain ⟨K₀, hK₀⟩ := Frobenius.exists_stab_le h.two_ne_zero _ hW le_sup_left
  have hK₁ := (Frobenius.stab_antitone h.two_ne_zero (Nat.le_succ K₀)).trans hK₀
  have hNV : kummerN K Ω ϖ h.two_ne_zero ⊔
      (V₀.toSubgroup ⊓ kummerStab K Ω ϖ h.two_ne_zero k) ≤
        kummerStab K Ω ϖ h.two_ne_zero k :=
    sup_le (fun x hx => (mem_kummerN_iff ϖ h.two_ne_zero x).1 hx k) inf_le_right
  have _hV₀n : V₀.toSubgroup.Normal := V₀.isNormal'
  have _hSn : (kummerStab K Ω ϖ h.two_ne_zero k).Normal := Frobenius.stab_normal h k
  refine ⟨V₀.toSubgroup ⊓ kummerStab K Ω ϖ h.two_ne_zero k, Subgroup.normal_inf_normal _ _,
    hVopen, fun x hx => hV₀ hx.1,
    ⟨K₀ + 1, hK₁ ((Frobenius.frob_pow_mem_iff h F hF K₀ _).2 dvd_rfl)⟩,
    fun j hj => ?_, fun σ => ?_⟩
  · have hj' := hNV hj
    cases k with
    | zero => rw [pow_zero]; exact one_dvd j
    | succ k => exact (Frobenius.frob_pow_mem_iff h F hF k j).1 hj'
  · obtain ⟨j, hj⟩ := Frobenius.frob_exists_pow h F hF K₀ σ
    exact ⟨j, hK₁ hj⟩

/-- An element negating `√ϖ` does not fix it. -/
theorem neg_root_ne (h : InertiaValuationData K Ω O ϖ) :
    -kummerRoot K Ω ϖ h.two_ne_zero 1 ≠ kummerRoot K Ω ϖ h.two_ne_zero 1 := by
  intro he
  have h2a : (2 : Ω) * kummerRoot K Ω ϖ h.two_ne_zero 1 = 0 := by
    linear_combination -he
  rcases mul_eq_zero.1 h2a with h0 | h0
  · exact h.two_ne_zero h0
  · exact Frobenius.root_ne_zero h.ne_zero h.two_ne_zero 1 h0

/-- Elements of `kummerN` fix `√ϖ`. -/
theorem kummerN_fix_root (h : InertiaValuationData K Ω O ϖ) (σ : Ω ≃ₐ[K] Ω)
    (hσ : σ ∈ kummerN K Ω ϖ h.two_ne_zero) :
    σ (kummerRoot K Ω ϖ h.two_ne_zero 1) = kummerRoot K Ω ϖ h.two_ne_zero 1 :=
  (mem_kummerStab_iff ϖ h.two_ne_zero 1 σ).1 ((mem_kummerN_iff ϖ h.two_ne_zero σ).1 hσ 1)

variable [HasDerivedCategory.{w} AddCommGrpCat.{u}]

/-- **The quadratic-character case for `Gal(Ω/K)`, degree `1`.** If `M` is `2`-primary and
`σ` acts by `+1` when it fixes `√ϖ` and by `-1` otherwise, then `2 • 𝟙 H¹(Gal(Ω/K), M) = 0`. -/
theorem galois_groupCoh_one_two_nsmul_id (h : InertiaValuationData K Ω O ϖ)
    (M : DiscMod (Ω ≃ₐ[K] Ω)) (hM : IsTwoPrimaryDisc M)
    (hfix : ∀ σ : Ω ≃ₐ[K] Ω, σ (kummerRoot K Ω ϖ h.two_ne_zero 1) =
      kummerRoot K Ω ϖ h.two_ne_zero 1 → ∀ m : M.obj.V, (M.obj.ρ σ).asHom.hom m = m)
    (hneg : ∀ σ : Ω ≃ₐ[K] Ω, σ (kummerRoot K Ω ϖ h.two_ne_zero 1) ≠
      kummerRoot K Ω ϖ h.two_ne_zero 1 → ∀ m : M.obj.V, (M.obj.ρ σ).asHom.hom m = -m) :
    2 • 𝟙 (groupCoh (Ω ≃ₐ[K] Ω) 1 M) = 0 := by
  obtain ⟨F, hF⟩ := Frobenius.exists_neg_root h
  exact groupCoh_one_two_nsmul_id (hasTwoAdicFrobenius_of_neg_root h F hF) M hM
    (fun n hn => hfix n (kummerN_fix_root h n hn))
    (hneg F (by rw [hF]; exact neg_root_ne h))

/-- **The quadratic-character case for `Gal(Ω/K)`, degree `0`.** -/
theorem galois_groupCoh_zero_two_nsmul_id (h : InertiaValuationData K Ω O ϖ)
    (M : DiscMod (Ω ≃ₐ[K] Ω))
    (hneg : ∀ σ : Ω ≃ₐ[K] Ω, σ (kummerRoot K Ω ϖ h.two_ne_zero 1) ≠
      kummerRoot K Ω ϖ h.two_ne_zero 1 → ∀ m : M.obj.V, (M.obj.ρ σ).asHom.hom m = -m) :
    2 • 𝟙 (groupCoh (Ω ≃ₐ[K] Ω) 0 M) = 0 := by
  obtain ⟨F, hF⟩ := Frobenius.exists_neg_root h
  exact groupCoh_zero_two_nsmul_id M F (hneg F (by rw [hF]; exact neg_root_ne h))

end ZInQ.Contrib.TwoAdicInertia
