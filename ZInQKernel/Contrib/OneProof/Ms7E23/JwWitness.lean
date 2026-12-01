import ZInQKernel.Contrib.OneProof.Ms7E23.Nsw752

/-!
# The witness for the print row `JannsenWingbergThm2`

Machine check of the witness argument of Neukirch–Schmidt–Wingberg, *Cohomology of Number
Fields*, 2nd ed., Ch. VII §5, for the existential row `JannsenWingbergThm2`: `X = G_K`,
`P = V_K`, `σ, τ` the images of the tame generators under a continuous section of
`G_K → G_K ⧸ V_K`, and the identity isomorphism.

* `jwShape_of_complement` (group theory): in a profinite group `G`, if `V` is closed and normal,
  `H` is a closed complement of `V` (`V ⊓ H = ⊥`, `V ⊔ H = ⊤`; the image of a continuous
  section), and `G ⧸ V ≅ ⟨σ, τ | σ τ σ⁻¹ = τ ^ q⟩` via `a, b` (`IsTameQuotient`), then the
  `H`-components `σ, τ` of `a, b` satisfy the relation EXACTLY, `closure ⟨σ, τ⟩` is a complement
  of `V`, and `G ⧸ V ≅ ⟨σ, τ | σ τ σ⁻¹ = τ ^ q⟩` via `σ, τ`.
* The final `example`: the cross-check leaf `TameStructureNSW752` (NSW (7.5.1)–(7.5.2), from which
  the presentation (7.5.3) is proved, `tameQuotientNSW_of_752`) together with the splitting,
  taken as an explicit hypothesis (every closed normal pro-`p` subgroup `V` of `G_K` with
  `G_K ⧸ V ≅ ⟨σ, τ | σ τ σ⁻¹ = τ ^ q⟩` has a closed complement: the splitting paragraph of the
  proof of (7.5.13), p. 418, via (3.5.6) (iv) ⇒ (ii)), implies `JannsenWingbergThm2`. It adds no
  declaration.
-/

namespace ZInQ.Contrib.OneProof.Ms7E23

open TauCeti ValuativeRel
open scoped Pointwise

/-- The components in a closed complement `H` of `V` of a pair presenting `G ⧸ V` as the tame
group satisfy the tame relation exactly and generate a complement of `V`. -/
theorem jwShape_of_complement {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] {q : ℕ} {V H : Subgroup G} [hVn : V.Normal]
    (hVc : IsClosed (V : Set G)) (hHc : IsClosed (H : Set G)) (hVH : V ⊓ H = ⊥)
    (hVH' : V ⊔ H = ⊤) {a b : G} (hT : IsTameQuotient V q a b) :
    ∃ σ τ : G, σ ∈ H ∧ τ ∈ H ∧ σ * τ * σ⁻¹ = τ ^ q ∧
      V ⊓ (Subgroup.closure {σ, τ}).topologicalClosure = ⊥ ∧
      V ⊔ (Subgroup.closure {σ, τ}).topologicalClosure = ⊤ ∧
      IsTameQuotient V q σ τ := by
  have haVH : a ∈ V ⊔ H := by rw [hVH']; exact Subgroup.mem_top _
  have hbVH : b ∈ V ⊔ H := by rw [hVH']; exact Subgroup.mem_top _
  obtain ⟨y₁, hy₁, σ, hσ, h₁⟩ := Subgroup.mem_sup_of_normal_left.mp haVH
  obtain ⟨y₂, hy₂, τ, hτ, h₂⟩ := Subgroup.mem_sup_of_normal_left.mp hbVH
  have hmkσ : (QuotientGroup.mk σ : G ⧸ V) = QuotientGroup.mk a := by
    rw [← h₁, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff y₁).2 hy₁, one_mul]
  have hmkτ : (QuotientGroup.mk τ : G ⧸ V) = QuotientGroup.mk b := by
    rw [← h₂, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff y₂).2 hy₂, one_mul]
  -- the exact relation
  have hrel : σ * τ * σ⁻¹ = τ ^ q := by
    have hzH : σ * τ * σ⁻¹ * (τ ^ q)⁻¹ ∈ H :=
      H.mul_mem (H.mul_mem (H.mul_mem hσ hτ) (H.inv_mem hσ)) (H.inv_mem (H.pow_mem hτ q))
    have hzV : σ * τ * σ⁻¹ * (τ ^ q)⁻¹ ∈ V := by
      rw [← QuotientGroup.eq_one_iff]
      have h0 : (QuotientGroup.mk (a * b * a⁻¹ * (b ^ q)⁻¹) : G ⧸ V) = 1 :=
        (QuotientGroup.eq_one_iff _).2 hT.rel
      simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_pow] at h0 ⊢
      rw [hmkσ, hmkτ]
      exact h0
    have hz : σ * τ * σ⁻¹ * (τ ^ q)⁻¹ ∈ V ⊓ H := ⟨hzV, hzH⟩
    rw [hVH, Subgroup.mem_bot] at hz
    exact mul_inv_eq_one.mp hz
  set C := (Subgroup.closure {σ, τ}).topologicalClosure with hC
  have hCH : C ≤ H := by
    refine Subgroup.topologicalClosure_minimal _ ?_ hHc
    rw [Subgroup.closure_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hσ
    · exact hτ
  have hab : Subgroup.closure {a, b} ⊔ V ≤ Subgroup.closure {σ, τ} ⊔ V := by
    refine sup_le ?_ le_sup_right
    rw [Subgroup.closure_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · rw [← h₁]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_right hy₁)
        (Subgroup.mem_sup_left (Subgroup.subset_closure (by simp)))
    · rw [← h₂]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_right hy₂)
        (Subgroup.mem_sup_left (Subgroup.subset_closure (by simp)))
  have hdense : (Subgroup.closure {σ, τ} ⊔ V).topologicalClosure = ⊤ := by
    have := Subgroup.topologicalClosure_mono hab
    rw [hT.dense] at this
    exact top_le_iff.mp this
  refine ⟨σ, τ, hσ, hτ, hrel, ?_, ?_, ?_⟩
  · exact le_bot_iff.mp (hVH ▸ inf_le_inf_left V hCH)
  · have hVC : ((V ⊔ C : Subgroup G) : Set G) = (V : Set G) * (C : Set G) :=
      Subgroup.normal_mul V C
    have hcl : IsClosed ((V ⊔ C : Subgroup G) : Set G) := by
      rw [hVC]
      exact (hVc.isCompact.mul (Subgroup.isClosed_topologicalClosure _).isCompact).isClosed
    have hle : Subgroup.closure {σ, τ} ⊔ V ≤ V ⊔ C :=
      sup_le ((Subgroup.le_topologicalClosure _).trans le_sup_right) le_sup_left
    have := Subgroup.topologicalClosure_minimal _ hle hcl
    rw [hdense] at this
    exact top_le_iff.mp this
  · refine ⟨by rw [hrel, mul_inv_cancel]; exact V.one_mem, hdense, ?_⟩
    intro F _ _ A B hAB
    obtain ⟨ρ, hρo, hVρ, hρa, hρb⟩ := hT.lift F A B hAB
    refine ⟨ρ, hρo, hVρ, ?_, ?_⟩
    · have : σ = y₁⁻¹ * a := by rw [← h₁]; group
      rw [this, map_mul, map_inv, (MonoidHom.mem_ker).1 (hVρ hy₁), inv_one, one_mul, hρa]
    · have : τ = y₂⁻¹ * b := by rw [← h₂]; group
      rw [this, map_mul, map_inv, (MonoidHom.mem_ker).1 (hVρ hy₂), inv_one, one_mul, hρb]

/-- The witness of NSW Ch. VII §5 for the row `JannsenWingbergThm2`, machine-checked: from the
leaf `TameStructureNSW752` and the splitting (proof of (7.5.13), p. 418, via (3.5.6)) as an
explicit hypothesis, with `X = G_K`, `P = V_K` and the identity isomorphism. -/
example (hT : TameStructureNSW752)
    (hsplit : ∀ (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
      [IsNonarchimedeanLocalField K] [CharZero K] (V : Subgroup (Field.absoluteGaloisGroup K)),
      V.Normal → IsClosed (V : Set (Field.absoluteGaloisGroup K)) → IsProP (ringChar 𝓀[K]) V →
      (∃ a b : Field.absoluteGaloisGroup K, IsTameQuotient V (Nat.card 𝓀[K]) a b) →
      ∃ H : Subgroup (Field.absoluteGaloisGroup K),
        IsClosed (H : Set (Field.absoluteGaloisGroup K)) ∧ V ⊓ H = ⊥ ∧ V ⊔ H = ⊤) :
    JannsenWingbergThm2 := by
  intro K _ _ _ _ _ _
  obtain ⟨V, f₀, i₀, hVn, hVc, hVp, -, -, -, -, hTV⟩ := tameQuotientNSW_of_752 hT K
  obtain ⟨H, hHc, hVH, hVH'⟩ := hsplit K V hVn hVc hVp ⟨f₀, i₀, hTV⟩
  obtain ⟨σ, τ, -, -, hrel, hinf, hsup, hTq⟩ := jwShape_of_complement hVc hHc hVH hVH' hTV
  exact ⟨ProfiniteGrp.of (Field.absoluteGaloisGroup K), V, σ, τ, hVn, hVc, hVp, hrel, hinf, hsup,
    hTq, ⟨ContinuousMulEquiv.refl _⟩⟩

end ZInQ.Contrib.OneProof.Ms7E23
