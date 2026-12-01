import ZInQKernel.Contrib.OneProof.Ms7E23.TameRigid

/-!
# The bridge from an abstract semidirect decomposition to exact tame generators

Abstract form of steps (ii) and (iii) of the bridge, for a profinite group `G` (later the
absolute Galois group of a `p`-adic field) with:

* tame-structure data: a closed normal pro-`p` subgroup `V` contained in a closed subgroup `I`
  (later: the wild inertia inside the inertia subgroup), elements `f₀` (satisfying a predicate
  `Fr` stable under multiplication by `I`; later: being an arithmetic Frobenius lift) and
  `i₀ ∈ I` with `I ≤ closure(⟨i₀⟩ V)`, and `G ⧸ V ≅ 𝒢` via `σ ↦ f₀ V`, `τ ↦ i₀ V`;
* decomposition data: a closed normal pro-`p` subgroup `N` with a complement `H`
  (`N ⊓ H = ⊥`, `N ⊔ H = ⊤`) and `G ⧸ N ≅ 𝒢` via some pair `s, t`.

Conclusions:

* (ii) `N = V`: both are the largest closed normal pro-`p` subgroup, by
  `le_of_isTameQuotient` applied twice (once for each identification of the quotient with `𝒢`).
  No compatibility between the two identifications is assumed: the decomposition may come from
  an abstract isomorphism of profinite groups.
* (iii) the `H`-components `φ` of `f₀` and `σ` of `i₀` satisfy the EXACT relation
  `φ σ φ⁻¹ = σ ^ q` (the defect lies in `N ⊓ H = ⊥`), `φ` still satisfies `Fr`, `σ ∈ I`, and
  `I = closure(⟨σ⟩ V)`. Taking components in the complement `H ≅ G ⧸ N = G ⧸ V` is the
  correction by the automorphism of `𝒢` induced by the two identifications.
-/

namespace ZInQ.Contrib.OneProof.Ms7E23

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]

/-- **(ii) + (iii)**: the semidirect complement carries an exact tame generating pair, the
Frobenius and inertia conditions transported from the tame-structure data. -/
theorem exact_tame_pair {p q : ℕ} (hp : p.Prime) (hpq : p ∣ q) (hq0 : q ≠ 0)
    (I : Subgroup G) (hIc : IsClosed (I : Set G)) (Fr : G → Prop)
    (hFr : ∀ x y : G, Fr x → x⁻¹ * y ∈ I → Fr y)
    {V : Subgroup G} (hVn : V.Normal) (hVc : IsClosed (V : Set G)) (hVp : IsProPQuot p V)
    (hVI : V ≤ I) {f₀ i₀ : G} (hf₀ : Fr f₀) (hi₀ : i₀ ∈ I)
    (hIV : I ≤ (Subgroup.zpowers i₀ ⊔ V).topologicalClosure) (hTV : IsTameQuotient V q f₀ i₀)
    {N H : Subgroup G} (hNn : N.Normal) (hNc : IsClosed (N : Set G)) (hNp : IsProPQuot p N)
    (hNH : N ⊓ H = ⊥) (hNH' : N ⊔ H = ⊤) {s t : G} (hTN : IsTameQuotient N q s t) :
    N = V ∧ ∃ φ σ : G, φ ∈ H ∧ σ ∈ H ∧ Fr φ ∧ σ ∈ I ∧ φ * σ * φ⁻¹ = σ ^ q ∧
      (Subgroup.zpowers σ ⊔ V).topologicalClosure = I := by
  have hNV : N ≤ V := le_of_isTameQuotient hVc hp hpq hq0 hTV hNn hNp
  have hVN : V ≤ N := le_of_isTameQuotient hNc hp hpq hq0 hTN hVn hVp
  refine ⟨le_antisymm hNV hVN, ?_⟩
  have hf₀NH : f₀ ∈ N ⊔ H := by rw [hNH']; exact Subgroup.mem_top _
  have hi₀NH : i₀ ∈ N ⊔ H := by rw [hNH']; exact Subgroup.mem_top _
  obtain ⟨y₁, hy₁, φ, hφ, h₁⟩ := Subgroup.mem_sup_of_normal_left.mp hf₀NH
  obtain ⟨y₂, hy₂, σ, hσ, h₂⟩ := Subgroup.mem_sup_of_normal_left.mp hi₀NH
  have hσI : σ ∈ I := by
    have : σ = y₂⁻¹ * i₀ := by rw [← h₂]; group
    rw [this]
    exact I.mul_mem (hVI (hNV (N.inv_mem hy₂))) hi₀
  have hFrφ : Fr φ := by
    refine hFr f₀ φ hf₀ ?_
    have : f₀⁻¹ * φ = φ⁻¹ * y₁⁻¹ * φ⁻¹⁻¹ := by rw [← h₁]; group
    rw [this]
    exact hVI (hNV (hNn.conj_mem _ (N.inv_mem hy₁) φ⁻¹))
  have hmkφ : (QuotientGroup.mk φ : G ⧸ N) = QuotientGroup.mk f₀ := by
    rw [← h₁, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff y₁).2 hy₁, one_mul]
  have hmkσ : (QuotientGroup.mk σ : G ⧸ N) = QuotientGroup.mk i₀ := by
    rw [← h₂, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff y₂).2 hy₂, one_mul]
  have hrel : φ * σ * φ⁻¹ = σ ^ q := by
    have hzH : φ * σ * φ⁻¹ * (σ ^ q)⁻¹ ∈ H :=
      H.mul_mem (H.mul_mem (H.mul_mem hφ hσ) (H.inv_mem hφ)) (H.inv_mem (H.pow_mem hσ q))
    have hzN : φ * σ * φ⁻¹ * (σ ^ q)⁻¹ ∈ N := by
      rw [← QuotientGroup.eq_one_iff]
      have h0 : (QuotientGroup.mk (f₀ * i₀ * f₀⁻¹ * (i₀ ^ q)⁻¹) : G ⧸ N) = 1 :=
        (QuotientGroup.eq_one_iff _).2 (hVN hTV.rel)
      simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_pow] at h0 ⊢
      rw [hmkφ, hmkσ]
      exact h0
    have hz : φ * σ * φ⁻¹ * (σ ^ q)⁻¹ ∈ N ⊓ H := ⟨hzN, hzH⟩
    rw [hNH, Subgroup.mem_bot] at hz
    exact mul_inv_eq_one.mp hz
  refine ⟨φ, σ, hφ, hσ, hFrφ, hσI, hrel, le_antisymm ?_ ?_⟩
  · refine Subgroup.topologicalClosure_minimal _ (sup_le ?_ hVI) hIc
    exact (Subgroup.zpowers_le).2 hσI
  · refine hIV.trans (Subgroup.topologicalClosure_mono (sup_le ?_ le_sup_right))
    refine (Subgroup.zpowers_le).2 ?_
    rw [← h₂]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_right (hNV hy₂))
      (Subgroup.mem_sup_left (Subgroup.mem_zpowers σ))

section Transport

variable {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]

omit [CompactSpace G] [TotallyDisconnectedSpace G] [IsTopologicalGroup G] [IsTopologicalGroup X] in
/-- Pro-`p` in the finite-quotient sense is transported along a topological isomorphism. -/
theorem IsProPQuot.map_equiv {p : ℕ} {P : Subgroup X} (hP : IsProPQuot p P) (e : X ≃ₜ* G) :
    IsProPQuot p (P.map (e : X →* G)) := by
  rintro _ ⟨x, hx, rfl⟩ F _ _ ρ hρ
  have hρe : IsOpen ((ρ.comp (e : X →* G)).ker : Set X) := by
    have : ((ρ.comp (e : X →* G)).ker : Set X) = e ⁻¹' (ρ.ker : Set G) := by
      ext y; simp [MonoidHom.mem_ker]
    rw [this]
    exact hρ.preimage e.continuous
  exact hP x hx F (ρ.comp (e : X →* G)) hρe

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- `G ⧸ V ≅ 𝒢` is transported along a topological isomorphism. -/
theorem IsTameQuotient.map_equiv {q : ℕ} {P : Subgroup X} {σ τ : X}
    (hT : IsTameQuotient P q σ τ) (e : X ≃ₜ* G) :
    IsTameQuotient (P.map (e : X →* G)) q (e σ) (e τ) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨σ * τ * σ⁻¹ * (τ ^ q)⁻¹, hT.rel, ?_⟩
    simp
  · have hmap : (Subgroup.closure {σ, τ} ⊔ P).map (e : X →* G) =
        Subgroup.closure {e σ, e τ} ⊔ P.map (e : X →* G) := by
      rw [Subgroup.map_sup, MonoidHom.map_closure, Set.image_pair]
      rfl
    rw [eq_top_iff]
    intro g _
    obtain ⟨x, rfl⟩ := e.surjective g
    have hx : x ∈ ((Subgroup.closure {σ, τ} ⊔ P).topologicalClosure : Set X) := by
      rw [hT.dense]; exact Subgroup.mem_top x
    rw [Subgroup.topologicalClosure_coe] at hx
    have h1 := image_closure_subset_closure_image (f := fun a => e a) e.continuous ⟨x, hx, rfl⟩
    rw [← SetLike.mem_coe, Subgroup.topologicalClosure_coe, ← hmap]
    simpa [Subgroup.coe_map] using h1
  · intro F _ _ A B hAB
    obtain ⟨ρ, hρo, hPρ, hρa, hρb⟩ := hT.lift F A B hAB
    refine ⟨ρ.comp (e.symm : G →* X), ?_, ?_, ?_, ?_⟩
    · have : ((ρ.comp (e.symm : G →* X)).ker : Set G) = e.symm ⁻¹' (ρ.ker : Set X) := by
        ext y; simp [MonoidHom.mem_ker]
      rw [this]
      exact hρo.preimage e.symm.continuous
    · rintro _ ⟨x, hx, rfl⟩
      rw [MonoidHom.mem_ker]
      simpa [MonoidHom.mem_ker] using hPρ hx
    · simpa using hρa
    · simpa using hρb

end Transport

end ZInQ.Contrib.OneProof.Ms7E23
