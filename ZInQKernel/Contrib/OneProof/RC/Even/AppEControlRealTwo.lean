import ZInQKernel.Contrib.OneProof.GaloisSixTermWitness

/-!
# Theorem 5.3, Lane RC11-even, App E lane (d): the real `H¹` is killed by `2`, so `2z` always lifts

The 11/5 manuscript (`diophantine_zq.tex`), Appendix E (tex 7519–7521): "Since real `H¹` is killed by
two, `2^{c_E+1} F_E Z_F` has an integral positive lift `b`". In the central calibration the lift `b ∈ P`
of `2z` exists as soon as `2z` lies in `ker ρ`, where `ρ : H¹_glob → H¹_ℝ` is the real restriction.
This file proves that the real limit `H¹_ℝ = lim_n H¹(G_ℝ, E[2ⁿ])` of the six-term construction is
killed by `2`, so a lift exists for **every** global class `z`:

* `isCoboundary₁_card_smul` (PROVED): for a finite group `G` and a `1`-cocycle `f`, `|G| • f` is a
  coboundary (`|G| f(σ) = a − σ a` with `a = Σ_τ f(τ)`).
* `contH1_card_smul_eq_zero`, `ext1_card_smul_eq_zero` (PROVED): the continuous `H¹` of a finite
  topological group, and the `Ext¹` of discrete modules over a finite profinite group, are killed by
  `|G|`.
* `sysHR_two_smul` (PROVED): the real limit `lim_n H¹(G_ℝ, A n)` of the six-term tower is killed by `2`
  (the real decomposition group is the image of `Gal(ℂ/ℝ)`, of order dividing `2`).
* `exists_lift_two_of_killed` (PROVED, generic): for a held-free central input whose real `H¹` is
  killed by `2`, every `z` has `b ∈ P` with `π b = 2z`.
* `sixTermHyp_HR1_two_smul`, `sixTermHyp_exists_lift_two` (PROVED): the statements at the six-term
  lane's canonical witness.
-/

universe u v

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.GaloisPT

/-! ## Finite groups -/

section Finite

/-- **For a finite group, `|G|` times a `1`-cocycle is a coboundary** (PROVED). -/
theorem isCoboundary₁_card_smul {G : Type u} [Group G] [Fintype G] {A : Type v} [AddCommGroup A]
    [DistribMulAction G A] {f : G → A} (hf : groupCohomology.IsCocycle₁ f) :
    groupCohomology.IsCoboundary₁ (Fintype.card G • f) := by
  refine ⟨-(∑ τ, f τ), fun g => ?_⟩
  have h1 : ∑ τ, f (g * τ) = g • ∑ τ, f τ + Fintype.card G • f g := by
    rw [Finset.smul_sum, ← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun τ _ => hf g τ
  have h2 : ∑ τ, f (g * τ) = ∑ τ, f τ :=
    Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)
  rw [h2] at h1
  rw [Pi.smul_apply, smul_neg, neg_sub_neg]
  exact sub_eq_of_eq_add' h1

/-- **The continuous `H¹` of a finite group is killed by `|G|`** (PROVED). -/
theorem contH1_card_smul_eq_zero {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Fintype G] (A : DiscMod G) (x : DiscMod.H1 A) : Fintype.card G • x = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | H f =>
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf,
      AddSubgroup.coe_nsmul]
    exact TauCeti.ContCohomology.mem_B1_iff.mpr
      (isCoboundary₁_card_smul (TauCeti.ContCohomology.mem_Z1_iff.mp f.2).2)

/-- **`Ext¹` over a finite profinite group is killed by `|G|`** (PROVED, through `ext1Equiv`). -/
theorem ext1_card_smul_eq_zero {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [HasExt.{0} (DiscMod G)] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [Finite G]
    (A : DiscMod G) (x : Ext.{0} (trivialZDisc G) A 1) : Nat.card G • x = 0 := by
  have _inst : Fintype G := Fintype.ofFinite G
  apply (ext1Equiv G A).injective
  rw [map_nsmul, map_zero, Nat.card_eq_fintype_card]
  exact contH1_card_smul_eq_zero A _

end Finite

/-! ## The real limit of the six-term tower -/

section Real

attribute [local instance] FinSys.md

variable (S : Finset ℕ)
  (invv : ∀ v : placesS S,
    Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (μS S)) 2 →+ Λ₂)
  (invR : Ext.{0} (trivialZDisc (HrealS S))
    ((pullbackDisc (subgroupIncl (HrealS S))).obj (μS S)) 2 →+ Λ₂)

/-- The real decomposition group has order dividing `2` (PROVED: it is the image of `Gal(ℂ/ℝ)`). -/
theorem card_HrealS_dvd_two : Nat.card (gsDataS S invv invR).GR ∣ 2 := by
  have h := Subgroup.card_range_dvd (locMapR S)
  rw [complexAut_card] at h
  exact h

/-- **The real `H¹` of the six-term tower is killed by `2`, levelwise** (PROVED). -/
theorem HR1_level_two_smul (A : DiscMod (gsDataS S invv invR).G)
    (x : (gsDataS S invv invR).HR 1 A) : (2 : ℕ) • x = 0 := by
  obtain ⟨k, hk⟩ := card_HrealS_dvd_two S invv invR
  have h0 := ext1_card_smul_eq_zero (G := (gsDataS S invv invR).GR)
    ((pullbackDisc (gsDataS S invv invR).φR).obj A) x
  have h1 : (2 : ℕ) • x = k • (Nat.card (gsDataS S invv invR).GR • x) := by
    rw [smul_smul, mul_comm k, ← hk]
  rw [h1, h0, nsmul_zero]

/-- **The real limit `lim_n H¹(G_ℝ, A n)` of the six-term tower is killed by `2`** (PROVED). -/
theorem sysHR_two_smul (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (h3 : (gsDataS S invv invR).FiniteCohReal)
    (w : ((gsTowerS S E invv invR).sysHR 1 h3).L) : (2 : ℤ_[2]) • w = 0 := by
  apply Subtype.ext
  funext n
  have h2 : ((2 : ℤ_[2])) = (((2 : ℕ) : ℤ_[2])) := by norm_num
  show (2 : ℤ_[2]) • ((w : ∀ n, ((gsTowerS S E invv invR).sysHR 1 h3).X n) n) = 0
  rw [h2, Nat.cast_smul_eq_nsmul]
  exact HR1_level_two_smul S invv invR _ _

end Real

/-! ## Lifting `2z` -/

/-- **A lift of `2z` exists for every `z`** when the real `H¹` is killed by `2` (PROVED, generic): `2z`
lies in `ker ρ`, and `π : P → ker ρ` is onto. -/
theorem exists_lift_two_of_killed (C : CentralLengthGalois)
    (h2 : ∀ w : C.HR1, (2 : ℤ_[2]) • w = 0) (z : C.M) :
    ∃ b : C.P, ((C.π b : ↥(LinearMap.ker C.ρ)) : C.M) = (2 : ℤ_[2]) • z := by
  have hz : (2 : ℤ_[2]) • z ∈ LinearMap.ker C.ρ := by
    rw [LinearMap.mem_ker, map_smul]
    exact h2 _
  obtain ⟨b, hb⟩ := C.exπ ⟨_, hz⟩
  exact ⟨b, congrArg Subtype.val hb⟩

section Witness

universe w

variable {ℓ N : ℕ} {hNp : EllPinnedN ℓ N} {h : ℤ} {U : Finset ℕ} [(ellE ℓ h).IsElliptic]
  [HasDerivedCategory.{w} AddCommGrpCat.{0}]

/-- **The real `H¹` of the canonical six-term witness is killed by `2`** (PROVED). -/
theorem sixTermHyp_HR1_two_smul (H : EllSixTermHyp (h := h) hNp U) (x : H.C.HR1) :
    (2 : ℤ_[2]) • x = 0 :=
  sysHR_two_smul (ellS N h U) H.invv H.invR (ellE ℓ h) (finiteCohReal_S _ H.invv H.invR) x

/-- **At the canonical six-term witness, `2z` lifts to `P` for every global class `z`** (PROVED). -/
theorem sixTermHyp_exists_lift_two (H : EllSixTermHyp (h := h) hNp U) (z : H.C.M) :
    ∃ b : H.C.P, ((H.C.π b : ↥(LinearMap.ker H.C.ρ)) : H.C.M) = (2 : ℤ_[2]) • z :=
  exists_lift_two_of_killed H.C (sixTermHyp_HR1_two_smul H) z

end Witness

end ZInQ.Manuscript.RC.Even.ExpStar
