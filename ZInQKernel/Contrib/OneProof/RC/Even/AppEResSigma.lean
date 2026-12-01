import ZInQKernel.Contrib.OneProof.RC.Even.AppEResLeaves

/-!
# E7, the `2`-torsion of `ker(Σ : ⊕ ℚ₂/ℤ₂ ⊕ ⊕ ½ℤ/ℤ → ℚ₂/ℤ₂)`

`(ℚ₂/ℤ₂)[2] = {0, ½} = ½ℤ/ℤ` (`eq_zero_or_hQ`), so for finite index sets `α`, `β` the `2`-torsion of
`ker(Σ : (α →₀ ℚ₂/ℤ₂) × (β →₀ ½ℤ/ℤ) → ℚ₂/ℤ₂)` is `{(ε, δ) ∈ 𝔽₂^α × 𝔽₂^β | Σε + Σδ = 0}`
(`torsTwoKerSigmaEquiv`), of dimension `#α + #β - 1` when `α ⊕ β` is nonempty
(`finrank_torsTwo_ker_sigma`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.E7

/-- The `2`-torsion subgroup `A[2]`. -/
def torsTwo (A : Type*) [AddCommGroup A] : AddSubgroup A := (2 • AddMonoidHom.id A).ker

theorem mem_torsTwo {A : Type*} [AddCommGroup A] {x : A} : x ∈ torsTwo A ↔ 2 • x = 0 := by
  simp [torsTwo]

theorem two_nsmul_torsTwo {A : Type*} [AddCommGroup A] (x : torsTwo A) : 2 • x = 0 :=
  Subtype.ext (by rw [AddSubgroup.coe_nsmul]; exact mem_torsTwo.1 x.2)

/-! ### `ℚ₂/ℤ₂` -/

/-- The class of `1/2` in `ℚ₂/ℤ₂`. -/
def hQ : Q2Z2 := QuotientAddGroup.mk ((2 : ℚ_[2])⁻¹)

theorem two_nsmul_hQ : 2 • hQ = 0 := by
  rw [hQ, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, nsmul_eq_mul, Nat.cast_ofNat,
    mul_inv_cancel₀ two_ne_zero]
  exact (PadicInt.subring 2).one_mem

theorem hQ_ne_zero : hQ ≠ 0 := by
  rw [hQ, Ne, QuotientAddGroup.eq_zero_iff]
  intro h
  have h1 : ‖((2 : ℚ_[2])⁻¹ : ℚ_[2])‖ ≤ 1 := h
  rw [norm_inv] at h1
  have h2 : ‖((2 : ℕ) : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by
    have := Padic.norm_p (p := 2)
    exact_mod_cast this
  have h3 : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by exact_mod_cast h2
  rw [h3, inv_inv] at h1
  norm_num at h1

/-- **`(ℚ₂/ℤ₂)[2] = {0, ½}`.** -/
theorem eq_zero_or_hQ {x : Q2Z2} (hx : 2 • x = 0) : x = 0 ∨ x = hQ := by
  induction x using QuotientAddGroup.induction_on with
  | H q =>
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, nsmul_eq_mul,
      Nat.cast_ofNat] at hx
    set z : ℤ_[2] := ⟨2 * q, hx⟩ with hz
    obtain ⟨m, hm2, hm⟩ := PadicInt.exists_mem_range z
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hm
    obtain ⟨w, hw⟩ := hm
    have hw' : (2 : ℚ_[2]) * q - m = 2 * (w : ℚ_[2]) := by
      have h3 := congrArg (fun t : ℤ_[2] => (t : ℚ_[2])) hw
      simp only [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_natCast] at h3
      exact_mod_cast h3
    interval_cases m
    · left
      rw [QuotientAddGroup.eq_zero_iff]
      have hq : q = (w : ℚ_[2]) := by
        have : (2 : ℚ_[2]) * q = 2 * (w : ℚ_[2]) := by simpa using hw'
        exact mul_left_cancel₀ two_ne_zero this
      rw [hq]
      exact w.2
    · right
      rw [hQ, QuotientAddGroup.eq]
      have hq : -q + (2 : ℚ_[2])⁻¹ = -(w : ℚ_[2]) := by
        have h2 : (2 : ℚ_[2]) ≠ 0 := two_ne_zero
        field_simp
        push_cast at hw'
        linear_combination -hw'
      rw [hq]
      exact neg_mem w.2

theorem mem_halfZ_iff {x : Q2Z2} : x ∈ halfZ ↔ x = 0 ∨ x = hQ := by
  constructor
  · rintro ⟨k, rfl⟩
    refine eq_zero_or_hQ ?_
    change 2 • (k • hQ) = 0
    rw [smul_comm, two_nsmul_hQ, smul_zero]
  · rintro (rfl | rfl)
    · exact zero_mem _
    · exact AddSubgroup.mem_zmultiples _

/-- `𝔽₂ ≅ ½ℤ/ℤ ⊆ ℚ₂/ℤ₂`, `k ↦ k/2`. -/
def hZ : ZMod 2 →+ Q2Z2 :=
  ZMod.lift 2 ⟨zmultiplesHom Q2Z2 hQ, by rw [zmultiplesHom_apply, natCast_zsmul]; exact two_nsmul_hQ⟩

theorem hZ_one : hZ 1 = hQ := by
  have h1 : (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) := by simp
  rw [h1, hZ, ZMod.lift_coe, zmultiplesHom_apply, one_zsmul]

theorem zmod_two_cases (k : ZMod 2) : k = 0 ∨ k = 1 := by
  have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  exact h01 k

theorem hZ_injective : Function.Injective hZ := by
  rw [injective_iff_map_eq_zero]
  intro k hk
  rcases zmod_two_cases k with h | h
  · exact h
  · rw [h, hZ_one] at hk
    exact absurd hk hQ_ne_zero

theorem hZ_mem_halfZ (k : ZMod 2) : hZ k ∈ halfZ := by
  rcases zmod_two_cases k with h | h
  · rw [h, map_zero]
    exact zero_mem _
  · rw [h, hZ_one]
    exact AddSubgroup.mem_zmultiples _

theorem exists_hZ_eq {x : Q2Z2} (hx : 2 • x = 0) : ∃ k, hZ k = x := by
  rcases eq_zero_or_hQ hx with rfl | rfl
  · exact ⟨0, map_zero _⟩
  · exact ⟨1, hZ_one⟩

/-- `𝔽₂ ≅ ½ℤ/ℤ`. -/
def hZh : ZMod 2 →+ halfZ := hZ.codRestrict halfZ hZ_mem_halfZ

/-! ### The kernel of `Σ` -/

section Sigma

variable (α β : Type*) [Fintype α] [Fintype β]

/-- `Σ : (α →₀ ℚ₂/ℤ₂) × (β →₀ ½ℤ/ℤ) → ℚ₂/ℤ₂`. -/
def sigmaGen : ((α →₀ Q2Z2) × (β →₀ halfZ)) →+ Q2Z2 :=
  (Finsupp.liftAddHom fun _ => AddMonoidHom.id Q2Z2).comp (AddMonoidHom.fst _ _) +
    (Finsupp.liftAddHom fun _ => halfZ.subtype).comp (AddMonoidHom.snd _ _)

/-- `(ε, δ) ↦ (ε/2, δ/2)`. -/
def phiGen : ((α → ZMod 2) × (β → ZMod 2)) →+ ((α →₀ Q2Z2) × (β →₀ halfZ)) :=
  AddMonoidHom.prodMap
    ((Finsupp.addEquivFunOnFinite : (α →₀ Q2Z2) ≃+ (α → Q2Z2)).symm.toAddMonoidHom.comp
      (hZ.compLeft α))
    ((Finsupp.addEquivFunOnFinite : (β →₀ halfZ) ≃+ (β → halfZ)).symm.toAddMonoidHom.comp
      (hZh.compLeft β))

/-- `(ε, δ) ↦ Σε + Σδ`. -/
def sumF2 : ((α → ZMod 2) × (β → ZMod 2)) →ₗ[ZMod 2] ZMod 2 :=
  (Fintype.linearCombination (ZMod 2) (fun _ : α => (1 : ZMod 2))).comp (LinearMap.fst _ _ _) +
    (Fintype.linearCombination (ZMod 2) (fun _ : β => (1 : ZMod 2))).comp (LinearMap.snd _ _ _)

theorem sumF2_apply (x : (α → ZMod 2) × (β → ZMod 2)) :
    sumF2 α β x = ∑ a, x.1 a + ∑ b, x.2 b := by
  simp [sumF2, Fintype.linearCombination_apply]

theorem sigmaGen_phiGen (x : (α → ZMod 2) × (β → ZMod 2)) :
    sigmaGen α β (phiGen α β x) = hZ (sumF2 α β x) := by
  rw [sumF2_apply, map_add, map_sum, map_sum]
  change (Finsupp.liftAddHom fun _ => AddMonoidHom.id Q2Z2)
      ((Finsupp.addEquivFunOnFinite : (α →₀ Q2Z2) ≃+ (α → Q2Z2)).symm (hZ.compLeft α x.1)) +
    (Finsupp.liftAddHom fun _ => halfZ.subtype)
      ((Finsupp.addEquivFunOnFinite : (β →₀ halfZ) ≃+ (β → halfZ)).symm (hZh.compLeft β x.2)) = _
  rw [Finsupp.liftAddHom_apply, Finsupp.liftAddHom_apply,
    Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => map_zero _)]
  rfl

theorem phiGen_injective : Function.Injective (phiGen α β) := by
  intro x y h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  refine Prod.ext (funext fun a => hZ_injective ?_) (funext fun b => hZ_injective ?_)
  · exact congrArg (fun f => f a) h1
  · exact congrArg (fun f => ((f b : halfZ) : Q2Z2)) h2

theorem exists_phiGen_eq {z : (α →₀ Q2Z2) × (β →₀ halfZ)} (hz : 2 • z = 0) :
    ∃ x, phiGen α β x = z := by
  classical
  have ha : ∀ a, 2 • z.1 a = 0 := fun a => by
    have := congrArg (fun w => w.1 a) hz
    simpa using this
  have hb : ∀ b, 2 • ((z.2 b : halfZ) : Q2Z2) = 0 := fun b => by
    have := congrArg (fun w => ((w.2 b : halfZ) : Q2Z2)) hz
    simpa using this
  choose ka hka using fun a => exists_hZ_eq (ha a)
  choose kb hkb using fun b => exists_hZ_eq (hb b)
  refine ⟨(ka, kb), Prod.ext (Finsupp.ext fun a => ?_) (Finsupp.ext fun b => Subtype.ext ?_)⟩
  · exact hka a
  · exact hkb b

theorem phiGen_mem_ker (x : LinearMap.ker (sumF2 α β)) : phiGen α β x.1 ∈ (sigmaGen α β).ker := by
  rw [AddMonoidHom.mem_ker, sigmaGen_phiGen, LinearMap.mem_ker.1 x.2, map_zero]

omit [Fintype α] [Fintype β] in
theorem two_nsmul_F2pair (x : (α → ZMod 2) × (β → ZMod 2)) : 2 • x = 0 := by
  have h2 : ∀ t : ZMod 2, 2 • t = 0 := by decide
  ext a
  · exact h2 _
  · exact h2 _

theorem phiGen_mem_torsTwo (x : LinearMap.ker (sumF2 α β)) :
    (⟨phiGen α β x.1, phiGen_mem_ker α β x⟩ : (sigmaGen α β).ker) ∈ torsTwo (sigmaGen α β).ker := by
  rw [mem_torsTwo]
  apply Subtype.ext
  rw [AddSubgroup.coe_nsmul, ← map_nsmul, two_nsmul_F2pair, map_zero]
  rfl

/-- `(ε, δ) ↦ (ε/2, δ/2)` on `ker(Σε + Σδ)`. -/
def psiGen : LinearMap.ker (sumF2 α β) →+ torsTwo (sigmaGen α β).ker where
  toFun x := ⟨⟨phiGen α β x.1, phiGen_mem_ker α β x⟩, phiGen_mem_torsTwo α β x⟩
  map_zero' := Subtype.ext (Subtype.ext (map_zero _))
  map_add' _ _ := Subtype.ext (Subtype.ext (map_add _ _ _))

/-- **`ker(Σ)[2] ≅ ker(Σε + Σδ)`.** -/
def torsTwoKerSigmaEquiv : LinearMap.ker (sumF2 α β) ≃+ torsTwo (sigmaGen α β).ker :=
  AddEquiv.ofBijective (psiGen α β)
    ⟨fun x y h => Subtype.ext (phiGen_injective α β
        (congrArg (fun w : torsTwo (sigmaGen α β).ker => ((w : (sigmaGen α β).ker) :
          (α →₀ Q2Z2) × (β →₀ halfZ))) h)),
     fun z => by
      obtain ⟨x, hx⟩ := exists_phiGen_eq α β (z := z.1.1) (by
        have := mem_torsTwo.1 z.2
        exact congrArg Subtype.val this)
      have hsum : sumF2 α β x = 0 := hZ_injective (by
        rw [← sigmaGen_phiGen, hx, map_zero]
        exact z.1.2)
      exact ⟨⟨x, LinearMap.mem_ker.2 hsum⟩, Subtype.ext (Subtype.ext hx)⟩⟩

/-- **`dim_{𝔽₂} ker(Σ)[2] = #α + #β - 1`** when `α ⊕ β` is nonempty. -/
theorem finrank_torsTwo_ker_sigma (hne : 0 < Fintype.card α + Fintype.card β) :
    @Module.finrank (ZMod 2) (torsTwo (sigmaGen α β).ker) _ _
      (AddCommGroup.zmodModule two_nsmul_torsTwo) = Fintype.card α + Fintype.card β - 1 := by
  classical
  let _ : Module (ZMod 2) (torsTwo (sigmaGen α β).ker) := AddCommGroup.zmodModule two_nsmul_torsTwo
  rw [← finrank_eq_of_addEquiv (torsTwoKerSigmaEquiv α β)]
  have hsurj : LinearMap.range (sumF2 α β) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro t
    rcases Nat.lt_or_ge 0 (Fintype.card α) with ha | ha
    · obtain ⟨a⟩ := Fintype.card_pos_iff.1 ha
      refine ⟨(Pi.single a t, 0), ?_⟩
      rw [sumF2_apply]
      simp
    · have hb : 0 < Fintype.card β := by omega
      obtain ⟨b⟩ := Fintype.card_pos_iff.1 hb
      refine ⟨(0, Pi.single b t), ?_⟩
      rw [sumF2_apply]
      simp
  have hrn := LinearMap.finrank_range_add_finrank_ker (sumF2 α β)
  rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_prod,
    Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at hrn
  omega

end Sigma

end ZInQ.Manuscript.RC.Even.E7
