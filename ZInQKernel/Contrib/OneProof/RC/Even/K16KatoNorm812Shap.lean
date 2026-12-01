import ZInQKernel.Contrib.OneProof.KatoEtaleLocalCoefficient

/-! # Transitivity of coinduction and Shapiro versus relative corestriction (abstract part)

For `φ₁ : G₁ →* G`, `φ₂₁ : G₂ →* G₁` and `φ₂ = φ₁ ∘ φ₂₁`:
* `katoCoindTrans` : the natural map `Coind_{G₂}^{G} N ⟶ Coind_{G₁}^{G} Coind_{G₂}^{G₁} N`,
  `f ↦ (g ↦ (g₁ ↦ f(φ₁(g₁) g)))`.
-/

open CategoryTheory
open ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.KatoGaloisCoinduction

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

attribute [local instance] katoLCRes_preservesFiniteLimits katoLCRes_preservesFiniteColimits
  katoLCCoind_preservesFiniteLimits katoLCCoind_preservesFiniteColimits katoLCRes_additive
  katoLCCoind_additive

variable {G G₁ G₂ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁] [Group G₂] [TopologicalSpace G₂]
  (φ₁ : G₁ →* G) (φ₂₁ : G₂ →* G₁)
  [φ₁.range.FiniteIndex] [φ₂₁.range.FiniteIndex] [(φ₁.comp φ₂₁).range.FiniteIndex]
  (h₁ : IsOpenMap φ₁) (h₂₁ : IsOpenMap φ₂₁) (h₂ : IsOpenMap (φ₁.comp φ₂₁))

/-- The underlying map of `katoCoindTrans`. -/
def katoCoindTransFun (N : Action AddCommGrpCat G₂) :
    galCoindSubgroup (φ₁.comp φ₂₁) N →+ galCoindSubgroup φ₁ (galCoindObj φ₂₁ N) where
  toFun f := ⟨fun g => ⟨fun g₁ => f.1 (φ₁ g₁ * g), fun h g₁ => by
      show f.1 (φ₁ (φ₂₁ h * g₁) * g) = _
      rw [map_mul, mul_assoc]
      exact f.2 h (φ₁ g₁ * g)⟩, fun h₁' g => by
      apply Subtype.ext
      funext g₁
      rw [galCoindObj_rho_apply]
      simp only [map_mul, mul_assoc]⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- **Transitivity of coinduction**: `Coind_{G₂}^{G} ⟶ Coind_{G₁}^{G} ∘ Coind_{G₂}^{G₁}`. -/
def katoCoindTrans :
    galCoind (φ₁.comp φ₂₁) h₂ ⟶ galCoind φ₂₁ h₂₁ ⋙ galCoind φ₁ h₁ where
  app N := ObjectProperty.homMk
    { hom := AddCommGrpCat.ofHom (katoCoindTransFun φ₁ φ₂₁ N.obj)
      comm := fun σ => by
        ext f
        apply Subtype.ext
        funext g
        apply Subtype.ext
        funext g₁
        change f.1 (φ₁ g₁ * g * σ) = f.1 (φ₁ g₁ * (g * σ))
        rw [mul_assoc] }
  naturality N N' α := by
    ext f
    apply Subtype.ext
    funext g
    apply Subtype.ext
    funext g₁
    rfl

section Fields

variable (L L₁ L₂ Ω : Type) [Field L] [Field L₁] [Field L₂] [Field Ω]
  [Algebra L L₁] [Algebra L₁ L₂] [Algebra L L₂] [Algebra L Ω] [Algebra L₁ Ω] [Algebra L₂ Ω]
  [IsScalarTower L L₁ Ω] [IsScalarTower L₁ L₂ Ω] [IsScalarTower L L₂ Ω] [IsSepClosed Ω]
  [Algebra.IsSeparable L Ω] [Algebra.IsSeparable L₁ Ω] [Algebra.IsSeparable L₂ Ω]
  [FiniteDimensional L L₁] [FiniteDimensional L₁ L₂] [FiniteDimensional L L₂]
  [Algebra.IsSeparable L L₁] [Algebra.IsSeparable L₁ L₂] [Algebra.IsSeparable L L₂]
  [(katoLCPhi L L₁ Ω).range.FiniteIndex] [(katoLCPhi L₁ L₂ Ω).range.FiniteIndex]
  [(katoLCPhi L L₂ Ω).range.FiniteIndex]

/-- Transitivity of coinduction for `L ⊆ L₁ ⊆ L₂ ⊆ Ω`. -/
abbrev katoLCCoindTrans :
    katoLCCoind L L₂ Ω ⟶ katoLCCoind L₁ L₂ Ω ⋙ katoLCCoind L L₁ Ω :=
  haveI : ((katoLCPhi L L₁ Ω).comp (katoLCPhi L₁ L₂ Ω)).range.FiniteIndex :=
    inferInstanceAs (katoLCPhi L L₂ Ω).range.FiniteIndex
  katoCoindTrans (katoLCPhi L L₁ Ω) (katoLCPhi L₁ L₂ Ω) (katoLCPhi_isOpenMap L L₁ Ω)
    (katoLCPhi_isOpenMap L₁ L₂ Ω) (katoLCPhi_isOpenMap L L₂ Ω)

omit [IsSepClosed Ω] [Algebra.IsSeparable L Ω] [Algebra.IsSeparable L L₁]
  [Algebra.IsSeparable L₁ L₂] [Algebra.IsSeparable L L₂] in
/-- The units of the three restriction–coinduction adjunctions are compatible on `ℤ`. -/
theorem katoLCUnitTrans :
    (katoLCAdj L L₂ Ω).unit.app (trivialZ (Ω ≃ₐ[L] Ω)) ≫
        (katoLCCoind L L₂ Ω).map (katoLCResTrivialIso L L₂ Ω).hom ≫
          (katoLCCoindTrans L L₁ L₂ Ω).app (trivialZ (Ω ≃ₐ[L₂] Ω)) =
      (katoLCAdj L L₁ Ω).unit.app (trivialZ (Ω ≃ₐ[L] Ω)) ≫
        (katoLCCoind L L₁ Ω).map (katoLCResTrivialIso L L₁ Ω).hom ≫
          (katoLCCoind L L₁ Ω).map ((katoLCAdj L₁ L₂ Ω).unit.app (trivialZ (Ω ≃ₐ[L₁] Ω))) ≫
            (katoLCCoind L L₁ Ω).map ((katoLCCoind L₁ L₂ Ω).map (katoLCResTrivialIso L₁ L₂ Ω).hom) := by
  apply ObjectProperty.hom_ext
  apply Action.Hom.ext
  ext m
  apply Subtype.ext
  funext g
  apply Subtype.ext
  funext g₁
  rfl

end Fields

section Shapiro

variable (L L' Ω : Type) [Field L] [Field L'] [Field Ω] [Algebra L L'] [Algebra L Ω] [Algebra L' Ω]
  [IsScalarTower L L' Ω] [IsSepClosed Ω] [Algebra.IsSeparable L Ω] [Algebra.IsSeparable L' Ω]
  [FiniteDimensional L L'] [Algebra.IsSeparable L L'] [(katoLCPhi L L' Ω).range.FiniteIndex]

/-- Shapiro's isomorphism as `mk₀(unit) ∘ Coind(-)`. -/
theorem katoLCGaloisShapiro_eq (N : DiscreteGMod (Ω ≃ₐ[L'] Ω)) (n : ℕ)
    (x : Abelian.Ext (trivialZ (Ω ≃ₐ[L'] Ω)) N n) :
    katoLCGaloisShapiro L L' Ω N n x =
      (Abelian.Ext.mk₀ ((katoLCAdj L L' Ω).unit.app (trivialZ (Ω ≃ₐ[L] Ω)) ≫
          (katoLCCoind L L' Ω).map (katoLCResTrivialIso L L' Ω).hom)).comp
        (x.mapExactFunctor (katoLCCoind L L' Ω)) (zero_add n) := by
  change (katoLCAdj L L' Ω).extEquiv ((Abelian.Ext.mk₀ (katoLCResTrivialIso L L' Ω).hom).comp x
    (zero_add n)) = _
  rw [Adjunction.extEquiv_apply, Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_mk₀,
    ← Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add n) (by omega), Abelian.Ext.mk₀_comp_mk₀]

/-- Shapiro's isomorphism is natural in the coefficient. -/
theorem katoLCGaloisShapiro_comp_mk₀ {N N' : DiscreteGMod (Ω ≃ₐ[L'] Ω)} (f : N ⟶ N') (n : ℕ)
    (x : Abelian.Ext (trivialZ (Ω ≃ₐ[L'] Ω)) N n) :
    katoLCGaloisShapiro L L' Ω N' n (x.comp (Abelian.Ext.mk₀ f) (add_zero n)) =
      (katoLCGaloisShapiro L L' Ω N n x).comp (Abelian.Ext.mk₀ ((katoLCCoind L L' Ω).map f))
        (add_zero n) := by
  rw [katoLCGaloisShapiro_eq, katoLCGaloisShapiro_eq, Abelian.Ext.mapExactFunctor_comp,
    Abelian.Ext.mapExactFunctor_mk₀, Abelian.Ext.comp_assoc _ _ _ (zero_add n) (add_zero n) (by omega)]

end Shapiro

section Trans

variable (L L₁ L₂ Ω : Type) [Field L] [Field L₁] [Field L₂] [Field Ω]
  [Algebra L L₁] [Algebra L₁ L₂] [Algebra L L₂] [Algebra L Ω] [Algebra L₁ Ω] [Algebra L₂ Ω]
  [IsScalarTower L L₁ Ω] [IsScalarTower L₁ L₂ Ω] [IsScalarTower L L₂ Ω] [IsSepClosed Ω]
  [Algebra.IsSeparable L Ω] [Algebra.IsSeparable L₁ Ω] [Algebra.IsSeparable L₂ Ω]
  [FiniteDimensional L L₁] [FiniteDimensional L₁ L₂] [FiniteDimensional L L₂]
  [Algebra.IsSeparable L L₁] [Algebra.IsSeparable L₁ L₂] [Algebra.IsSeparable L L₂]
  [(katoLCPhi L L₁ Ω).range.FiniteIndex] [(katoLCPhi L₁ L₂ Ω).range.FiniteIndex]
  [(katoLCPhi L L₂ Ω).range.FiniteIndex]

/-- **Transitivity of Shapiro's isomorphism** (up to the transitivity map of coinduction). -/
theorem katoLCGaloisShapiro_trans (N : DiscreteGMod (Ω ≃ₐ[L₂] Ω)) (n : ℕ)
    (x : Abelian.Ext (trivialZ (Ω ≃ₐ[L₂] Ω)) N n) :
    katoLCGaloisShapiro L L₁ Ω ((katoLCCoind L₁ L₂ Ω).obj N) n (katoLCGaloisShapiro L₁ L₂ Ω N n x) =
      (katoLCGaloisShapiro L L₂ Ω N n x).comp
        (Abelian.Ext.mk₀ ((katoLCCoindTrans L L₁ L₂ Ω).app N)) (add_zero n) := by
  rw [katoLCGaloisShapiro_eq, katoLCGaloisShapiro_eq, katoLCGaloisShapiro_eq,
    Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_mk₀,
    ← Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add n) (by omega), Abelian.Ext.mk₀_comp_mk₀,
    ← Abelian.Ext.comp_mapExactFunctor,
    Abelian.Ext.comp_assoc _ _ _ (zero_add n) (add_zero n) (by omega),
    Abelian.Ext.mapExactFunctor_comp_mk₀_natTransApp,
    ← Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add n) (by omega), Abelian.Ext.mk₀_comp_mk₀]
  congr 2

end Trans

section Fiber

variable {G G₁ G₂ : Type} [Group G] [Group G₁] [Group G₂] (φ₁ : G₁ →* G) (φ₂₁ : G₂ →* G₁)
  {Γ₂ Γ₁ : Type} [Group Γ₂] [Group Γ₁] [Fintype Γ₂] [DecidableEq Γ₁]
  (q₂ : G →* Γ₂) (π : Γ₂ →* Γ₁) (hq₂ : Function.Surjective q₂)
  (hq₁ : Function.Surjective (π.comp q₂))
  (hker₂ : q₂.ker = (φ₁.comp φ₂₁).range) (hker₁ : (π.comp q₂).ker = φ₁.range)
  (hφ₁ : Function.Injective φ₁) [φ₂₁.range.FiniteIndex]
  (M : Action AddCommGrpCat G)

omit [Fintype Γ₂] [φ₂₁.range.FiniteIndex] in
theorem katoActRho_mul (a b : G) (x : M.V) :
    (M.ρ a).asHom.hom ((M.ρ b).asHom.hom x) = (M.ρ (a * b)).asHom.hom x := by
  rw [map_mul]
  rfl

omit [Fintype Γ₂] [φ₂₁.range.FiniteIndex] in
/-- `E(g) = g⁻¹ F(g)` is constant on the fibres of `q₂`. -/
theorem katoTwistE_fiber (hker₂ : q₂.ker = (φ₁.comp φ₂₁).range)
    (F : galCoindSubgroup (φ₁.comp φ₂₁) ((Action.res AddCommGrpCat (φ₁.comp φ₂₁)).obj M))
    {g g' : G} (h : q₂ g = q₂ g') :
    (M.ρ g⁻¹).asHom.hom (F.1 g) = (M.ρ g'⁻¹).asHom.hom (F.1 g') := by
  have hm : g * g'⁻¹ ∈ q₂.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]
  rw [hker₂] at hm
  obtain ⟨k, hk⟩ := hm
  have hg : g = (φ₁.comp φ₂₁) k * g' := by rw [hk, inv_mul_cancel_right]
  have hF := F.2 k g'
  rw [hg, hF]
  change (M.ρ ((φ₁.comp φ₂₁) k * g')⁻¹).asHom.hom ((M.ρ ((φ₁.comp φ₂₁) k)).asHom.hom (F.1 g')) = _
  exact (katoActRho_mul M _ _ (F.1 g')).trans (by rw [mul_inv_rev, inv_mul_cancel_right])

include hq₁ hker₂ hker₁ hφ₁ in
/-- **The fibre-sum identity**: the trace of `Coind_{G₂}^{G₁}` pushed through transitivity and
untwisted along `q₁ = π ∘ q₂` is the sum over the `π`-fibres of the untwist along `q₂`. -/
theorem katoTwist_trace_fiber
    (F : galCoindSubgroup (φ₁.comp φ₂₁) ((Action.res AddCommGrpCat (φ₁.comp φ₂₁)).obj M)) (y : Γ₁) :
    (M.ρ (Function.surjInv hq₁ y)⁻¹).asHom.hom
        (galCoindTraceHom φ₂₁ ((Action.res AddCommGrpCat φ₁).obj M)
          ((katoCoindTransFun φ₁ φ₂₁ ((Action.res AddCommGrpCat (φ₁.comp φ₂₁)).obj M) F).1
            (Function.surjInv hq₁ y))) =
      ∑ x ∈ Finset.univ.filter (fun x => π x = y),
        (M.ρ (Function.surjInv hq₂ x)⁻¹).asHom.hom (F.1 (Function.surjInv hq₂ x)) := by
  classical
  set s₁ := Function.surjInv hq₁ y with hs₁
  have hs₁y : π (q₂ s₁) = y := Function.surjInv_eq hq₁ y
  have : Fintype (G₁ ⧸ φ₂₁.range) := Fintype.ofFinite _
  obtain ⟨t, ht⟩ : ∃ t : G₁ ⧸ φ₂₁.range → G₁, ∀ c, (((t c)⁻¹ : G₁) : G₁ ⧸ φ₂₁.range) = c :=
    ⟨fun c => (Quotient.out c)⁻¹, fun c => by
      simp only [inv_inv]
      exact QuotientGroup.out_eq' c⟩
  let e : G₁ ⧸ φ₂₁.range → Γ₂ := fun c => q₂ (φ₁ (t c) * s₁)
  have e1 : galCoindTraceHom φ₂₁ ((Action.res AddCommGrpCat φ₁).obj M)
      ((katoCoindTransFun φ₁ φ₂₁ ((Action.res AddCommGrpCat (φ₁.comp φ₂₁)).obj M) F).1 s₁) =
      ∑ c, (M.ρ (φ₁ (t c)⁻¹)).asHom.hom (F.1 (φ₁ (t c) * s₁)) :=
    (galCoindTraceHom_eq_sum_reps φ₂₁ _ _ t ht).trans (finsum_eq_sum_of_fintype _)
  have hterm : ∀ c, (M.ρ s₁⁻¹).asHom.hom ((M.ρ (φ₁ (t c)⁻¹)).asHom.hom (F.1 (φ₁ (t c) * s₁))) =
      (M.ρ (Function.surjInv hq₂ (e c))⁻¹).asHom.hom (F.1 (Function.surjInv hq₂ (e c))) := by
    intro c
    refine Eq.trans ?_ (katoTwistE_fiber φ₁ φ₂₁ q₂ M hker₂ F
      (Function.surjInv_eq hq₂ (e c)).symm)
    have hg : s₁⁻¹ * φ₁ (t c)⁻¹ = (φ₁ (t c) * s₁)⁻¹ := by rw [map_inv, mul_inv_rev]
    exact (katoActRho_mul M _ _ (F.1 (φ₁ (t c) * s₁))).trans
      (congrArg (fun a : G => (M.ρ a).asHom.hom (F.1 (φ₁ (t c) * s₁) : M.V)) hg)
  calc (M.ρ s₁⁻¹).asHom.hom (galCoindTraceHom φ₂₁ ((Action.res AddCommGrpCat φ₁).obj M)
        ((katoCoindTransFun φ₁ φ₂₁ ((Action.res AddCommGrpCat (φ₁.comp φ₂₁)).obj M) F).1 s₁))
      = (M.ρ s₁⁻¹).asHom.hom (∑ c, (M.ρ (φ₁ (t c)⁻¹)).asHom.hom (F.1 (φ₁ (t c) * s₁))) :=
        congrArg _ e1
    _ = ∑ c, (M.ρ s₁⁻¹).asHom.hom ((M.ρ (φ₁ (t c)⁻¹)).asHom.hom (F.1 (φ₁ (t c) * s₁))) :=
        map_sum _ _ _
    _ = ∑ c, (M.ρ (Function.surjInv hq₂ (e c))⁻¹).asHom.hom (F.1 (Function.surjInv hq₂ (e c))) :=
        Finset.sum_congr rfl fun c _ => hterm c
    _ = _ := ?_
  -- reindex along `e`
  refine Finset.sum_bij (fun c _ => e c) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro c _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have h1 : φ₁ (t c) ∈ (π.comp q₂).ker := by rw [hker₁]; exact ⟨t c, rfl⟩
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply] at h1
    show π (q₂ (φ₁ (t c) * s₁)) = y
    rw [map_mul, map_mul, h1, one_mul, hs₁y]
  · intro c _ d _ hcd
    have h' : q₂ (φ₁ (t c) * s₁) = q₂ (φ₁ (t d) * s₁) := hcd
    rw [map_mul, map_mul] at h'
    have h'' := mul_right_cancel h'
    have hm : φ₁ (t c) * (φ₁ (t d))⁻¹ ∈ q₂.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, h'', mul_inv_cancel]
    rw [hker₂] at hm
    obtain ⟨k, hk⟩ := hm
    have hk' : φ₂₁ k = t c * (t d)⁻¹ := hφ₁ (by rw [map_mul, map_inv]; exact hk)
    rw [← ht c, ← ht d]
    exact QuotientGroup.eq.mpr ⟨k, by rw [inv_inv]; exact hk'⟩
  · intro x hx
    rw [Finset.mem_filter] at hx
    have hm : Function.surjInv hq₂ x * s₁⁻¹ ∈ (π.comp q₂).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, MonoidHom.comp_apply, MonoidHom.comp_apply,
        Function.surjInv_eq hq₂ x, hx.2, hs₁y, mul_inv_cancel]
    rw [hker₁] at hm
    obtain ⟨g₁, hg₁⟩ := hm
    refine ⟨((g₁⁻¹ : G₁) : G₁ ⧸ φ₂₁.range), Finset.mem_univ _, ?_⟩
    have hrel : (((t ((g₁⁻¹ : G₁) : G₁ ⧸ φ₂₁.range))⁻¹ : G₁) : G₁ ⧸ φ₂₁.range) =
        ((g₁⁻¹ : G₁) : G₁ ⧸ φ₂₁.range) := ht _
    obtain ⟨k, hk⟩ := QuotientGroup.eq.mp hrel
    simp only [inv_inv] at hk
    show q₂ (φ₁ (t _) * s₁) = x
    have ht' : t ((g₁⁻¹ : G₁) : G₁ ⧸ φ₂₁.range) = φ₂₁ k * g₁ :=
      mul_inv_eq_iff_eq_mul.mp hk.symm
    have h2 : q₂ (φ₁ (φ₂₁ k)) = 1 := by
      have : φ₁ (φ₂₁ k) ∈ q₂.ker := by rw [hker₂]; exact ⟨k, rfl⟩
      exact this
    rw [ht', map_mul φ₁, hg₁, mul_assoc, mul_assoc, inv_mul_cancel, mul_one, map_mul, h2, one_mul,
      Function.surjInv_eq hq₂ x]

end Fiber

section Proj

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {Γ₂ Γ₁ : Type} [CommGroup Γ₂] [CommGroup Γ₁] [Fintype Γ₂] [DecidableEq Γ₁]
  [TopologicalSpace Γ₂] [DiscreteTopology Γ₂] [TopologicalSpace Γ₁] [DiscreteTopology Γ₁] [Finite Γ₁]
  (q₂ : G →* Γ₂) (π : Γ₂ →* Γ₁) (hq₂ : Continuous q₂) (hq₁ : Continuous (π.comp q₂))

/-- The fibre-sum map `(Γ₂ → M) ⟶ (Γ₁ → M)`, `(P f)(y) = Σ_{π x = y} f(x)`. -/
def katoCoindProjFun (M : Action AddCommGrpCat G) : (Γ₂ → M.V) →+ (Γ₁ → M.V) where
  toFun f y := ∑ x ∈ Finset.univ.filter (fun x => π x = y), f x
  map_zero' := by funext y; simp
  map_add' f g := by funext y; simp [Finset.sum_add_distrib]

omit [TopologicalSpace Γ₂] [DiscreteTopology Γ₂] [TopologicalSpace Γ₁] [DiscreteTopology Γ₁]
  [Finite Γ₁] in
theorem katoCoindProj_comm_aux {V : Type} [AddCommGroup V] (r : V →+ V) (f : Γ₂ → V)
    (y : Γ₁) (g : Γ₂) :
    ∑ x ∈ Finset.univ.filter (fun x => π x = y), r (f (x * g)) =
      r (∑ x ∈ Finset.univ.filter (fun x => π x = y * π g), f x) := by
  rw [map_sum]
  refine Finset.sum_nbij' (fun x => x * g) (fun x => x * g⁻¹) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [map_mul, hx]
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [map_mul, hx, map_inv, mul_inv_cancel_right]
  · intro x _
    simp
  · intro x _
    simp
  · intro x _
    rfl

/-- **The projection** `galCoindTensor q₂ M ⟶ galCoindTensor (π ∘ q₂) M` (fibre sums). -/
def katoCoindProj (M : DiscreteGMod G) :
    (galCoindTensor q₂ hq₂).obj M ⟶ (galCoindTensor (π.comp q₂) hq₁).obj M :=
  ObjectProperty.homMk
    { hom := AddCommGrpCat.ofHom (katoCoindProjFun π M.obj)
      comm := fun σ => by
        ext f
        funext y
        exact katoCoindProj_comm_aux π (M.obj.ρ σ).asHom.hom f y (q₂ σ) }

end Proj

section C3

variable (L L₁ L₂ Ω : Type) [Field L] [Field L₁] [Field L₂] [Field Ω]
  [Algebra L L₁] [Algebra L₁ L₂] [Algebra L L₂] [Algebra L Ω] [Algebra L₁ Ω] [Algebra L₂ Ω]
  [IsScalarTower L L₁ Ω] [IsScalarTower L₁ L₂ Ω] [IsScalarTower L L₂ Ω] [IsSepClosed Ω]
  [Algebra.IsSeparable L Ω] [Algebra.IsSeparable L₁ Ω] [Algebra.IsSeparable L₂ Ω]
  [FiniteDimensional L L₁] [FiniteDimensional L₁ L₂] [FiniteDimensional L L₂]
  [Algebra.IsSeparable L L₁] [Algebra.IsSeparable L₁ L₂] [Algebra.IsSeparable L L₂]
  [(katoLCPhi L L₁ Ω).range.FiniteIndex] [(katoLCPhi L₁ L₂ Ω).range.FiniteIndex]
  [(katoLCPhi L L₂ Ω).range.FiniteIndex]
  {Γ₂ Γ₁ : Type} [CommGroup Γ₂] [CommGroup Γ₁] [Fintype Γ₂] [DecidableEq Γ₁]
  [TopologicalSpace Γ₂] [DiscreteTopology Γ₂] [TopologicalSpace Γ₁] [DiscreteTopology Γ₁] [Finite Γ₁]
  (q₂ : (Ω ≃ₐ[L] Ω) →* Γ₂) (π : Γ₂ →* Γ₁) (hq₂c : Continuous q₂) (hq₁c : Continuous (π.comp q₂))
  (hq₂s : Function.Surjective q₂) (hq₁s : Function.Surjective (π.comp q₂))
  (hker₂ : q₂.ker = (katoLCPhi L L₂ Ω).range) (hker₁ : (π.comp q₂).ker = (katoLCPhi L L₁ Ω).range)

/-- **C3: Shapiro turns the relative corestriction into the fibre-sum projection.** For
`L ⊆ L₁ ⊆ L₂` with `Gal(Ω/L₂) = ker q₂`, `Gal(Ω/L₁) = ker (π ∘ q₂)`:
`Coef_{L₁}(cor_{L₂/L₁} x) = Coef_{L₂}(x) ∘ proj`. -/
theorem katoLCCoef_cor (M : DiscreteGMod (Ω ≃ₐ[L] Ω)) (n : ℕ)
    (x : Abelian.Ext (trivialZ (Ω ≃ₐ[L₂] Ω)) ((katoLCRes L L₂ Ω).obj M) n) :
    katoLCGaloisCoefficient L L₁ Ω (π.comp q₂) hq₁c hq₁s hker₁ M n
        (katoLCCor L₁ L₂ Ω ((katoLCRes L L₁ Ω).obj M) n x) =
      (katoLCGaloisCoefficient L L₂ Ω q₂ hq₂c hq₂s hker₂ M n x).comp
        (Abelian.Ext.mk₀ (katoCoindProj q₂ π hq₂c hq₁c M)) (add_zero n) := by
  change ((katoLCGaloisShapiro L L₁ Ω ((katoLCRes L L₁ Ω).obj M) n)
      ((katoLCGaloisShapiro L₁ L₂ Ω ((katoLCRes L₁ L₂ Ω).obj ((katoLCRes L L₁ Ω).obj M)) n x).comp
        (Abelian.Ext.mk₀ ((galCoindTrace (katoLCPhi L₁ L₂ Ω) (katoLCPhi_continuous L₁ L₂ Ω)
          (katoLCPhi_isOpenMap L₁ L₂ Ω)).app ((katoLCRes L L₁ Ω).obj M))) (add_zero n))).comp
      (Abelian.Ext.mk₀ ((galCoindResIso (katoLCPhi L L₁ Ω) (π.comp q₂) hq₁s hker₁ hq₁c
        (katoLCPhi_continuous L L₁ Ω) (katoLCPhi_isOpenMap L L₁ Ω)).app M).hom) (add_zero n) =
    ((katoLCGaloisShapiro L L₂ Ω ((katoLCRes L L₂ Ω).obj M) n x).comp
      (Abelian.Ext.mk₀ ((galCoindResIso (katoLCPhi L L₂ Ω) q₂ hq₂s hker₂ hq₂c
        (katoLCPhi_continuous L L₂ Ω) (katoLCPhi_isOpenMap L L₂ Ω)).app M).hom) (add_zero n)).comp
      (Abelian.Ext.mk₀ (katoCoindProj q₂ π hq₂c hq₁c M)) (add_zero n)
  have hmor : (katoLCCoindTrans L L₁ L₂ Ω).app ((katoLCRes L L₂ Ω).obj M) ≫
      (katoLCCoind L L₁ Ω).map ((galCoindTrace (katoLCPhi L₁ L₂ Ω) (katoLCPhi_continuous L₁ L₂ Ω)
        (katoLCPhi_isOpenMap L₁ L₂ Ω)).app ((katoLCRes L L₁ Ω).obj M)) ≫
      ((galCoindResIso (katoLCPhi L L₁ Ω) (π.comp q₂) hq₁s hker₁ hq₁c
        (katoLCPhi_continuous L L₁ Ω) (katoLCPhi_isOpenMap L L₁ Ω)).app M).hom =
      ((galCoindResIso (katoLCPhi L L₂ Ω) q₂ hq₂s hker₂ hq₂c
        (katoLCPhi_continuous L L₂ Ω) (katoLCPhi_isOpenMap L L₂ Ω)).app M).hom ≫
      katoCoindProj q₂ π hq₂c hq₁c M := by
    apply ObjectProperty.hom_ext
    apply Action.Hom.ext
    ext f
    funext y
    exact katoTwist_trace_fiber (katoLCPhi L L₁ Ω) (katoLCPhi L₁ L₂ Ω) q₂ π hq₂s hq₁s hker₂ hker₁
      (AlgEquiv.restrictScalars_injective L) M.obj f y
  have h1 := katoLCGaloisShapiro_comp_mk₀ L L₁ Ω ((galCoindTrace (katoLCPhi L₁ L₂ Ω)
    (katoLCPhi_continuous L₁ L₂ Ω) (katoLCPhi_isOpenMap L₁ L₂ Ω)).app ((katoLCRes L L₁ Ω).obj M)) n
    (katoLCGaloisShapiro L₁ L₂ Ω ((katoLCRes L₁ L₂ Ω).obj ((katoLCRes L L₁ Ω).obj M)) n x)
  have h2 := katoLCGaloisShapiro_trans L L₁ L₂ Ω
    ((katoLCRes L₁ L₂ Ω).obj ((katoLCRes L L₁ Ω).obj M)) n x
  erw [h1, h2]
  have hL : ∀ {X Y₀ Y₁ Y₂ Y₃ : DiscreteGMod (Ω ≃ₐ[L] Ω)} (a : Abelian.Ext X Y₀ n) (b : Y₀ ⟶ Y₁)
      (c : Y₁ ⟶ Y₂) (d : Y₂ ⟶ Y₃),
      ((a.comp (Abelian.Ext.mk₀ b) (add_zero n)).comp (Abelian.Ext.mk₀ c) (add_zero n)).comp
        (Abelian.Ext.mk₀ d) (add_zero n) = a.comp (Abelian.Ext.mk₀ (b ≫ c ≫ d)) (add_zero n) := by
    intros X Y₀ Y₁ Y₂ Y₃ a b c d
    rw [Abelian.Ext.comp_assoc _ _ _ (add_zero n) (add_zero 0) (by omega), Abelian.Ext.mk₀_comp_mk₀,
      Abelian.Ext.comp_assoc _ _ _ (add_zero n) (add_zero 0) (by omega), Abelian.Ext.mk₀_comp_mk₀]
  have hR : ∀ {X Y₀ Y₁ Y₂ : DiscreteGMod (Ω ≃ₐ[L] Ω)} (a : Abelian.Ext X Y₀ n) (b : Y₀ ⟶ Y₁)
      (c : Y₁ ⟶ Y₂),
      (a.comp (Abelian.Ext.mk₀ b) (add_zero n)).comp (Abelian.Ext.mk₀ c) (add_zero n) =
        a.comp (Abelian.Ext.mk₀ (b ≫ c)) (add_zero n) := by
    intros X Y₀ Y₁ Y₂ a b c
    rw [Abelian.Ext.comp_assoc _ _ _ (add_zero n) (add_zero 0) (by omega), Abelian.Ext.mk₀_comp_mk₀]
  exact (hL _ _ _ _).trans ((congrArg (fun φ =>
    (katoLCGaloisShapiro L L₂ Ω ((katoLCRes L L₂ Ω).obj M) n x).comp (Abelian.Ext.mk₀ φ) (add_zero n))
    hmor).trans (hR _ _ _).symm)

end C3

end ZInQ.Manuscript.RC.KatoSupport
