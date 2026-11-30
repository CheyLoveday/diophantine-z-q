import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosCentral

/-!
# Appendix E: transporting the central conjunct to the six-term objects

* `EvenCommonModel.CentralAt.transport` (PROVED): the central conjunct moves along linear
  equivalences `P₀ ≃ P₁`, `H2₀ ≃ H2₁` (the determinant element by `⋀²(ℚ₂ ⊗ f)`).
* `EvenPosModel.TwoTermNorm.centralAt_of_equiv` (PROVED): the central conjunct at given objects
  `P₁, H2₁, a₁, b₁, p₁, lH2` (the six-term objects `C.P, C.H2p, C.a t₀, b, C.p₀, C.lH2p` at the
  consumer), from identifications `P₁ ≃ H¹(P ⊗ ℤ₂)`, `H2₁ ≃ H²(P ⊗ ℤ₂)` carrying `a₁, b₁` to the
  images of `aΛ, bΛ`, the finite length of `H2₁`, and `p₁ = 0`.
-/

open scoped TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open CategoryTheory ZInQ.Manuscript.RC.Even.Outer

section Transport

variable {A : Subring (PowerSeries ℚ_[2])} {nb cE : ℕ} {M : EvenWedgeModel A nb cE}
  {hΛ : ∀ l : PowerSeries ℤ_[2], coeLam l ∈ A} {ΛG : Type} [CommRing ΛG]
  {toOuter : ΛG →+* LamTwoGroupRing nb}

/-- `⋀²(ℚ₂ ⊗ f)` for a linear equivalence `f`. -/
abbrev wedgeBC {P₀ P₁ : Type} [AddCommGroup P₀] [Module ℤ_[2] P₀] [AddCommGroup P₁]
    [Module ℤ_[2] P₁] (f : P₀ ≃ₗ[ℤ_[2]] P₁) :
    ⋀[ℚ_[2]]^2 (ℚ_[2] ⊗[ℤ_[2]] P₀) →ₗ[ℚ_[2]] ⋀[ℚ_[2]]^2 (ℚ_[2] ⊗[ℤ_[2]] P₁) :=
  exteriorPower.map 2 (LinearEquiv.baseChange ℤ_[2] ℚ_[2] P₀ P₁ f).toLinearMap

theorem wedgeBC_ιMulti {P₀ P₁ : Type} [AddCommGroup P₀] [Module ℤ_[2] P₀] [AddCommGroup P₁]
    [Module ℤ_[2] P₁] (f : P₀ ≃ₗ[ℤ_[2]] P₁) (u v : P₀) :
    wedgeBC f (exteriorPower.ιMulti ℚ_[2] 2 ![(1 : ℚ_[2]) ⊗ₜ[ℤ_[2]] u, 1 ⊗ₜ[ℤ_[2]] v]) =
      exteriorPower.ιMulti ℚ_[2] 2 ![(1 : ℚ_[2]) ⊗ₜ[ℤ_[2]] f u, 1 ⊗ₜ[ℤ_[2]] f v] := by
  rw [wedgeBC, exteriorPower.map_apply_ιMulti]
  congr 1
  funext k
  fin_cases k
  · simp
  · simp

theorem wedgeBC_injective {P₀ P₁ : Type} [AddCommGroup P₀] [Module ℤ_[2] P₀] [AddCommGroup P₁]
    [Module ℤ_[2] P₁] (f : P₀ ≃ₗ[ℤ_[2]] P₁) : Function.Injective (wedgeBC f) := by
  apply exteriorPower.map_injective (LinearEquiv.baseChange ℤ_[2] ℚ_[2] P₁ P₀ f.symm).toLinearMap
  apply TensorProduct.AlgebraTensorModule.ext
  intro a p
  simp

theorem torsion_map_equiv {P₀ P₁ : Type} [AddCommGroup P₀] [Module ℤ_[2] P₀] [AddCommGroup P₁]
    [Module ℤ_[2] P₁] (f : P₀ ≃ₗ[ℤ_[2]] P₁) {w : P₀}
    (hw : f w ∈ Submodule.torsion ℤ_[2] P₁) : w ∈ Submodule.torsion ℤ_[2] P₀ := by
  obtain ⟨r, hr⟩ := (Submodule.mem_torsion_iff _).mp hw
  refine (Submodule.mem_torsion_iff _).mpr ⟨r, ?_⟩
  apply f.injective
  rw [map_zero, ← hr]
  exact map_smul f (r : ℤ_[2]) w

/-- **Transport of the central conjunct** (PROVED) along `f : P₀ ≃ P₁`, `g : H2₀ ≃ H2₁`. -/
def EvenCommonModel.CentralAt.transport {E : EvenCommonModel M hΛ ΛG toOuter}
    {x : Fin nb → ZMod 2} {σ₀ : ΛG →+* ℤ_[2]} {P₀ : Type} [AddCommGroup P₀] [Module ℤ_[2] P₀]
    {H2₀ : Type} [AddCommGroup H2₀] [Module ℤ_[2] H2₀] {a₀ b₀ : P₀} {p₀ lH2 : ℕ}
    (C : E.CentralAt x σ₀ P₀ H2₀ a₀ b₀ p₀ lH2) {P₁ : Type} [AddCommGroup P₁] [Module ℤ_[2] P₁]
    {H2₁ : Type} [AddCommGroup H2₁] [Module ℤ_[2] H2₁] (f : P₀ ≃ₗ[ℤ_[2]] P₁)
    (g : H2₀ ≃ₗ[ℤ_[2]] H2₁) : E.CentralAt x σ₀ P₁ H2₁ (f a₀) (f b₀) p₀ lH2 where
  eP := C.eP.trans f
  eH2 := C.eH2.trans g
  θ₀ := wedgeBC f C.θ₀
  θ₀_ne := fun h0 => C.θ₀_ne (wedgeBC_injective f (h0.trans (map_zero _).symm))
  hKM := by
    intro e₁ e₂ hgen
    have hgen' : ∀ v : P₀, ∃ c₁ c₂ : ℤ_[2],
        v - (c₁ • f.symm e₁ + c₂ • f.symm e₂) ∈ Submodule.torsion ℤ_[2] P₀ := by
      intro v
      obtain ⟨c₁, c₂, hc⟩ := hgen (f v)
      refine ⟨c₁, c₂, torsion_map_equiv f ?_⟩
      rw [map_sub, map_add, map_smul, map_smul, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply]
      exact hc
    obtain ⟨c₀, hc₀, hθ, hv⟩ := C.hKM (f.symm e₁) (f.symm e₂) hgen'
    refine ⟨c₀, hc₀, ?_, hv⟩
    have h1 := congrArg (wedgeBC f) hθ
    rw [map_smul, wedgeBC_ιMulti, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h1
    exact h1
  hwedge := by
    have h1 := congrArg (wedgeBC f) C.hwedge
    rw [map_smul, map_smul, wedgeBC_ιMulti] at h1
    exact h1

end Transport

section Wire

attribute [local instance] Nat.fact_prime_two

/-- **The central conjunct at given objects** (PROVED): from identifications
`eP : P₁ ≃ H¹(P ⊗_{σ₀} ℤ₂)` and `eH : H2₁ ≃ H²(P ⊗_{σ₀} ℤ₂)` with `eP a₁ = a₀`, `eP b₁ = b₀` (the
images of `aΛ, bΛ`), the length `ℓ H2₁ = lH2` and `p₁ = 0`. At the consumer: `P₁ = C.P`,
`H2₁ = C.H2p`, `a₁ = C.a t₀`, `b₁ = b`, `p₁ = C.p₀` (`= 0`), `lH2 = C.lH2p` (`C.lenH2p`). -/
theorem EvenPosModel.TwoTermNorm.centralAt_of_equiv {A : Subring (PowerSeries ℚ_[2])} {nb : ℕ}
    {hΛ : ∀ l : PowerSeries ℤ_[2], coeLam l ∈ A}
    {Pm : EvenPosModel hΛ (LamGroupRing nb) (lamGroupToOuter nb)} (N : Pm.TwoTermNorm) (cE : ℕ)
    (x : Fin nb → ZMod 2) {P₁ : Type} [AddCommGroup P₁] [Module ℤ_[2] P₁] {H2₁ : Type}
    [AddCommGroup H2₁] [Module ℤ_[2] H2₁] (a₁ b₁ : P₁) (p₁ lH2 : ℕ)
    (eP : P₁ ≃ₗ[ℤ_[2]] (baseChangeComplex (S := ℤ_[2]) (centralSpec x) Pm.P).homology 1)
    (eH : H2₁ ≃ₗ[ℤ_[2]] (baseChangeComplex (S := ℤ_[2]) (centralSpec x) Pm.P).homology 2)
    (ha : eP a₁ = (twoTermHomologyOneEquiv _).symm (innerUnitH1 ℤ_[2] (centralSpec x) Pm.P Pm.aΛ))
    (hb : eP b₁ = (twoTermHomologyOneEquiv _).symm (innerUnitH1 ℤ_[2] (centralSpec x) Pm.P Pm.bΛ))
    (hlen : Module.length ℤ_[2] H2₁ = lH2) (hp : p₁ = 0) :
    Nonempty ((Pm.native cE).toCommon.CentralAt x (centralSpec x) P₁ H2₁ a₁ b₁ p₁ lH2) := by
  have hlen' : Module.length ℤ_[2]
      ((baseChangeComplex (S := ℤ_[2]) (centralSpec x) Pm.P).homology 2) = lH2 := by
    rw [← eH.length_eq, hlen]
  obtain ⟨C⟩ := N.centralAt_lamGroup cE x lH2 hlen'
  have C' := C.transport eP.symm eH.symm
  rw [← ha, ← hb, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at C'
  subst hp
  exact ⟨C'⟩

end Wire

end ZInQ.Manuscript.RC.Even.AppE

end
