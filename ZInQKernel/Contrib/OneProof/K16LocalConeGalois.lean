import ZInQKernel.Contrib.OneProof.K16TameRelation
import ZInQKernel.Contrib.OneProof.K16LocalConeRational

/-!
# K16 lane L4: `D_q = E_q(χ)` for the inertia group of a field, over `ℚ₂`

Manuscript (Deicyde/diophantine-z-q, commit fd94625), ¶8, tex 7272–7273: "At a good inactive
prime, `W_q = Vχ(-1)`, so `D_q = E_q(χ)` with exactly the convention of (K9)."

Setting: `InertiaValuationData K Ω O ϖ` (the inertia group `Gal(Ω/K)`), a Frobenius lift
`Φ : Ω ≃ₐ[K₀] Ω` mapping `K` into `K`, fixing `ϖ` and acting on the residue field of `O` as
`x ↦ x^q` (the tame relation is then a theorem, `htame_of_frobLift`), and `T` free of rank two
over `ℤ₂` (`T = T₂E ⊗ χ`) with trivial inertia action on every level `T / 2ⁿ T` (good reduction,
`χ` unramified at `q`) and `Fr₀` with characteristic polynomial `X² - a X + q`.

`galois_inactive_rational`: there is a generator `F` of the maximal pro-2 quotient of inertia
such that `lim_n H¹(Gal(Ω/K), T / 2ⁿ T) ≃+ T` (`tateH1Equiv`) carries the Frobenius `Φ` (computed
levelwise on cocycles, with `Fr_M = χq • Fr₀`) to `(χq * qinv) • Fr₀`, and the cone determinant
of the latter on `W_q ⊗ K'[Γ]` (`K'` any commutative `ℤ₂`-algebra, e.g. `ℚ₂`) is `E_q(χ)`.

Explicit hypotheses (printed sources not read in this lane): the characteristic polynomial of
`Fr₀`, the trivial inertia action, and the two properties of the Frobenius lift.
-/

universe u v w x y

noncomputable section

namespace ZInQ.Contrib.K16LocalCone

open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.TwoAdicCohomology ZInQ.Contrib.TwoAdicInertia
  IsLocalRing Polynomial

attribute [local instance] IsSepClosure.sep_closed

variable {K₀ : Type u} {K : Type u} {Ω : Type u} [Field K₀] [Field K] [Field Ω]
  [Algebra K₀ Ω] [Algebra K Ω] [IsSepClosure K Ω] {O : ValuationSubring Ω} {ϖ : K}

/-- **L4, good inactive prime, inertia of a field, over `K'[Γ]`.** -/
theorem galois_inactive_rational (h : InertiaValuationData K Ω O ϖ) (Φ : Ω ≃ₐ[K₀] Ω)
    (hΦK : ∀ c : K, ∃ c' : K, Φ (algebraMap K Ω c) = algebraMap K Ω c')
    (hϖ : Φ (algebraMap K Ω ϖ) = algebraMap K Ω ϖ) (q : ℕ)
    (hres : ∀ y ∈ O, O.valuation (Φ y - y ^ q) < 1)
    {T : Type w} [AddCommGroup T] [Module ℤ_[2] T] [Module.Free ℤ_[2] T] [Module.Finite ℤ_[2] T]
    [hact : ∀ n, DistribMulAction (Ω ≃ₐ[K] Ω) (levelQ (maximalIdeal ℤ_[2]) T n)]
    (htriv : ∀ n (g : Ω ≃ₐ[K] Ω) (m : levelQ (maximalIdeal ℤ_[2]) T n), g • m = m)
    (b : Module.Basis (Fin 2) ℤ_[2] T) (Fr₀ : T →ₗ[ℤ_[2]] T) (a : ℤ_[2])
    (hchar : Fr₀.charpoly = X ^ 2 - C a * X + C (q : ℤ_[2])) (χq qinv : ℤ_[2])
    (hχ : χq ^ 2 = 1) (hqinv : (q : ℤ_[2]) * qinv = 1)
    {K' : Type x} [CommRing K'] [Algebra ℤ_[2] K'] {Γ : Type y} [CommGroup Γ] (σ : Γ) :
    haveI : Algebra.IsIntegral K Ω := ⟨Algebra.IsSeparable.isIntegral K⟩
    ∃ (F : Ω ≃ₐ[K] Ω) (hq : HasTwoAdicFrobenius (kummerN K Ω ϖ h.two_ne_zero) F),
      (∀ z : seqLim (A := h1Level (Ω ≃ₐ[K] Ω) T) (h1TransLin htriv),
        ∃ hmem : (fun n => frobH1 htriv (frobConj Φ hΦK) (frobConj_continuous Φ hΦK)
            (χq • Fr₀) n (z.1 n)) ∈ seqLim (A := h1Level (Ω ≃ₐ[K] Ω) T) (h1TransLin htriv),
          tateH1Equiv hq htriv b ⟨_, hmem⟩ = ((χq * qinv) • Fr₀) (tateH1Equiv hq htriv b z)) ∧
      LinearMap.det (1 - MonoidAlgebra.single σ⁻¹ (1 : K') •
          ((χq * qinv) • Fr₀).baseChange (MonoidAlgebra K' Γ)) =
        1 - MonoidAlgebra.single σ⁻¹ (algebraMap ℤ_[2] K' (a * χq * qinv)) +
          MonoidAlgebra.single (σ⁻¹ ^ 2) (algebraMap ℤ_[2] K' qinv) ∧
      LinearMap.det (1 - MonoidAlgebra.single σ⁻¹ (1 : K') •
          ((χq * qinv) • Fr₀).baseChange (MonoidAlgebra K' Γ)) =
        eulerFactorL4 (revCharPoly (algebraMap ℤ_[2] K' (a * χq)) (algebraMap ℤ_[2] K' q))
          (algebraMap ℤ_[2] K' qinv) σ := by
  have hint : Algebra.IsIntegral K Ω := ⟨Algebra.IsSeparable.isIntegral K⟩
  obtain ⟨F, hF⟩ := exists_kummerFrobenius h
  have hq : HasTwoAdicFrobenius (kummerN K Ω ϖ h.two_ne_zero) F :=
    ⟨kummerN_normal h, fun U hU => kummerN_odd_index h U hU, hF⟩
  obtain ⟨hd1, hd2⟩ := coneDet_rational_inactive (K := K') b Fr₀ a q hchar χq qinv hχ hqinv σ
  refine ⟨F, hq, fun z => ?_, hd1, hd2⟩
  obtain ⟨hmem, he⟩ := tateH1Equiv_frob hq htriv b (frobConj Φ hΦK)
    (frobConj_continuous Φ hΦK) (χq • Fr₀) q qinv hqinv (htame_of_frobLift h Φ hΦK hϖ q hres F) z
  refine ⟨hmem, ?_⟩
  rw [he, LinearMap.smul_apply, LinearMap.smul_apply, smul_smul, mul_comm]

end ZInQ.Contrib.K16LocalCone
