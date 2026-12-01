import ZInQKernel.Contrib.OneProof.Ms7Mx.R2.ThetaCusp
import ZInQKernel.Contrib.OneProof.Ms2Constituents.Leaves

/-!
# The theta product `θ f` is a modular form of weight two

For `f` of weight `3/2`, level `4N` and character `ψ` in Shimura's sense, the product `F = θ f`
satisfies `F(γz) = ψ(d) (cz+d)² F(z)` on `Γ₀(4N)` (multiply the law for `f` by `θ(γz)`, use
`θ(γz)⁴ = (cz+d)² θ(z)⁴` and cancel `θ(z)³`). Hence `F` is invariant under the weight-two slash
action of `Γ₁(4N)`, it is holomorphic on `ℍ`, and at every cusp `(cz+d)^{-2} θ(Az) f(Az)` is
bounded by `|θ(Az)| = O(|cz+d|^{1/2})` and `|f(Az)| = O(|cz+d|^{3/2})`. The theta transformation
law on `Γ₀(4)` is taken as a hypothesis.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R2

open UpperHalfPlane CongruenceSubgroup ModularForm
open ZInQ.Contrib.OneProof.Ms7Mx.R2.Cusp
open ZInQ.Contrib.OneProof.Ms3HalfWeight (ThetaMultiplierLaw)
open ZInQ.Manuscript.RC.Ms2Constituents (cd ThreeHalvesForm)
open scoped MatrixGroups Manifold

lemma mem_gamma0_four {N : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 (4 * N)) : γ ∈ Gamma0 4 := by
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hγ ⊢
  exact dvd_trans ⟨(N : ℤ), by push_cast; ring⟩ hγ

/-- `θ(γz) f(γz) = ψ(d) (cz+d)² θ(z) f(z)` on `Γ₀(4N)`. -/
theorem theta_mul_transform (hθ : ThetaMultiplierLaw) {N : ℕ} {ψ : DirichletCharacter ℂ (4 * N)}
    (f : ThreeHalvesForm N ψ) (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 (4 * N)) (z : ℍ) :
    ZInQ.Manuscript.RC.Ms2Constituents.theta (γ • z) * f.toFun (γ • z) =
      ψ (γ 1 1 : ZMod (4 * N)) * cd γ z ^ 2 *
        (ZInQ.Manuscript.RC.Ms2Constituents.theta z * f.toFun z) :=
  thetaH_mul_transform hθ f.holo (mem_gamma0_four hγ) _ (f.transform γ hγ) z

/-- **The theta product.** Given the theta transformation law on `Γ₀(4)`, for every form `f` of
weight `3/2`, level `4N` and character `ψ`, the product `θ f` is a modular form of weight two on
`Γ₁(4N)` with character `ψ` on `Γ₀(4N)`. -/
theorem shimuraThetaProduct_of_thetaLaw
    (hθ : ZInQ.Contrib.OneProof.Ms3HalfWeight.ThetaMultiplierLaw) :
    ZInQ.Manuscript.RC.Ms2Constituents.ShimuraThetaProduct := by
  intro N _ ψ f
  have htr := theta_mul_transform hθ f
  refine ⟨{ toFun := fun z => ZInQ.Manuscript.RC.Ms2Constituents.theta z * f.toFun z
            slash_action_eq' := ?_
            holo' := ?_
            bdd_at_cusps' := ?_ }, fun z => rfl, fun γ hγ z => htr γ hγ z⟩
  · intro g hg
    obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.1 hg
    have h1 : γ ∈ Gamma0 (4 * N) := Gamma1_in_Gamma0 _ hγ
    have hd : ((γ 1 1 : ℤ) : ZMod (4 * N)) = 1 := ((Gamma1_mem _ γ).1 hγ).2.1
    funext z
    show ((fun z => ZInQ.Manuscript.RC.Ms2Constituents.theta z * f.toFun z) ∣[(2 : ℤ)] γ) z =
      ZInQ.Manuscript.RC.Ms2Constituents.theta z * f.toFun z
    rw [slash_action_eq'_iff, htr γ h1 z, hd, map_one, one_mul,
      show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
    rfl
  · exact mdifferentiable_thetaH.mul f.holo
  · intro c hc
    have hc' : IsCusp c (Matrix.SpecialLinearGroup.mapGL ℝ).range :=
      hc.mono (Subgroup.map_le_range _ _)
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc']
    intro A _
    convert isBoundedAtImInfty_thetaH_mul hθ f.cusp A using 1
    funext z
    rw [SL_slash_apply, ModularGroup.denom_apply]
    rfl

end ZInQ.Contrib.OneProof.Ms7Mx.R2
