import ZInQKernel.Contrib.RC53Assist.CentralBridge.LocalGalois

/-!
# The real places of an imaginary quadratic field impose no condition

The first continuous cohomology of a trivial group vanishes, since a `1`-cocycle vanishes at the
identity. For `k < 0` the decomposition group of `ℚ(√k)` at every real embedding is trivial, so
localization there is zero.
-/

noncomputable section

namespace ZInQ.Manuscript.RC53Assist.CentralBridge

open TauCeti TauCeti.ContCohomology
open ZInQ.Manuscript.RC53Assist.QuadraticDescent ZInQ.Manuscript.SelmerTwoPower

/-- **The first cohomology of a trivial group vanishes.** -/
theorem H1_eq_zero_of_subsingleton {G : Type*} [Monoid G] [TopologicalSpace G] [Subsingleton G]
    {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M] (x : H1 G M) : x = 0 := by
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective x
  have h1 : (c : G → M) 1 = 0 := by
    have hc := ((mem_Z1_iff.mp c.2).2 1 1)
    rw [mul_one, one_smul] at hc
    exact left_eq_add.mp hc
  have hc0 : (c : G → M) = 0 := funext fun g => by
    rw [Subsingleton.elim g 1, h1]
    rfl
  have hc' : c = 0 := Subtype.ext hc0
  rw [hc']
  rfl

/-- The decomposition group at a real embedding of an imaginary quadratic field is trivial. -/
theorem subsingleton_decomp_real {k : ℤ} (hk : k < 0) (τ : SepEmb ℚ (RealCompletion ())) :
    Subsingleton (decomp (sqrtK k) τ) := by
  have h1 : ∀ g, g ∈ decomp (sqrtK k) τ → g = 1 := fun g hg => by
    rw [decomp_sqrtK_realCompletion_eq_bot hk τ] at hg
    exact Subgroup.mem_bot.mp hg
  refine ⟨fun x y => Subtype.ext ?_⟩
  rw [h1 _ x.2, h1 _ y.2]

/-- **Localization of `ℚ(√k)`, `k < 0`, at a real embedding is zero.** -/
theorem locK_real_eq_zero {k : ℤ} (hk : k < 0) (τ : SepEmb ℚ (RealCompletion ()))
    (E : WeierstrassCurve ℚ) (z : H1 (galK (sqrtK k)) E.PointCoeff) :
    locK (sqrtK k) τ E z = 0 := by
  have := subsingleton_decomp_real hk τ
  exact H1_eq_zero_of_subsingleton _

end ZInQ.Manuscript.RC53Assist.CentralBridge
