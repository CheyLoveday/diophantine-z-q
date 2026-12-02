import ZInQKernel.Contrib.OneProof.Ms7Mx.R17.NSWPoitouTate

/-!
# The local duality pairing vanishes on a coboundary against a cocycle

If the local invariants kill coboundaries, the value `Σ_v t_v(p_v ∪ q_v)` is zero as soon as one
argument is a coboundary and the other a cocycle (Leibniz rule).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R17.PTXi

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.OneProof.Ms7Mx.R17.NSWPT

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  {A A' T : Type}
  [AddCommGroup A] [Module (ZMod 2) A] [DistribMulAction (GKS K S) A]
  [SMulCommClass (GKS K S) (ZMod 2) A] [TopologicalSpace A] [ContinuousAdd A]
  [ContinuousConstSMul (ZMod 2) A] [ContinuousSMul (GKS K S) A]
  [AddCommGroup A'] [Module (ZMod 2) A'] [DistribMulAction (GKS K S) A']
  [SMulCommClass (GKS K S) (ZMod 2) A'] [TopologicalSpace A'] [ContinuousAdd A']
  [ContinuousConstSMul (ZMod 2) A'] [ContinuousSMul (GKS K S) A']
  [AddCommGroup T] [Module (ZMod 2) T] [DistribMulAction (GKS K S) T]
  [SMulCommClass (GKS K S) (ZMod 2) T] [TopologicalSpace T] [ContinuousAdd T]
  [ContinuousConstSMul (ZMod 2) T] [ContinuousSMul (GKS K S) T]
  (β : A →ₗ[ZMod 2] A' →ₗ[ZMod 2] T)
  (hβ : ∀ (g : GKS K S) (a : A) (b : A'), β (g • a) (g • b) = g • β a b)
  (hβc : Continuous fun x : A × A' => β x.1 x.2)
  (t : ∀ v : Places K S, (lc K S T v).X 2 →ₗ[ZMod 2] ZMod 2)

/-- The sum of local invariants kills a local coboundary. -/
theorem sum_t_d (ht : ∀ v (y : (lc K S T v).X 1), t v ((lc K S T v).d 1 2 rfl y) = 0)
    (z : (lo K S T).X 1) : ∑ᶠ v, t v ((lo K S T).d 1 2 rfl z v) = 0 := by
  have h : ∀ v, t v ((lo K S T).d 1 2 rfl z v) = 0 := fun v => ht v (z v)
  simp only [h, finsum_zero]

include hβ hβc in
/-- **Coboundary on the left.** -/
theorem xi_cob_left (ht : ∀ v (y : (lc K S T v).X 1), t v ((lc K S T v).d 1 2 rfl y) = 0)
    (i j : ℤ) (h : i + j = 2) (w : (lo K S A).X (i - 1)) (q : (lo K S A').X j)
    (hq : IsCoc _ j q) :
    xi β hβ hβc t i j h ((lo K S A).d (i - 1) i (sub_add_cancel i 1) w) q = 0 := by
  have hl := (localSumPair (ZMod 2) (GKS K S) (fun v : Places K S => Gloc K v.1)
    (fun v => locMap K S v.1) β hβ hβc).leib (i - 1) i j (j + 1) 1 2 (by omega)
    (sub_add_cancel i 1) rfl rfl w q
  unfold IsCoc at hq
  rw [hq, map_zero, smul_zero, add_zero] at hl
  unfold xi
  rw [← hl]
  exact sum_t_d t ht _

include hβ hβc in
/-- **Coboundary on the right.** -/
theorem xi_cob_right (ht : ∀ v (y : (lc K S T v).X 1), t v ((lc K S T v).d 1 2 rfl y) = 0)
    (i j : ℤ) (h : i + j = 2) (p : (lo K S A).X i) (hp : IsCoc _ i p)
    (w : (lo K S A').X (j - 1)) :
    xi β hβ hβc t i j h p ((lo K S A').d (j - 1) j (sub_add_cancel j 1) w) = 0 := by
  have hl := (localSumPair (ZMod 2) (GKS K S) (fun v : Places K S => Gloc K v.1)
    (fun v => locMap K S v.1) β hβ hβc).leib i (i + 1) (j - 1) j 1 2 (by omega)
    rfl (sub_add_cancel j 1) rfl p w
  unfold IsCoc at hp
  rw [hp, map_zero, LinearMap.zero_apply, zero_add] at hl
  have key : ∀ v, t v (((localSumPair (ZMod 2) (GKS K S) (fun v : Places K S => Gloc K v.1)
      (fun v => locMap K S v.1) β hβ hβc).P i j 2 h p
        ((lo K S A').d (j - 1) j (sub_add_cancel j 1) w)) v) = 0 := by
    intro v
    have hv0 := congrArg (fun z => t v (z v)) hl
    have hv := (hv0.symm.trans (ht v _)).symm
    have hs : sgn i = 1 ∨ sgn i = -1 := by
      unfold sgn
      rcases Int.units_eq_one_or i.negOnePow with h1 | h1 <;> simp [h1]
    rcases hs with h1 | h1
    · rw [h1, one_smul] at hv
      exact hv.symm
    · rw [h1, neg_smul, one_smul] at hv
      change 0 = t v (-(_ : (lc K S T v).X 2)) at hv
      rw [map_neg] at hv
      exact neg_eq_zero.mp hv.symm
  unfold xi
  simp only [key, finsum_zero]

end ZInQ.Contrib.OneProof.Ms7Mx.R17.PTXi
