import ZInQKernel.Contrib.OneProof.Ms7Mx.R17.PTCup1

/-!
# The global adjoint on `Ш²(A) × Ш¹(A')`

For `a ∈ Z²(A)` and a compact `1`-cocycle `(x', y')` (so `res x' = ∂y'`), the global adjoint
evaluates to the printed value `Σ_v t_v(y'_v ∪ a_v − z'_v)` of NSW p. 488, `∂z' = x' ∪ a`. The
global cup in the adjoint comes in the order `a ∪ x'`; the cup-one cochain `h` with
`∂h = a ∪ x' − x' ∪ a` and `res h = res a ∪ y' − y' ∪ res a` converts it.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R17.PTSha2

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Contrib.CloudB3RC53.SwitchInputs
open ZInQ.Contrib.RC53Assist.IntegralDuality
open ZInQ.Contrib.OneProof.Ms7Mx.R17.NSWPT ZInQ.Contrib.OneProof.Ms7Mx.R17.PTTrace
open ZInQ.Contrib.OneProof.Ms7Mx.R17.PTSha1 ZInQ.Contrib.OneProof.Ms7Mx.R17.PTCup1

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  {A A' T : Type}
  [AddCommGroup A] [Module (ZMod 2) A] [DistribMulAction (GKS K S) A]
  [SMulCommClass (GKS K S) (ZMod 2) A] [TopologicalSpace A] [ContinuousAdd A]
  [ContinuousConstSMul (ZMod 2) A] [ContinuousSMul (GKS K S) A]
  [AddCommGroup A'] [Module (ZMod 2) A'] [DistribMulAction (GKS K S) A']
  [SMulCommClass (GKS K S) (ZMod 2) A'] [TopologicalSpace A'] [ContinuousAdd A']
  [ContinuousConstSMul (ZMod 2) A'] [ContinuousSMul (GKS K S) A']
  [AddCommGroup T] [Module (ZMod 2) T] [DistribMulAction (GKS K S) T]
  [SMulCommClass (GKS K S) (ZMod 2) T] [TopologicalSpace T]
  [ContinuousAdd T] [ContinuousConstSMul (ZMod 2) T] [ContinuousSMul (GKS K S) T]
  (β : A →ₗ[ZMod 2] A' →ₗ[ZMod 2] T)
  (hβ : ∀ (g : GKS K S) (a : A) (b : A'), β (g • a) (g • b) = g • β a b)
  (hβc : Continuous fun x : A × A' => β x.1 x.2)

/-- **The adjoint on `Ш²(A) × Ш¹(A')` is the printed value.** -/
theorem phi_sha21 [Finite (Places K S)] (t : ∀ v : Places K S, (lc K S T v).X 2 →ₗ[ZMod 2] ZMod 2)
    (tr : (coneCx (Qd β hβ hβc).resE).X 3 →ₗ[ZMod 2] ZMod 2)
    (htr : ∀ z, tr ((coneCx (Qd β hβ hβc).resE).d 2 3 rfl z) = 0)
    (hnorm : ∀ u : (lo K S T).X 2, IsCoc _ 2 u → lam β hβ hβc tr u = ∑ᶠ v, t v (u v))
    (a : (gl K S A).X 2) (ha : IsCoc _ 2 a)
    (x' : (gl K S A').X 1) (hx' : IsCoc _ 1 x') (y' : (lo K S A').X 0)
    (hy : (lo K S A').d 0 1 rfl y' = (rs K S A').f 1 1 rfl x')
    (z' : (gl K S T).X 2)
    (hz : (gl K S T).d 2 3 rfl z' = (globalPair (ZMod 2) (GKS K S) β.flip (fun g b a => hβ g a b)
      (hβc.comp continuous_swap)).P 1 2 3 rfl x' a) :
    asDual ((globalDualityMap (Qd β hβ hβc) tr htr).f 2 2 rfl a)
        ((x', y') : (Cc (K := K) (S := S) (A' := A')).X (3 - 2)) =
      xi' β hβ hβc t 0 2 rfl y' ((rs K S A).f 2 2 rfl a) -
        ∑ᶠ v, t v ((rs K S T).f 2 2 rfl z' v) := by
  set LP := localSumPair (ZMod 2) (GKS K S) (fun v : Places K S => Gloc K v.1)
    (fun v => locMap K S v.1) β hβ hβc with hLP
  set LPf := localSumPair (ZMod 2) (GKS K S) (fun v : Places K S => Gloc K v.1)
    (fun v => locMap K S v.1) β.flip (fun g b a => hβ g a b) (hβc.comp continuous_swap) with hLPf
  set z : (gl K S T).X 2 := z' + cup1 β hβc a x' with hzdef
  have hdz : (gl K S T).d 2 3 rfl z = (globalPair (ZMod 2) (GKS K S) β hβ hβc).P 2 1 3 rfl a x' := by
    rw [hzdef, map_add, hz, d_cup1 β hβ hβc a ha x' hx', add_sub_cancel]
  -- the local cocycle
  set w : (lo K S T).X 2 := LPf.P 0 2 2 rfl y' ((rs K S A).f 2 2 rfl a) +
    (rs K S T).f 2 2 rfl z' with hw
  have hwc : IsCoc _ 2 w := by
    show (lo K S T).d 2 3 rfl w = 0
    have h1 := LPf.leib 0 1 2 3 2 3 rfl rfl rfl rfl y' ((rs K S A).f 2 2 rfl a)
    rw [hy] at h1
    have hra : (lo K S A).d 2 3 rfl ((rs K S A).f 2 2 rfl a) = 0 := by
      rw [← (rs K S A).comm 2 3 2 3 rfl rfl rfl rfl a]
      have ha' : (gl K S A).d 2 3 rfl a = 0 := ha
      rw [ha', map_zero]
    rw [hra, map_zero, smul_zero, add_zero] at h1
    have h2 : (lo K S T).d 2 3 rfl ((rs K S T).f 2 2 rfl z') =
        (rs K S T).f 3 3 rfl ((globalPair (ZMod 2) (GKS K S) β.flip (fun g b a => hβ g a b)
          (hβc.comp continuous_swap)).P 1 2 3 rfl x' a) := by
      rw [← hz, (rs K S T).comm 2 3 2 3 rfl rfl rfl rfl z']
    rw [hw, map_add, h1, h2, res_cup β.flip (fun g b a => hβ g a b) (hβc.comp continuous_swap)
      1 2 3 rfl x' a, add_self_two]
  refine (globalDualityMap_evaluation (Qd β hβ hβc) tr htr 2 a x' y').trans ?_
  have hsplit : @id ((coneCx (Qd β hβ hβc).resE).X 3)
      (((Qd β hβ hβc).cupG.P 2 (3 - 2) 3 (by omega) a x',
        sgn 2 • (Qd β hβ hβc).cupL.P 2 (3 - 2 - 1) (3 - 1) (by omega)
          ((selData (ZMod 2) (GKS K S) (fun v : Places K S => Gloc K v.1)
            (fun v => locMap K S v.1) A
            (strictConditions (ZMod 2) (GKS K S) (fun v : Places K S => Gloc K v.1)
              (fun v => locMap K S v.1) A)).res.f 2 2 rfl a) y') :
        coneT (Qd β hβ hβc).resE 3) =
      (coneCx (Qd β hβ hβc).resE).d 2 3 rfl ((z, 0) : coneT (Qd β hβ hβc).resE 2) +
        @id ((coneCx (Qd β hβ hβc).resE).X 3)
          ((0, (truncSub (lo K S T) 2).mkQ w) : coneT (Qd β hβ hβc).resE 3) := by
    rw [cone_d_c_zero, hdz]
    refine Prod.ext ?_ ?_
    · change (globalPair (ZMod 2) (GKS K S) β hβ hβc).P 2 1 3 rfl a x' =
        (globalPair (ZMod 2) (GKS K S) β hβ hβc).P 2 1 3 rfl a x' + 0
      rw [add_zero]
    · change sgn 2 • (truncSub (lo K S T) 2).mkQ (LP.P 2 0 2 rfl ((rs K S A).f 2 2 rfl a) y') =
        (truncSub (lo K S T) 2).mkQ ((rs K S T).f 2 2 rfl z) +
          (truncSub (lo K S T) 2).mkQ w
      rw [sgn_smul_two, ← map_add]
      congr 1
      rw [hzdef, map_add, res_cup1 β hβ hβc a x' y' hy, hw]
      rw [show (rs K S T).f 2 2 rfl z' + (LP.P 2 0 2 rfl ((rs K S A).f 2 2 rfl a) y' -
          LPf.P 0 2 2 rfl y' ((rs K S A).f 2 2 rfl a)) +
          (LPf.P 0 2 2 rfl y' ((rs K S A).f 2 2 rfl a) + (rs K S T).f 2 2 rfl z') =
          LP.P 2 0 2 rfl ((rs K S A).f 2 2 rfl a) y' +
            ((rs K S T).f 2 2 rfl z' + (rs K S T).f 2 2 rfl z') by abel,
        add_self_two]
      exact (add_zero _).symm
  change tr (@id ((coneCx (Qd β hβ hβc).resE).X 3) _) = _
  rw [hsplit, map_add]
  refine (congrArg (fun r => r + _) (htr _)).trans ?_
  rw [zero_add]
  change lam β hβ hβc tr w = _
  rw [hnorm w hwc]
  have hsum : ∀ v, t v (w v) = t v (LPf.P 0 2 2 rfl y' ((rs K S A).f 2 2 rfl a) v) +
      t v ((rs K S T).f 2 2 rfl z' v) := fun v => map_add _ _ _
  simp only [hsum]
  rw [finsum_add_distrib (Set.toFinite _) (Set.toFinite _), sub_two]
  rfl

end ZInQ.Contrib.OneProof.Ms7Mx.R17.PTSha2
