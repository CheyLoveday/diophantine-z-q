import ZInQKernel.Contrib.OneProof.Ms7Mx.R17.PTTrace
import ZInQKernel.Contrib.OneProof.Ms7Mx.R17.PTXi
import ZInQKernel.Contrib.RC53Assist.IntegralDuality.GlobalDualityEvaluation

/-!
# The global adjoint on `Ш¹(A) × Ш²(A')`

For `a ∈ Z¹(A)` with `res a = ∂η` and a compact `2`-cocycle `(x', y'')` (so `res x' = ∂y''`), the
global adjoint evaluates to the printed value `Σ_v t_v(η_v ∪ x'_v − z_v)`, `∂z = a ∪ x'`.
Everything is over `ℤ/2`, where signs do not matter.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R17.PTSha1

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Contrib.CloudB3RC53.SwitchInputs
open ZInQ.Contrib.RC53Assist.IntegralDuality
open ZInQ.Contrib.OneProof.Ms7Mx.R17.NSWPT ZInQ.Contrib.OneProof.Ms7Mx.R17.PTTrace

section Two

variable {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]

theorem add_self_two (x : M) : x + x = 0 := by
  rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 from rfl, zero_smul]

theorem neg_two (x : M) : -x = x := by
  rw [neg_eq_iff_add_eq_zero, add_self_two]

theorem sub_two (x y : M) : x - y = x + y := by
  rw [sub_eq_add_neg, neg_two]

theorem sgn_smul_two (i : ℤ) (x : M) : sgn i • x = x := by
  unfold sgn
  rcases Int.units_eq_one_or i.negOnePow with h | h
  · rw [h, Units.val_one, one_smul]
  · rw [h, Units.val_neg, Units.val_one, neg_smul, one_smul, neg_two]

end Two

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

/-- Restriction commutes with cup products. -/
theorem res_cup (p q n : ℤ) (h : p + q = n) (a : (gl K S A).X p) (b : (gl K S A').X q) :
    (rs K S T).f n n rfl ((globalPair (ZMod 2) (GKS K S) β hβ hβc).P p q n h a b) =
      (localSumPair (ZMod 2) (GKS K S) (fun v : Places K S => Gloc K v.1)
        (fun v => locMap K S v.1) β hβ hβc).P p q n h ((rs K S A).f p p rfl a)
        ((rs K S A').f q q rfl b) :=
  (genuinePairData (ZMod 2) (GKS K S) (fun v : Places K S => Gloc K v.1)
    (fun v => locMap K S v.1) β hβ hβc _ _
    (strictIsotropy (ZMod 2) (GKS K S) (fun v : Places K S => Gloc K v.1)
      (fun v => locMap K S v.1) β hβ hβc)).compat p q n p q n h h rfl rfl rfl a b

/-- The compactly supported cochains of `A'`. -/
abbrev Cc := compactCx (selData (ZMod 2) (GKS K S) (fun v : Places K S => Gloc K v.1)
  (fun v => locMap K S v.1) A'
  (strictConditions (ZMod 2) (GKS K S) (fun v : Places K S => Gloc K v.1)
    (fun v => locMap K S v.1) A'))

/-- **The adjoint on `Ш¹(A) × Ш²(A')` is the printed value.** -/
theorem phi_sha12 [Finite (Places K S)] (t : ∀ v : Places K S, (lc K S T v).X 2 →ₗ[ZMod 2] ZMod 2)
    (tr : (coneCx (Qd β hβ hβc).resE).X 3 →ₗ[ZMod 2] ZMod 2)
    (htr : ∀ z, tr ((coneCx (Qd β hβ hβc).resE).d 2 3 rfl z) = 0)
    (hnorm : ∀ u : (lo K S T).X 2, IsCoc _ 2 u → lam β hβ hβc tr u = ∑ᶠ v, t v (u v))
    (a : (gl K S A).X 1) (η : (lo K S A).X 0)
    (hη : (lo K S A).d 0 1 rfl η = (rs K S A).f 1 1 rfl a)
    (x' : (gl K S A').X 2) (hx' : IsCoc _ 2 x') (y'' : (lo K S A').X 1)
    (hy : (lo K S A').d 1 2 rfl y'' = (rs K S A').f 2 2 rfl x')
    (z : (gl K S T).X 2)
    (hz : (gl K S T).d 2 3 rfl z = (globalPair (ZMod 2) (GKS K S) β hβ hβc).P 1 2 3 rfl a x') :
    asDual ((globalDualityMap (Qd β hβ hβc) tr htr).f 1 1 rfl a)
        ((x', y'') : (Cc (K := K) (S := S) (A' := A')).X (3 - 1)) =
      xi β hβ hβc t 0 2 rfl η ((rs K S A').f 2 2 rfl x') -
        ∑ᶠ v, t v ((rs K S T).f 2 2 rfl z v) := by
  set LP := localSumPair (ZMod 2) (GKS K S) (fun v : Places K S => Gloc K v.1)
    (fun v => locMap K S v.1) β hβ hβc with hLP
  -- the local cocycle
  set w : (lo K S T).X 2 := LP.P 0 2 2 rfl η ((rs K S A').f 2 2 rfl x') +
    (rs K S T).f 2 2 rfl z with hw
  set dd : (lo K S T).X 2 := (lo K S T).d 1 2 rfl (LP.P 0 1 1 rfl η y'') with hdd
  have hleib := LP.leib 0 1 1 2 1 2 rfl rfl rfl rfl η y''
  rw [hη, hy] at hleib
  have hwc : IsCoc _ 2 w := by
    show (lo K S T).d 2 3 rfl w = 0
    have h1 := LP.leib 0 1 2 3 2 3 rfl rfl rfl rfl η ((rs K S A').f 2 2 rfl x')
    rw [hη] at h1
    have hrx : (lo K S A').d 2 3 rfl ((rs K S A').f 2 2 rfl x') = 0 := by
      rw [← (rs K S A').comm 2 3 2 3 rfl rfl rfl rfl x']
      have hx'' : (gl K S A').d 2 3 rfl x' = 0 := hx'
      rw [hx'', map_zero]
    rw [hrx, map_zero, smul_zero, add_zero] at h1
    have h2 : (lo K S T).d 2 3 rfl ((rs K S T).f 2 2 rfl z) =
        (rs K S T).f 3 3 rfl ((globalPair (ZMod 2) (GKS K S) β hβ hβc).P 1 2 3 rfl a x') := by
      rw [← hz, (rs K S T).comm 2 3 2 3 rfl rfl rfl rfl z]
    rw [hw, map_add, h1, h2, res_cup β hβ hβc 1 2 3 rfl a x', add_self_two]
  -- the cone element splits as a coboundary plus `(0, dd + w)`
  refine (globalDualityMap_evaluation (Qd β hβ hβc) tr htr 1 a x' y'').trans ?_
  have hsplit : @id ((coneCx (Qd β hβ hβc).resE).X 3)
      (((Qd β hβ hβc).cupG.P 1 (3 - 1) 3 (by omega) a x',
        sgn 1 • (Qd β hβ hβc).cupL.P 1 (3 - 1 - 1) (3 - 1) (by omega)
          ((selData (ZMod 2) (GKS K S) (fun v : Places K S => Gloc K v.1)
            (fun v => locMap K S v.1) A
            (strictConditions (ZMod 2) (GKS K S) (fun v : Places K S => Gloc K v.1)
              (fun v => locMap K S v.1) A)).res.f 1 1 rfl a) y'') :
        coneT (Qd β hβ hβc).resE 3) =
      (coneCx (Qd β hβ hβc).resE).d 2 3 rfl ((z, 0) : coneT (Qd β hβ hβc).resE 2) +
        @id ((coneCx (Qd β hβ hβc).resE).X 3)
          ((0, (truncSub (lo K S T) 2).mkQ (dd + w)) : coneT (Qd β hβ hβc).resE 3) := by
    rw [cone_d_c_zero, hz]
    refine Prod.ext ?_ ?_
    · change (globalPair (ZMod 2) (GKS K S) β hβ hβc).P 1 2 3 rfl a x' =
        (globalPair (ZMod 2) (GKS K S) β hβ hβc).P 1 2 3 rfl a x' + 0
      rw [add_zero]
    · change sgn 1 • (truncSub (lo K S T) 2).mkQ (LP.P 1 1 2 rfl ((rs K S A).f 1 1 rfl a) y'') =
        (truncSub (lo K S T) 2).mkQ ((rs K S T).f 2 2 rfl z) +
          (truncSub (lo K S T) 2).mkQ (dd + w)
      rw [sgn_smul_two, ← map_add]
      congr 1
      have e1 : LP.P 1 1 2 rfl ((rs K S A).f 1 1 rfl a) y'' =
          dd - sgn 0 • LP.P 0 2 2 rfl η ((rs K S A').f 2 2 rfl x') := by
        rw [hdd, hleib, add_sub_cancel_right]
      rw [e1, sgn_smul_two, sub_two, hw,
        show (rs K S T).f 2 2 rfl z + (dd + (LP.P 0 2 2 rfl η ((rs K S A').f 2 2 rfl x') +
          (rs K S T).f 2 2 rfl z)) = dd + LP.P 0 2 2 rfl η ((rs K S A').f 2 2 rfl x') +
            ((rs K S T).f 2 2 rfl z + (rs K S T).f 2 2 rfl z) by abel,
        add_self_two, add_zero]
  change tr (@id ((coneCx (Qd β hβ hβc).resE).X 3) _) = _
  rw [hsplit, map_add]
  refine (congrArg (fun r => r + _) (htr _)).trans ?_
  rw [zero_add]
  change lam β hβ hβc tr (dd + w) = _
  rw [map_add, hdd, lam_d, zero_add, hnorm w hwc]
  have hsum : ∀ v, t v (w v) = t v (LP.P 0 2 2 rfl η ((rs K S A').f 2 2 rfl x') v) +
      t v ((rs K S T).f 2 2 rfl z v) := fun v => map_add _ _ _
  simp only [hsum]
  rw [finsum_add_distrib (Set.toFinite _) (Set.toFinite _), sub_two]
  rfl

end ZInQ.Contrib.OneProof.Ms7Mx.R17.PTSha1
