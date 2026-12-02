import ZInQKernel.Contrib.OneProof.Ms7Mx.R17.PTAsm1

/-!
# Degree zero of the comparison

Injectivity and surjectivity of the global adjoint on cohomology in degree zero, from the
Poitou–Tate sequence at `H⁰(A) → P⁰(A) → H²(A')^∨` and local duality.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R17.PTDeg0

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Contrib.CloudB3RC53.SwitchInputs
open ZInQ.Contrib.RC53Assist.IntegralDuality
open ZInQ.Contrib.OneProof.Ms7Mx.R17.NSWPT ZInQ.Contrib.OneProof.Ms7Mx.R17.PTTrace
open ZInQ.Contrib.OneProof.Ms7Mx.R17.PTSha1 ZInQ.Contrib.OneProof.Ms7Mx.R17.PTAsm1
open ZInQ.Contrib.OneProof.Ms7Mx.R17.QIBridge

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

/-- Restriction of `A'` as the structure map of its Selmer data. -/
abbrev resA' (K : Type) [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K)))
    (A' : Type) [AddCommGroup A'] [Module (ZMod 2) A'] [DistribMulAction (GKS K S) A']
    [SMulCommClass (GKS K S) (ZMod 2) A'] [TopologicalSpace A'] [ContinuousAdd A']
    [ContinuousConstSMul (ZMod 2) A'] [ContinuousSMul (GKS K S) A'] :=
  (selData (ZMod 2) (GKS K S) (fun v : Places K S => Gloc K v.1) (fun v => locMap K S v.1) A'
    (strictConditions (ZMod 2) (GKS K S) (fun v : Places K S => Gloc K v.1)
      (fun v => locMap K S v.1) A')).res

variable (β : A →ₗ[ZMod 2] A' →ₗ[ZMod 2] T)
  (hβ : ∀ (g : GKS K S) (a : A) (b : A'), β (g • a) (g • b) = g • β a b)
  (hβc : Continuous fun x : A × A' => β x.1 x.2)
  (t : ∀ v : Places K S, (lc K S T v).X 2 →ₗ[ZMod 2] ZMod 2)
  (tr : (coneCx (Qd β hβ hβc).resE).X 3 →ₗ[ZMod 2] ZMod 2)
  (htr : ∀ z, tr ((coneCx (Qd β hβ hβc).resE).d 2 3 rfl z) = 0)

/-- The adjoint of a cocycle kills compact coboundaries. -/
theorem phi_kills_cob (n : ℤ) (a : (gl K S A).X n) (ha : IsCoc _ n a)
    (c : (Cc (K := K) (S := S) (A' := A')).X (3 - (n + 1))) :
    asDual ((globalDualityMap (Qd β hβ hβc) tr htr).f n n rfl a)
      ((Cc (K := K) (S := S) (A' := A')).d (3 - (n + 1)) (3 - n) (by omega) c) = 0 := by
  have h1 := (globalDualityMap (Qd β hβ hβc) tr htr).comm n (n + 1) n (n + 1) rfl rfl rfl rfl a
  have h2 := h1.symm.trans ((congrArg _ ha).trans (map_zero _))
  exact (ZInQ.Contrib.OneProof.Ms7Mx.R17.DualCoc.dual_coc_iff _ 3 n _).mp h2 c

/-- Degree-zero injectivity. -/
theorem inj0 (hnorm : ∀ u : (lo K S T).X 2, IsCoc _ 2 u → lam β hβ hβc tr u = ∑ᶠ v, t v (u v))
    (H : PoitouTateMod2 β hβ hβc t) :
    CohInj (globalDualityMap (Qd β hβ hβc) tr htr) 0 := by
  intro a ha ψ hψ
  have hv : ∀ y : (lo K S A').X 2, IsCoc _ 2 y →
      xi β hβ hβc t 0 2 rfl ((rs K S A).f 0 0 rfl a) y = 0 := by
    intro y hy
    have hz : (Cc (K := K) (S := S) (A' := A')).d (3 - 0) (3 - (0 - 1)) (by omega)
        ((0, y) : (Cc (K := K) (S := S) (A' := A')).X (3 - 0)) = 0 := by
      refine Prod.ext (map_zero _) ?_
      change (rs K S A').f (3 - 0) (3 - (0 - 1) - 1) (by omega) 0 -
        (lo K S A').d (3 - 0 - 1) (3 - (0 - 1) - 1) (by omega) y = 0
      rw [map_zero]
      exact (zero_sub _).trans (neg_eq_zero.mpr hy)
    have h0 := ZInQ.Contrib.OneProof.Ms7Mx.R17.DualCoc.dual_vanish_of_cob _ 3 0 ψ _ hz
    have h1 : asDual ((globalDualityMap (Qd β hβ hβc) tr htr).f 0 0 rfl a)
        ((0, y) : (Cc (K := K) (S := S) (A' := A')).X (3 - 0)) = 0 := by
      rw [hψ]; exact h0
    have h2 := (phi_zero_left β hβ hβc tr htr 0 a y).symm.trans h1
    rw [← h2]
    exact (hnorm _ (coc_local_cup β hβ hβc 0 2 rfl _ (coc_res 0 a ha) y hy)).symm
  obtain ⟨w, hw⟩ := H.loc_nondeg 0 rfl ((rs K S A).f 0 0 rfl a) (coc_res 0 a ha) hv
  have hw0 : w = 0 := funext fun v => rfl
  rw [hw0, map_zero] at hw
  have ha0 := H.exact_H0 a ha hw.symm
  exact ⟨0, (map_zero _).trans ha0.symm⟩

/-- Splitting a compact cocycle whose global part is a coboundary. -/
theorem split_compact (j : ℤ) (b₀ : (gl K S A').X (j - 1)) (y : (lo K S A').X (j - 1)) :
    @id ((Cc (K := K) (S := S) (A' := A')).X j)
        (((gl K S A').d (j - 1) j (sub_add_cancel j 1) b₀, y)) =
      (Cc (K := K) (S := S) (A' := A')).d (j - 1) j (sub_add_cancel j 1)
          ((b₀, 0) : (Cc (K := K) (S := S) (A' := A')).X (j - 1)) +
        @id ((Cc (K := K) (S := S) (A' := A')).X j)
          ((0, y - (rs K S A').f (j - 1) (j - 1) rfl b₀)) := by
  refine Prod.ext ?_ ?_
  · exact (add_zero _).symm
  · change y = ((rs K S A').f (j - 1) (j - 1) rfl b₀ -
      (lo K S A').d (j - 1 - 1) (j - 1) (by omega) 0) + (y - (rs K S A').f (j - 1) (j - 1) rfl b₀)
    rw [map_zero, sub_zero]
    abel

/-- Degree-zero surjectivity. -/
theorem surj0 [Finite (Places K S)]
    (hnorm : ∀ u : (lo K S T).X 2, IsCoc _ 2 u → lam β hβ hβc tr u = ∑ᶠ v, t v (u v))
    (H : PoitouTateMod2 β hβ hβc t) (H' : PoitouTateMod2 β.flip (fun g b a => hβ g a b)
      (hβc.comp continuous_swap) t) :
    CohSurj (globalDualityMap (Qd β hβ hβc) tr htr) 0 := by
  intro φ hφ
  have hφc := (ZInQ.Contrib.OneProof.Ms7Mx.R17.DualCoc.dual_coc_iff _ 3 0 φ).mp hφ
  let ψ : (lo K S A').X 2 →ₗ[ZMod 2] ZMod 2 :=
    (asDual φ).comp (LinearMap.inr (ZMod 2) ((gl K S A').X 3) ((lo K S A').X 2))
  have hψ : ∀ y, ψ y = asDual φ ((0, y) : (Cc (K := K) (S := S) (A' := A')).X (3 - 0)) :=
    fun _ => rfl
  have hψcob : ∀ q, IsCob _ (2 - 0) q → ψ q = 0 := by
    rintro q ⟨w, hw⟩
    rw [hψ]
    have hq : ((0, q) : (Cc (K := K) (S := S) (A' := A')).X (3 - 0)) =
        (Cc (K := K) (S := S) (A' := A')).d (3 - (0 + 1)) (3 - 0) (by omega)
          ((0, -w) : (Cc (K := K) (S := S) (A' := A')).X (3 - (0 + 1))) := by
      refine Prod.ext (map_zero _).symm ?_
      change q = (rs K S A').f (3 - (0 + 1)) (3 - 0 - 1) (by omega) 0 -
        (lo K S A').d (3 - (0 + 1) - 1) (3 - 0 - 1) (by omega) (-w)
      rw [map_zero, map_neg, ← hw, sub_neg_eq_add, zero_add]
      rfl
    rw [hq]
    exact hφc _
  obtain ⟨p, hp, hrep⟩ := H.loc_rep 0 rfl ψ hψcob
  have hp0 : ∀ y : (gl K S A').X 2, IsCoc _ 2 y →
      xi β hβ hβc t 0 2 rfl p ((rs K S A').f 2 2 rfl y) = 0 := by
    intro y hy
    refine (hrep _ (coc_res 2 y hy)).symm.trans ?_
    rw [hψ]
    have hq : ((0, (rs K S A').f 2 2 rfl y) : (Cc (K := K) (S := S) (A' := A')).X (3 - 0)) =
        (Cc (K := K) (S := S) (A' := A')).d (3 - (0 + 1)) (3 - 0) (by omega)
          ((y, 0) : (Cc (K := K) (S := S) (A' := A')).X (3 - (0 + 1))) := by
      refine Prod.ext hy.symm ?_
      change (rs K S A').f 2 2 rfl y = (rs K S A').f (3 - (0 + 1)) (3 - 0 - 1) (by omega) y -
        (lo K S A').d (3 - (0 + 1) - 1) (3 - 0 - 1) (by omega) 0
      rw [map_zero, sub_zero]
      rfl
    rw [hq]
    exact hφc _
  obtain ⟨a, ha, hpa⟩ := (H.exact_P0 p hp).mp hp0
  refine ⟨a, ha, ?_⟩
  have hvan : ∀ z : (Cc (K := K) (S := S) (A' := A')).X (3 - 0),
      (Cc (K := K) (S := S) (A' := A')).d (3 - 0) (3 - (0 - 1)) (by omega) z = 0 →
      asDual (φ - (globalDualityMap (Qd β hβ hβc) tr htr).f 0 0 rfl a) z = 0 := by
    rintro ⟨(b : (gl K S A').X 3), (y : (lo K S A').X 2)⟩ hz
    have hb : (gl K S A').d 3 4 rfl b = 0 := congrArg Prod.fst hz
    have hres : (rs K S A').f 3 3 rfl b = (lo K S A').d 2 3 rfl y := by
      have h2 := congrArg Prod.snd hz
      exact sub_eq_zero.mp h2
    obtain ⟨b₀, hb₀⟩ := H'.vanish_A 3 b le_rfl hb
    have hsplit := split_compact (K := K) (S := S) (A' := A') 3 b₀ y
    have hb₀' : (gl K S A').d (3 - 1) 3 (sub_add_cancel 3 1) b₀ = b := hb₀
    rw [hb₀'] at hsplit
    set y' : (lo K S A').X 2 := y - (rs K S A').f 2 2 rfl b₀ with hy'
    have hsplit' : @id ((Cc (K := K) (S := S) (A' := A')).X 3) (b, y) =
        (Cc (K := K) (S := S) (A' := A')).d (3 - 1) 3 (sub_add_cancel 3 1)
          ((b₀, 0) : (Cc (K := K) (S := S) (A' := A')).X (3 - 1)) +
        @id ((Cc (K := K) (S := S) (A' := A')).X 3) (0, y') := hsplit
    have hy'c : IsCoc _ 2 y' := by
      show (lo K S A').d 2 3 rfl y' = 0
      rw [hy', map_sub, ← hres, ← hb₀']
      exact sub_eq_zero.mpr ((rs K S A').comm (3 - 1) 3 2 3 (by norm_num) (by norm_num) rfl rfl b₀)
    change asDual φ (@id ((Cc (K := K) (S := S) (A' := A')).X 3) (b, y)) -
      asDual ((globalDualityMap (Qd β hβ hβc) tr htr).f 0 0 rfl a)
        (@id ((Cc (K := K) (S := S) (A' := A')).X 3) (b, y)) = 0
    rw [hsplit', map_add, map_add]
    have k1 := hφc ((b₀, 0) : (Cc (K := K) (S := S) (A' := A')).X (3 - 1))
    have k2 := phi_kills_cob β hβ hβc tr htr 0 a ha
      ((b₀, 0) : (Cc (K := K) (S := S) (A' := A')).X (3 - 1))
    have e1 : asDual φ (@id ((Cc (K := K) (S := S) (A' := A')).X 3) (0, y')) =
        xi β hβ hβc t 0 2 rfl ((rs K S A).f 0 0 rfl a) y' := by
      refine (hψ y').symm.trans ?_
      rw [hrep y' hy'c, hpa]
      rfl
    have e2 := (phi_zero_left β hβ hβc tr htr 0 a y').trans
      (hnorm _ (coc_local_cup β hβ hβc 0 2 rfl _ (coc_res 0 a ha) y' hy'c))
    rw [e1]
    have k1' : asDual φ ((Cc (K := K) (S := S) (A' := A')).d (3 - 1) 3 (sub_add_cancel 3 1)
        ((b₀, 0) : (Cc (K := K) (S := S) (A' := A')).X (3 - 1))) = 0 := k1
    have k2' : asDual ((globalDualityMap (Qd β hβ hβc) tr htr).f 0 0 rfl a)
        ((Cc (K := K) (S := S) (A' := A')).d (3 - 1) 3 (sub_add_cancel 3 1)
          ((b₀, 0) : (Cc (K := K) (S := S) (A' := A')).X (3 - 1))) = 0 := k2
    have e2' : asDual ((globalDualityMap (Qd β hβ hβc) tr htr).f 0 0 rfl a)
        (@id ((Cc (K := K) (S := S) (A' := A')).X 3) (0, y')) =
        xi β hβ hβc t 0 2 rfl ((rs K S A).f 0 0 rfl a) y' := e2
    rw [k1', k2', e2']
    abel
  obtain ⟨c, hc⟩ := ZInQ.Contrib.OneProof.Ms7Mx.R17.DualCoc.dual_cob_of_vanish _ 3 0
    (φ - (globalDualityMap (Qd β hβ hβc) tr htr).f 0 0 rfl a) hvan
  exact ⟨c, by rw [hc]; abel⟩

end ZInQ.Contrib.OneProof.Ms7Mx.R17.PTDeg0
