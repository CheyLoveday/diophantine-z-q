import ZInQKernel.Contrib.OneProof.Ms7Mx.R17.PTDeg1

/-!
# Degree two of the comparison

Injectivity and surjectivity of the global adjoint on cohomology in degree two: local duality
reduces to `Ш²(A)`, where the adjoint is the printed pairing of NSW p. 488 with `Ш¹(A')` (through
the cup-one correction) and the Poitou–Tate sequence (exactness at `P²(A)`, perfectness and
representability on Ш) concludes.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R17.PTDeg2

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Contrib.CloudB3RC53.SwitchInputs
open ZInQ.Contrib.RC53Assist.IntegralDuality
open ZInQ.Contrib.OneProof.Ms7Mx.R17.NSWPT ZInQ.Contrib.OneProof.Ms7Mx.R17.PTTrace
open ZInQ.Contrib.OneProof.Ms7Mx.R17.PTSha1 ZInQ.Contrib.OneProof.Ms7Mx.R17.PTAsm1
open ZInQ.Contrib.OneProof.Ms7Mx.R17.PTDeg0 ZInQ.Contrib.OneProof.Ms7Mx.R17.QIBridge
open ZInQ.Contrib.OneProof.Ms7Mx.R17.PTDeg1 ZInQ.Contrib.OneProof.Ms7Mx.R17.PTSha2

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
  (t : ∀ v : Places K S, (lc K S T v).X 2 →ₗ[ZMod 2] ZMod 2)
  (tr : (coneCx (Qd β hβ hβc).resE).X 3 →ₗ[ZMod 2] ZMod 2)
  (htr : ∀ z, tr ((coneCx (Qd β hβ hβc).resE).d 2 3 rfl z) = 0)

/-- Degree-two injectivity. -/
theorem inj2 [Finite (Places K S)]
    (hnorm : ∀ u : (lo K S T).X 2, IsCoc _ 2 u → lam β hβ hβc tr u = ∑ᶠ v, t v (u v))
    (H : PoitouTateMod2 β hβ hβc t) :
    CohInj (globalDualityMap (Qd β hβ hβc) tr htr) 2 := by
  intro a ha ψ hψ
  have hvan : ∀ z : (Cc (K := K) (S := S) (A' := A')).X (3 - 2),
      (Cc (K := K) (S := S) (A' := A')).d (3 - 2) (3 - (2 - 1)) (by omega) z = 0 →
      asDual ((globalDualityMap (Qd β hβ hβc) tr htr).f 2 2 rfl a) z = 0 := by
    intro z hz
    rw [hψ]
    exact ZInQ.Contrib.OneProof.Ms7Mx.R17.DualCoc.dual_vanish_of_cob _ 3 2 ψ z hz
  have hv : ∀ y : (lo K S A').X 0, IsCoc _ 0 y →
      xi β hβ hβc t 2 0 rfl ((rs K S A).f 2 2 rfl a) y = 0 := by
    intro y hy
    have hz : (Cc (K := K) (S := S) (A' := A')).d (3 - 2) (3 - (2 - 1)) (by omega)
        ((0, y) : (Cc (K := K) (S := S) (A' := A')).X (3 - 2)) = 0 := by
      refine Prod.ext (map_zero _) ?_
      change (rs K S A').f (3 - 2) (3 - (2 - 1) - 1) (by omega) 0 -
        (lo K S A').d (3 - 2 - 1) (3 - (2 - 1) - 1) (by omega) y = 0
      rw [map_zero]
      exact (zero_sub _).trans (neg_eq_zero.mpr hy)
    have h2 := (phi_zero_left β hβ hβc tr htr 2 a y).symm.trans (hvan _ hz)
    rw [← h2]
    exact (hnorm _ (coc_local_cup β hβ hβc 2 0 rfl _ (coc_res 2 a ha) y hy)).symm
  obtain ⟨η, hη⟩ := H.loc_nondeg 2 rfl ((rs K S A).f 2 2 rfl a) (coc_res 2 a ha) hv
  refine H.sha21_right a ha ⟨η, hη⟩ ?_
  rintro x' hx' ⟨y0, hy0⟩ y z hy hz
  rw [← phi_sha21 β hβ hβc t tr htr hnorm a ha x' hx' y hy z hz]
  apply hvan
  refine Prod.ext hx' ?_
  change (rs K S A').f (3 - 2) (3 - (2 - 1) - 1) (by omega) x' -
    (lo K S A').d (3 - 2 - 1) (3 - (2 - 1) - 1) (by omega) y = 0
  exact sub_eq_zero.mpr hy.symm

/-- Degree-two surjectivity. -/
theorem surj2 [Finite (Places K S)]
    (ht : ∀ v (y : (lc K S T v).X 1), t v ((lc K S T v).d 1 2 rfl y) = 0)
    (hnorm : ∀ u : (lo K S T).X 2, IsCoc _ 2 u → lam β hβ hβc tr u = ∑ᶠ v, t v (u v))
    (H : PoitouTateMod2 β hβ hβc t) :
    CohSurj (globalDualityMap (Qd β hβ hβc) tr htr) 2 := by
  intro φ hφ
  have hφc := (ZInQ.Contrib.OneProof.Ms7Mx.R17.DualCoc.dual_coc_iff _ 3 2 φ).mp hφ
  let ψ : (lo K S A').X 0 →ₗ[ZMod 2] ZMod 2 :=
    (asDual φ).comp (LinearMap.inr (ZMod 2) ((gl K S A').X 1) ((lo K S A').X 0))
  have hψ : ∀ y, ψ y = asDual φ ((0, y) : (Cc (K := K) (S := S) (A' := A')).X (3 - 2)) :=
    fun _ => rfl
  have hψcob : ∀ q, IsCob _ (2 - 2) q → ψ q = 0 := by
    rintro q ⟨w, hw⟩
    have hw0 : w = 0 := funext fun v => rfl
    rw [hw0, map_zero] at hw
    rw [← hw, map_zero]
  obtain ⟨p, hp, hrep⟩ := H.loc_rep 2 rfl ψ hψcob
  have hp0 : ∀ y : (gl K S A').X 0, IsCoc _ 0 y →
      xi β hβ hβc t 2 0 rfl p ((rs K S A').f 0 0 rfl y) = 0 := by
    intro y hy
    refine (hrep _ (coc_res 0 y hy)).symm.trans ?_
    rw [hψ]
    have hq : ((0, (rs K S A').f 0 0 rfl y) : (Cc (K := K) (S := S) (A' := A')).X (3 - 2)) =
        (Cc (K := K) (S := S) (A' := A')).d (3 - (2 + 1)) (3 - 2) (by omega)
          ((y, 0) : (Cc (K := K) (S := S) (A' := A')).X (3 - (2 + 1))) := by
      refine Prod.ext hy.symm ?_
      change (rs K S A').f 0 0 rfl y = (rs K S A').f (3 - (2 + 1)) (3 - 2 - 1) (by omega) y -
        (lo K S A').d (3 - (2 + 1) - 1) (3 - 2 - 1) (by omega) 0
      rw [map_zero, sub_zero]
      rfl
    rw [hq]
    exact hφc _
  obtain ⟨a₂, ha₂, w, hw⟩ := (H.exact_P2 p hp).mp hp0
  set Φ := globalDualityMap (Qd β hβ hβc) tr htr with hΦ
  have hχc : ∀ c : (Cc (K := K) (S := S) (A' := A')).X (3 - (2 + 1)),
      asDual φ ((Cc (K := K) (S := S) (A' := A')).d (3 - (2 + 1)) (3 - 2) (by omega) c) -
        asDual (Φ.f 2 2 rfl a₂)
          ((Cc (K := K) (S := S) (A' := A')).d (3 - (2 + 1)) (3 - 2) (by omega) c) = 0 :=
    fun c => (congrArg₂ (· - ·) (hφc c) (phi_kills_cob β hβ hβc tr htr 2 a₂ ha₂ c)).trans
      (sub_zero 0)
  have hχ0 : ∀ q : (lo K S A').X 0, IsCoc _ 0 q →
      asDual φ ((0, q) : (Cc (K := K) (S := S) (A' := A')).X (3 - 2)) -
        asDual (Φ.f 2 2 rfl a₂) ((0, q) : (Cc (K := K) (S := S) (A' := A')).X (3 - 2)) = 0 := by
    intro q hq
    have e1 : asDual φ ((0, q) : (Cc (K := K) (S := S) (A' := A')).X (3 - 2)) =
        xi β hβ hβc t 2 0 rfl p q := (hψ q).symm.trans (hrep q hq)
    have e2 : asDual (Φ.f 2 2 rfl a₂) ((0, q) : (Cc (K := K) (S := S) (A' := A')).X (3 - 2)) =
        xi β hβ hβc t 2 0 rfl ((rs K S A).f 2 2 rfl a₂) q :=
      (phi_zero_left β hβ hβc tr htr 2 a₂ q).trans
        (hnorm _ (coc_local_cup β hβ hβc 2 0 rfl _ (coc_res 2 a₂ ha₂) q hq))
    rw [e1, e2, ← xi_sub, ← hw]
    exact ZInQ.Contrib.OneProof.Ms7Mx.R17.PTXi.xi_cob_left β hβ hβc t ht 2 0 rfl w q hq
  -- the functional on `Ш¹(A')`
  let W : Submodule (ZMod 2) ((gl K S A').X 1 × (lo K S A').X 0) :=
    LinearMap.ker ((rs K S A').f 1 1 rfl ∘ₗ LinearMap.fst (ZMod 2) _ _ -
      (lo K S A').d 0 1 rfl ∘ₗ LinearMap.snd (ZMod 2) _ _)
  have hmemW : ∀ (x' : (gl K S A').X 1) (y' : (lo K S A').X 0),
      (x', y') ∈ W ↔ (rs K S A').f 1 1 rfl x' = (lo K S A').d 0 1 rfl y' := by
    intro x' y'
    exact sub_eq_zero
  let π : W →ₗ[ZMod 2] (gl K S A').X 1 := LinearMap.fst (ZMod 2) _ _ ∘ₗ W.subtype
  let χW : W →ₗ[ZMod 2] ZMod 2 :=
    (asDual φ - asDual (Φ.f 2 2 rfl a₂)).comp
      (W.subtype : W →ₗ[ZMod 2] (Cc (K := K) (S := S) (A' := A')).X (3 - 2))
  have hχW : ∀ (x' : (gl K S A').X 1) (y' : (lo K S A').X 0) (h : (x', y') ∈ W),
      χW ⟨(x', y'), h⟩ =
        asDual φ ((x', y') : (Cc (K := K) (S := S) (A' := A')).X (3 - 2)) -
          asDual (Φ.f 2 2 rfl a₂) ((x', y') : (Cc (K := K) (S := S) (A' := A')).X (3 - 2)) :=
    fun _ _ _ => rfl
  obtain ⟨ω, hω⟩ := factor_extend π χW (by
    rintro ⟨⟨x', y'⟩, h⟩ h0
    have hx0 : x' = 0 := h0
    subst hx0
    rw [hχW]
    apply hχ0
    have := (hmemW 0 y').mp h
    rw [map_zero] at this
    exact this.symm)
  have hωcob : ∀ y : (gl K S A').X 1, IsCob _ 1 y → ω y = 0 := by
    rintro _ ⟨c, rfl⟩
    have hmem : ((gl K S A').d (1 - 1) 1 (sub_add_cancel 1 1) c, (rs K S A').f 0 0 rfl c) ∈ W := by
      rw [hmemW]
      exact (rs K S A').comm 0 1 0 1 rfl rfl rfl rfl c
    refine (hω ⟨_, hmem⟩).trans ?_
    rw [hχW]
    have hq : (((gl K S A').d (1 - 1) 1 (sub_add_cancel 1 1) c, (rs K S A').f 0 0 rfl c) :
          (Cc (K := K) (S := S) (A' := A')).X (3 - 2)) =
        (Cc (K := K) (S := S) (A' := A')).d (3 - (2 + 1)) (3 - 2) (by omega)
          ((c, 0) : (Cc (K := K) (S := S) (A' := A')).X (3 - (2 + 1))) := by
      refine Prod.ext rfl ?_
      change (rs K S A').f 0 0 rfl c = (rs K S A').f (3 - (2 + 1)) (3 - 2 - 1) (by omega) c -
        (lo K S A').d (3 - (2 + 1) - 1) (3 - 2 - 1) (by omega) 0
      rw [map_zero, sub_zero]
      rfl
    rw [hq]
    exact hχc _
  obtain ⟨x, hx, ⟨η, hη⟩, hrepx⟩ := H.sha21_rep ω hωcob
  have hax : IsCoc _ 2 (a₂ + x) := by
    unfold IsCoc at ha₂ hx ⊢
    rw [map_add, ha₂, hx, add_zero]
  refine ⟨a₂ + x, hax, ?_⟩
  have hvan : ∀ z : (Cc (K := K) (S := S) (A' := A')).X (3 - 2),
      (Cc (K := K) (S := S) (A' := A')).d (3 - 2) (3 - (2 - 1)) (by omega) z = 0 →
      asDual (φ - Φ.f 2 2 rfl (a₂ + x)) z = 0 := by
    rintro ⟨(x' : (gl K S A').X 1), (y' : (lo K S A').X 0)⟩ hz
    have hx' : IsCoc _ 1 x' := congrArg Prod.fst hz
    have hy' : (lo K S A').d 0 1 rfl y' = (rs K S A').f 1 1 rfl x' :=
      (sub_eq_zero.mp (congrArg Prod.snd hz)).symm
    have hmem : (x', y') ∈ W := (hmemW x' y').mpr hy'.symm
    have e1 := (hω ⟨_, hmem⟩).symm
    rw [hχW] at e1
    obtain ⟨z, hz⟩ := H.vanish_T 3 ((globalPair (ZMod 2) (GKS K S) β.flip (fun g b a => hβ g a b)
      (hβc.comp continuous_swap)).P 1 2 3 rfl x' x)
      le_rfl (coc_global_cup β.flip (fun g b a => hβ g a b) (hβc.comp continuous_swap)
        1 2 3 rfl x' hx' x hx)
    have e2 := hrepx x' hx' ⟨y', hy'⟩ y' z hy' hz
    have e3 := phi_sha21 β hβ hβc t tr htr hnorm x hx x' hx' y' hy' z hz
    change asDual φ ((x', y') : (Cc (K := K) (S := S) (A' := A')).X (3 - 2)) -
      asDual (Φ.f 2 2 rfl (a₂ + x)) ((x', y') : (Cc (K := K) (S := S) (A' := A')).X (3 - 2)) = 0
    have hadd : Φ.f 2 2 rfl (a₂ + x) = Φ.f 2 2 rfl a₂ + Φ.f 2 2 rfl x := map_add _ _ _
    rw [hadd]
    change asDual φ ((x', y') : (Cc (K := K) (S := S) (A' := A')).X (3 - 2)) -
      (asDual (Φ.f 2 2 rfl a₂) ((x', y') : (Cc (K := K) (S := S) (A' := A')).X (3 - 2)) +
        asDual (Φ.f 2 2 rfl x) ((x', y') : (Cc (K := K) (S := S) (A' := A')).X (3 - 2))) = 0
    rw [← sub_sub, e1]
    change ω x' - _ = 0
    rw [e2]
    exact sub_eq_zero.mpr e3.symm
  obtain ⟨c, hc⟩ := ZInQ.Contrib.OneProof.Ms7Mx.R17.DualCoc.dual_cob_of_vanish _ 3 2
    (φ - Φ.f 2 2 rfl (a₂ + x)) hvan
  exact ⟨c, by rw [hc]; abel⟩

end ZInQ.Contrib.OneProof.Ms7Mx.R17.PTDeg2
