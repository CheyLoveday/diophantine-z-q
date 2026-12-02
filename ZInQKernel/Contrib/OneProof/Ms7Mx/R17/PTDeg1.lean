import ZInQKernel.Contrib.OneProof.Ms7Mx.R17.PTDeg0

/-!
# Degree one of the comparison

Injectivity and surjectivity of the global adjoint on cohomology in degree one: local duality
reduces to `Ш¹(A)`, where the adjoint is the printed pairing with `Ш²(A')` (NSW p. 488) and the
Poitou–Tate sequence (exactness at `P¹(A)`, perfectness and representability on Ш) concludes.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R17.PTDeg1

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Contrib.CloudB3RC53.SwitchInputs
open ZInQ.Contrib.RC53Assist.IntegralDuality
open ZInQ.Contrib.OneProof.Ms7Mx.R17.NSWPT ZInQ.Contrib.OneProof.Ms7Mx.R17.PTTrace
open ZInQ.Contrib.OneProof.Ms7Mx.R17.PTSha1 ZInQ.Contrib.OneProof.Ms7Mx.R17.PTAsm1
open ZInQ.Contrib.OneProof.Ms7Mx.R17.PTDeg0 ZInQ.Contrib.OneProof.Ms7Mx.R17.QIBridge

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

/-- The pairing is additive in the first argument. -/
theorem xi_sub [Finite (Places K S)] (i j : ℤ) (h : i + j = 2) (p p' : (lo K S A).X i)
    (q : (lo K S A').X j) :
    xi β hβ hβc t i j h (p - p') q = xi β hβ hβc t i j h p q - xi β hβ hβc t i j h p' q := by
  unfold xi
  have e : ∀ v, t v (((localSumPair (ZMod 2) (GKS K S) (fun v : Places K S => Gloc K v.1)
      (fun v => locMap K S v.1) β hβ hβc).P i j 2 h (p - p') q) v) =
      t v (((localSumPair (ZMod 2) (GKS K S) (fun v : Places K S => Gloc K v.1)
        (fun v => locMap K S v.1) β hβ hβc).P i j 2 h p q) v) -
      t v (((localSumPair (ZMod 2) (GKS K S) (fun v : Places K S => Gloc K v.1)
        (fun v => locMap K S v.1) β hβ hβc).P i j 2 h p' q) v) := by
    intro v
    rw [map_sub, LinearMap.sub_apply]
    exact map_sub _ _ _
  simp only [e]
  exact finsum_sub_distrib (Set.toFinite _) (Set.toFinite _)

/-- Degree-one injectivity. -/
theorem inj1 [Finite (Places K S)]
    (hnorm : ∀ u : (lo K S T).X 2, IsCoc _ 2 u → lam β hβ hβc tr u = ∑ᶠ v, t v (u v))
    (H : PoitouTateMod2 β hβ hβc t) :
    CohInj (globalDualityMap (Qd β hβ hβc) tr htr) 1 := by
  intro a ha ψ hψ
  have hvan : ∀ z : (Cc (K := K) (S := S) (A' := A')).X (3 - 1),
      (Cc (K := K) (S := S) (A' := A')).d (3 - 1) (3 - (1 - 1)) (by omega) z = 0 →
      asDual ((globalDualityMap (Qd β hβ hβc) tr htr).f 1 1 rfl a) z = 0 := by
    intro z hz
    rw [hψ]
    exact ZInQ.Contrib.OneProof.Ms7Mx.R17.DualCoc.dual_vanish_of_cob _ 3 1 ψ z hz
  have hv : ∀ y : (lo K S A').X 1, IsCoc _ 1 y →
      xi β hβ hβc t 1 1 rfl ((rs K S A).f 1 1 rfl a) y = 0 := by
    intro y hy
    have hz : (Cc (K := K) (S := S) (A' := A')).d (3 - 1) (3 - (1 - 1)) (by omega)
        ((0, y) : (Cc (K := K) (S := S) (A' := A')).X (3 - 1)) = 0 := by
      refine Prod.ext (map_zero _) ?_
      change (rs K S A').f (3 - 1) (3 - (1 - 1) - 1) (by omega) 0 -
        (lo K S A').d (3 - 1 - 1) (3 - (1 - 1) - 1) (by omega) y = 0
      rw [map_zero]
      exact (zero_sub _).trans (neg_eq_zero.mpr hy)
    have h2 := (phi_zero_left β hβ hβc tr htr 1 a y).symm.trans (hvan _ hz)
    rw [← h2]
    exact (hnorm _ (coc_local_cup β hβ hβc 1 1 rfl _ (coc_res 1 a ha) y hy)).symm
  obtain ⟨η, hη⟩ := H.loc_nondeg 1 rfl ((rs K S A).f 1 1 rfl a) (coc_res 1 a ha) hv
  refine H.sha12_left a ha ⟨η, hη⟩ ?_
  rintro x' hx' ⟨y'', hy''⟩ y z hy hz
  rw [← phi_sha12 β hβ hβc t tr htr hnorm a y hy x' hx' y'' hy'' z hz]
  apply hvan
  refine Prod.ext hx' ?_
  change (rs K S A').f (3 - 1) (3 - (1 - 1) - 1) (by omega) x' -
    (lo K S A').d (3 - 1 - 1) (3 - (1 - 1) - 1) (by omega) y'' = 0
  exact sub_eq_zero.mpr hy''.symm

/-- Degree-one surjectivity. -/
theorem surj1 [Finite (Places K S)]
    (ht : ∀ v (y : (lc K S T v).X 1), t v ((lc K S T v).d 1 2 rfl y) = 0)
    (hnorm : ∀ u : (lo K S T).X 2, IsCoc _ 2 u → lam β hβ hβc tr u = ∑ᶠ v, t v (u v))
    (H : PoitouTateMod2 β hβ hβc t) :
    CohSurj (globalDualityMap (Qd β hβ hβc) tr htr) 1 := by
  intro φ hφ
  have hφc := (ZInQ.Contrib.OneProof.Ms7Mx.R17.DualCoc.dual_coc_iff _ 3 1 φ).mp hφ
  let ψ : (lo K S A').X 1 →ₗ[ZMod 2] ZMod 2 :=
    (asDual φ).comp (LinearMap.inr (ZMod 2) ((gl K S A').X 2) ((lo K S A').X 1))
  have hψ : ∀ y, ψ y = asDual φ ((0, y) : (Cc (K := K) (S := S) (A' := A')).X (3 - 1)) :=
    fun _ => rfl
  have hψcob : ∀ q, IsCob _ (2 - 1) q → ψ q = 0 := by
    rintro q ⟨w, hw⟩
    rw [hψ]
    have hq : ((0, q) : (Cc (K := K) (S := S) (A' := A')).X (3 - 1)) =
        (Cc (K := K) (S := S) (A' := A')).d (3 - (1 + 1)) (3 - 1) (by omega)
          ((0, -w) : (Cc (K := K) (S := S) (A' := A')).X (3 - (1 + 1))) := by
      refine Prod.ext (map_zero _).symm ?_
      change q = (rs K S A').f (3 - (1 + 1)) (3 - 1 - 1) (by omega) 0 -
        (lo K S A').d (3 - (1 + 1) - 1) (3 - 1 - 1) (by omega) (-w)
      rw [map_zero, map_neg, ← hw, sub_neg_eq_add, zero_add]
      rfl
    rw [hq]
    exact hφc _
  obtain ⟨p, hp, hrep⟩ := H.loc_rep 1 rfl ψ hψcob
  have hp0 : ∀ y : (gl K S A').X 1, IsCoc _ 1 y →
      xi β hβ hβc t 1 1 rfl p ((rs K S A').f 1 1 rfl y) = 0 := by
    intro y hy
    refine (hrep _ (coc_res 1 y hy)).symm.trans ?_
    rw [hψ]
    have hq : ((0, (rs K S A').f 1 1 rfl y) : (Cc (K := K) (S := S) (A' := A')).X (3 - 1)) =
        (Cc (K := K) (S := S) (A' := A')).d (3 - (1 + 1)) (3 - 1) (by omega)
          ((y, 0) : (Cc (K := K) (S := S) (A' := A')).X (3 - (1 + 1))) := by
      refine Prod.ext hy.symm ?_
      change (rs K S A').f 1 1 rfl y = (rs K S A').f (3 - (1 + 1)) (3 - 1 - 1) (by omega) y -
        (lo K S A').d (3 - (1 + 1) - 1) (3 - 1 - 1) (by omega) 0
      rw [map_zero, sub_zero]
      rfl
    rw [hq]
    exact hφc _
  obtain ⟨a₁, ha₁, w, hw⟩ := (H.exact_P1 p hp).mp hp0
  set Φ := globalDualityMap (Qd β hβ hβc) tr htr with hΦ
  have hχc : ∀ c : (Cc (K := K) (S := S) (A' := A')).X (3 - (1 + 1)),
      asDual φ ((Cc (K := K) (S := S) (A' := A')).d (3 - (1 + 1)) (3 - 1) (by omega) c) -
        asDual (Φ.f 1 1 rfl a₁)
          ((Cc (K := K) (S := S) (A' := A')).d (3 - (1 + 1)) (3 - 1) (by omega) c) = 0 :=
    fun c => (congrArg₂ (· - ·) (hφc c) (phi_kills_cob β hβ hβc tr htr 1 a₁ ha₁ c)).trans
      (sub_zero 0)
  have hχ0 : ∀ q : (lo K S A').X 1, IsCoc _ 1 q →
      asDual φ ((0, q) : (Cc (K := K) (S := S) (A' := A')).X (3 - 1)) -
        asDual (Φ.f 1 1 rfl a₁) ((0, q) : (Cc (K := K) (S := S) (A' := A')).X (3 - 1)) = 0 := by
    intro q hq
    have e1 : asDual φ ((0, q) : (Cc (K := K) (S := S) (A' := A')).X (3 - 1)) =
        xi β hβ hβc t 1 1 rfl p q := (hψ q).symm.trans (hrep q hq)
    have e2 : asDual (Φ.f 1 1 rfl a₁) ((0, q) : (Cc (K := K) (S := S) (A' := A')).X (3 - 1)) =
        xi β hβ hβc t 1 1 rfl ((rs K S A).f 1 1 rfl a₁) q :=
      (phi_zero_left β hβ hβc tr htr 1 a₁ q).trans
        (hnorm _ (coc_local_cup β hβ hβc 1 1 rfl _ (coc_res 1 a₁ ha₁) q hq))
    rw [e1, e2, ← xi_sub, ← hw]
    exact ZInQ.Contrib.OneProof.Ms7Mx.R17.PTXi.xi_cob_left β hβ hβc t ht 1 1 rfl w q hq
  -- the functional on `Ш²(A')`
  let W : Submodule (ZMod 2) ((gl K S A').X 2 × (lo K S A').X 1) :=
    LinearMap.ker ((rs K S A').f 2 2 rfl ∘ₗ LinearMap.fst (ZMod 2) _ _ -
      (lo K S A').d 1 2 rfl ∘ₗ LinearMap.snd (ZMod 2) _ _)
  have hmemW : ∀ (x' : (gl K S A').X 2) (y'' : (lo K S A').X 1),
      (x', y'') ∈ W ↔ (rs K S A').f 2 2 rfl x' = (lo K S A').d 1 2 rfl y'' := by
    intro x' y''
    exact sub_eq_zero
  let π : W →ₗ[ZMod 2] (gl K S A').X 2 := LinearMap.fst (ZMod 2) _ _ ∘ₗ W.subtype
  let χW : W →ₗ[ZMod 2] ZMod 2 :=
    (asDual φ - asDual (Φ.f 1 1 rfl a₁)).comp
      (W.subtype : W →ₗ[ZMod 2] (Cc (K := K) (S := S) (A' := A')).X (3 - 1))
  have hχW : ∀ (x' : (gl K S A').X 2) (y'' : (lo K S A').X 1) (h : (x', y'') ∈ W),
      χW ⟨(x', y''), h⟩ =
        asDual φ ((x', y'') : (Cc (K := K) (S := S) (A' := A')).X (3 - 1)) -
          asDual (Φ.f 1 1 rfl a₁) ((x', y'') : (Cc (K := K) (S := S) (A' := A')).X (3 - 1)) :=
    fun _ _ _ => rfl
  obtain ⟨ω, hω⟩ := factor_extend π χW (by
    rintro ⟨⟨x', y''⟩, h⟩ h0
    have hx0 : x' = 0 := h0
    subst hx0
    rw [hχW]
    apply hχ0
    have := (hmemW 0 y'').mp h
    rw [map_zero] at this
    exact this.symm)
  have hωcob : ∀ y : (gl K S A').X 2, IsCob _ 2 y → ω y = 0 := by
    rintro _ ⟨c, rfl⟩
    have hmem : ((gl K S A').d (2 - 1) 2 (sub_add_cancel 2 1) c, (rs K S A').f 1 1 rfl c) ∈ W := by
      rw [hmemW]
      exact (rs K S A').comm 1 2 1 2 rfl rfl rfl rfl c
    refine (hω ⟨_, hmem⟩).trans ?_
    rw [hχW]
    have hq : (((gl K S A').d (2 - 1) 2 (sub_add_cancel 2 1) c, (rs K S A').f 1 1 rfl c) :
          (Cc (K := K) (S := S) (A' := A')).X (3 - 1)) =
        (Cc (K := K) (S := S) (A' := A')).d (3 - (1 + 1)) (3 - 1) (by omega)
          ((c, 0) : (Cc (K := K) (S := S) (A' := A')).X (3 - (1 + 1))) := by
      refine Prod.ext rfl ?_
      change (rs K S A').f 1 1 rfl c = (rs K S A').f (3 - (1 + 1)) (3 - 1 - 1) (by omega) c -
        (lo K S A').d (3 - (1 + 1) - 1) (3 - 1 - 1) (by omega) 0
      rw [map_zero, sub_zero]
      rfl
    rw [hq]
    exact hχc _
  obtain ⟨x, hx, ⟨η, hη⟩, hrepx⟩ := H.sha12_rep ω hωcob
  have hax : IsCoc _ 1 (a₁ + x) := by
    unfold IsCoc at ha₁ hx ⊢
    rw [map_add, ha₁, hx, add_zero]
  refine ⟨a₁ + x, hax, ?_⟩
  have hvan : ∀ z : (Cc (K := K) (S := S) (A' := A')).X (3 - 1),
      (Cc (K := K) (S := S) (A' := A')).d (3 - 1) (3 - (1 - 1)) (by omega) z = 0 →
      asDual (φ - Φ.f 1 1 rfl (a₁ + x)) z = 0 := by
    rintro ⟨(x' : (gl K S A').X 2), (y'' : (lo K S A').X 1)⟩ hz
    have hx' : IsCoc _ 2 x' := congrArg Prod.fst hz
    have hy'' : (lo K S A').d 1 2 rfl y'' = (rs K S A').f 2 2 rfl x' :=
      (sub_eq_zero.mp (congrArg Prod.snd hz)).symm
    have hmem : (x', y'') ∈ W := (hmemW x' y'').mpr hy''.symm
    have e1 := (hω ⟨_, hmem⟩).symm
    rw [hχW] at e1
    obtain ⟨z, hz⟩ := H.vanish_T 3 ((globalPair (ZMod 2) (GKS K S) β hβ hβc).P 1 2 3 rfl x x')
      le_rfl (coc_global_cup β hβ hβc 1 2 3 rfl x hx x' hx')
    have e2 := hrepx x' hx' ⟨y'', hy''⟩ η z hη hz
    have e3 := phi_sha12 β hβ hβc t tr htr hnorm x η hη x' hx' y'' hy'' z hz
    change asDual φ ((x', y'') : (Cc (K := K) (S := S) (A' := A')).X (3 - 1)) -
      asDual (Φ.f 1 1 rfl (a₁ + x)) ((x', y'') : (Cc (K := K) (S := S) (A' := A')).X (3 - 1)) = 0
    have hadd : Φ.f 1 1 rfl (a₁ + x) = Φ.f 1 1 rfl a₁ + Φ.f 1 1 rfl x := map_add _ _ _
    rw [hadd]
    change asDual φ ((x', y'') : (Cc (K := K) (S := S) (A' := A')).X (3 - 1)) -
      (asDual (Φ.f 1 1 rfl a₁) ((x', y'') : (Cc (K := K) (S := S) (A' := A')).X (3 - 1)) +
        asDual (Φ.f 1 1 rfl x) ((x', y'') : (Cc (K := K) (S := S) (A' := A')).X (3 - 1))) = 0
    rw [← sub_sub, e1]
    change ω x' - _ = 0
    rw [e2]
    exact sub_eq_zero.mpr e3.symm
  obtain ⟨c, hc⟩ := ZInQ.Contrib.OneProof.Ms7Mx.R17.DualCoc.dual_cob_of_vanish _ 3 1
    (φ - Φ.f 1 1 rfl (a₁ + x)) hvan
  exact ⟨c, by rw [hc]; abel⟩

end ZInQ.Contrib.OneProof.Ms7Mx.R17.PTDeg1
