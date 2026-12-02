import ZInQKernel.Contrib.OneProof.Ms7Mx.R17.PTDeg2

/-!
# The remaining degrees of the comparison

Outside degrees `0, 1, 2` both sides are acyclic: the global groups vanish in degrees `≥ 3`
(NSW (8.6.10)(ii)), the local groups in degrees `≥ 3` (NSW (7.1.8)(i), through `loc_nondeg`
outside `[0, 2]`), and `H⁰(A')` injects into `P⁰(A')`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R17.PTEdge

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

omit [NumberField K] in
theorem gl_neg {M : Type} [AddCommGroup M] [Module (ZMod 2) M] [DistribMulAction (GKS K S) M]
    [SMulCommClass (GKS K S) (ZMod 2) M] [TopologicalSpace M] [ContinuousAdd M]
    [ContinuousConstSMul (ZMod 2) M] [ContinuousSMul (GKS K S) M]
    (m : ℤ) (hm : m < 0) (x : (gl K S M).X m) : x = 0 := by
  obtain ⟨k, rfl⟩ := Int.eq_negSucc_of_lt_zero hm
  rfl

theorem lo_neg {M : Type} [AddCommGroup M] [Module (ZMod 2) M] [DistribMulAction (GKS K S) M]
    [SMulCommClass (GKS K S) (ZMod 2) M] [TopologicalSpace M] [ContinuousAdd M]
    [ContinuousConstSMul (ZMod 2) M] [ContinuousSMul (GKS K S) M]
    (m : ℤ) (hm : m < 0) (x : (lo K S M).X m) : x = 0 := by
  obtain ⟨k, rfl⟩ := Int.eq_negSucc_of_lt_zero hm
  exact funext fun v => rfl

omit [NumberField K] in
theorem d_zero_congr {R : Type} [CommRing R] (C : GCx R) (i j j' : ℤ) (h : i + 1 = j)
    (h' : i + 1 = j') (x : C.X i) : C.d i j h x = 0 ↔ C.d i j' h' x = 0 := by
  obtain rfl : j = j' := by omega
  rfl

theorem res_d_congr (m i j j' : ℤ) (h1 : m = j) (h2 : i + 1 = j) (h1' : m = j')
    (h2' : i + 1 = j') (b : (gl K S A').X m) (y : (lo K S A').X i) :
    (rs K S A').f m j h1 b = (lo K S A').d i j h2 y ↔
      (rs K S A').f m j' h1' b = (lo K S A').d i j' h2' y := by
  obtain rfl : j = j' := by omega
  rfl

/-- A functional on a cochain module all of whose cocycles vanish is a coboundary. -/
theorem surj_of_vanish (n : ℤ) (φ : (dualCx (Cc (K := K) (S := S) (A' := A')) 3).X n)
    (h : ∀ z : (Cc (K := K) (S := S) (A' := A')).X (3 - n),
      (Cc (K := K) (S := S) (A' := A')).d (3 - n) (3 - (n - 1)) (by omega) z = 0 →
        asDual φ z = 0) :
    ∃ a : (gl K S A).X n, (gl K S A).d n (n + 1) rfl a = 0 ∧
      ∃ c, φ = (globalDualityMap (Qd β hβ hβc) tr htr).f n n rfl a +
        (dualCx (Cc (K := K) (S := S) (A' := A')) 3).d (n - 1) n (sub_add_cancel n 1) c := by
  refine ⟨0, map_zero _, ?_⟩
  obtain ⟨c, hc⟩ := ZInQ.Contrib.OneProof.Ms7Mx.R17.DualCoc.dual_cob_of_vanish _ 3 n φ h
  refine ⟨c, ?_⟩
  rw [hc]
  exact ((congrArg (· + _) (map_zero _)).trans (zero_add _)).symm

/-- Injectivity in degrees `≥ 3`. -/
theorem inj_ge3 (H : PoitouTateMod2 β hβ hβc t) (n : ℤ) (hn : 3 ≤ n) :
    CohInj (globalDualityMap (Qd β hβ hβc) tr htr) n := by
  intro a ha _ _
  exact H.vanish_A n a hn ha

/-- Injectivity in negative degrees. -/
theorem inj_neg (n : ℤ) (hn : n < 0) : CohInj (globalDualityMap (Qd β hβ hβc) tr htr) n := by
  intro a _ _ _
  refine ⟨0, ?_⟩
  rw [gl_neg n hn a]
  exact map_zero _

/-- Surjectivity in degrees `≥ 4`: the compact cochains vanish in negative degrees. -/
theorem surj_ge4 (n : ℤ) (hn : 4 ≤ n) : CohSurj (globalDualityMap (Qd β hβ hβc) tr htr) n := by
  intro φ _
  apply surj_of_vanish
  rintro ⟨b, y⟩ _
  have hb : b = 0 := gl_neg (3 - n) (by omega) b
  have hy : y = 0 := lo_neg (3 - n - 1) (by omega) y
  subst hb hy
  exact map_zero _

/-- Surjectivity in degree three: `H⁰(A') → P⁰(A')` is injective. -/
theorem surj3 (H' : PoitouTateMod2 β.flip (fun g b a => hβ g a b) (hβc.comp continuous_swap) t) :
    CohSurj (globalDualityMap (Qd β hβ hβc) tr htr) 3 := by
  intro φ _
  apply surj_of_vanish
  rintro ⟨(b : (gl K S A').X 0), y⟩ hz
  have hy : y = 0 := lo_neg (3 - 3 - 1) (by omega) y
  subst hy
  have hb : IsCoc _ 0 b := congrArg Prod.fst hz
  have hres : (rs K S A').f 0 0 rfl b = 0 := by
    have h2 := congrArg Prod.snd hz
    change (rs K S A').f (3 - 3) (3 - (3 - 1) - 1) (by omega) b -
      (lo K S A').d (3 - 3 - 1) (3 - (3 - 1) - 1) (by omega) 0 = 0 at h2
    rw [map_zero, sub_zero] at h2
    exact h2
  have hb0 := H'.exact_H0 b hb hres
  subst hb0
  exact map_zero _

/-- Surjectivity in negative degrees: compact cocycles in degrees `≥ 4` are coboundaries. -/
theorem surj_neg (H' : PoitouTateMod2 β.flip (fun g b a => hβ g a b) (hβc.comp continuous_swap) t)
    (n : ℤ) (hn : n < 0) : CohSurj (globalDualityMap (Qd β hβ hβc) tr htr) n := by
  intro φ hφ
  have hφc := (ZInQ.Contrib.OneProof.Ms7Mx.R17.DualCoc.dual_coc_iff _ 3 n φ).mp hφ
  have hφc' : ∀ (k : ℤ) (hk : k + 1 = 3 - n) (c : (Cc (K := K) (S := S) (A' := A')).X k),
      asDual φ ((Cc (K := K) (S := S) (A' := A')).d k (3 - n) hk c) = 0 := by
    intro k hk c
    obtain rfl : k = 3 - (n + 1) := by omega
    exact hφc c
  apply surj_of_vanish
  rintro ⟨(b : (gl K S A').X (3 - n)), (y : (lo K S A').X (3 - n - 1))⟩ hz
  have hb : IsCoc _ (3 - n) b :=
    (d_zero_congr (gl K S A') (3 - n) (3 - (n - 1)) (3 - n + 1) (by omega) rfl b).mp
      (congrArg Prod.fst hz)
  have hres : (rs K S A').f (3 - n) (3 - n) rfl b =
      (lo K S A').d (3 - n - 1) (3 - n) (by omega) y :=
    (res_d_congr (3 - n) (3 - n - 1) (3 - (n - 1) - 1) (3 - n) (by omega) (by omega) rfl
      (by omega) b y).mp (sub_eq_zero.mp (congrArg Prod.snd hz))
  obtain ⟨b₀, hb₀⟩ := H'.vanish_A (3 - n) b (by omega) hb
  have hsplit := split_compact (K := K) (S := S) (A' := A') (3 - n) b₀ y
  rw [hb₀] at hsplit
  set y' : (lo K S A').X (3 - n - 1) := y - (rs K S A').f (3 - n - 1) (3 - n - 1) rfl b₀ with hy'
  have hy'c : IsCoc _ (3 - n - 1) y' := by
    refine (d_zero_congr (lo K S A') (3 - n - 1) (3 - n) (3 - n - 1 + 1) (by omega) rfl y').mp ?_
    rw [hy', map_sub, ← hres, ← hb₀]
    exact sub_eq_zero.mpr ((rs K S A').comm (3 - n - 1) (3 - n) (3 - n - 1) (3 - n)
      rfl (by omega) (by omega) rfl b₀)
  -- the local remainder is a coboundary: local cohomology vanishes in degrees `≥ 3`
  -- (`loc_nondeg` outside `[0, 2]`, read as NSW (7.1.8)(i))
  obtain ⟨y₀, hy₀⟩ := H'.loc_nondeg (3 - n - 1) (by omega) y' hy'c (by
    intro q _
    have hq : q = 0 := lo_neg (2 - (3 - n - 1)) (by omega) q
    subst hq
    unfold xi
    rw [map_zero]
    exact (finsum_congr fun v => map_zero (t v)).trans finsum_zero)
  have hsplit2 : @id ((Cc (K := K) (S := S) (A' := A')).X (3 - n))
      ((0, y') : (Cc (K := K) (S := S) (A' := A')).X (3 - n)) =
      (Cc (K := K) (S := S) (A' := A')).d (3 - n - 1) (3 - n) (by omega)
        ((0, -y₀) : (Cc (K := K) (S := S) (A' := A')).X (3 - n - 1)) := by
    refine Prod.ext (map_zero _).symm ?_
    change y' = (rs K S A').f (3 - n - 1) (3 - n - 1) rfl 0 -
      (lo K S A').d (3 - n - 1 - 1) (3 - n - 1) (by omega) (-y₀)
    rw [map_zero, map_neg, sub_neg_eq_add, zero_add]
    exact hy₀.symm
  change asDual φ (@id ((Cc (K := K) (S := S) (A' := A')).X (3 - n)) (b, y)) = 0
  rw [hsplit, map_add, hsplit2]
  exact (congrArg₂ (· + ·) (hφc' _ _ _) (hφc' _ _ _)).trans (add_zero 0)

end ZInQ.Contrib.OneProof.Ms7Mx.R17.PTEdge
