import ZInQKernel.Contrib.OneProof.Ms7Mx.R8.Defs
import ZInQKernel.Contrib.OneProof.Ms7Mx.R8.Classes
import ZInQKernel.Contrib.OneProof.Ms7Mx.R8.ZTwo

/-!
# From all finite cyclotomic levels to the integral line `ℤ₂(1)`

For a place `v` of `S`, let `B` be the complex of continuous cochains of `G_{K_v}` with values in
`ℤ₂(1)`, `B_k` the one with values in `ℤ/2^k(1)`, and `C`, `C_k` the integral and level-`k`
compact cones. Reduction modulo `2^k` is surjective on cochains with kernel `2^k`, and it
commutes with the differentials, the restrictions, the cone differentials and the inclusion of
one local complex.

* `integralLocalToCompact_quasiIsoAt`: if the inclusion `B_k[−1] → C_k` is an isomorphism on
  cohomology in degree three for every `k`, then so is `B[−1] → C`. Injectivity uses the
  vanishing of `H³(B)` (every level 2-cocycle lifts to an integral 2-cocycle) and the finiteness
  of the level cohomology (approximate coboundaries are coboundaries); surjectivity is a
  successive approximation, completed by two-adic completeness and separatedness.
* `integralLocal_shift_equiv`: if `H²(B_k) ≅ ℤ/2^k` for every `k`, then `H²(B)` is free of rank
  one over `ℤ₂`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R8

open CategoryTheory NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.FibreDuality
open ZInQ.Contrib.RC53Assist.IntegralDuality ZInQ.Contrib.RC53Assist.Finiteness
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Manuscript.RC.Local

/-- A quasi-isomorphism in degree `n` satisfies the elementwise conditions. -/
private theorem elementwise_of_qi {R : Type} [CommRing R] {A B : GCx R} (f : GHom A B)
    (m n p : ℤ) (hmn : m + 1 = n) (hnp : n + 1 = p) (h : QuasiIsoAt (GHom.toCC f) n) :
    (∀ z : A.X n, A.d n p hnp z = 0 → ∀ y : B.X m, B.d m n hmn y = f.f n n rfl z →
      ∃ x : A.X m, A.d m n hmn x = z) ∧
    (∀ w : B.X n, B.d n p hnp w = 0 → ∃ z : A.X n, A.d n p hnp z = 0 ∧
      ∃ y : B.X m, f.f n n rfl z - w = B.d m n hmn y) := by
  rw [quasiIsoAt_iff' _ m n p ((ComplexShape.up ℤ).prev_eq' hmn)
    ((ComplexShape.up ℤ).next_eq' hnp), quasiIso_iff_bijective_homologyMapLin] at h
  refine ⟨fun z hz y hy => ?_, fun w hw => ?_⟩
  · have hz' : ((A.toCC).d n p).hom z = 0 := (GCx.toCC_d_hom A n p hnp z).trans hz
    let zc : LinearMap.ker ((A.toCC).d n p).hom := ⟨z, hz'⟩
    have h0 : homologyMapLin ((HomologicalComplex.shortComplexFunctor' (ModuleCat R)
        (ComplexShape.up ℤ) m n p).map (GHom.toCC f)) (Submodule.Quotient.mk zc) = 0 := by
      change (Submodule.Quotient.mk (cyclesMapLin ((HomologicalComplex.shortComplexFunctor'
        (ModuleCat R) (ComplexShape.up ℤ) m n p).map (GHom.toCC f)) zc) :
          LinearMap.ker ((B.toCC).d n p).hom ⧸ LinearMap.range
            ((B.toCC).sc' m n p).moduleCatToCycles) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨y, Subtype.ext ?_⟩
      exact (GCx.toCC_d_hom B m n hmn y).trans hy
    have h1 := h.1 (h0.trans (map_zero _).symm)
    rw [Submodule.Quotient.mk_eq_zero] at h1
    obtain ⟨x, hx⟩ := h1
    exact ⟨x, (GCx.toCC_d_hom A m n hmn x).symm.trans (congrArg Subtype.val hx)⟩
  · have hw' : ((B.toCC).d n p).hom w = 0 := (GCx.toCC_d_hom B n p hnp w).trans hw
    obtain ⟨c, hc⟩ := h.2 (Submodule.Quotient.mk ⟨w, hw'⟩)
    induction c using Submodule.Quotient.induction_on with
    | H zc =>
      have hc' : (Submodule.Quotient.mk (cyclesMapLin ((HomologicalComplex.shortComplexFunctor'
          (ModuleCat R) (ComplexShape.up ℤ) m n p).map (GHom.toCC f)) zc) :
            LinearMap.ker ((B.toCC).d n p).hom ⧸ LinearMap.range
              ((B.toCC).sc' m n p).moduleCatToCycles) = Submodule.Quotient.mk ⟨w, hw'⟩ := hc
      rw [Submodule.Quotient.eq] at hc'
      obtain ⟨y, hy⟩ := hc'
      refine ⟨zc.1, (GCx.toCC_d_hom A n p hnp zc.1).symm.trans zc.2, y, ?_⟩
      exact (congrArg Subtype.val hy).symm.trans (GCx.toCC_d_hom B m n hmn y)

/-- No `2^k`-torsion from no `2`-torsion. -/
private theorem two_pow_torsionFree {M : Type*} [AddCommGroup M] [Module ℤ_[2] M]
    (ht : ∀ m : M, (2 : ℤ_[2]) • m = 0 → m = 0) (k : ℕ) (m : M)
    (h : (2 : ℤ_[2]) ^ k • m = 0) : m = 0 := by
  induction k generalizing m with
  | zero => simpa using h
  | succ k ih =>
    apply ih
    apply ht
    rw [smul_smul, ← pow_succ']
    exact h

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  [HasTwoPowerRoots K S]

variable (K S) in
/-- The integral local complex at `v`. -/
private abbrev Bv (v : Places K S) : GCx ℤ_[2] :=
  natCx (contCochains ℤ_[2] (Gloc K v.1) (ResMod (locMap K S v.1) (IntegralTate1 K S)))

variable (K S) in
/-- The local complex at `v` at level `k`. -/
private abbrev Bk (k : ℕ) (v : Places K S) : GCx ℤ :=
  natCx (contCochains ℤ (Gloc K v.1) (ResMod (locMap K S v.1) (FiniteCyclotomicLine K S k)))

variable (K S) in
/-- Reduction of global cochains modulo `2^k`. -/
private abbrev rG (k : ℕ) (m : ℤ) :=
  red (GKS K S) (integralCoefficientProj K S) (integralCoefficient_isTwoAdicLimit K S) k m

variable (K S) in
/-- Reduction of local cochains modulo `2^k`. -/
private abbrev rL (w : Places K S) (k : ℕ) (m : ℤ) :=
  red (Gloc K w.1) (T := ResMod (locMap K S w.1) (IntegralTate1 K S))
    (L := fun k => ResMod (locMap K S w.1) (FiniteCyclotomicLine K S k))
    (integralCoefficientProj K S) (isTwoAdicLimit_res w.1) k m

variable (K S) in
/-- Reduction of the compact cone modulo `2^k`. -/
private def rC (k : ℕ) (n : ℤ) :
    (integralCompactTarget K S).X n →+ (levelCompactTarget K S k).X n where
  toFun c := ((rG K S k n c.1, fun w => rL K S w k (n - 1) (c.2 w)) :
    (levelCompactTarget K S k).X n)
  map_zero' := Prod.ext (map_zero _) (funext fun w => map_zero (rL K S w k (n - 1)))
  map_add' _ _ := Prod.ext (map_add _ _ _) (funext fun w => map_add (rL K S w k (n - 1)) _ _)

private theorem rL_res (w : Places K S) (k : ℕ) (i j : ℤ) (h : i = j)
    (a : (natCx (contCochains ℤ_[2] (GKS K S) (IntegralTate1 K S))).X i) :
    rL K S w k j ((resS ℤ_[2] (GKS K S) (fun w : Places K S => Gloc K w.1)
      (fun w => locMap K S w.1) (IntegralTate1 K S)).f i j h a w) =
    (resS ℤ (GKS K S) (fun w : Places K S => Gloc K w.1)
      (fun w => locMap K S w.1) (FiniteCyclotomicLine K S k)).f i j h (rG K S k i a) w := by
  subst h
  cases i with
  | ofNat n => exact cochain_ext fun x => rfl
  | negSucc n => rfl

private theorem rC_d (k : ℕ) (i j : ℤ) (h : i + 1 = j) (c : (integralCompactTarget K S).X i) :
    rC K S k j ((integralCompactTarget K S).d i j h c) =
      (levelCompactTarget K S k).d i j h (rC K S k i c) := by
  refine Prod.ext ?_ (funext fun w => ?_)
  · exact red_comm (integralCoefficient_isTwoAdicLimit K S)
      (integralCoefficient_isEquivariantLevels K S) k i j h c.1
  · change rL K S w k (j - 1) ((resS ℤ_[2] (GKS K S) (fun w : Places K S => Gloc K w.1)
        (fun w => locMap K S w.1) (IntegralTate1 K S)).f i (j - 1) (by omega) c.1 w -
        (Bv K S w).d (i - 1) (j - 1) (by omega) (c.2 w)) =
      (resS ℤ (GKS K S) (fun w : Places K S => Gloc K w.1)
        (fun w => locMap K S w.1) (FiniteCyclotomicLine K S k)).f i (j - 1) (by omega)
          (rG K S k i c.1) w -
        (levelLocalCx K S k w).d (i - 1) (j - 1) (by omega) (rL K S w k (i - 1) (c.2 w))
    rw [map_sub, rL_res, red_comm (isTwoAdicLimit_res w.1) (isEquivariantLevels_res w.1) k]
    rfl

open scoped Classical in
private theorem rC_incl (k : ℕ) (v : Places K S) (z : (Bv K S v).X 2) :
    rC K S k 3 ((integralLocalToCompactTarget K S v).f 3 3 rfl z) =
      (levelLocalToCompact K S k v).f 3 3 rfl (rL K S v k 2 z) := by
  refine Prod.ext (map_zero (rG K S k 3)) (funext fun w => ?_)
  by_cases hw : w = v
  · subst hw
    change rL K S w k (3 - 1) (Pi.single (M := fun w => (Bv K S w).X 2) w z w) =
      Pi.single (M := fun w => (Bk K S k w).X 2) w (rL K S w k 2 z) w
    rw [Pi.single_eq_same, Pi.single_eq_same]
    rfl
  · change rL K S w k (3 - 1) (Pi.single (M := fun w => (Bv K S w).X 2) v z w) =
      Pi.single (M := fun w => (Bk K S k w).X 2) v (rL K S v k 2 z) w
    rw [Pi.single_eq_of_ne hw, Pi.single_eq_of_ne hw, map_zero]

private theorem C_torsionFree (n : ℤ) (c : (integralCompactTarget K S).X n)
    (hc : (2 : ℤ_[2]) • c = 0) : c = 0 :=
  Prod.ext (cochains_torsionFree (integralCoefficient_isTwoAdicLimit K S) n c.1
      (congrArg Prod.fst hc))
    (funext fun w => cochains_torsionFree (isTwoAdicLimit_res w.1) (n - 1) (c.2 w)
      (congrFun (congrArg Prod.snd hc) w))

private theorem C_separated (n : ℤ) (c : (integralCompactTarget K S).X n)
    (hc : ∀ k : ℕ, ∃ c', c = (2 : ℤ_[2]) ^ k • c') : c = 0 := by
  choose c' hc' using hc
  exact Prod.ext (cochains_separated (integralCoefficient_isTwoAdicLimit K S) n c.1
      (fun k => ⟨(c' k).1, congrArg Prod.fst (hc' k)⟩))
    (funext fun w => cochains_separated (isTwoAdicLimit_res w.1) (n - 1) (c.2 w)
      (fun k => ⟨(c' k).2 w, congrFun (congrArg Prod.snd (hc' k)) w⟩))

private theorem C_complete (n : ℤ) (s : ℕ → (integralCompactTarget K S).X n)
    (hs : ∀ k, ∃ a, s (k + 1) - s k = (2 : ℤ_[2]) ^ k • a) :
    ∃ s', ∀ k, ∃ a, s' - s k = (2 : ℤ_[2]) ^ k • a := by
  choose a ha using hs
  obtain ⟨g, hg⟩ := cochains_complete (integralCoefficient_isTwoAdicLimit K S) n
    (fun k => (s k).1) (fun k => ⟨(a k).1, congrArg Prod.fst (ha k)⟩)
  have hl : ∀ w : Places K S, ∃ t : (Bv K S w).X (n - 1), ∀ k, ∃ e : (Bv K S w).X (n - 1),
      t - (s k).2 w = (2 : ℤ_[2]) ^ k • e := fun w =>
    cochains_complete (isTwoAdicLimit_res w.1) (n - 1) (fun k => (s k).2 w)
      (fun k => ⟨(a k).2 w, congrFun (congrArg Prod.snd (ha k)) w⟩)
  choose t ht using hl
  choose e he using ht
  choose eg heg using hg
  refine ⟨((g, t) : (integralCompactTarget K S).X n), fun k =>
    ⟨((eg k, fun w => e w k) : (integralCompactTarget K S).X n), ?_⟩⟩
  exact Prod.ext (heg k) (funext fun w => he w k)

private theorem rC_surjective (k : ℕ) (n : ℤ) : Function.Surjective (rC K S k n) := by
  intro c
  obtain ⟨a, ha⟩ := red_surjective (integralCoefficient_isTwoAdicLimit K S) k n c.1
  have hl : ∀ w : Places K S, ∃ b : (Bv K S w).X (n - 1), rL K S w k (n - 1) b = c.2 w :=
    fun w => red_surjective (isTwoAdicLimit_res w.1) k (n - 1) (c.2 w)
  choose b hb using hl
  exact ⟨((a, b) : (integralCompactTarget K S).X n), Prod.ext ha (funext hb)⟩

private theorem rC_ker (k : ℕ) (n : ℤ) (c : (integralCompactTarget K S).X n)
    (hc : rC K S k n c = 0) : ∃ c', c = (2 : ℤ_[2]) ^ k • c' := by
  obtain ⟨a, ha⟩ := red_ker (integralCoefficient_isTwoAdicLimit K S) k n c.1
    (congrArg Prod.fst hc)
  have hl : ∀ w : Places K S, ∃ b : (Bv K S w).X (n - 1), c.2 w = (2 : ℤ_[2]) ^ k • b :=
    fun w => red_ker (isTwoAdicLimit_res w.1) k (n - 1) (c.2 w)
      (congrFun (congrArg Prod.snd hc) w)
  choose b hb using hl
  exact ⟨((a, b) : (integralCompactTarget K S).X n), Prod.ext ha (funext hb)⟩

/-- Lifting: every level-`k` local 2-cocycle is the reduction of an integral 2-cocycle. -/
private theorem lift_cocycle (hloc : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneLocalFiniteness)
    (hLD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneLocalDimensionTwo)
    (v : Places K S) (k : ℕ) (x : (Bk K S k v).X 2) (hx : (Bk K S k v).d 2 3 rfl x = 0) :
    ∃ z : (Bv K S v).X 2, (Bv K S v).d 2 3 rfl z = 0 ∧ rL K S v k 2 z = x := by
  obtain ⟨x', rfl⟩ := red_surjective (isTwoAdicLimit_res v.1) k 2 x
  have hd : rL K S v k 3 ((Bv K S v).d 2 3 rfl x') = 0 := by
    rw [red_comm (isTwoAdicLimit_res v.1) (isEquivariantLevels_res v.1) k 2 3 rfl]
    exact hx
  obtain ⟨e, he⟩ := red_ker (isTwoAdicLimit_res v.1) k 3 _ hd
  have hde : (Bv K S v).d 3 (3 + 1) rfl e = 0 := by
    apply two_pow_torsionFree (cochains_torsionFree (isTwoAdicLimit_res v.1) (3 + 1)) k
    rw [← map_smul, ← he]
    exact (Bv K S v).d_d 2 3 (3 + 1) rfl rfl x'
  have := local_tate1_subsingleton (S := S) hloc hLD v.1 3 (by norm_num)
  obtain ⟨g0, hg⟩ := (gcxCls_eq_zero_iff (Bv K S v) 3 ⟨e, hde⟩).1 (Subsingleton.elim _ _)
  obtain ⟨g, rfl⟩ : ∃ g : (Bv K S v).X 2, g = g0 := ⟨g0, rfl⟩
  have hg' : (Bv K S v).d 2 3 rfl g = e := hg
  refine ⟨x' - (2 : ℤ_[2]) ^ k • g, ?_, ?_⟩
  · rw [map_sub, map_smul, he, hg', sub_self]
  · rw [map_sub, red_two_pow_smul (isTwoAdicLimit_res v.1) k 2 g, sub_zero]

variable (K S) in
/-- The local inclusion in degree three, on integral local 2-cochains. -/
private def fB (v : Places K S) : (Bv K S v).X 2 →ₗ[ℤ_[2]] (integralCompactTarget K S).X 3 :=
  (integralLocalToCompactTarget K S v).f 3 3 rfl

/-- Injectivity in degree three of the integral local inclusion. -/
private theorem inj_part (hloc : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneLocalFiniteness)
    (v : Places K S)
    (hlev : ∀ k : ℕ, QuasiIsoAt (GHom.toCC (levelLocalToCompact K S k v)) 3)
    (z : (Bv K S v).X 2) (hz : (Bv K S v).d 2 3 rfl z = 0)
    (y : (integralCompactTarget K S).X 2)
    (hy : (integralCompactTarget K S).d 2 3 rfl y =
      (integralLocalToCompactTarget K S v).f 3 3 rfl z) :
    ∃ x : (Bv K S v).X 1, (Bv K S v).d 1 2 rfl x = z := by
  have happrox : ∀ k : ℕ, ∃ (b : (Bv K S v).X 2) (a : (Bv K S v).X 1),
      z - (Bv K S v).d 1 2 rfl a = (2 : ℤ_[2]) ^ k • b := by
    intro k
    obtain ⟨hinjk, -⟩ := elementwise_of_qi (levelLocalToCompact K S k v) 2 3 4 rfl rfl (hlev k)
    have hzk : (shiftDown (levelLocalCx K S k v)).d 3 4 rfl (rL K S v k 2 z) = 0 := by
      change -((Bk K S k v).d 2 3 rfl (rL K S v k 2 z)) = 0
      rw [← red_comm (isTwoAdicLimit_res v.1) (isEquivariantLevels_res v.1) k 2 3 rfl, hz,
        map_zero, neg_zero]
    have hyk : (levelCompactTarget K S k).d 2 3 rfl (rC K S k 2 y) =
        (levelLocalToCompact K S k v).f 3 3 rfl (rL K S v k 2 z) := by
      rw [← rC_d, hy, rC_incl]
    obtain ⟨xk, hxk⟩ := hinjk _ hzk _ hyk
    obtain ⟨a, ha⟩ := red_surjective (isTwoAdicLimit_res v.1) k 1 xk
    have hxk' : -((Bk K S k v).d 1 2 rfl (rL K S v k 1 a)) = rL K S v k 2 z := by
      rw [ha]
      exact hxk
    obtain ⟨b, hb⟩ := red_ker (isTwoAdicLimit_res v.1) k 2 (z + (Bv K S v).d 1 2 rfl a) (by
      rw [map_add, red_comm (isTwoAdicLimit_res v.1) (isEquivariantLevels_res v.1) k 1 2 rfl,
        ← hxk']
      exact neg_add_cancel _)
    exact ⟨b, -a, by rw [map_neg, sub_neg_eq_add]; exact hb⟩
  exact exists_eq_of_forall_two_pow ((Bv K S v).d 0 1 rfl) ((Bv K S v).d 1 2 rfl)
    (fun p => (Bv K S v).d_d _ _ _ _ _ p) (cochains_separated (isTwoAdicLimit_res v.1) 2)
    (cochains_complete (isTwoAdicLimit_res v.1) 1)
    (fun k => twoPowResidualFinite_of_levels (isTwoAdicLimit_res v.1)
      (isEquivariantLevels_res v.1) k 0 1 2 rfl rfl (local_level_finite hloc v.1 k 1)) z happrox

/-- One approximation step for surjectivity in degree three. -/
private theorem step (hloc : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneLocalFiniteness)
    (hLD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneLocalDimensionTwo)
    (v : Places K S) (hlev1 : QuasiIsoAt (GHom.toCC (levelLocalToCompact K S 1 v)) 3)
    (w : (integralCompactTarget K S).X 3) (hw : (integralCompactTarget K S).d 3 4 rfl w = 0) :
    ∃ (z : (Bv K S v).X 2) (y : (integralCompactTarget K S).X 2)
      (w' : (integralCompactTarget K S).X 3),
      (Bv K S v).d 2 3 rfl z = 0 ∧ (integralCompactTarget K S).d 3 4 rfl w' = 0 ∧
      fB K S v z - w =
        (integralCompactTarget K S).d 2 3 rfl y - (2 : ℤ_[2]) • w' := by
  obtain ⟨-, hsurj1⟩ := elementwise_of_qi (levelLocalToCompact K S 1 v) 2 3 4 rfl rfl hlev1
  have hw1 : (levelCompactTarget K S 1).d 3 4 rfl (rC K S 1 3 w) = 0 := by
    rw [← rC_d, hw, map_zero]
  obtain ⟨z₁, hz₁, y₁, hy₁⟩ := hsurj1 _ hw1
  have hz₁' : (Bk K S 1 v).d 2 3 rfl z₁ = 0 := neg_eq_zero.1 hz₁
  obtain ⟨z, hz, hzz⟩ := lift_cocycle hloc hLD v 1 z₁ hz₁'
  obtain ⟨y, rfl⟩ := rC_surjective 1 2 y₁
  obtain ⟨u, hu⟩ := rC_ker 1 3 ((integralLocalToCompactTarget K S v).f 3 3 rfl z - w -
      (integralCompactTarget K S).d 2 3 rfl y) (by
    rw [map_sub, map_sub, rC_incl, rC_d, hzz, hy₁, sub_self])
  have hfz : (integralCompactTarget K S).d 3 4 rfl
      ((integralLocalToCompactTarget K S v).f 3 3 rfl z) = 0 := by
    rw [← (integralLocalToCompactTarget K S v).comm 3 4 3 4 rfl rfl rfl rfl z]
    have h0 : (shiftDown (localCx ℤ_[2] (GKS K S) (fun w : Places K S => Gloc K w.1)
        (fun w => locMap K S w.1) (IntegralTate1 K S) v)).d 3 4 rfl z = 0 := by
      change -((Bv K S v).d 2 3 rfl z) = 0
      rw [hz, neg_zero]
    rw [h0, map_zero]
  have hdu : (integralCompactTarget K S).d 3 4 rfl u = 0 := by
    apply C_torsionFree 4
    rw [← map_smul, ← pow_one (2 : ℤ_[2]), ← hu, map_sub, map_sub,
      (integralCompactTarget K S).d_d, sub_zero, hw, sub_zero, hfz]
  refine ⟨z, y, -u, hz, by rw [map_neg, hdu, neg_zero], ?_⟩
  have hfin : (integralLocalToCompactTarget K S v).f 3 3 rfl z - w =
      (integralCompactTarget K S).d 2 3 rfl y - (2 : ℤ_[2]) • -u := by
    rw [smul_neg, sub_neg_eq_add, ← pow_one (2 : ℤ_[2]), ← hu]
    abel
  exact hfin

/-- Surjectivity in degree three of the integral local inclusion. -/
private theorem surj_part (hloc : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneLocalFiniteness)
    (hLD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneLocalDimensionTwo)
    (v : Places K S) (hlev1 : QuasiIsoAt (GHom.toCC (levelLocalToCompact K S 1 v)) 3)
    (w : (integralCompactTarget K S).X 3) (hw : (integralCompactTarget K S).d 3 4 rfl w = 0) :
    ∃ (z : (Bv K S v).X 2), (Bv K S v).d 2 3 rfl z = 0 ∧
      ∃ y : (integralCompactTarget K S).X 2,
        fB K S v z - w =
          (integralCompactTarget K S).d 2 3 rfl y := by
  have hstep : ∀ c : {c : (integralCompactTarget K S).X 3 //
      (integralCompactTarget K S).d 3 4 rfl c = 0},
      ∃ (z : (Bv K S v).X 2) (y : (integralCompactTarget K S).X 2)
        (c' : {c : (integralCompactTarget K S).X 3 //
          (integralCompactTarget K S).d 3 4 rfl c = 0}),
        (Bv K S v).d 2 3 rfl z = 0 ∧
        fB K S v z - c.1 =
          (integralCompactTarget K S).d 2 3 rfl y - (2 : ℤ_[2]) • c'.1 := by
    intro c
    obtain ⟨z, y, w', hz, hw', h⟩ := step hloc hLD v hlev1 c.1 c.2
    exact ⟨z, y, ⟨w', hw'⟩, hz, h⟩
  choose Zf Yf Nf hZf hNf using hstep
  obtain ⟨W, hW0, hWs⟩ : ∃ W : ℕ → {c : (integralCompactTarget K S).X 3 //
      (integralCompactTarget K S).d 3 4 rfl c = 0}, W 0 = ⟨w, hw⟩ ∧
      ∀ j, W (j + 1) = Nf (W j) :=
    ⟨fun j => Nat.rec ⟨w, hw⟩ (fun _ c => Nf c) j, rfl, fun _ => rfl⟩
  obtain ⟨Zn, hZ0, hZs⟩ : ∃ Zn : ℕ → (Bv K S v).X 2, Zn 0 = 0 ∧
      ∀ n, Zn (n + 1) = Zn n + (2 : ℤ_[2]) ^ n • Zf (W n) :=
    ⟨fun n => ∑ j ∈ Finset.range n, (2 : ℤ_[2]) ^ j • Zf (W j), Finset.sum_range_zero _,
      fun n => Finset.sum_range_succ _ n⟩
  obtain ⟨Yn, hY0, hYs⟩ : ∃ Yn : ℕ → (integralCompactTarget K S).X 2, Yn 0 = 0 ∧
      ∀ n, Yn (n + 1) = Yn n + (2 : ℤ_[2]) ^ n • Yf (W n) :=
    ⟨fun n => ∑ j ∈ Finset.range n, (2 : ℤ_[2]) ^ j • Yf (W j), Finset.sum_range_zero _,
      fun n => Finset.sum_range_succ _ n⟩
  have hinv : ∀ n, fB K S v (Zn n) - w =
      (integralCompactTarget K S).d 2 3 rfl (Yn n) - (2 : ℤ_[2]) ^ n • (W n).1 := by
    intro n
    induction n with
    | zero => rw [hZ0, hY0, hW0, map_zero, map_zero, pow_zero, one_smul]
    | succ n ih =>
      rw [hZs, hYs, hWs, map_add, map_add, map_smul, map_smul]
      linear_combination (norm := module) ih + (2 : ℤ_[2]) ^ n • hNf (W n)
  obtain ⟨Z, hZ⟩ := cochains_complete (isTwoAdicLimit_res v.1) 2 Zn
    (fun n => ⟨Zf (W n), by rw [hZs, add_sub_cancel_left]⟩)
  obtain ⟨Y, hY⟩ := C_complete 2 Yn (fun n => ⟨Yf (W n), by rw [hYs, add_sub_cancel_left]⟩)
  choose a ha using hZ
  choose b hb using hY
  have hZc : ∀ n, (Bv K S v).d 2 3 rfl (Zn n) = 0 := by
    intro n
    induction n with
    | zero => rw [hZ0, map_zero]
    | succ n ih => rw [hZs, map_add, map_smul, ih, hZf, smul_zero, add_zero]
  have hdZ : (Bv K S v).d 2 3 rfl Z = 0 :=
    cochains_separated (isTwoAdicLimit_res v.1) 3 _ (fun k => ⟨(Bv K S v).d 2 3 rfl (a k), by
      rw [← map_smul, ← ha k, map_sub, hZc, sub_zero]⟩)
  refine ⟨Z, hdZ, Y, ?_⟩
  rw [← sub_eq_zero]
  apply C_separated 3
  intro k
  refine ⟨fB K S v (a k) - (W k).1 -
    (integralCompactTarget K S).d 2 3 rfl (b k), ?_⟩
  have e1 : Z = Zn k + (2 : ℤ_[2]) ^ k • a k := by rw [← ha k]; abel
  have e2 : Y = Yn k + (2 : ℤ_[2]) ^ k • b k := by rw [← hb k]; abel
  rw [e1, e2, map_add, map_add, map_smul, map_smul]
  linear_combination (norm := module) hinv k

/-- If every finite level inclusion of the local complex into the compact cone is an isomorphism
on degree-three cohomology, so is the integral one. -/
theorem integralLocalToCompact_quasiIsoAt
    (hloc : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneLocalFiniteness)
    (hLD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneLocalDimensionTwo)
    (v : Places K S)
    (hlev : ∀ k : ℕ, QuasiIsoAt (GHom.toCC (levelLocalToCompact K S k v)) 3) :
    QuasiIsoAt (GHom.toCC (integralLocalToCompactTarget K S v)) 3 := by
  apply quasiIsoAt_toCC_of_elementwise _ 2 3 4 rfl rfl
  · intro z hz y hy
    obtain ⟨x, hx⟩ := inj_part hloc v hlev z (neg_eq_zero.1 hz) y hy
    refine ⟨-x, ?_⟩
    change -((Bv K S v).d 1 2 rfl (-x)) = z
    rw [map_neg, neg_neg, hx]
  · intro w hw
    obtain ⟨z, hz, y, hy⟩ := surj_part hloc hLD v (hlev 1) w hw
    refine ⟨z, ?_, y, hy⟩
    change -((Bv K S v).d 2 3 rfl z) = 0
    rw [hz, neg_zero]

private theorem lev_cocycle (v : Places K S) (k : ℕ) (x : (Bv K S v).X 2)
    (hx : (Bv K S v).d 2 3 rfl x = 0) : (Bk K S k v).d 2 3 rfl (rL K S v k 2 x) = 0 := by
  rw [← red_comm (isTwoAdicLimit_res v.1) (isEquivariantLevels_res v.1) k 2 3 rfl, hx,
    map_zero]

/-- If `H²(G_{K_v}, ℤ/2^k(1))` is cyclic of order `2^k` for every `k`, then the degree-three
cohomology of the shifted integral local complex, that is `H²(G_{K_v}, ℤ₂(1))`, is free of rank
one over `ℤ₂`. -/
theorem integralLocal_shift_equiv
    (hloc : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneLocalFiniteness)
    (hLD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneLocalDimensionTwo)
    (v : Places K S)
    (he : ∀ k : ℕ, Nonempty ((levelLocalCx K S k v).toCC.homology 2 ≃+ ZMod (2 ^ k))) :
    Nonempty ((shiftDown (localCx ℤ_[2] (GKS K S) (fun w : Places K S => Gloc K w.1)
      (fun w => locMap K S w.1) (IntegralTate1 K S) v)).toCC.homology 3 ≃ₗ[ℤ_[2]] ℤ_[2]) := by
  have hpos : ∀ z : LinearMap.ker ((shiftDown (Bv K S v)).d 3 (3 + 1) rfl),
      (Bv K S v).d 2 3 rfl z.1 = 0 := by
    intro z
    have h : (shiftDown (Bv K S v)).d 3 (3 + 1) rfl z.1 = 0 := z.2
    exact neg_eq_zero.1 h
  have hcoc : ∀ (k : ℕ) (z : LinearMap.ker ((shiftDown (Bv K S v)).d 3 (3 + 1) rfl)),
      (Bk K S k v).d 2 3 rfl (rL K S v k 2 z.1) = 0 := by
    intro k z
    exact lev_cocycle v k z.1 (hpos z)
  let e : ∀ k : ℕ, (levelLocalCx K S k v).toCC.homology 2 ≃+ ZMod (2 ^ k) := fun k => (he k).some
  obtain ⟨φ, hφ⟩ : ∃ φ : ∀ k : ℕ, LinearMap.ker ((shiftDown (Bv K S v)).d 3 (3 + 1) rfl) →
      ZMod (2 ^ k), ∀ k z, φ k z = e k (gcxCls (levelLocalCx K S k v) 2
        ⟨rL K S v k 2 z.1, hcoc k z⟩) :=
    ⟨fun k z => e k (gcxCls (levelLocalCx K S k v) 2 ⟨rL K S v k 2 z.1, hcoc k z⟩),
      fun k z => rfl⟩
  have hφadd : ∀ k z z', φ k (z + z') = φ k z + φ k z' := by
    intro k z z'
    rw [hφ, hφ, hφ, ← map_add, ← map_add]
    congr 2
    exact Subtype.ext (map_add _ _ _)
  have hφkill : ∀ k z, (∃ x : (Bv K S v).X 1, (Bv K S v).d 1 2 rfl x = z.1) → φ k z = 0 := by
    rintro k z ⟨x, hx⟩
    rw [hφ]
    have h0 : gcxCls (levelLocalCx K S k v) 2 ⟨rL K S v k 2 z.1, hcoc k z⟩ = 0 := by
      refine (gcxCls_eq_zero_iff _ 2 _).2 ⟨rL K S v k 1 x, ?_⟩
      change (Bk K S k v).d 1 2 rfl (rL K S v k 1 x) = rL K S v k 2 z.1
      rw [← red_comm (isTwoAdicLimit_res v.1) (isEquivariantLevels_res v.1) k 1 2 rfl, hx]
    rw [h0, map_zero]
  have hresp : ∀ k z z', gcxCls (shiftDown (Bv K S v)) 3 z = gcxCls (shiftDown (Bv K S v)) 3 z' →
      φ k z = φ k z' := by
    intro k z z' h
    obtain ⟨x, hx⟩ := (gcxCls_eq_iff _ 3 z z').1 h
    obtain ⟨x1, rfl⟩ : ∃ x1 : (Bv K S v).X 1, x1 = x := ⟨x, rfl⟩
    have hk : φ k (z - z') = 0 := by
      refine hφkill k _ ⟨-x1, ?_⟩
      have hx' : -((Bv K S v).d 1 2 rfl x1) = z.1 - z'.1 := hx
      rw [map_neg, hx']
      rfl
    have hsplit := hφadd k (z - z') z'
    rw [sub_add_cancel, hk, zero_add] at hsplit
    exact hsplit
  have hsurjCls := gcxCls_surjective (shiftDown (Bv K S v)) 3
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ∀ k : ℕ, (shiftDown (Bv K S v)).toCC.homology 3 →+ ZMod (2 ^ k),
      ∀ k z, ψ k (gcxCls (shiftDown (Bv K S v)) 3 z) = φ k z := by
    refine ⟨fun k => AddMonoidHom.mk' (fun n => φ k (Function.surjInv hsurjCls n)) ?_,
      fun k z => ?_⟩
    · intro n m
      rw [← hφadd, hresp k _ (Function.surjInv hsurjCls n + Function.surjInv hsurjCls m)
        (by rw [map_add, Function.surjInv_eq hsurjCls, Function.surjInv_eq hsurjCls,
          Function.surjInv_eq hsurjCls])]
    · exact hresp k _ _ (Function.surjInv_eq hsurjCls _)
  have := moduleFinite_homology_shiftDown (Bv K S v) 3
    (local_tate1_moduleFinite (S := S) hloc v.1 (3 - 1))
  refine nonempty_linearEquiv_of_levels ψ (fun k => ?_) (fun k n => ?_)
  · intro a
    obtain ⟨c, hc⟩ := (e k).surjective a
    obtain ⟨x, rfl⟩ := gcxCls_surjective (levelLocalCx K S k v) 2 c
    have hx : (Bk K S k v).d 2 3 rfl x.1 = 0 := x.2
    obtain ⟨z, hz, hzx⟩ := lift_cocycle hloc hLD v k x.1 hx
    have hzs : z ∈ LinearMap.ker ((shiftDown (Bv K S v)).d 3 (3 + 1) rfl) := by
      show -((Bv K S v).d 2 3 rfl z) = 0
      rw [hz, neg_zero]
    refine ⟨gcxCls (shiftDown (Bv K S v)) 3 ⟨z, hzs⟩, ?_⟩
    rw [hψ, hφ, ← hc]
    have hxx : (⟨rL K S v k 2 z, hcoc k ⟨z, hzs⟩⟩ :
        LinearMap.ker ((levelLocalCx K S k v).d 2 (2 + 1) rfl)) = x := Subtype.ext hzx
    rw [hxx]
  · obtain ⟨z, rfl⟩ := hsurjCls n
    obtain ⟨z1, hz1⟩ : ∃ z1 : (Bv K S v).X 2, z1 = z.1 := ⟨z.1, rfl⟩
    rw [hψ]
    constructor
    · intro h
      rw [hφ] at h
      have h1 := (e k).map_eq_zero_iff.1 h
      obtain ⟨xk, hxk⟩ := (gcxCls_eq_zero_iff _ 2 _).1 h1
      obtain ⟨a, ha⟩ := red_surjective (isTwoAdicLimit_res v.1) k 1 xk
      have hxk' : (Bk K S k v).d 1 2 rfl (rL K S v k 1 a) = rL K S v k 2 z1 := by
        rw [ha, hz1]
        exact hxk
      obtain ⟨b, hb⟩ := red_ker (isTwoAdicLimit_res v.1) k 2 (z1 - (Bv K S v).d 1 2 rfl a) (by
        rw [map_sub, red_comm (isTwoAdicLimit_res v.1) (isEquivariantLevels_res v.1) k 1 2 rfl,
          hxk', sub_self])
      have hbc : (Bv K S v).d 2 3 rfl b = 0 := by
        apply two_pow_torsionFree (cochains_torsionFree (isTwoAdicLimit_res v.1) 3) k
        rw [← map_smul, ← hb, map_sub, (Bv K S v).d_d, sub_zero, hz1]
        exact hpos z
      have hbs : b ∈ LinearMap.ker ((shiftDown (Bv K S v)).d 3 (3 + 1) rfl) := by
        show -((Bv K S v).d 2 3 rfl b) = 0
        rw [hbc, neg_zero]
      refine ⟨gcxCls (shiftDown (Bv K S v)) 3 ⟨b, hbs⟩, ?_⟩
      rw [← map_smul]
      refine (gcxCls_eq_iff _ 3 _ _).2 ⟨-a, ?_⟩
      have hfin : (Bv K S v).d 1 2 rfl a = z1 - (2 : ℤ_[2]) ^ k • b := by
        rw [← hb, sub_sub_cancel]
      rw [hz1] at hfin
      have h2 : -((Bv K S v).d 1 2 rfl (-a)) = (Bv K S v).d 1 2 rfl a := by
        rw [map_neg, neg_neg]
      exact h2.trans hfin
    · rintro ⟨y, hy⟩
      obtain ⟨b, rfl⟩ := hsurjCls y
      rw [← map_smul] at hy
      rw [hresp k _ _ hy, hφ]
      have h0 : (⟨rL K S v k 2 ((2 : ℤ_[2]) ^ k • b).1, hcoc k _⟩ :
          LinearMap.ker ((levelLocalCx K S k v).d 2 (2 + 1) rfl)) = 0 :=
        Subtype.ext (red_two_pow_smul (isTwoAdicLimit_res v.1) k 2 b.1)
      rw [h0, map_zero, map_zero]

end ZInQ.Contrib.OneProof.Ms7Mx.R8
