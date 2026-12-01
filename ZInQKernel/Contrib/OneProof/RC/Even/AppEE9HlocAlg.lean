import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosTwoTerm
import ZInQKernel.Contrib.OneProof.RC.Even.K16ConeData
import ZInQKernel.Contrib.OneProof.RC.Even.CharEvalHeightOne
import ZInQKernel.Contrib.OneProof.RC.Even.AppEOuterLamGroup

/-!
# E9 hloc, generic algebra

Pieces of the local comparison `LocalCmpPre` that do not depend on the Galois side:
* `e9Cone_f₁_surjective`, `e9ConeF₁Equiv`: in a K16 cone the map `f₁ : Mj → Mfull` is an isomorphism (the
  local factors `φ_q` are injective, so `π₁ = 0`);
* `e9_twoTerm_exactAt`, `e9_bc_twoTerm_exactAt`: a two-term complex, and its base change, is exact outside
  degrees `1` and `2`;
* `e9_hcompat`: the two rationalizations of `lamGroupToAtPrime` agree;
* `e9_rank_span_of_tf`, `e9_rank_ker_two`: the rank of `ker d̄` is `2` once `ker d̄ ↠ Mj` with kernel `R a`,
  `a` torsion-free and `Mj` of rank one;
* `e9_twoTermH2Torsion_of_rank`: `H²` of a two-term complex over a domain is torsion when the ranks satisfy
  `n₁ = n₂ + 2` and `ker d̄` has rank two;
* `e9LocalCmpPreOfUnit`: a `LocalCmpPre` with `π := u • Φ` for a unit `u`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open CategoryTheory CategoryTheory.Limits

/-! ### The cone map `f₁` is an isomorphism -/

section Cone

variable {R : Type} [CommRing R]

/-- In a K16 cone, `f₁ : Mj → Mfull` is onto: `π₁` lands in `∏ ker φ_q = 0`. -/
theorem e9Cone_f₁_surjective (C : K16ConeData R) : Function.Surjective C.f₁ := by
  intro m
  have h0 : C.π₁ m = 0 := by
    funext q
    apply Subtype.ext
    have hq : C.φ q ((C.π₁ m q : C.W q)) = 0 := (C.π₁ m q).2
    exact C.hφ q (by rw [hq]; simp)
  exact (C.h₁ m).mp h0

/-- **`f₁ : Mj ≃ Mfull`** for a K16 cone. -/
def e9ConeF₁Equiv (C : K16ConeData R) : C.Mj ≃ₗ[R] C.Mfull :=
  LinearEquiv.ofBijective C.f₁ ⟨C.hf₁, e9Cone_f₁_surjective C⟩

theorem e9ConeF₁Equiv_apply (C : K16ConeData R) (m : C.Mj) : e9ConeF₁Equiv C m = C.f₁ m := rfl

end Cone

/-! ### Exactness outside degrees one and two -/

section Exact

/-- A two-term complex is exact outside degrees `1` and `2`. -/
theorem e9_twoTerm_exactAt {S : Type} [CommRing S] {n₁ n₂ : ℕ} (D : Matrix (Fin n₂) (Fin n₁) S) (i : ℤ)
    (h1 : i ≠ 1) (h2 : i ≠ 2) : (twoTermComplex D).ExactAt i :=
  ShortComplex.exact_of_isZero_X₂ _ (HomologicalComplex.isZero_double_X (ModuleCat.ofHom D.mulVecLin)
    (c := ComplexShape.up ℤ) (show (ComplexShape.up ℤ).Rel 1 2 from rfl) i h1 h2)

/-- **The base change of a two-term complex is exact outside degrees `1` and `2`.** -/
theorem e9_bc_twoTerm_exactAt {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {n₁ n₂ : ℕ}
    (D : Matrix (Fin n₂) (Fin n₁) R) (i : ℤ) (h1 : i ≠ 1) (h2 : i ≠ 2) :
    (baseChangeComplex f (twoTermComplex D)).ExactAt i :=
  have := isIso_bcTwoTermHom f D
  (e9_twoTerm_exactAt (bcMat f D) i h1 h2).of_iso (asIso (bcTwoTermHom f D))

end Exact

/-! ### The two rationalizations agree -/

theorem e9_hcompat (hΛ : ∀ l : PowerSeries ℤ_[2], Outer.coeLam l ∈ lamHalf) {nb : ℕ} (x : Fin nb → ZMod 2)
    (𝔭 : Ideal lamHalf) [𝔭.IsPrime] :
    (algebraMap (Localization.AtPrime 𝔭) (FractionRing lamHalf)).comp
        (Outer.lamGroupToAtPrime lamHalf hΛ x 𝔭) =
      (Outer.baseChangeHom lamHalf hΛ x).comp (Outer.lamGroupToOuter nb) :=
  Outer.lamGroupToAtPrime_comp_eq lamHalf hΛ x 𝔭 _ fun a =>
    (IsScalarTower.algebraMap_apply lamHalf (Localization.AtPrime 𝔭) (FractionRing lamHalf) a).symm

/-! ### Ranks -/

section Rank

variable {R : Type} [CommRing R] [IsDomain R]

/-- The span of a torsion-free element has rank one. -/
theorem e9_rank_span_of_tf {M : Type} [AddCommGroup M] [Module R M] (a : M)
    (ha : ∀ r : R, r • a = 0 → r = 0) : Module.rank R (R ∙ a) = 1 := by
  let f : R →ₗ[R] (R ∙ a) := (LinearMap.toSpanSingleton R M a).codRestrict (R ∙ a)
    (fun r => Submodule.smul_mem _ r (Submodule.mem_span_singleton_self a))
  have hf : Function.Bijective f := by
    refine ⟨fun r s hrs => ?_, fun ⟨m, hm⟩ => ?_⟩
    · have h := congrArg Subtype.val hrs
      change r • a = s • a at h
      exact sub_eq_zero.mp (ha _ (by rw [sub_smul, h, sub_self]))
    · obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hm
      exact ⟨r, rfl⟩
  rw [← (LinearEquiv.ofBijective f hf).rank_eq, Module.rank_self]

/-- **`ker d̄` has rank two**: it surjects onto `Mj` (rank one) with kernel `R a`, `a` torsion-free. -/
theorem e9_rank_ker_two {K Mj : Type} [AddCommGroup K] [Module R K] [AddCommGroup Mj] [Module R Mj]
    (Φ : K →ₗ[R] Mj) (hs : Function.Surjective Φ) (a : K) (hk : LinearMap.ker Φ = R ∙ a)
    (ha : ∀ r : R, r • a = 0 → r = 0) (hMj : Module.rank R Mj = 1) : Module.rank R K = 2 := by
  have h1 := Submodule.rank_quotient_add_rank (LinearMap.ker Φ)
  rw [(Φ.quotKerEquivOfSurjective hs).rank_eq, hMj, hk, e9_rank_span_of_tf a ha] at h1
  rw [← h1]
  norm_num

/-- **`H²` of a two-term-shaped complex is torsion** when `n₁ = n₂ + 2`, `ker d̄` has rank two, and the
outer differentials vanish. -/
theorem e9_twoTermH2Torsion_of_rank (Q : CochainComplex (ModuleCat R) ℤ) (n₁ n₂ : ℕ) (hn : n₁ = n₂ + 2)
    (h01 : Q.d 0 1 = 0) (h23 : Q.d 2 3 = 0) (hX1 : Module.rank R (Q.X 1) = n₁)
    (hX2 : Module.rank R (Q.X 2) = n₂) (hker : Module.rank R (LinearMap.ker (twoTermDbar Q)) = 2) :
    TwoTermH2Torsion Q := by
  have hB1 : twoTermB1 Q = ⊥ := by
    rw [twoTermB1, h01]
    exact LinearMap.range_zero
  have hZ2 : twoTermZ2 Q = ⊤ := by
    rw [twoTermZ2, h23]
    exact LinearMap.ker_zero
  -- rank of the source `X1 / B1`
  have hsrc : Module.rank R (↑(Q.X 1) ⧸ twoTermB1 Q) = n₁ := by
    rw [hB1, (Submodule.quotEquivOfEqBot (⊥ : Submodule R (Q.X 1)) rfl).rank_eq, hX1]
  -- rank of the target `Z2`
  have htgt : Module.rank R (twoTermZ2 Q) = n₂ := by
    rw [hZ2, rank_top, hX2]
  -- rank-nullity for `d̄`
  have hrn := LinearMap.rank_range_add_rank_ker (twoTermDbar Q)
  rw [hker, hsrc, hn] at hrn
  have hlt : Module.rank R (LinearMap.range (twoTermDbar Q)) < Cardinal.aleph0 :=
    lt_of_le_of_lt (Submodule.rank_le _) (by rw [htgt]; exact Cardinal.natCast_lt_aleph0)
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp hlt
  have hm2 : m = n₂ := by
    rw [hm] at hrn
    have : m + 2 = n₂ + 2 := by exact_mod_cast hrn
    omega
  -- the cokernel has rank zero
  have hq := Submodule.rank_quotient_add_rank (LinearMap.range (twoTermDbar Q))
  rw [hm, hm2, htgt] at hq
  have hqlt : Module.rank R (↥(twoTermZ2 Q) ⧸ LinearMap.range (twoTermDbar Q)) < Cardinal.aleph0 := by
    refine lt_of_le_of_lt ?_ (Cardinal.natCast_lt_aleph0 (n := n₂))
    rw [← hq]
    exact le_self_add
  obtain ⟨c, hc⟩ := Cardinal.lt_aleph0.mp hqlt
  have hc0 : c = 0 := by
    rw [hc] at hq
    have : c + n₂ = n₂ := by exact_mod_cast hq
    omega
  have hzero : Module.rank R (↥(twoTermZ2 Q) ⧸ LinearMap.range (twoTermDbar Q)) = 0 := by
    rw [hc, hc0, Nat.cast_zero]
  intro w hw
  obtain ⟨r, hr, hrw⟩ := (rank_eq_zero_iff.mp hzero) (Submodule.Quotient.mk ⟨w, hw⟩)
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hrw
  obtain ⟨q, hq'⟩ := hrw
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  refine ⟨r, hr, z, ?_⟩
  have h3 := congrArg Subtype.val hq'
  rw [twoTermDbar_mk] at h3
  exact h3

/-- **`H²` of a base-changed two-term complex is torsion** when `n₁ = n₂ + 2` and `ker d̄` has rank two. -/
theorem e9_bc_twoTermH2Torsion {R' : Type} [CommRing R'] (f : R' →+* R) {n₁ n₂ : ℕ}
    (D : Matrix (Fin n₂) (Fin n₁) R') (hn : n₁ = n₂ + 2)
    (hker : Module.rank R (LinearMap.ker (twoTermDbar (baseChangeComplex f (twoTermComplex D)))) = 2) :
    TwoTermH2Torsion (baseChangeComplex f (twoTermComplex D)) := by
  have := isIso_bcTwoTermHom f D
  let e := asIso (bcTwoTermHom f D)
  have hz : ∀ i : ℤ, i ≠ 1 → i ≠ 2 → IsZero ((baseChangeComplex f (twoTermComplex D)).X i) := fun i h1 h2 =>
    (HomologicalComplex.isZero_double_X (ModuleCat.ofHom (bcMat f D).mulVecLin) (c := ComplexShape.up ℤ)
      (show (ComplexShape.up ℤ).Rel 1 2 from rfl) i h1 h2).of_iso (HomologicalComplex.Hom.isoApp e i).symm
  have hX : ∀ (m : ℕ) (i : ℤ) (X : ModuleCat R) (_ : X ≅ ModuleCat.of R (Fin m → R))
      (_ : (baseChangeComplex f (twoTermComplex D)).X i ≅ X),
      Module.rank R ((baseChangeComplex f (twoTermComplex D)).X i) = m := by
    intro m i X e1 e2
    rw [(e2 ≪≫ e1).toLinearEquiv.rank_eq, rank_fin_fun]
  refine e9_twoTermH2Torsion_of_rank _ n₁ n₂ hn ((hz 0 (by decide) (by decide)).eq_of_src _ _)
    ((hz 3 (by decide) (by decide)).eq_of_tgt _ _) ?_ ?_ hker
  · exact hX n₁ 1 _ (HomologicalComplex.doubleXIso₀ _ _) (HomologicalComplex.Hom.isoApp e 1).symm
  · exact hX n₂ 2 _ (HomologicalComplex.doubleXIso₁ _ _ (by decide)) (HomologicalComplex.Hom.isoApp e 2).symm

end Rank

/-! ### `LocalCmpPre` with `π := u • Φ` -/

section Pre

variable {A : Subring (PowerSeries ℚ_[2])} {nb : ℕ} {hΛ : ∀ l : PowerSeries ℤ_[2], Outer.coeLam l ∈ A}
  {ΛG : Type} [CommRing ΛG] {toOuter : ΛG →+* Outer.LamTwoGroupRing nb}

/-- **A `LocalCmpPre` from a comparison `Φ` and a unit `u`**, with `π := u • Φ`: scaling by a unit keeps the
surjectivity and the kernel, and makes the positive-lift field exact. -/
def e9LocalCmpPreOfUnit (Pm : EvenPosModel hΛ ΛG toOuter) (cE : ℕ) (x : Fin nb → ZMod 2) (R : Type)
    [CommRing R] [IsDomain R] [Algebra R (FractionRing A)] (toR : ΛG →+* R) (Mj : Type) [AddCommGroup Mj]
    [Module R Mj] (y : Mj) (F : R) (H2 : Type) [AddCommGroup H2] [Module R H2]
    (hcompat : (algebraMap R (FractionRing A)).comp toR = (Outer.baseChangeHom A hΛ x).comp toOuter)
    (hex : ∀ i : ℤ, i ≠ 1 → i ≠ 2 → (baseChangeComplex toR Pm.P).ExactAt i)
    (Φ : LinearMap.ker (twoTermDbar (baseChangeComplex toR Pm.P)) →ₗ[R] Mj) (hΦs : Function.Surjective Φ)
    (hΦk : LinearMap.ker Φ = R ∙ innerUnitH1 R toR Pm.P Pm.aΛ)
    (ha_tf : ∀ r : R, r • innerUnitH1 R toR Pm.P Pm.aΛ = 0 → r = 0) (u : Rˣ)
    (hb : (u : R) • Φ (innerUnitH1 R toR Pm.P Pm.bΛ) = ((2 : R) ^ (cE + 1) * F) • y)
    (eH2 : H2 ≃ₗ[R] (twoTermZ2 (baseChangeComplex toR Pm.P) ⧸
      LinearMap.range (twoTermDbar (baseChangeComplex toR Pm.P))))
    (hH2 : TwoTermH2Torsion (baseChangeComplex toR Pm.P)) : Pm.LocalCmpPre cE x R toR Mj y F H2 where
  hcompat := hcompat
  hex := hex
  π := (u : R) • Φ
  hπ_surj m := by
    obtain ⟨k, hk⟩ := hΦs ((u⁻¹ : Rˣ) • m)
    refine ⟨k, ?_⟩
    rw [LinearMap.smul_apply, hk, Units.smul_def, smul_smul, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, one_smul]
  hπ_ker := by
    rw [← hΦk]
    ext k
    simp only [LinearMap.mem_ker, LinearMap.smul_apply]
    constructor
    · intro h
      have h' := congrArg (fun m => ((u⁻¹ : Rˣ) : R) • m) h
      simpa [smul_smul] using h'
    · intro h
      rw [h, smul_zero]
  ha_tf := ha_tf
  hπ_b := by rw [LinearMap.smul_apply]; exact hb
  eH2 := eH2
  hH2 := hH2

end Pre

end ZInQ.Manuscript.RC.Even.AppE
