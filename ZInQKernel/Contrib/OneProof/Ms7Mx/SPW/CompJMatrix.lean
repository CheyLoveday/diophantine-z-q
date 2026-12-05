import ZInQKernel.Contrib.OneProof.Ms7Mx.SPF.Pin

/-!
# Model-level transport of a stage δ-inverse (matrices)

Manuscript `diophantine_zq.tex`, tex 3837–3858, 4391–4406. Through the strict retractions of
retained models (`SPF.RModel`), a cochain-level δ-inverse of a stage map in degrees `≤ 1` gives
matrix identities on the models: `stage_inj` (`K¹ j = δ + d E¹ + E² d`, `K¹ d = d K⁰`) and, over
a self-injective coefficient ring, `stage_surj` (`j K¹ = δ + d H¹ + H² d`, `d K¹ = K² d`; the
degree-2 matrix `K²` by `exists_factor`).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW

open Matrix ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.OneProof.Ms7Mx.SPF

variable {A : Type} [CommRing A]

section Mat

variable {ι κ : Type} [Fintype ι] [DecidableEq ι]

/-- The matrix of a linear map between coordinate modules (columns on `Pi.single`). -/
def matOf (L : (ι → A) →ₗ[A] (κ → A)) : Matrix κ ι A := fun c b => L (Pi.single b 1) c

theorem matOf_mulVec (L : (ι → A) →ₗ[A] (κ → A)) (x : ι → A) : matOf L *ᵥ x = L x := by
  have hx : x = ∑ b, x b • (Pi.single b 1 : ι → A) := by
    funext a
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hx]
  rw [map_sum]
  funext c
  simp only [mulVec, dotProduct, matOf, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _

theorem matOf_comp {μ : Type} [Fintype κ] [DecidableEq κ] (L : (ι → A) →ₗ[A] (κ → A))
    (L' : (κ → A) →ₗ[A] (μ → A)) : matOf (L' ∘ₗ L) = matOf L' * matOf L := by
  ext c b
  have e : (matOf L' * matOf L) c b = ((matOf L' * matOf L) *ᵥ (Pi.single b 1 : ι → A)) c := by
    simp [mulVec, dotProduct, Pi.single_apply]
  rw [e, ← mulVec_mulVec, matOf_mulVec, matOf_mulVec]
  rfl

/-- Two linear maps agree iff their matrices do. -/
theorem matOf_eq_iff (L L' : (ι → A) →ₗ[A] (κ → A)) : matOf L = matOf L' ↔ L = L' := by
  constructor
  · intro h
    refine LinearMap.ext fun x => ?_
    rw [← matOf_mulVec L, ← matOf_mulVec L', h]
  · intro h
    rw [h]

end Mat

section Factor

variable {ι1 ι2 κ : Type} [Fintype ι1] [Fintype ι2] [DecidableEq ι1] [DecidableEq ι2]

/-- A matrix as a matrix of its own linear map. -/
theorem matOf_mulVecLin (M : Matrix κ ι1 A) : matOf M.mulVecLin = M := by
  ext c b
  simp [matOf, mulVec, dotProduct, Pi.single_apply]

/-- Matrices are determined by their action. -/
theorem mat_ext_mulVec {M N : Matrix κ ι1 A} (h : ∀ v, M *ᵥ v = N *ᵥ v) : M = N := by
  rw [← matOf_mulVecLin M, ← matOf_mulVecLin N]
  exact congrArg matOf (LinearMap.ext h)

/-- **Factoring through a differential over a self-injective ring**: a matrix vanishing on the
cycles of `D` is `H * D`. PROVED (extension along the image of `D`). -/
theorem exists_factor [Module.Injective A A] (D : Matrix ι2 ι1 A) (X : Matrix κ ι1 A)
    (hX : ∀ w, D *ᵥ w = 0 → X *ᵥ w = 0) : ∃ H : Matrix κ ι2 A, X = H * D := by
  have hrow : ∀ c : κ, ∃ h : (ι2 → A) →ₗ[A] A, ∀ w, h (D *ᵥ w) = (X *ᵥ w) c := by
    intro c
    let fc : (ι1 → A) →ₗ[A] A := (LinearMap.proj c) ∘ₗ X.mulVecLin
    have hle : LinearMap.ker D.mulVecLin ≤ LinearMap.ker fc := by
      intro w hw
      have hw' : D *ᵥ w = 0 := hw
      change (X *ᵥ w) c = 0
      rw [hX w hw', Pi.zero_apply]
    let g : ↥(LinearMap.range D.mulVecLin) →ₗ[A] A :=
      (LinearMap.ker D.mulVecLin).liftQ fc hle ∘ₗ
        (LinearMap.quotKerEquivRange D.mulVecLin).symm.toLinearMap
    obtain ⟨h, hh⟩ := Module.Injective.out (LinearMap.range D.mulVecLin).subtype
      Subtype.val_injective g
    refine ⟨h, fun w => ?_⟩
    have e1 : (LinearMap.range D.mulVecLin).subtype ⟨D *ᵥ w, w, rfl⟩ = D *ᵥ w := rfl
    rw [← e1, hh]
    have e2 : (⟨D *ᵥ w, w, rfl⟩ : ↥(LinearMap.range D.mulVecLin)) =
        LinearMap.quotKerEquivRange D.mulVecLin (Submodule.Quotient.mk w) := by
      rfl
    simp only [g, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, e2,
      LinearEquiv.symm_apply_apply, Submodule.liftQ_apply]
    rfl
  choose h hh using hrow
  refine ⟨Matrix.of fun c b => h c (Pi.single b 1), mat_ext_mulVec fun w => ?_⟩
  rw [← mulVec_mulVec]
  funext c
  rw [← hh c w]
  have hw : D *ᵥ w = ∑ b, (D *ᵥ w) b • (Pi.single b 1 : ι2 → A) := by
    funext a
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hw]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, mulVec, dotProduct, Matrix.of_apply]
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _

end Factor

section Stage

variable {X : GCx A} {m0 m1 m2 : ℕ} (R : RModel m0 m1 m2 X)

/-- The retraction in degree `0`, as a coordinate map. -/
def pr0 : ↑(X.X 0) →ₗ[A] (Fin m0 → A) := R.R.p.f 0 0 rfl
/-- The retraction in degree `1`. -/
def pr1 : ↑(X.X 1) →ₗ[A] (cD1 m0 m1 0 → A) := R.R.p.f 1 1 rfl
/-- The retraction in degree `2`. -/
def pr2 : ↑(X.X 2) →ₗ[A] (cD2 m1 m2 0 → A) := R.R.p.f 2 2 rfl
/-- The inclusion in degree `0`. -/
def in0 : (Fin m0 → A) →ₗ[A] ↑(X.X 0) := R.R.i.f 0 0 rfl
/-- The inclusion in degree `1`. -/
def in1 : (cD1 m0 m1 0 → A) →ₗ[A] ↑(X.X 1) := R.R.i.f 1 1 rfl
/-- The inclusion in degree `2`. -/
def in2 : (cD2 m1 m2 0 → A) →ₗ[A] ↑(X.X 2) := R.R.i.f 2 2 rfl
/-- The homotopy from degree `1` to `0`. -/
def hh10 : ↑(X.X 1) →ₗ[A] ↑(X.X 0) := R.R.h 1 0 rfl
/-- The homotopy from degree `2` to `1`. -/
def hh21 : ↑(X.X 2) →ₗ[A] ↑(X.X 1) := R.R.h 2 1 rfl

theorem pr1_d (x : ↑(X.X 0)) : pr1 R (X.d 0 1 rfl x) = R.d0 *ᵥ pr0 R x :=
  R.R.p.comm 0 1 0 1 rfl rfl rfl rfl x

theorem pr2_d (x : ↑(X.X 1)) : pr2 R (X.d 1 2 rfl x) = R.d1 *ᵥ pr1 R x :=
  R.R.p.comm 1 2 1 2 rfl rfl rfl rfl x

theorem d_in0 (v : Fin m0 → A) : X.d 0 1 rfl (in0 R v) = in1 R (R.d0 *ᵥ v) :=
  (R.R.i.comm 0 1 0 1 rfl rfl rfl rfl v).symm

theorem d_in1 (v : cD1 m0 m1 0 → A) : X.d 1 2 rfl (in1 R v) = in2 R (R.d1 *ᵥ v) :=
  (R.R.i.comm 1 2 1 2 rfl rfl rfl rfl v).symm

theorem pr1_in1 (v : cD1 m0 m1 0 → A) : pr1 R (in1 R v) = v := R.R.p_i 1 v

theorem in1_pr1 (x : ↑(X.X 1)) :
    in1 R (pr1 R x) = x - X.d 0 1 rfl (hh10 R x) - hh21 R (X.d 1 2 rfl x) := by
  have h := R.R.homotopy 1 x
  change x - in1 R (pr1 R x) = X.d 0 1 rfl (hh10 R x) + hh21 R (X.d 1 2 rfl x) at h
  rw [sub_sub, ← h]
  abel

end Stage

section Transport

variable {Y Z : GCx A} {a0 a1 a2 b0 b1 b2 : ℕ} (RY : RModel b0 b1 b2 Y) (RZ : RModel a0 a1 a2 Z)
  (j : GHom Y Z) (δ : A) (k0 : ↑(Z.X 0) →ₗ[A] ↑(Y.X 0)) (k1 : ↑(Z.X 1) →ₗ[A] ↑(Y.X 1))
  (H : ↑(Z.X 1) →ₗ[A] ↑(Z.X 0))
  (hP1 : ∀ z, k1 (Z.d 0 1 rfl z) = Y.d 0 1 rfl (k0 z))
  (hP2 : ∀ z, Z.d 1 2 rfl z = 0 → Y.d 1 2 rfl (k1 z) = 0)
  (hP3 : ∀ y, k1 (j.f 1 1 rfl y) = δ • y)
  (hP4 : ∀ z, Z.d 1 2 rfl z = 0 → δ • z - j.f 1 1 rfl (k1 z) = Z.d 0 1 rfl (H z))

theorem mulVec_of_lin {ι κ : Type} [Fintype ι] {inst : DecidableEq ι}
    (L : (ι → A) →ₗ[A] (κ → A)) (v : ι → A) :
    (Matrix.of fun c b => L (@Pi.single ι (fun _ => A) _ inst b 1) c) *ᵥ v = L v :=
  @matOf_mulVec A _ ι κ _ inst L v

theorem mapCoord1_mulVec (v : cD1 b0 b1 0 → A) :
    mapCoord1 RY RZ j *ᵥ v = pr1 RZ (j.f 1 1 rfl (in1 RY v)) :=
  mulVec_of_lin (pr1 RZ ∘ₗ j.f 1 1 rfl ∘ₗ in1 RY) v

include hP1 hP3 in
/-- **The model δ-inverse, injectivity side** (stage). PROVED. -/
theorem stage_inj : ∃ (K0 : Matrix (Fin b0) (Fin a0) A) (K1 : Matrix (cD1 b0 b1 0) (cD1 a0 a1 0) A)
    (E1 : Matrix (Fin b0) (cD1 b0 b1 0) A) (E2 : Matrix (cD1 b0 b1 0) (cD2 b1 b2 0) A),
    K1 * RZ.d0 = RY.d0 * K0 ∧ K1 * mapCoord1 RY RZ j = δ • 1 + RY.d0 * E1 + E2 * RY.d1 := by
  refine ⟨matOf (pr0 RY ∘ₗ k0 ∘ₗ in0 RZ), matOf (pr1 RY ∘ₗ k1 ∘ₗ in1 RZ),
    -matOf (pr0 RY ∘ₗ k0 ∘ₗ hh10 RZ ∘ₗ j.f 1 1 rfl ∘ₗ in1 RY),
    -matOf (pr1 RY ∘ₗ k1 ∘ₗ hh21 RZ ∘ₗ j.f 2 2 rfl ∘ₗ in2 RY), ?_, ?_⟩
  · refine mat_ext_mulVec fun v => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, matOf_mulVec, matOf_mulVec]
    simp only [LinearMap.coe_comp, Function.comp_apply]
    rw [← d_in0, hP1, pr1_d]
  · refine mat_ext_mulVec fun v => ?_
    rw [← mulVec_mulVec, mapCoord1_mulVec, matOf_mulVec, add_mulVec, add_mulVec,
      ← mulVec_mulVec, ← mulVec_mulVec, neg_mulVec, neg_mulVec, matOf_mulVec, matOf_mulVec,
      smul_mulVec, one_mulVec]
    simp only [LinearMap.coe_comp, Function.comp_apply]
    rw [in1_pr1, map_sub, map_sub, map_sub, map_sub, hP3, map_smul, pr1_in1, hP1, pr1_d,
      ← j.comm 1 2 1 2 rfl rfl rfl rfl, d_in1, mulVec_neg]
    abel

include hP2 hP4 in
/-- **The model δ-inverse, surjectivity side** (stage; degree two by self-injectivity). PROVED. -/
theorem stage_surj [Module.Injective A A] :
    ∃ (K1 : Matrix (cD1 b0 b1 0) (cD1 a0 a1 0) A) (K2 : Matrix (cD2 b1 b2 0) (cD2 a1 a2 0) A)
      (H1 : Matrix (Fin a0) (cD1 a0 a1 0) A) (H2 : Matrix (cD1 a0 a1 0) (cD2 a1 a2 0) A),
      RY.d1 * K1 = K2 * RZ.d1 ∧ mapCoord1 RY RZ j * K1 = δ • 1 + RZ.d0 * H1 + H2 * RZ.d1 := by
  set K1 := matOf (pr1 RY ∘ₗ k1 ∘ₗ in1 RZ) with hK1
  have hcyc : ∀ w, RZ.d1 *ᵥ w = 0 → Z.d 1 2 rfl (in1 RZ w) = 0 := by
    intro w hw
    rw [d_in1, hw, map_zero]
  have hYc : ∀ w, RZ.d1 *ᵥ w = 0 → Y.d 1 2 rfl (k1 (in1 RZ w)) = 0 :=
    fun w hw => hP2 _ (hcyc w hw)
  obtain ⟨K2, hK2⟩ := exists_factor RZ.d1 (RY.d1 * K1) (fun w hw => by
    rw [← mulVec_mulVec, hK1, matOf_mulVec]
    simp only [LinearMap.coe_comp, Function.comp_apply]
    rw [← pr2_d, hYc w hw, map_zero])
  set H1 := -(matOf (pr0 RZ ∘ₗ H ∘ₗ in1 RZ) +
    matOf (pr0 RZ ∘ₗ j.f 0 0 rfl ∘ₗ hh10 RY ∘ₗ k1 ∘ₗ in1 RZ)) with hH1
  obtain ⟨H2, hH2⟩ := exists_factor RZ.d1 (mapCoord1 RY RZ j * K1 - δ • 1 - RZ.d0 * H1)
    (fun w hw => by
      rw [sub_mulVec, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hK1, matOf_mulVec,
        mapCoord1_mulVec, smul_mulVec, one_mulVec, hH1, neg_mulVec, add_mulVec,
        matOf_mulVec, matOf_mulVec, mulVec_neg, mulVec_add]
      simp only [LinearMap.coe_comp, Function.comp_apply]
      rw [in1_pr1, hYc w hw, map_zero, sub_zero, map_sub, map_sub,
        j.comm 0 1 0 1 rfl rfl rfl rfl, pr1_d]
      have e := hP4 _ (hcyc w hw)
      rw [sub_eq_iff_eq_add] at e
      rw [show j.f 1 1 rfl (k1 (in1 RZ w)) = δ • in1 RZ w - Z.d 0 1 rfl (H (in1 RZ w)) by
        rw [e]; abel, map_sub, map_smul, pr1_in1, pr1_d]
      abel)
  refine ⟨K1, K2, H1, H2, hK2, ?_⟩
  rw [← hH2]
  abel

end Transport

end ZInQ.Contrib.OneProof.Ms7Mx.SPW
