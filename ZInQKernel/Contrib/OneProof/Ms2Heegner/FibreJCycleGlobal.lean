import ZInQKernel.Contrib.OneProof.Ms2Heegner.FibreStageCanonical
import ZInQKernel.Contrib.OneProof.Ms2Heegner.FibreJCycleAlg

/-!
# The Kummer cycle `j_s(b₁)` of the specified point on the fibre Selmer cone: global part

Manuscript `diophantine_zq.tex`, display (4.5) in the fibre `t = 0` (tex 3895–3925, 3912–3916).
For `P ∈ E(K)` and the stage `s = t + 1`, let `Q ∈ E(K_{S₀})` with `2^s Q = P` (`exists_div_of_K`).
The Kummer cocycle `g ↦ g Q − Q` has values in `E[2^s] = E(K_{S₀})[2^s]`; its lift to the stage
global cochains is `g ↦ 1 ⊗ (g Q − Q) ∈ M_s = (E[2^s] ⊗ A_s)(α)` (the canonical map `x ↦ 1 ⊗ x`,
whose fibre is the identity of `E[2^s]`).

* `smul_inclK` (PROVED): `G_{K,S}` fixes the points of `E(K)`; `exists_divQ`, `ptMap_inclK`
  (PROVED): division points in `E(K_{S₀})` and the comparison `E(K) → E(K_{S₀}) → E(K_S)`;
* `kumQ` (definition): `g ↦ g Q − Q ∈ E(K_{S₀})[2^s]`; `kumQ_mul` (cocycle identity), `kumQ_mul_fix`
  (constant on the cosets of the open subgroup fixing `Q`), `continuous_comp_kumQ` (PROVED);
* **`jLift`** (definition): the stage global `1`-cochain `g ↦ 1 ⊗ (g Q − Q)`;
* **`fibCochain1_jLift`** (PROVED): its fibre image is the coboundary of `Q` read in `E(K_S)`;
* **`fibCls_jLift`** (PROVED): the class of `1 ⊗ jLift` is the Kummer class `fibKummer P`;
* **`jLift_d_mem`** (PROVED, for `h_x = 1`): `d (jLift) ∈ t · C²` (the fibre of every value of
  `d (jLift)` vanishes, since the character reduces to `1` at `t = 0`).

Kinds: definitions and PROVED.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace ZInQ.Contrib.OneProof.Ms2Heegner

open TensorProduct
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Contrib.CloudB3E2.NormCochain
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Manuscript.RC.BaseZeroLimit (twoAdicStage)
open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.PairedFunctional
  ZInQ.Contrib.CloudB3RC53.CommonCoordinate ZInQ.Contrib.OneProof.MsHeegnerStages
open ZInQ.Manuscript.RC.KummerMaps (oneTmul oneTmul_apply)
open Classical
open scoped PowerSeries.WithPiTopology Pointwise

attribute [local instance] ptSAction acoefTop acoefTop_discrete stageIsoA TopRep.distribMulAction
  TopRep.smulCommClass groupRingTop

/-! ### Points of `E(K)` are fixed -/

/-- **`G_{K,S}` fixes the points of `E(K)`** read in `E(K_S)`. Kind: PROVED. -/
theorem smul_inclK {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K)
    {S : Set (HeightOneSpectrum (𝓞 K))} (g : GKS K S) (Pt : W.toAffine.Point) :
    g • inclK W S Pt = inclK W S Pt := by
  rw [ptS_smul_def]
  change WeierstrassCurve.Affine.Point.map (W' := W.toAffine)
      ((galS K S g : KS K S ≃ₐ[K] KS K S) : KS K S →ₐ[K] KS K S)
      (WeierstrassCurve.Affine.Point.map (W' := W.toAffine) (Algebra.ofId K (KS K S)) Pt) = _
  have e1 := WeierstrassCurve.Affine.Point.map_map (W' := W.toAffine) (Algebra.ofId K (KS K S))
    ((galS K S g : KS K S ≃ₐ[K] KS K S) : KS K S →ₐ[K] KS K S) Pt
  exact e1.trans (congrArg (fun f => WeierstrassCurve.Affine.Point.map (W' := W.toAffine) f Pt)
    (Subsingleton.elim _ _))

/-! ### The Kummer function of a division point -/

section Kum

variable {K : Type} [Field K] [NumberField K] {S S₀ : Set (HeightOneSpectrum (𝓞 K))}
  (hS : S₀ ⊆ S) (W : WeierstrassCurve K) (i : ℕ) (Pt : W.toAffine.Point) (Q : PtS K S₀ W)
  (hQ : ((2 ^ i : ℕ) : ℤ) • Q = inclK W S₀ Pt)

include hQ in
theorem kumQ_mem (g : GKS K S) :
    inflMap K hS g • Q - Q ∈ AddSubgroup.torsionBy (PtS K S₀ W) ((2 ^ i : ℕ) : ℤ) := by
  rw [AddSubgroup.torsionBy.nsmul_iff, nsmul_sub, smul_comm, ← natCast_zsmul, hQ, smul_inclK,
    sub_self]

/-- **The Kummer function `g ↦ g Q − Q ∈ E(K_{S₀})[2^i]`** of a division point `2^i Q = P`
(tex 3912–3916). Kind: definition. -/
def kumQ (g : GKS K S) : TorsT S₀ W i :=
  ⟨inflMap K hS g • Q - Q, kumQ_mem hS W i Pt Q hQ g⟩

theorem coe_kumQ (g : GKS K S) :
    (kumQ hS W i Pt Q hQ g : PtS K S₀ W) = inflMap K hS g • Q - Q := rfl

/-- The cocycle identity. Kind: PROVED. -/
theorem kumQ_mul (g h : GKS K S) :
    kumQ hS W i Pt Q hQ (g * h) = inflMap K hS g • kumQ hS W i Pt Q hQ h + kumQ hS W i Pt Q hQ g := by
  apply Subtype.ext
  change inflMap K hS (g * h) • Q - Q =
    inflMap K hS g • (inflMap K hS h • Q - Q) + (inflMap K hS g • Q - Q)
  rw [map_mul, mul_smul, smul_sub]
  abel

/-- **Constant on the cosets of the open subgroup fixing `Q`**. Kind: PROVED. -/
theorem kumQ_mul_fix (g v : GKS K S) (hv : v ∈ divV hS W ⊥ Q) :
    kumQ hS W i Pt Q hQ (g * v) = kumQ hS W i Pt Q hQ g := by
  apply Subtype.ext
  change inflMap K hS (g * v) • Q - Q = inflMap K hS g • Q - Q
  rw [map_mul, mul_smul, divV_fixes hS W ⊥ Q v hv]

/-- **The Kummer function is continuous** (locally constant), composed with any map out of the
torsion. Kind: PROVED. -/
theorem continuous_comp_kumQ {X : Type} [TopologicalSpace X] (f : TorsT S₀ W i → X) :
    Continuous (fun g => f (kumQ hS W i Pt Q hQ g)) := by
  refine continuous_def.mpr fun s _ => ?_
  have hV : IsOpen ((divV hS W ⊥ Q : Subgroup (GKS K S)) : Set (GKS K S)) :=
    fixH_isOpen hS _
  have : (fun g => f (kumQ hS W i Pt Q hQ g)) ⁻¹' s =
      ⋃ g ∈ (fun g => f (kumQ hS W i Pt Q hQ g)) ⁻¹' s,
        g • ((divV hS W ⊥ Q : Subgroup (GKS K S)) : Set (GKS K S)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion]
    constructor
    · intro hx
      exact ⟨x, hx, ⟨1, (divV hS W ⊥ Q).one_mem, by simp⟩⟩
    · rintro ⟨g, hg, v, hv, rfl⟩
      simpa [kumQ_mul_fix hS W i Pt Q hQ g v hv] using hg
  rw [this]
  exact isOpen_biUnion fun g _ => hV.smul g

end Kum


/-! ### The lift of the Kummer cocycle to the stage global cochains -/

section Stage

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {G : GenuineFamilyMovingCharacter C.K ℓ Fam.Q}
  {P : StagedPresentation C D Fam x G.toFamily} [∀ s, DecidableEq (Places C.K (P.S₀ s))]

/-- **Division points of the specified point in `E(K_{S₀})`** at the stage `t + 1`
(`exists_div_of_K` with the inputs of the stage). Kind: PROVED. -/
theorem exists_divQ (t : ℕ) (I : E2ChainInputsS P t)
    (Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point) :
    ∃ Q : PtS C.K (P.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K),
      ((2 ^ (t + 1) : ℕ) : ℤ) • Q = inclK ((Ecurve ℓ).baseChange C.K) (P.S₀ (t + 1)) Pt :=
  exists_div_of_K ((Ecurve ℓ).baseChange C.K) (pow_ne_zero _ two_ne_zero)
    (fun v hv => I.htwo v (v.isPrime.mem_of_pow_mem _ (by exact_mod_cast hv))) I.hgood Pt

/-- `E(K) → E(K_{S₀}) → E(K_S)` is `E(K) → E(K_S)`. Kind: PROVED. -/
theorem ptMap_inclK (t : ℕ) (Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point) :
    ptMap (P.hS (t + 1)) ((Ecurve ℓ).baseChange C.K)
        (inclK ((Ecurve ℓ).baseChange C.K) (P.S₀ (t + 1)) Pt) =
      inclK ((Ecurve ℓ).baseChange C.K) (P.S (t + 1)) Pt := by
  change WeierstrassCurve.Affine.Point.map (W' := ((Ecurve ℓ).baseChange C.K).toAffine)
      (ksIncl (P.hS (t + 1))) (WeierstrassCurve.Affine.Point.map
        (W' := ((Ecurve ℓ).baseChange C.K).toAffine)
        (Algebra.ofId C.K (KS C.K (P.S₀ (t + 1)))) Pt) =
    WeierstrassCurve.Affine.Point.map (W' := ((Ecurve ℓ).baseChange C.K).toAffine)
      (Algebra.ofId C.K (KS C.K (P.S (t + 1)))) Pt
  have e1 := WeierstrassCurve.Affine.Point.map_map (W' := ((Ecurve ℓ).baseChange C.K).toAffine)
    (Algebra.ofId C.K (KS C.K (P.S₀ (t + 1)))) (ksIncl (P.hS (t + 1))) Pt
  have e3 : (ksIncl (P.hS (t + 1))).comp (Algebra.ofId C.K (KS C.K (P.S₀ (t + 1)))) =
      Algebra.ofId C.K (KS C.K (P.S (t + 1))) := Subsingleton.elim _ _
  exact e1.trans (congrArg (fun f => WeierstrassCurve.Affine.Point.map
    (W' := ((Ecurve ℓ).baseChange C.K).toAffine) f Pt) e3)

variable (P)

/-- **The lift of the Kummer cocycle to the stage global cochains** `g ↦ 1 ⊗ (g Q − Q)`
(tex 3912–3916). Kind: definition. -/
def jLift (t : ℕ) (Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point)
    (Q : PtS C.K (P.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K))
    (hQ : ((2 ^ (t + 1) : ℕ) : ℤ) • Q = inclK ((Ecurve ℓ).baseChange C.K) (P.S₀ (t + 1)) Pt) :
    (stageSelData P (t + 1)).G.X 1 :=
  (contSubCx (StageRing (t + 1)) (GKS C.K (P.S (t + 1))) (famM P (t + 1) (t + 1))).ofSub
    ⟨(fun y => (oneTmul (Acoef (t + 1)) (P.alphaF (t + 1) (t + 1))
        (TorsS C.K (P.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K) ((2 ^ (t + 1) : ℕ) : ℤ))
        (kumQ (P.hS (t + 1)) ((Ecurve ℓ).baseChange C.K) (t + 1) Pt Q hQ (y 0)) :
          famM P (t + 1) (t + 1)) : (Fin 1 → GKS C.K (P.S (t + 1))) → famM P (t + 1) (t + 1)),
      (continuous_comp_kumQ (P.hS (t + 1)) ((Ecurve ℓ).baseChange C.K) (t + 1) Pt Q hQ
        (fun z => (oneTmul (Acoef (t + 1)) (P.alphaF (t + 1) (t + 1))
          (TorsS C.K (P.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K) ((2 ^ (t + 1) : ℕ) : ℤ)) z :
            famM P (t + 1) (t + 1)))).comp (continuous_apply 0)⟩

variable {P}

theorem gval_jLift (t : ℕ) (Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point)
    (Q : PtS C.K (P.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K))
    (hQ : ((2 ^ (t + 1) : ℕ) : ℤ) • Q = inclK ((Ecurve ℓ).baseChange C.K) (P.S₀ (t + 1)) Pt)
    (y : Fin 1 → GKS C.K (P.S (t + 1))) :
    gval (A := StageRing (t + 1)) (M := famM P (t + 1) (t + 1)) (jLift P t Pt Q hQ) y =
      oneTmul (Acoef (t + 1)) (P.alphaF (t + 1) (t + 1))
        (TorsS C.K (P.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K) ((2 ^ (t + 1) : ℕ) : ℤ))
        (kumQ (P.hS (t + 1)) ((Ecurve ℓ).baseChange C.K) (t + 1) Pt Q hQ (y 0)) := rfl

/-- **The fibre of `x ↦ 1 ⊗ x` is the identity of `E[2^s]`**. Kind: PROVED. -/
theorem fibT_oneTmul {K : Type} [Field K] [NumberField K] {S₀ : Set (HeightOneSpectrum (𝓞 K))}
    (W : WeierstrassCurve K) (i : ℕ) [NeZero i] (α : GKS K S₀ →* (Acoef i)ˣ)
    (z : TorsT S₀ W i) :
    fibT W i α (oneTmul (Acoef i) α (TorsS K S₀ W ((2 ^ i : ℕ) : ℤ)) z) = z := by
  rw [oneTmul_apply, fibT_tmul, map_one, val_one_nsmul]

/-- **The fibre image of `1 ⊗ jLift` is the coboundary of `Q`** read in `E(K_S)` (tex 3912–3916).
Kind: PROVED. -/
theorem fibCochain1_jLift (t : ℕ) (Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point)
    (Q : PtS C.K (P.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K))
    (hQ : ((2 ^ (t + 1) : ℕ) : ℤ) • Q = inclK ((Ecurve ℓ).baseChange C.K) (P.S₀ (t + 1)) Pt) :
    letI := (fib0 (t + 1)).toAlgebra
    fibCochain1 P (t + 1) ((1 : Rz (t + 1)) ⊗ₜ[StageRing (t + 1)] jLift P t Pt Q hQ) =
      cobHom (GKS C.K (P.S (t + 1))) (PtS C.K (P.S (t + 1)) ((Ecurve ℓ).baseChange C.K))
        (ptMap (P.hS (t + 1)) ((Ecurve ℓ).baseChange C.K) Q) := by
  let _ := (fib0 (t + 1)).toAlgebra
  funext g
  erw [fibCochain1_tmul]
  rw [map_one, val_one_nsmul, cobHom_apply]
  change torsInclS (P.hS (t + 1)) ((Ecurve ℓ).baseChange C.K) (t + 1)
      (fibT ((Ecurve ℓ).baseChange C.K) (t + 1) (P.alphaF (t + 1) (t + 1))
        (oneTmul (Acoef (t + 1)) (P.alphaF (t + 1) (t + 1))
          (TorsS C.K (P.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K) ((2 ^ (t + 1) : ℕ) : ℤ))
          (kumQ (P.hS (t + 1)) ((Ecurve ℓ).baseChange C.K) (t + 1) Pt Q hQ g))) = _
  rw [fibT_oneTmul, torsInclS_apply, coe_kumQ, map_sub, ptMap_smul]

/-- **`hjcls`: the class of `1 ⊗ jLift` is the Kummer class of the specified point**
(tex 3912–3916). Kind: PROVED. -/
theorem fibCls_jLift (t : ℕ) (I : E2ChainInputsS P t)
    (Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point)
    (Q : PtS C.K (P.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K))
    (hQ : ((2 ^ (t + 1) : ℕ) : ℤ) • Q = inclK ((Ecurve ℓ).baseChange C.K) (P.S₀ (t + 1)) Pt) :
    letI := (fib0 (t + 1)).toAlgebra
    fibCls P (t + 1) ((1 : Rz (t + 1)) ⊗ₜ[StageRing (t + 1)] jLift P t Pt Q hQ) =
      fibKummer P t I Pt := by
  let _ := (fib0 (t + 1)).toAlgebra
  change QuotientAddGroup.mk' _ (fibCochain1 P (t + 1)
    ((1 : Rz (t + 1)) ⊗ₜ[StageRing (t + 1)] jLift P t Pt Q hQ)) = _
  rw [fibCochain1_jLift]
  have h : ((2 ^ (t + 1) : ℕ) : ℤ) • ptMap (P.hS (t + 1)) ((Ecurve ℓ).baseChange C.K) Q =
      inclK ((Ecurve ℓ).baseChange C.K) (P.S (t + 1)) Pt := by
    rw [← map_zsmul, hQ, ptMap_inclK]
  exact (kummerMap_eq _ _ Pt _ h).symm

/-- **`d(jLift) ∈ t · C²`** for `h_x = 1` (tex 2725, 3912–3916): every value
`g₀ (1 ⊗ κ(g₁)) − 1 ⊗ κ(g₀g₁) + 1 ⊗ κ(g₀)` has fibre `g₀ κ(g₁) − κ(g₀g₁) + κ(g₀) = 0` (the
character reduces to `1` at `t = 0`, `alphaF_reduces`), hence lies in `t M_s` (`fibT_ker`); the
module being discrete, the quotient is a continuous cochain. Kind: PROVED. -/
theorem jLift_d_mem (hh : Fam.h x = 1) (t : ℕ) (Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point)
    (Q : PtS C.K (P.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K))
    (hQ : ((2 ^ (t + 1) : ℕ) : ℤ) • Q = inclK ((Ecurve ℓ).baseChange C.K) (P.S₀ (t + 1)) Pt) :
    ∃ c' : (stageSelData P (t + 1)).G.X 2,
      (stageSelData P (t + 1)).G.d 1 2 rfl (jLift P t Pt Q hQ) = tauS (t + 1) • c' := by
  set ι₁ := oneTmul (Acoef (t + 1)) (P.alphaF (t + 1) (t + 1))
    (TorsS C.K (P.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K) ((2 ^ (t + 1) : ℕ) : ℤ)) with hι₁
  set κ := kumQ (P.hS (t + 1)) ((Ecurve ℓ).baseChange C.K) (t + 1) Pt Q hQ with hκ
  refine Exists.imp (fun c' hc' => hc') (exists_smul_eq_contCochain (k := StageRing (t + 1))
    (G := GKS C.K (P.S (t + 1))) (M := famM P (t + 1) (t + 1)) (tauS (t + 1)) (n := 2)
    (((contCochains (StageRing (t + 1)) (GKS C.K (P.S (t + 1))) (famM P (t + 1) (t + 1))).d 1
      (1 + 1)).hom (jLift P t Pt Q hQ)) ?_)
  · intro y
    have h1 := contCochains_d_apply (k := StageRing (t + 1)) (G := GKS C.K (P.S (t + 1)))
      (M := famM P (t + 1) (t + 1)) 1 (jLift P t Pt Q hQ) y
    have hval : asFun (StageRing (t + 1)) (GKS C.K (P.S (t + 1))) (famM P (t + 1) (t + 1))
        (((contSubCx (StageRing (t + 1)) (GKS C.K (P.S (t + 1))) (famM P (t + 1) (t + 1))).el
          (((contCochains (StageRing (t + 1)) (GKS C.K (P.S (t + 1)))
            (famM P (t + 1) (t + 1))).d 1 (1 + 1)).hom (jLift P t Pt Q hQ))) :
          (groupCohomology.inhomogeneousCochains (rep (StageRing (t + 1)) (GKS C.K (P.S (t + 1)))
            (famM P (t + 1) (t + 1)))).X (1 + 1)) y =
        (y 0 • (show famM P (t + 1) (t + 1) from ι₁ (κ (y 1))) - (show famM P (t + 1) (t + 1) from ι₁ (κ (y 0 * y 1))) +
          (show famM P (t + 1) (t + 1) from ι₁ (κ (y 0)))) := by
      refine h1.trans ?_
      rw [Fin.sum_univ_two]
      change y 0 • (show famM P (t + 1) (t + 1) from ι₁ (κ (y 1))) +
        ((-1 : StageRing (t + 1)) ^ ((0 : ℕ) + 1) • (show famM P (t + 1) (t + 1) from ι₁ (κ (y 0 * y 1))) +
          (-1 : StageRing (t + 1)) ^ ((1 : ℕ) + 1) • (show famM P (t + 1) (t + 1) from ι₁ (κ (y 0)))) = _
      rw [show (-1 : StageRing (t + 1)) ^ ((0 : ℕ) + 1) = -1 by ring,
        show (-1 : StageRing (t + 1)) ^ ((1 : ℕ) + 1) = 1 by ring, neg_one_smul, one_smul]
      abel
    have hz : fibT ((Ecurve ℓ).baseChange C.K) (t + 1) (P.alphaF (t + 1) (t + 1))
        (y 0 • (show famM P (t + 1) (t + 1) from ι₁ (κ (y 1))) - (show famM P (t + 1) (t + 1) from ι₁ (κ (y 0 * y 1))) +
          (show famM P (t + 1) (t + 1) from ι₁ (κ (y 0)))) = 0 := by
      change fibT ((Ecurve ℓ).baseChange C.K) (t + 1) (P.alphaF (t + 1) (t + 1))
        (inflMap C.K (P.hS (t + 1)) (y 0) • ι₁ (κ (y 1)) - ι₁ (κ (y 0 * y 1)) + ι₁ (κ (y 0))) = 0
      rw [map_add, map_sub, fibT_galois _ _ _ _ (alphaF_reduces P hh (t + 1) _), hι₁, fibT_oneTmul,
        fibT_oneTmul, fibT_oneTmul, hκ, kumQ_mul]
      abel
    obtain ⟨m', hm'⟩ := fibT_ker (t + 1) ((Ecurve ℓ).baseChange C.K) (P.alphaF (t + 1) (t + 1)) _ hz
    refine ⟨m', ?_⟩
    rw [hval]
    change ZInQ.Manuscript.RC.Limits.stageEquiv (t + 1) (tauS (t + 1)) • m' = _
    rw [stageEquiv_X]
    exact hm'

end Stage

end ZInQ.Contrib.OneProof.Ms2Heegner
