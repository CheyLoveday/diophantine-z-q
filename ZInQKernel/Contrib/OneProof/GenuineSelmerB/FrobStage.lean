import ZInQKernel.Contrib.OneProof.RC.Wiring.CommonCoordinate19Staged
import ZInQKernel.Contrib.OneProof.RC.Wiring.InnerLimitFamilyPinGenuine
import ZInQKernel.Contrib.OneProof.ClearingLeaf.FrobCongruence

/-!
# The Frobenius congruence at the stages, for the genuine moving character

Manuscript `diophantine_zq.tex` (commit `97cec7fd`), Lemma 9.7: tex 5208–5252, in particular
tex 5239–5246 (`Φ_v ≡ (1 + t)^{±1} I₂ (mod 2)` at the two conjugate new places `w, w̄`), and
tex 5456–5463 (the two exponents are opposite). The stage coefficients are
`M_i = (T₂E ⊗ A_i)(α_i)`, `A_i = (ℤ/2^i)[t]/t^i` (tex 2724–2727), with the moving character
`Ψ_i = (1 + t)^{ψ_i}` (tex 2729–2737, 2781–2783).

* `stageChar Ψ i`: the genuine moving character `(1 + t)^{ψ_i}` of a
  `GenuineFamilyMovingCharacter` at the stage `i`, an `A_i`-valued character of `G_{K, S_{r_i}}`.
* **`stageChar_orient`**, **`stageChar_orientBar`** (PROVED from `orient_one`, `orientBar_neg`):
  at every arithmetic Frobenius lift at the orientation `w = 𝔭_{o(q)}` the stage character takes
  the value `1 + t`, and at the conjugate `w̄ = 𝔭̄_{o(q)}` the value `(1 + t)⁻¹`.
* `stageCoords`: the coordinates of the actual stage module `(A_s ⊗ E(K_S)[2^s])(α)` (lane E2's
  `Mcoef`, carried to `Λ ⧸ (2^s, t^s)`) in the stage basis of the Tate basis; this is the stage
  form of `𝕋 = Λ ⊗ T₂E(α)`.
* **`stageCoords_smul`** (PROVED): `σ` acts in these coordinates by `α(σ) · ρ_T(σ)`.
* **`stageCoords_frob`** (PROVED): when `σ` fixes `E(K_S)[2]`, by `α(σ) · (I₂ + 2E)`, `E` the
  error matrix of `ClearingLeaf.tateMatrix_eq`.
* **`stage_frob_orient`**, **`stage_frob_orientBar`** (PROVED): for the genuine moving character
  at the Frobenius lifts at `w` and `w̄`, by `(1 + t)^{±1} · (I₂ + 2E)`: the Frobenius congruence
  at every positive stage.
* `stageMk_uLam` (PROVED): the stage factor `1 + t` is the reduction of `1 + t ∈ Λ^×`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.GenuineSelmerB

open NumberField IsDedekindDomain TensorProduct
open ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.SelmerComplex (GKS Gloc locMap)
open ZInQ.Manuscript.RC.CoefModules (CoefMod onePlusT onePlusT_pow movingCharS)
open ZInQ.Manuscript.RC.LambdaCoef (TateS Lev HasFullTwoTorsion tateBasis)
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef tA unitPowHom unitPowHom_apply movingChar)
open ZInQ.Manuscript.RC.Limits (stageEquiv stageMap)
open ZInQ.Contrib.OneProof.ClearingLeaf (tateErr tateMatrix_eq uLam uLam_val)
open ZInQ.Manuscript.RC.Determinant (Lam)

/-! ### The genuine moving character at a stage -/

section Values

variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} {Q : Finset ℕ}

/-- **The genuine moving character `(1 + t)^{ψ_i}` at the stage `i`** (tex 2729–2737,
2781–2783): the pullback `genuinePsi` of the family's character of `Gal(H_{r_i}/K)`, followed by
`n ↦ (1 + t)^n`. Kind: definition. -/
abbrev stageChar (Ψ : GenuineFamilyMovingCharacter K ℓ Q) (i : ℕ) :
    GKS K (Ψ.C.Sr (Ψ.r i)) →* (Acoef i)ˣ :=
  movingCharS i (genuinePsi Ψ.C (Ψ.r i) (2 * i) (Ψ.ξ₀ i))

theorem stageChar_apply (Ψ : GenuineFamilyMovingCharacter K ℓ Q) (i : ℕ)
    (σ : GKS K (Ψ.C.Sr (Ψ.r i))) :
    stageChar Ψ i σ =
      unitPowHom (2 * i) (onePlusT i) (onePlusT_pow i)
        (genuinePsi Ψ.C (Ψ.r i) (2 * i) (Ψ.ξ₀ i) σ) := rfl

/-- **`α_i(σ_w) = 1 + t`** at every arithmetic Frobenius lift at the orientation `w = 𝔭_{o(q)}`
(tex 2731–2736, 5239–5246). PROVED from `orient_one`. -/
theorem stageChar_orient (Ψ : GenuineFamilyMovingCharacter K ℓ Q) {i : ℕ} (hi : 0 < i)
    {q : ℕ} (hq : q ∈ Q) (φ : Gloc K (Ψ.C.𝔭 (Ψ.o q)))
    (hφ : TauCeti.IsArithFrobeniusLift ((Ψ.C.𝔭 (Ψ.o q)).adicCompletion K) φ) :
    stageChar Ψ i (locMap K (Ψ.C.Sr (Ψ.r i)) (Ψ.C.𝔭 (Ψ.o q)) φ) = onePlusT i := by
  have : Fact (1 < 2 ^ (2 * i)) := ⟨Nat.one_lt_two_pow (by omega)⟩
  rw [stageChar_apply, Ψ.orient_one i q hq φ hφ, unitPowHom_apply, toAdd_ofAdd, ZMod.val_one,
    pow_one]

/-- **`α_i(σ_w̄) = (1 + t)⁻¹`** at every arithmetic Frobenius lift at the conjugate orientation
`w̄ = 𝔭̄_{o(q)}` (tex 2786–2788, 5456–5458). PROVED from `orientBar_neg`. -/
theorem stageChar_orientBar (Ψ : GenuineFamilyMovingCharacter K ℓ Q) {i : ℕ} (hi : 0 < i)
    {q : ℕ} (hq : q ∈ Q) (φ : Gloc K (Ψ.C.𝔭bar (Ψ.o q)))
    (hφ : TauCeti.IsArithFrobeniusLift ((Ψ.C.𝔭bar (Ψ.o q)).adicCompletion K) φ) :
    stageChar Ψ i (locMap K (Ψ.C.Sr (Ψ.r i)) (Ψ.C.𝔭bar (Ψ.o q)) φ) = (onePlusT i)⁻¹ := by
  have : Fact (1 < 2 ^ (2 * i)) := ⟨Nat.one_lt_two_pow (by omega)⟩
  rw [stageChar_apply, Ψ.orientBar_neg i q hq φ hφ, ofAdd_neg, map_inv, unitPowHom_apply,
    toAdd_ofAdd, ZMod.val_one, pow_one]

end Values

/-! ### The stage coordinates of the actual stage module -/

section StageMatrix

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  {W : WeierstrassCurve K} [W.IsElliptic] [HasFullTwoTorsion K S W]

/-- **The coordinates of `M_s = (A_s ⊗ E(K_S)[2^s])(α)`** over `Λ ⧸ (2^s, t^s)` in the stage
basis of the Tate basis (tex 2724–2727, 2836–2838): `stageCoefEquiv` followed by `stageBasis`,
as in the staged presentation's `mcoefBasis`. Kind: definition. -/
def stageCoords (s : ℕ) (α : GKS K S →* (Acoef s)ˣ) (x : CoefMod (Acoef s) α (Lev K S W s)) :
    Fin 2 → StageRing s :=
  stageBasis (tateBasis (K := K) (S := S) (W := W)) s (stageCoefEquiv s (Lev K S W s) α x)

/-- **The action of `σ` in the stage coordinates is `α(σ) · ρ_T(σ)`** (tex 2724–2727,
4176–4184). PROVED. -/
theorem stageCoords_smul (s : ℕ) (α : GKS K S →* (Acoef s)ˣ) (σ : GKS K S)
    (x : CoefMod (Acoef s) α (Lev K S W s)) :
    stageCoords s α (σ • x) =
      Matrix.toLin' ((((stageRingChar s α σ : (StageRing s)ˣ)) : StageRing s) •
        (tateMat (tateBasis (K := K) (S := S) (W := W)) σ).map (stageC s))
        (stageCoords s α x) := by
  unfold stageCoords
  rw [stageCoefEquiv_smul, ZInQ.Manuscript.RC.CoefModules.CoefMod.smul_def,
    ZInQ.Manuscript.RC.CoefModules.CoefMod.act_apply]
  erw [LinearEquiv.map_smul, stageBasis_baseChangeAct]
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.smul_mulVec]

/-- **The Frobenius congruence at a stage** (tex 5239–5246): if `σ` fixes `E(K_S)[2]` and
`α(σ) = c`, then `σ` acts in the stage coordinates by `c · (I₂ + 2E)`. PROVED from
`stageCoords_smul` and `ClearingLeaf.tateMatrix_eq`. -/
theorem stageCoords_frob (s : ℕ) (α : GKS K S →* (Acoef s)ˣ) (σ : GKS K S)
    (hσ : ∀ P : Lev K S W 1, σ • P = P) (c : (Acoef s)ˣ) (hc : α σ = c)
    (x : CoefMod (Acoef s) α (Lev K S W s)) :
    stageCoords s α (σ • x) =
      Matrix.toLin' ((stageEquiv s).symm (c : Acoef s) •
        (1 + (2 : ℤ_[2]) • tateErr σ hσ).map (stageC s)) (stageCoords s α x) := by
  rw [stageCoords_smul, ← tateMatrix_eq σ hσ]
  have h1 : (((stageRingChar s α σ : (StageRing s)ˣ)) : StageRing s) =
      (stageEquiv s).symm (c : Acoef s) := by
    rw [stageRingChar, MonoidHom.comp_apply, hc]
    rfl
  rw [h1]
  rfl

/-- **The stage factor is the reduction of `1 + t ∈ Λ^×`** (tex 2725, 2783): in
`Λ ⧸ (2^s, t^s)`, `stageEquiv⁻¹ (1 + t) = 1 + t`. PROVED. -/
theorem stageMk_uLam (s : ℕ) :
    (stageEquiv s).symm ((onePlusT s : (Acoef s)ˣ) : Acoef s) = stageMk s (uLam : Lam) := by
  apply (stageEquiv s).injective
  rw [RingEquiv.apply_symm_apply]
  change _ = stageMap s (uLam : Lam)
  rw [uLam_val, map_add, map_one, stageMap_X]
  rfl

/-- **The stage factor `(1 + t)⁻¹`** is the reduction of `(1 + t)⁻¹ ∈ Λ^×` (tex 2725, 2783).
PROVED. -/
theorem stageMk_uLam_inv (s : ℕ) :
    (stageEquiv s).symm ((((onePlusT s)⁻¹ : (Acoef s)ˣ)) : Acoef s) =
      stageMk s ((uLam⁻¹ : Lamˣ) : Lam) := by
  have h1 : (stageEquiv s).symm ((((onePlusT s)⁻¹ : (Acoef s)ˣ)) : Acoef s) *
      stageMk s (uLam : Lam) = 1 := by
    rw [← stageMk_uLam, ← map_mul, Units.inv_mul, map_one]
  calc (stageEquiv s).symm ((((onePlusT s)⁻¹ : (Acoef s)ˣ)) : Acoef s)
      = (stageEquiv s).symm ((((onePlusT s)⁻¹ : (Acoef s)ˣ)) : Acoef s) *
          (stageMk s (uLam : Lam) * stageMk s ((uLam⁻¹ : Lamˣ) : Lam)) := by
        rw [← map_mul, Units.mul_inv, map_one, mul_one]
    _ = stageMk s ((uLam⁻¹ : Lamˣ) : Lam) := by rw [← mul_assoc, h1, one_mul]

end StageMatrix

/-! ### The congruence for the genuine moving character -/

section Genuine

variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} {Q : Finset ℕ}
  {W : WeierstrassCurve K} [W.IsElliptic]

/-- **The Frobenius congruence at the orientation, at every positive stage** (tex 5239–5246):
on the stage module of the genuine moving character, an arithmetic Frobenius lift at
`w = 𝔭_{o(q)}` acts by `(1 + t) · (I₂ + 2E)` when `E(K_{S_{r_i}})[2]` is rational. PROVED. -/
theorem stage_frob_orient (Ψ : GenuineFamilyMovingCharacter K ℓ Q) {i : ℕ} (hi : 0 < i)
    [HasFullTwoTorsion K (Ψ.C.Sr (Ψ.r i)) W] {q : ℕ} (hq : q ∈ Q)
    (φ : Gloc K (Ψ.C.𝔭 (Ψ.o q)))
    (hφ : TauCeti.IsArithFrobeniusLift ((Ψ.C.𝔭 (Ψ.o q)).adicCompletion K) φ)
    (hσ : ∀ P : Lev K (Ψ.C.Sr (Ψ.r i)) W 1,
      locMap K (Ψ.C.Sr (Ψ.r i)) (Ψ.C.𝔭 (Ψ.o q)) φ • P = P)
    (x : CoefMod (Acoef i) (stageChar Ψ i) (Lev K (Ψ.C.Sr (Ψ.r i)) W i)) :
    stageCoords i (stageChar Ψ i) (locMap K (Ψ.C.Sr (Ψ.r i)) (Ψ.C.𝔭 (Ψ.o q)) φ • x) =
      Matrix.toLin' (stageMk i (uLam : Lam) •
        (1 + (2 : ℤ_[2]) • tateErr _ hσ).map (stageC i)) (stageCoords i (stageChar Ψ i) x) := by
  rw [stageCoords_frob i _ _ hσ (onePlusT i) (stageChar_orient Ψ hi hq φ hφ), stageMk_uLam]

/-- **The Frobenius congruence at the conjugate orientation, at every positive stage**
(tex 5239–5246, 5456–5458): an arithmetic Frobenius lift at `w̄ = 𝔭̄_{o(q)}` acts by
`(1 + t)⁻¹ · (I₂ + 2E)`. PROVED. -/
theorem stage_frob_orientBar (Ψ : GenuineFamilyMovingCharacter K ℓ Q) {i : ℕ} (hi : 0 < i)
    [HasFullTwoTorsion K (Ψ.C.Sr (Ψ.r i)) W] {q : ℕ} (hq : q ∈ Q)
    (φ : Gloc K (Ψ.C.𝔭bar (Ψ.o q)))
    (hφ : TauCeti.IsArithFrobeniusLift ((Ψ.C.𝔭bar (Ψ.o q)).adicCompletion K) φ)
    (hσ : ∀ P : Lev K (Ψ.C.Sr (Ψ.r i)) W 1,
      locMap K (Ψ.C.Sr (Ψ.r i)) (Ψ.C.𝔭bar (Ψ.o q)) φ • P = P)
    (x : CoefMod (Acoef i) (stageChar Ψ i) (Lev K (Ψ.C.Sr (Ψ.r i)) W i)) :
    stageCoords i (stageChar Ψ i) (locMap K (Ψ.C.Sr (Ψ.r i)) (Ψ.C.𝔭bar (Ψ.o q)) φ • x) =
      Matrix.toLin' (stageMk i ((uLam⁻¹ : Lamˣ) : Lam) •
        (1 + (2 : ℤ_[2]) • tateErr _ hσ).map (stageC i)) (stageCoords i (stageChar Ψ i) x) := by
  rw [stageCoords_frob i _ _ hσ (onePlusT i)⁻¹ (stageChar_orientBar Ψ hi hq φ hφ),
    stageMk_uLam_inv]

end Genuine

end ZInQ.Contrib.OneProof.GenuineSelmerB
