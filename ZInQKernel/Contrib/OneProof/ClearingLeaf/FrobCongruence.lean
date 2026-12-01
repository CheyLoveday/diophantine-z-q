import ZInQKernel.Contrib.OneProof.RC.LambdaCoef.Rank
import ZInQKernel.Contrib.OneProof.ClearingLeaf.LambdaBlock

/-!
# The Frobenius congruence `Φ ≡ (1 + t)^{±1} · I₂ (mod 2)` on the `Λ`-adic Tate module

`𝕋 = Λ ⊗_{ℤ₂} T₂E` with the twisted action `σ (λ ⊗ P) = α(σ) λ ⊗ σ P` (`TLam`), and its
`Λ`-basis `1 ⊗ e_i` (`tlamBasis`). The local block lemma of the clearing leaf assumes that the
`Λ`-adic Frobenius matrices are `Φ_v = (1 + t)^{ε_v} · I₂ + 2 E_v`. This file proves that shape
for the matrix of the actual Galois action on `𝕋`:

* `tate_smul_eq_add_two_smul`: if `σ ∈ G_{K,S}` fixes `E(K_S)[2]`, then `σ P ≡ P (mod 2 T₂E)` for
  every `P ∈ T₂E` (the kernel of `T₂E → E(K_S)[2]` is `2 T₂E`);
* `tateMatrix_eq`: the matrix of `σ` on `T₂E` in the basis `tateBasis` is `I₂ + 2 E`;
* `tlamMatrix_eq`: the matrix of `σ` on `𝕋` in the basis `tlamBasis` is `α(σ) · I₂ + 2 E'`;
  for `α(σ) = (1 + t)^{ε}` this is the shape `FrobeniusBlocks.hΦ`;
* `RationalTwoTorsion`, `smul_lev_one_of_rational`: if every point of `E(K_S)[2]` has coordinates
  in `K` (full rational `2`-torsion), every `σ ∈ G_{K,S}` fixes `E(K_S)[2]`;
  `rationalTwoTorsion_of_card`: this holds when `E(K)[2]` has four points;
* `frobeniusBlocksOfTate`: the Frobenius data of the local block lemma, with `Φ_v` the matrix of the
  actual action of the chosen elements `σ_v` on `𝕋`, and `frobeniusBlocksOfTate_Φ`.

**Classification.** PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.ClearingLeaf

open Matrix NumberField IsDedekindDomain WeierstrassCurve TensorProduct
open Module (Basis)
open ZInQ.Manuscript.RC.LambdaCoef
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Manuscript.RC.SelmerComplex (GKS)
open ZInQ.Manuscript.RC.CoefModules (KS galS)
open ZInQ.Manuscript.RC.Determinant (Lam)

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  {W : WeierstrassCurve K}

/-! ### Trivial action on `E(K_S)[2]` -/

/-- **`σ P ≡ P (mod 2 T₂E)`** when `σ` fixes `E(K_S)[2]` (PROVED). -/
theorem tate_smul_eq_add_two_smul (σ : GKS K S) (hσ : ∀ P : Lev K S W 1, σ • P = P)
    (P : TateS K S W) : ∃ Q : TateS K S W, σ • P = P + (2 : ℤ_[2]) • Q := by
  have h1 : (σ • P - P).pt 1 = 0 := by
    rw [tate_pt_sub, TateS.pt_smul]
    have h := congrArg (fun R : Lev K S W 1 => (R : Pt K S W)) (hσ (projLev 1 P))
    simp only [smul_lev_coe, coe_projLev] at h
    rw [h, sub_self]
  obtain ⟨Q, hQ⟩ := (mem_ker_projLev_iff 1 (σ • P - P)).mp h1
  rw [pow_one] at hQ
  exact ⟨Q, by rw [hQ]; abel⟩

/-- The correction vectors: `σ e_j = e_j + 2 Q_j`. -/
def tateCorr [W.IsElliptic] [HasFullTwoTorsion K S W] (σ : GKS K S)
    (hσ : ∀ P : Lev K S W 1, σ • P = P) (j : Fin 2) : TateS K S W :=
  Classical.choose (tate_smul_eq_add_two_smul σ hσ (tateBasis j))

theorem tateCorr_spec [W.IsElliptic] [HasFullTwoTorsion K S W] (σ : GKS K S)
    (hσ : ∀ P : Lev K S W 1, σ • P = P) (j : Fin 2) :
    σ • (tateBasis j : TateS K S W) = tateBasis j + (2 : ℤ_[2]) • tateCorr σ hσ j :=
  Classical.choose_spec (tate_smul_eq_add_two_smul σ hσ (tateBasis j))

/-- The error matrix over `ℤ₂`: `E_{ij} = e_i^*(Q_j)`. -/
def tateErr [W.IsElliptic] [HasFullTwoTorsion K S W] (σ : GKS K S)
    (hσ : ∀ P : Lev K S W 1, σ • P = P) : Matrix (Fin 2) (Fin 2) ℤ_[2] :=
  fun i j => tateBasis.repr (tateCorr σ hσ j) i

/-- **The matrix of `σ` on `T₂E` is `I₂ + 2E`** when `σ` fixes `E(K_S)[2]` (PROVED). -/
theorem tateMatrix_eq [W.IsElliptic] [HasFullTwoTorsion K S W] (σ : GKS K S)
    (hσ : ∀ P : Lev K S W 1, σ • P = P) :
    LinearMap.toMatrix tateBasis tateBasis (actLin K S W σ) = 1 + (2 : ℤ_[2]) • tateErr σ hσ := by
  refine Matrix.ext fun i j => ?_
  rw [LinearMap.toMatrix_apply]
  have e : actLin K S W σ (tateBasis j) = σ • (tateBasis j : TateS K S W) := rfl
  rw [e, tateCorr_spec σ hσ j, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply,
    Module.Basis.repr_self, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    Finsupp.single_apply]
  simp only [tateErr, smul_eq_mul]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

/-! ### The `Λ`-adic matrix -/

section Lam

variable [W.IsElliptic] [HasFullTwoTorsion K S W] {α : GKS K S →* Lambdaˣ}

theorem tlamBasis_repr_tmul (l : Lambda) (P : TateS K S W) (i : Fin 2) :
    (tlamBasis (K := K) (S := S) (W := W) (α := α)).repr
        (show TLam K S W α from (l ⊗ₜ[ℤ_[2]] P : Lambda ⊗[ℤ_[2]] TateS K S W)) i =
      l * algebraMap ℤ_[2] Lambda (tateBasis.repr P i) := by
  rw [tlamBasis, Module.Basis.map_repr]
  change (Algebra.TensorProduct.basis Lambda (tateBasis (K := K) (S := S) (W := W))).repr
    (l ⊗ₜ[ℤ_[2]] P) i = _
  rw [Algebra.TensorProduct.basis_repr_tmul, Finsupp.smul_apply, Finsupp.mapRange_apply,
    smul_eq_mul]

/-- The `Λ`-adic error matrix `E' = α(σ) · E`. -/
def tlamErr (α : GKS K S →* Lambdaˣ) (σ : GKS K S) (hσ : ∀ P : Lev K S W 1, σ • P = P) :
    Matrix (Fin 2) (Fin 2) Lambda :=
  ((α σ : Lambdaˣ) : Lambda) • (tateErr σ hσ).map (algebraMap ℤ_[2] Lambda)

/-- **The matrix of `σ` on `𝕋 = Λ ⊗ T₂E(α)` is `α(σ) · I₂ + 2 E'`** when `σ` fixes `E(K_S)[2]`
(PROVED). -/
theorem tlamMatrix_eq (σ : GKS K S) (hσ : ∀ P : Lev K S W 1, σ • P = P) :
    LinearMap.toMatrix (tlamBasis (K := K) (S := S) (W := W) (α := α)) tlamBasis (TLam.act σ) =
      ((α σ : Lambdaˣ) : Lambda) • (1 : Matrix (Fin 2) (Fin 2) Lambda) +
        (2 : Lambda) • tlamErr α σ hσ := by
  refine Matrix.ext fun i j => ?_
  rw [LinearMap.toMatrix_apply, tlamBasis_apply, TLam.act_tmul, tateCorr_spec σ hσ j,
    tlamBasis_repr_tmul, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply,
    Module.Basis.repr_self, Finsupp.single_apply]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, tlamErr, Matrix.map_apply,
    tateErr, smul_eq_mul, mul_one]
  by_cases h : j = i
  · subst h
    simp only [ite_true, map_add, map_mul, map_ofNat, map_one]
    ring
  · simp only [h, Ne.symm h, ite_false, zero_add, map_mul, map_ofNat]
    ring

/-- **The Frobenius congruence** (PROVED): if `σ` fixes `E(K_S)[2]` and `α(σ) = (1 + t)^{ε}`, the
matrix of `σ` on `𝕋` is `(1 + t)^{ε} · I₂ + 2 E'`, the shape `FrobeniusBlocks.hΦ`. -/
theorem tlamMatrix_frob (σ : GKS K S) (hσ : ∀ P : Lev K S W 1, σ • P = P) (ε : ℤ)
    (hα : α σ = uLam ^ ε) :
    LinearMap.toMatrix (tlamBasis (K := K) (S := S) (W := W) (α := α)) tlamBasis (TLam.act σ) =
      ((uLam ^ ε : Lamˣ) : Lam) • (1 : Matrix (Fin 2) (Fin 2) Lam) +
        (2 : Lam) • tlamErr α σ hσ := by
  rw [tlamMatrix_eq σ hσ, hα]

end Lam

/-! ### Full rational `2`-torsion -/

variable (K S W) in
/-- **Full rational `2`-torsion**: every point of `E(K_S)[2]` has coordinates in `K`. -/
def RationalTwoTorsion [DecidableEq K] : Prop :=
  ∀ P : Lev K S W 1, ∃ P₀ : (W.baseChange K).toAffine.Point,
    (P : Pt K S W) = Affine.Point.map (Algebra.ofId K (KS K S)) P₀

/-- **Under full rational `2`-torsion every `σ ∈ G_{K,S}` fixes `E(K_S)[2]`** (PROVED). -/
theorem smul_lev_one_of_rational [DecidableEq K] (h : RationalTwoTorsion K S W) (σ : GKS K S)
    (P : Lev K S W 1) : σ • P = P := by
  obtain ⟨P₀, hP⟩ := h P
  apply Subtype.ext
  rw [smul_lev_coe, hP, Affine.Point.map_map,
    show (galS K S σ).toAlgHom.comp (Algebra.ofId K (KS K S)) = Algebra.ofId K (KS K S) from
      Subsingleton.elim _ _]

/-- **Full rational `2`-torsion from the count of `E(K)[2]`** (PROVED): if `E(K)[2]` has four
points (and `E[2^∞] ⊆ E(K_S)`), every point of `E(K_S)[2]` has coordinates in `K`. -/
theorem rationalTwoTorsion_of_card [DecidableEq K] [W.IsElliptic] [HasFullTwoTorsion K S W]
    (h4 : Nat.card (AddSubgroup.torsionBy (W.baseChange K).toAffine.Point ((2 ^ 1 : ℕ) : ℤ)) = 4) :
    RationalTwoTorsion K S W := by
  let ι := Affine.Point.map (W' := W.toAffine) (Algebra.ofId K (KS K S))
  let f : AddSubgroup.torsionBy (W.baseChange K).toAffine.Point ((2 ^ 1 : ℕ) : ℤ) →
      Lev K S W 1 := fun P => ⟨ι P.1, by
        have hP : ((2 ^ 1 : ℕ) : ℤ) • P.1 = 0 := (Submodule.mem_torsionBy_iff _ _).mp P.2
        change ι P.1 ∈ Submodule.torsionBy ℤ _ _
        rw [Submodule.mem_torsionBy_iff, ← map_zsmul, hP, map_zero]⟩
  have hf : Function.Injective f := fun P Q h =>
    Subtype.ext (Affine.Point.map_injective _ (congrArg Subtype.val h))
  have hb := hf.bijective_of_nat_card_le (by rw [natCard_lev, h4]; norm_num)
  intro P
  obtain ⟨P₀, hP₀⟩ := hb.2 P
  exact ⟨P₀.1, (congrArg Subtype.val hP₀).symm⟩

/-! ### The Frobenius data of the local block lemma -/

/-- **The Frobenius data with `Φ_v` the matrix of the actual action on `𝕋`**: at each place `v`
an element `σ_v ∈ G_{K,S}` fixing `E(K_S)[2]` with `α(σ_v) = (1 + t)^{ε_v}`, `ε_v = ±1`, and an
odd residue cardinality `q_v`. -/
def frobeniusBlocksOfTate [W.IsElliptic] [HasFullTwoTorsion K S W] (α : GKS K S →* Lambdaˣ)
    {Qn : Type} (σ : Qn → GKS K S) (hσ : ∀ v (P : Lev K S W 1), σ v • P = P) (ε : Qn → ℤ)
    (hε : ∀ v, ε v = 1 ∨ ε v = -1) (hα : ∀ v, α (σ v) = uLam ^ ε v) (qq : Qn → ℕ)
    (qq_odd : ∀ v, Odd (qq v)) : FrobeniusBlocks Qn where
  ε := ε
  hε := hε
  Φ v := LinearMap.toMatrix (tlamBasis (K := K) (S := S) (W := W) (α := α)) tlamBasis (TLam.act (σ v))
  E v := tlamErr α (σ v) (hσ v)
  hΦ v := tlamMatrix_frob (σ v) (hσ v) (ε v) (hα v)
  qq := qq
  qq_odd := qq_odd

theorem frobeniusBlocksOfTate_Φ [W.IsElliptic] [HasFullTwoTorsion K S W]
    (α : GKS K S →* Lambdaˣ) {Qn : Type} (σ : Qn → GKS K S)
    (hσ : ∀ v (P : Lev K S W 1), σ v • P = P) (ε : Qn → ℤ) (hε : ∀ v, ε v = 1 ∨ ε v = -1)
    (hα : ∀ v, α (σ v) = uLam ^ ε v) (qq : Qn → ℕ) (qq_odd : ∀ v, Odd (qq v)) (v : Qn) :
    (frobeniusBlocksOfTate (W := W) α σ hσ ε hε hα qq qq_odd).Φ v =
      LinearMap.toMatrix (tlamBasis (K := K) (S := S) (W := W) (α := α)) tlamBasis (TLam.act (σ v)) := rfl

/-- **Under full rational `2`-torsion** the hypothesis on `E(K_S)[2]` is automatic. -/
def frobeniusBlocksOfRational [DecidableEq K] [W.IsElliptic] [HasFullTwoTorsion K S W]
    (hrat : RationalTwoTorsion K S W) (α : GKS K S →* Lambdaˣ) {Qn : Type} (σ : Qn → GKS K S)
    (ε : Qn → ℤ) (hε : ∀ v, ε v = 1 ∨ ε v = -1) (hα : ∀ v, α (σ v) = uLam ^ ε v)
    (qq : Qn → ℕ) (qq_odd : ∀ v, Odd (qq v)) : FrobeniusBlocks Qn :=
  frobeniusBlocksOfTate (W := W) α σ (fun v => smul_lev_one_of_rational hrat (σ v)) ε hε hα qq
    qq_odd

end ZInQ.Contrib.OneProof.ClearingLeaf
