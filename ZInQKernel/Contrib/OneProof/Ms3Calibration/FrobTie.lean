import ZInQKernel.Contrib.OneProof.Ms2Calibration.Bridge
import ZInQKernel.Contrib.OneProof.Ms2Calibration.Blocks.FrobeniusConj
import ZInQKernel.Contrib.OneProof.GenuineSelmerB.FrobStage

/-!
# The Frobenius tie of the calibration local blocks

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-central-calibration`: the moving block is
`χ Fr − r` with `Fr` the Frobenius of the curve (tex 4062–4078); the stage coefficients
`M_i = (T₂E ⊗ A_i)(α_i)` (tex 2724–2727) and the Frobenius at the stages (tex 5239–5246).

* `stageCoordEquiv` (definition), `stageCoordEquiv_apply` (PROVED): the `A_i`-linear coordinates
  of `M_i = Mcoef K S W i α` given by the tree's Tate-basis stage coordinates (`stageCoefEquiv`,
  `stageBasis tateBasis`) followed by `stageEquiv : Λ/(2^i, t^i) ≃ A_i`.
* `stageEquiv_stageC` (PROVED): `stageEquiv ∘ stageC = constRed` on `ℤ₂`.
* **`frobMatrixModel_of_stage`** (definition; every field PROVED): the Frobenius matrix model
  with `FrZ = tateMat tateBasis (locMap σ)`, when `α (locMap σ) = χ`.
* **`FrobMatrixModel.conj`** (definition; PROVED): a model for `FrZ'` gives one for
  `P FrZ' P⁻¹` (`unitRedEquiv`).
* `TateModelIdentification` (GLUE, the statement): an equivariant identification of the tree's
  Tate module `TateS K S W` with the Tate module behind `tateMatrix E₀`, for `W = E₀ ×_ℚ K`;
  **`tateComparison_of_identification`** (PROVED from it): one unit `Q` with
  `localTateMatrix E₀ v φ = Q · tateMat tateBasis (locMap φ) · Q⁻¹` for all `v`, `φ`.
* `centralChar_val` (PROVED): the central character is the quadratic character;
  `CentralCharFrobenius` (the statement) and **`centralCharFrobenius_proved`** (PROVED, Euler's
  criterion, through the local lemma `maxIdealSqrtUnit_proved`): at an arithmetic Frobenius at a
  place of residue cardinality `r ∤ 2h`, `χ_h(σ) = (h/r)`; **`centralChar_frobenius`** (PROVED):
  the central character at the Frobenius is the moving sign of `MovingPrimeData`.
* **`frobMatrixModel_localTate`**, **`localPresentations_genuine`**,
  **`localPresentations_genuine_of_inertia`** (definitions; PROVED from the prints, the side
  conditions and `TateModelIdentification`): the presentations `LocalPresentations P χ
  (localTateMatrix (Ecurve ℓ) P.wmov φ)` of the genuine block model.

Kinds: definitions and PROVED theorems. Standard axioms.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3Calibration

open NumberField IsDedekindDomain Matrix
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Manuscript.RC.LambdaCoef (TateS Lev HasFullTwoTorsion tateBasis)
open ZInQ.Manuscript.RC.Wiring (StageRing stageMk stageC stageBasis stageCoefEquiv stageRingChar
  tateMat)
open ZInQ.Manuscript.RC.Limits (stageEquiv)
open ZInQ.Contrib.RC53Assist.Calibration (constRed)
open ZInQ.Contrib.OneProof.Ms2Calibration.Disk (FrobMatrixModel)
open ZInQ.Contrib.OneProof.GenuineSelmerB (stageCoords stageCoords_smul)

/-! ### The stage coordinates over `A_i` -/

/-- **`stageEquiv ∘ stageC = constRed`**: the reduction of a constant `c ∈ ℤ₂` to the stage ring
`Λ/(2^i, t^i)`, carried to `A_i`, is its reduction `constRed`. PROVED. -/
theorem stageEquiv_stageC (i : ℕ) (c : ℤ_[2]) : stageEquiv i (stageC i c) = constRed i c :=
  rfl

section Coords

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  (W : WeierstrassCurve K) [W.IsElliptic] [HasFullTwoTorsion K S W] (i : ℕ)
  (α : GKS K S →* (Acoef i)ˣ)

/-- **The `A_i`-linear Tate-basis coordinates of `M_i`**: `stageCoefEquiv` (the module over
`Λ/(2^i, t^i)`), the stage basis of `tateBasis`, then `stageEquiv` coordinatewise. Kind:
definition. -/
def stageCoordEquiv : Mcoef K S W i α ≃ₗ[Acoef i] (Fin 2 → Acoef i) where
  toFun x j := stageEquiv i (stageCoords (W := W) i α x j)
  invFun y := (stageCoefEquiv i (Lev K S W i) α).symm
    ((stageBasis (tateBasis (K := K) (S := S) (W := W)) i).symm fun j => (stageEquiv i).symm (y j))
  map_add' x y := by
    funext j
    simp only [stageCoords, map_add, Pi.add_apply]
    erw [map_add (stageBasis (tateBasis (K := K) (S := S) (W := W)) i)]
    rw [Pi.add_apply, map_add]
  map_smul' a x := by
    funext j
    simp only [stageCoords, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    rw [ZInQ.Manuscript.RC.Wiring.stageCoefEquiv_smul_coef]
    erw [LinearEquiv.map_smul (stageBasis (tateBasis (K := K) (S := S) (W := W)) i)]
    rw [Pi.smul_apply, smul_eq_mul, map_mul, RingEquiv.apply_symm_apply]
  left_inv x := by
    simp only [stageCoords, RingEquiv.symm_apply_apply]
    show (stageCoefEquiv i (Lev K S W i) α).symm
      ((stageBasis (tateBasis (K := K) (S := S) (W := W)) i).symm
        ((stageBasis (tateBasis (K := K) (S := S) (W := W)) i)
          (stageCoefEquiv i (Lev K S W i) α x))) = x
    erw [LinearEquiv.symm_apply_apply]
    exact LinearEquiv.symm_apply_apply _ x
  right_inv y := by
    funext j
    simp only [stageCoords]
    erw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact RingEquiv.apply_symm_apply _ _

theorem stageCoordEquiv_apply (x : Mcoef K S W i α) (j : Fin 2) :
    stageCoordEquiv W i α x j = stageEquiv i (stageCoords (W := W) i α x j) :=
  rfl

end Coords

/-! ### The Frobenius matrix model from the stage coordinates -/

section Model

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  (W : WeierstrassCurve K) [W.IsElliptic] [HasFullTwoTorsion K S W] (i : ℕ)
  (α : GKS K S →* (Acoef i)ˣ) [IsOpenKer α]

/-- **The Frobenius matrix model in the Tate-basis stage coordinates** (tex 2724–2727,
4062–4078, 5239–5246): if `α (locMap σ) = χ`, the coordinates `stageCoordEquiv` carry the action
of `σ` to `χ · tateMat tateBasis (locMap σ)`, reduced to `A_i` (`stageCoords_smul`). Kind:
definition (every field PROVED). -/
def frobMatrixModel_of_stage (v : Places K S) (σ : Gloc K v.1) (chimov : ℤ)
    (hχ : ((α (locMap K S v.1 σ) : (Acoef i)ˣ) : Acoef i) = (chimov : Acoef i)) :
    FrobMatrixModel W i α v σ chimov
      (tateMat (tateBasis (K := K) (S := S) (W := W)) (locMap K S v.1 σ)) where
  f := stageCoordEquiv W i α
  hf x := by
    funext j
    rw [← CoefMod.smul_def, stageCoordEquiv_apply, stageCoords_smul, Matrix.toLin'_apply,
      ← RingEquiv.coe_toRingHom, RingHom.map_mulVec, Matrix.mulVecLin_apply]
    congr 1
    ext a b
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
    rw [stageRingChar, MonoidHom.comp_apply, Units.coe_map]
    erw [RingEquiv.apply_symm_apply]
    rw [hχ, zsmul_eq_mul, map_mul, map_intCast]
    rfl

end Model

/-! ### Conjugation -/

section Conj

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  {W : WeierstrassCurve K} [W.IsElliptic] {i : ℕ} {α : GKS K S →* (Acoef i)ˣ} [IsOpenKer α]
  {v : Places K S} {σ : Gloc K v.1} {chimov : ℤ}

/-- The reduction of a unit matrix gives an `A_i`-linear automorphism of `A_i²`. Kind:
definition. -/
def unitRedEquiv (i : ℕ) (P : (Matrix (Fin 2) (Fin 2) ℤ_[2])ˣ) :
    (Fin 2 → Acoef i) ≃ₗ[Acoef i] (Fin 2 → Acoef i) :=
  LinearEquiv.ofLinearMap (Matrix.mulVecLin ((P : Matrix (Fin 2) (Fin 2) ℤ_[2]).map (constRed i)))
    (Matrix.mulVecLin (((P⁻¹ : (Matrix (Fin 2) (Fin 2) ℤ_[2])ˣ) :
      Matrix (Fin 2) (Fin 2) ℤ_[2]).map (constRed i)))
    (LinearMap.ext fun y => by
      rw [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
        Matrix.mulVec_mulVec, ← Matrix.map_mul, Units.mul_inv,
        Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec, LinearMap.id_apply])
    (LinearMap.ext fun y => by
      rw [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
        Matrix.mulVec_mulVec, ← Matrix.map_mul, Units.inv_mul,
        Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec, LinearMap.id_apply])

theorem unitRedEquiv_apply (i : ℕ) (P : (Matrix (Fin 2) (Fin 2) ℤ_[2])ˣ) (y : Fin 2 → Acoef i) :
    unitRedEquiv i P y = ((P : Matrix (Fin 2) (Fin 2) ℤ_[2]).map (constRed i)) *ᵥ y :=
  rfl

/-- **A Frobenius matrix model for `FrZ'` gives one for `P FrZ' P⁻¹`**: compose the coordinates
with the reduction of `P`. Kind: definition (PROVED). -/
def FrobMatrixModel.conj {FrZ' : Matrix (Fin 2) (Fin 2) ℤ_[2]}
    (F : FrobMatrixModel W i α v σ chimov FrZ') (P : (Matrix (Fin 2) (Fin 2) ℤ_[2])ˣ) :
    FrobMatrixModel W i α v σ chimov
      ((P : Matrix (Fin 2) (Fin 2) ℤ_[2]) * FrZ' *
        ((P⁻¹ : (Matrix (Fin 2) (Fin 2) ℤ_[2])ˣ) : Matrix (Fin 2) (Fin 2) ℤ_[2])) where
  f := F.f.trans (unitRedEquiv i P)
  hf x := by
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, unitRedEquiv_apply, unitRedEquiv_apply]
    rw [F.hf x, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec]
    congr 1
    have e : chimov • ((P : Matrix (Fin 2) (Fin 2) ℤ_[2]) * FrZ' *
        ((P⁻¹ : (Matrix (Fin 2) (Fin 2) ℤ_[2])ˣ) : Matrix (Fin 2) (Fin 2) ℤ_[2])) =
        (P : Matrix (Fin 2) (Fin 2) ℤ_[2]) * (chimov • FrZ') *
          ((P⁻¹ : (Matrix (Fin 2) (Fin 2) ℤ_[2])ˣ) : Matrix (Fin 2) (Fin 2) ℤ_[2]) := by
      rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [e, Matrix.map_mul, Matrix.mul_assoc,
      ← Matrix.map_mul (L := ((P⁻¹ : (Matrix (Fin 2) (Fin 2) ℤ_[2])ˣ) :
        Matrix (Fin 2) (Fin 2) ℤ_[2])) (M := (P : Matrix (Fin 2) (Fin 2) ℤ_[2])), Units.inv_mul,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, Matrix.map_mul]

end Conj

/-! ### The Tate-model comparison -/

section TateComparison

open ZInQ.Manuscript.RC.KummerMaps (tateGalToQ tateAlgEquiv)
open ZInQ.Contrib.RC53Assist.Calibration (localTateMatrix)

attribute [local instance] Nat.fact_prime_two

/-- **GLUE — the identification of the two Tate modules** (not proved here): for `W = E₀ ×_ℚ K`,
a `ℤ₂`-linear isomorphism `e : T₂(E(K_S)) ≃ T₂(E₀(ℚ̄))` between the tree's Tate module over `K_S`
(`TateS`, with its basis `tateBasis`) and the Tate module `TateMod E₀ 2` behind `tateMatrix E₀`,
intertwining `g ∈ Gal(K̄/K)` acting through `resAbsCont` with `tateRep E₀ 2` of the image of `g`
in `G_ℚ` under `tateGalToQ (tateAlgEquiv K)`. Both sides are the `2`-adic Tate module of the same
curve over two models of `ℚ̄ ⊃ K_S`, so the classical identification is the transport along
`K_S ⊂ K̄ ≃ ℚ̄`; the tree does not record it. Kind: definition (the statement). -/
def TateModelIdentification (E₀ : WeierstrassCurve ℚ) [E₀.IsElliptic] (K : Type) [Field K]
    [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K))) (W : WeierstrassCurve K) [W.IsElliptic]
    (hF : ∀ n : ℕ, FullTorsion K S W (2 ^ n)) : Prop :=
  haveI : HasFullTwoTorsion K S W := ⟨hF⟩
  W = E₀.baseChange K →
    ∃ e : TateS K S W ≃ₗ[ℤ_[2]] ZInQ.Manuscript.RC.PrintsArith.TateMod E₀ 2,
      ∀ (g : Field.absoluteGaloisGroup K) (P : TateS K S W),
        e (resAbsCont K S g • P) =
          ZInQ.Manuscript.RC.PrintsArith.tateRep E₀ 2 (tateGalToQ (tateAlgEquiv K) g) (e P)

/-- **The Tate-model comparison from the identification**: one unit `Q` with
`localTateMatrix E₀ v φ = Q · tateMat tateBasis (locMap φ) · Q⁻¹` for every place `v` and every
`φ ∈ G_{K_v}` (both are the matrix of `decompMap φ` on `T₂E`, in the two models). PROVED. -/
theorem tateComparison_of_identification (E₀ : WeierstrassCurve ℚ) [E₀.IsElliptic] {K : Type}
    [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))} {W : WeierstrassCurve K}
    [W.IsElliptic] (hF : ∀ n : ℕ, FullTorsion K S W (2 ^ n))
    (hI : TateModelIdentification E₀ K S W hF) (hW : W = E₀.baseChange K) :
    haveI : HasFullTwoTorsion K S W := ⟨hF⟩
    ∃ Q : (Matrix (Fin 2) (Fin 2) ℤ_[2])ˣ, ∀ (v : Places K S) (φ : Gloc K v.1),
      localTateMatrix E₀ v φ = (Q : Matrix (Fin 2) (Fin 2) ℤ_[2]) *
        tateMat (tateBasis (K := K) (S := S) (W := W)) (locMap K S v.1 φ) *
          ((Q⁻¹ : (Matrix (Fin 2) (Fin 2) ℤ_[2])ˣ) : Matrix (Fin 2) (Fin 2) ℤ_[2]) := by
  have : HasFullTwoTorsion K S W := ⟨hF⟩
  obtain ⟨e, he⟩ := hI hW
  set B1 := tateBasis (K := K) (S := S) (W := W)
  set B2 := ZInQ.Manuscript.RC.PrintsArith.tateBasis E₀
  have h1 : LinearMap.toMatrix B1 B2 e.toLinearMap * LinearMap.toMatrix B2 B1 e.symm.toLinearMap =
      1 := by
    rw [← LinearMap.toMatrix_comp, LinearEquiv.comp_symm, LinearMap.toMatrix_id]
  have h2 : LinearMap.toMatrix B2 B1 e.symm.toLinearMap * LinearMap.toMatrix B1 B2 e.toLinearMap =
      1 := by
    rw [← LinearMap.toMatrix_comp, LinearEquiv.symm_comp, LinearMap.toMatrix_id]
  refine ⟨⟨_, _, h1, h2⟩, fun v φ => ?_⟩
  have hrep : ZInQ.Manuscript.RC.PrintsArith.tateRep E₀ 2
      (tateGalToQ (tateAlgEquiv K) (decompMap K v.1 φ)) =
      e.toLinearMap ∘ₗ DistribSMul.toLinearMap ℤ_[2] (TateS K S W) (locMap K S v.1 φ) ∘ₗ
        e.symm.toLinearMap := by
    refine LinearMap.ext fun y => ?_
    have := he (decompMap K v.1 φ) (e.symm y)
    rw [LinearEquiv.apply_symm_apply] at this
    rw [LinearMap.comp_apply, LinearMap.comp_apply, DistribSMul.toLinearMap_apply]
    exact this.symm
  show LinearMap.toMatrix B2 B2 _ = _
  rw [hrep, LinearMap.toMatrix_comp B2 B1 B2, LinearMap.toMatrix_comp B2 B1 B1]
  simp only [Matrix.mul_assoc]
  rfl

end TateComparison

/-! ### The central character at an arithmetic Frobenius -/

section CentralChar

open ZInQ.Contrib.RC53Assist.Calibration (centralChar)
open ZInQ.Contrib.OneProof.Ms2Calibration.Disk (IsArithFrobenius)

/-- **The central character is the quadratic character** (the moving factor is trivial):
`centralChar i s (g) = χ_h(g)` in `A_i`. PROVED. -/
theorem centralChar_val {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
    (i : ℕ) (s : KS K S) {h : K} (hs : s ^ 2 = algebraMap K (KS K S) h) (hs0 : s ≠ 0)
    (g : GKS K S) :
    ((centralChar i s hs hs0 g : (Acoef i)ˣ) : Acoef i) =
      (((quadChar s hs hs0 g : ℤˣ) : ℤ) : Acoef i) := by
  simp [centralChar, alphaChar, charMul, intUnitsTo, movingCharS,
    ZInQ.Manuscript.RC.HeegnerAlgebra.movingChar]

/-- **The quadratic character at an arithmetic Frobenius is the Legendre symbol** (the statement;
PROVED below as `centralCharFrobenius_proved`, Euler's criterion): at a place `v` of residue
cardinality `r` (an odd prime with
`r ∤ h`), for an arithmetic Frobenius `σ` at `v`, `χ_h(σ) = (h/r)`. Classically:
`σ(√h) ≡ (√h)^r = √h · h^{(r−1)/2}` modulo the maximal ideal of `K̄_v`, `√h` is a unit, and
`h^{(r−1)/2} ≡ (h/r) (mod r)`. Kind: definition (the statement). -/
def CentralCharFrobenius (K : Type) [Field K] [NumberField K]
    (S : Set (HeightOneSpectrum (𝓞 K))) : Prop :=
  ∀ (s : KS K S) (hZ : ℤ) (hs : s ^ 2 = algebraMap K (KS K S) (hZ : K)) (hs0 : s ≠ 0)
    (v : Places K S) (σ : Gloc K v.1) (r : ℕ) (hr : r.Prime), r ≠ 2 →
    ((r : ℕ) : 𝓞 K) ∈ v.1.asIdeal → ¬ (r : ℤ) ∣ hZ → Nat.card (𝓞 K ⧸ v.1.asIdeal) = r →
    IsArithFrobenius σ r →
    ((quadChar s hs hs0 (locMap K S v.1 σ) : ℤˣ) : ℤ) = @legendreSym r ⟨hr⟩ hZ

/-- **The central character at the Frobenius is the moving sign** `χ = (h/r)` of
`MovingPrimeData`, from `CentralCharFrobenius`. PROVED. -/
theorem centralChar_frobenius {K : Type} [Field K] [NumberField K]
    {S : Set (HeightOneSpectrum (𝓞 K))} (hC : CentralCharFrobenius K S) {ℓ : ℕ} {hZ : ℤ}
    {rmov : ℕ} {amov chimov : ℤ}
    (M : ZInQ.Contrib.RC53Assist.Calibration.MovingPrimeData ℓ hZ rmov amov chimov) (i : ℕ)
    (s : KS K S) (hs : s ^ 2 = algebraMap K (KS K S) (hZ : K)) (hs0 : s ≠ 0) (v : Places K S)
    (σ : Gloc K v.1) (hv : ((rmov : ℕ) : 𝓞 K) ∈ v.1.asIdeal)
    (hq : Nat.card (𝓞 K ⧸ v.1.asIdeal) = rmov) (hσ : IsArithFrobenius σ rmov) :
    ((centralChar i s hs hs0 (locMap K S v.1 σ) : (Acoef i)ˣ) : Acoef i) = (chimov : Acoef i) := by
  have hr2 : rmov ≠ 2 := by
    rintro rfl
    exact M.hgood (Dvd.dvd.mul_right (Dvd.dvd.mul_right (by norm_num) _) _)
  have hrh : ¬ (rmov : ℤ) ∣ hZ := fun hd =>
    M.hgood (Dvd.dvd.mul_right (Dvd.dvd.mul_left hd 6) _)
  rw [centralChar_val, hC s hZ hs hs0 v σ rmov M.hprime hr2 hv hrh hq hσ]
  exact congrArg (fun z : ℤ => (z : Acoef i)) M.hsign.symm

end CentralChar

/-! ### Reduction of `CentralCharFrobenius` to a local lemma -/

section EulerReduction

open Polynomial
open ZInQ.Contrib.OneProof.Ms2Calibration.Disk (IsArithFrobenius IntegralV MaxIdealV)
open ZInQ.Manuscript.RC.KummerMaps (embS embS_locMap)

/-- **The local lemma** (local algebra; PROVED below as `maxIdealSqrtUnit_proved`): over a
valued field `F`, if `x ∈ F̄` has `x² = u`
with `u` a unit and `c x` lies in the maximal ideal (`MaxIdealV`: a root of a monic polynomial
whose lower coefficients lie in the maximal ideal of `F`), then `c` lies in the maximal ideal of
`F`. Idea: if `c` were a unit, `y = c x` would satisfy `y² = c²u`, a unit; if `y ∈ F` the
monic equation of `y` contradicts the ultrametric inequality, and otherwise `X² − c²u` divides the
monic equation in `O_F[X]`, whose reduction `X^n` is then divisible by `X² − c̄²ū`, `c̄²ū ≠ 0`.
Kind: definition (the statement). -/
def MaxIdealSqrtUnit : Prop :=
  ∀ (F : Type) [Field F] [Valued F (WithZero (Multiplicative ℤ))] (x : AlgebraicClosure F)
    (u c : F), x ^ 2 = algebraMap F (AlgebraicClosure F) u → Valued.v u = 1 →
    MaxIdealV (algebraMap F (AlgebraicClosure F) c * x) → Valued.v c < 1

section LocalLemma

variable {F : Type} [Field F] [Valued F (WithZero (Multiplicative ℤ))]

/-- A finite sum whose top term has valuation `G > 0` and whose other terms have valuation `< G`
is nonzero. PROVED. -/
theorem sum_ne_zero_of_top (t : ℕ → F) (n : ℕ) (G : WithZero (Multiplicative ℤ)) (hG : 0 < G)
    (htop : Valued.v (t n) = G) (hlow : ∀ i < n, Valued.v (t i) < G) :
    ∑ i ∈ Finset.range (n + 1), t i ≠ 0 := by
  intro h
  rw [Finset.sum_range_succ] at h
  have h1 : t n = -∑ i ∈ Finset.range n, t i := by linear_combination h
  have h2 : Valued.v (∑ i ∈ Finset.range n, t i) < G :=
    Valuation.map_sum_lt' _ hG fun i hi => hlow i (Finset.mem_range.1 hi)
  rw [h1, Valuation.map_neg] at htop
  exact absurd htop (ne_of_lt h2)

/-- `v(b wʲ) < v(w)^m` for `v(b) < 1 ≤ v(w)` and `j ≤ m`. PROVED. -/
theorem valued_mul_pow_lt {w b : F} {j m : ℕ} (hw : 1 ≤ Valued.v w) (hb : Valued.v b < 1)
    (hjm : j ≤ m) : Valued.v (b * w ^ j) < Valued.v w ^ m := by
  rw [Valuation.map_mul, Valuation.map_pow]
  have h0 : 0 < Valued.v w ^ j := lt_of_lt_of_le zero_lt_one (one_le_pow₀ hw)
  exact lt_of_lt_of_le (mul_lt_of_lt_one_left h0 hb) (pow_le_pow_right₀ hw hjm)

end LocalLemma

/-- **The local lemma `MaxIdealSqrtUnit`, PROVED**: split `p(cx) = E + O·(cx)` with
`E, O ∈ F` (`(cx)² = c²u ∈ F`); if `O ≠ 0` then `cx ∈ F` and its monic equation contradicts the
ultrametric inequality; if `O = 0` then `E = O = 0`, and the one of them that carries the leading
coefficient is a monic relation for `c²u`, again contradicting the ultrametric inequality. -/
theorem maxIdealSqrtUnit_proved : MaxIdealSqrtUnit := by
  intro F _ _ x u c hx2 hu hM
  obtain ⟨p, hmon, hcoef, hroot⟩ := hM
  by_contra hc'
  have hc : 1 ≤ Valued.v c := not_lt.mp hc'
  set n := p.natDegree with hn
  have hlead : p.coeff n = 1 := hmon.coeff_natDegree
  set a : F := c ^ 2 * u with ha
  have hva : 1 ≤ Valued.v a := by
    rw [ha, Valuation.map_mul, Valuation.map_pow, hu, mul_one]; exact one_le_pow₀ hc
  have hG : ∀ m : ℕ, 0 < Valued.v a ^ m := fun m => lt_of_lt_of_le zero_lt_one (one_le_pow₀ hva)
  set y := algebraMap F (AlgebraicClosure F) c * x with hy
  have hy2 : y ^ 2 = algebraMap F (AlgebraicClosure F) a := by
    rw [hy, mul_pow, hx2, ← map_pow, ← map_mul]
  have hypow : ∀ i : ℕ, y ^ i =
      algebraMap F (AlgebraicClosure F) (a ^ (i / 2)) * (if Even i then 1 else y) := by
    intro i
    rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
    · have h1 : 2 * k / 2 = k := by omega
      have he : Even (2 * k) := even_two_mul k
      simp only [he, ↓reduceIte]
      rw [mul_one, h1, pow_mul, hy2, map_pow]
    · have h1 : (2 * k + 1) / 2 = k := by omega
      have hne : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.2 (odd_two_mul_add_one k)
      simp only [hne, ↓reduceIte]
      rw [h1, pow_succ, pow_mul, hy2, map_pow]
  set E : F := ∑ i ∈ Finset.range (n + 1), (if Even i then p.coeff i * a ^ (i / 2) else 0)
    with hE
  set O : F := ∑ i ∈ Finset.range (n + 1), (if Even i then 0 else p.coeff i * a ^ (i / 2))
    with hO
  have hsplit : aeval y p = algebraMap F (AlgebraicClosure F) E +
      algebraMap F (AlgebraicClosure F) O * y := by
    rw [aeval_eq_sum_range, hE, hO, map_sum, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hypow i, Algebra.smul_def]
    split_ifs <;> simp only [map_mul, map_zero, mul_one, zero_mul, add_zero, zero_add]
    ring
  rw [hroot] at hsplit
  have hinj := (algebraMap F (AlgebraicClosure F)).injective
  by_cases hO0 : O = 0
  · have hE0 : E = 0 := by
      rw [hO0, map_zero, zero_mul, add_zero] at hsplit
      exact hinj (by rw [← hsplit, map_zero])
    rcases Nat.even_or_odd n with hev | hod
    · refine sum_ne_zero_of_top (fun i => if Even i then p.coeff i * a ^ (i / 2) else 0) n
        (Valued.v a ^ (n / 2)) (hG _) ?_ (fun i hi => ?_) hE0
      · simp only [hev, ↓reduceIte]
        rw [hlead, one_mul, Valuation.map_pow]
      · split_ifs
        · exact valued_mul_pow_lt hva (hcoef i hi) (Nat.div_le_div_right hi.le)
        · rw [Valuation.map_zero]; exact hG _
    · refine sum_ne_zero_of_top (fun i => if Even i then 0 else p.coeff i * a ^ (i / 2)) n
        (Valued.v a ^ (n / 2)) (hG _) ?_ (fun i hi => ?_) hO0
      · have hne : ¬ Even n := Nat.not_even_iff_odd.2 hod
        simp only [hne, ↓reduceIte]
        rw [hlead, one_mul, Valuation.map_pow]
      · split_ifs
        · rw [Valuation.map_zero]; exact hG _
        · exact valued_mul_pow_lt hva (hcoef i hi) (Nat.div_le_div_right hi.le)
  · set z : F := -E / O with hz
    have hyz : y = algebraMap F (AlgebraicClosure F) z := by
      have hO' : algebraMap F (AlgebraicClosure F) O ≠ 0 := by
        rw [Ne, map_eq_zero]; exact hO0
      rw [hz, map_div₀, map_neg, eq_div_iff hO']
      linear_combination -hsplit
    have hz2 : z ^ 2 = a := hinj (by rw [map_pow, ← hyz, hy2])
    have hvz : 1 ≤ Valued.v z := by
      by_contra h'
      have h : Valued.v z < 1 := not_le.mp h'
      have h2 : Valued.v z ^ 2 < 1 := pow_lt_one₀ zero_le h two_ne_zero
      rw [← Valuation.map_pow, hz2] at h2
      exact absurd hva (not_le.mpr h2)
    have hpz : p.eval z = 0 := by
      have h0 := hroot
      rw [hyz, aeval_algebraMap_apply, map_eq_zero] at h0
      exact h0
    rw [eval_eq_sum_range] at hpz
    exact sum_ne_zero_of_top (fun i => p.coeff i * z ^ i) n (Valued.v z ^ n)
      (lt_of_lt_of_le zero_lt_one (one_le_pow₀ hvz))
      (by rw [hlead, one_mul, Valuation.map_pow])
      (fun i hi => valued_mul_pow_lt hvz (hcoef i hi) hi.le) hpz


variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
/-- An integer lies in a finite place `v` above the odd prime `r` iff `r` divides it. PROVED. -/
theorem intCast_mem_iff_dvd (v : HeightOneSpectrum (𝓞 K)) {r : ℕ} (hr : r.Prime)
    (hv : ((r : ℕ) : 𝓞 K) ∈ v.asIdeal) (n : ℤ) : ((n : 𝓞 K) ∈ v.asIdeal ↔ (r : ℤ) ∣ n) := by
  constructor
  · intro hn
    by_contra hd
    have hc : IsCoprime (r : ℤ) n :=
      (Nat.prime_iff_prime_int.mp hr).irreducible.coprime_iff_not_dvd.2 hd
    obtain ⟨a, b, hab⟩ := hc
    have h1 : ((a * r + b * n : ℤ) : 𝓞 K) ∈ v.asIdeal := by
      push_cast
      exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ (by exact_mod_cast hv))
        (v.asIdeal.mul_mem_left _ hn)
    rw [hab, Int.cast_one] at h1
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  · rintro ⟨m, rfl⟩
    push_cast
    exact v.asIdeal.mul_mem_right _ (by exact_mod_cast hv)

/-- The valuation of an integer in `K_v`. PROVED. -/
theorem valued_intCast (v : HeightOneSpectrum (𝓞 K)) (n : ℤ) :
    Valued.v ((n : v.adicCompletion K)) = v.valuation K ((n : 𝓞 K) : K) := by
  have := HeightOneSpectrum.valuedAdicCompletion_eq_valuation (K := K) v (n : 𝓞 K)
  simpa using this

/-- **`CentralCharFrobenius` from the local lemma `MaxIdealSqrtUnit`** (Euler's criterion):
`σ(√h) = χ √h` (`embS_locMap`, `quadChar_spec`), `(√h)^r = h^{(r−1)/2} √h`, so the Frobenius
congruence puts `(χ − h^{(r−1)/2}) √h` in the maximal ideal; the local lemma gives
`r ∣ χ − h^{(r−1)/2}`, and Euler's criterion `(h/r) ≡ h^{(r−1)/2}` with `r` odd gives
`χ = (h/r)`. PROVED. -/
theorem centralCharFrobenius_of_local (hL : MaxIdealSqrtUnit) (S : Set (HeightOneSpectrum (𝓞 K))) :
    CentralCharFrobenius K S := by
  intro s hZ hs hs0 v σ r hr hr2 hv hrh hq hσ
  have : Fact r.Prime := ⟨hr⟩
  set F := v.1.adicCompletion K
  set x : AlgebraicClosure F := embS K S v.1 s with hxdef
  set q : ℤ := ((quadChar s hs hs0 (locMap K S v.1 σ) : ℤˣ) : ℤ) with hqdef
  -- valuations of integers
  have hvle : ∀ n : ℤ, Valued.v (n : F) ≤ 1 := fun n => by
    rw [valued_intCast]; exact HeightOneSpectrum.valuation_le_one v.1 _
  have hvlt : ∀ n : ℤ, Valued.v (n : F) < 1 ↔ (r : ℤ) ∣ n := fun n => by
    rw [valued_intCast, HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact intCast_mem_iff_dvd v.1 hr hv n
  -- `σ x = q x`
  have hσx : (show AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F from σ) x =
      (q : AlgebraicClosure F) * x := by
    have h := embS_locMap K S v.1 σ s
    rw [quadChar_spec s hs hs0, map_zsmul, zsmul_eq_mul] at h
    exact h.symm
  -- `x² = h`
  have hx2 : x ^ 2 = algebraMap F (AlgebraicClosure F) (hZ : F) := by
    rw [hxdef, ← map_pow, hs, AlgHom.commutes, map_intCast, map_intCast]
  -- `x` is integral
  have hint : IntegralV x := by
    refine ⟨X ^ 2 - C (hZ : F), monic_X_pow_sub_C _ two_ne_zero, fun j => ?_, ?_⟩
    · rw [coeff_sub, coeff_X_pow, coeff_C]
      split_ifs with h1 h2 h2
      · omega
      · simp
      · simp [Valuation.map_neg, hvle]
      · simp
    · rw [map_sub, map_pow, aeval_X, aeval_C, hx2, sub_self]
  have hM := hσ x hint
  -- `σ x − x^r = (q − h^k) x`
  have hr1 : r = 2 * (r / 2) + 1 := by
    have := Nat.div_add_mod r 2
    rw [Nat.odd_iff.mp (hr.odd_of_ne_two hr2)] at this
    omega
  have hkey : (show AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F from σ) x - x ^ r =
      algebraMap F (AlgebraicClosure F) ((q - hZ ^ (r / 2) : ℤ) : F) * x := by
    rw [hσx]
    conv_lhs => rw [hr1, pow_succ, pow_mul, hx2]
    rw [map_intCast, map_intCast]
    push_cast
    ring
  rw [hkey] at hM
  have hu : Valued.v (hZ : F) = 1 :=
    le_antisymm (hvle hZ) (not_lt.mp fun h => hrh ((hvlt hZ).1 h))
  have hlt := hL F x (hZ : F) _ hx2 hu hM
  have hdvd : (r : ℤ) ∣ q - hZ ^ (r / 2) := (hvlt _).1 (by exact_mod_cast hlt)
  -- Euler's criterion
  have he : ((q : ℤ) : ZMod r) = ((legendreSym r hZ : ℤ) : ZMod r) := by
    rw [legendreSym.eq_pow]
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub (hZ ^ (r / 2)) q r).2 hdvd
    push_cast at this
    exact this.symm
  have h2r : Fact (2 < r) := ⟨lt_of_le_of_ne hr.two_le (Ne.symm hr2)⟩
  have hh0 : (hZ : ZMod r) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hrh
  have hq1 : q = 1 ∨ q = -1 := by
    rcases Int.units_eq_one_or (quadChar s hs hs0 (locMap K S v.1 σ)) with h | h
    · left; rw [hqdef, h]; rfl
    · right; rw [hqdef, h]; rfl
  rcases hq1 with h1 | h1 <;> rcases legendreSym.eq_one_or_neg_one r hh0 with h3 | h3 <;>
    rw [h1, h3] at he ⊢
  · push_cast at he; exact absurd he.symm ZMod.neg_one_ne_one
  · push_cast at he; exact absurd he ZMod.neg_one_ne_one

/-- **`CentralCharFrobenius`, PROVED**: the central character at an arithmetic Frobenius is the
Legendre symbol. -/
theorem centralCharFrobenius_proved (S : Set (HeightOneSpectrum (𝓞 K))) :
    CentralCharFrobenius K S :=
  centralCharFrobenius_of_local maxIdealSqrtUnit_proved S

end EulerReduction

/-! ### The local presentations for the genuine Frobenius -/

section Assemble

open Module
open ZInQ.Contrib.RC53Assist.Calibration (centralChar isLocallyQuadAt_centralChar localTateMatrix
  MovingPrimeData)
open ZInQ.Contrib.OneProof.Ms2Calibration.Disk (IsArithFrobenius UnramifiedQuotientPrint
  ActiveQuotientPrint GoodReductionV card_residue_eq_of_split)
open ZInQ.Manuscript.RC.KummerMaps (localTwist)
open ZInQ.Contrib.OneProof.Ms2Calibration.Blocks (LocalPlaces LocalPresentations)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {hZ : ℤ} {rmov ω : ℕ} {amov chimov : ℤ}

/-- **The Frobenius matrix model for the Tate-module Frobenius at a moving place** (tex 4062–4078):
at a place `v` above `r` of residue cardinality `r`, for an arithmetic Frobenius `σ`, from the
stage model (`frobMatrixModel_of_stage`), the central character value
(`centralChar_frobenius`, `centralCharFrobenius_proved`) and the Tate-model comparison. Kind:
definition (PROVED from the GLUE statement `TateModelIdentification`). -/
def frobMatrixModel_localTate {ℓ : ℕ} [(Ecurve ℓ).IsElliptic]
    (P : LocalPlaces K (Ecurve ℓ) hZ rmov ω)
    (M : MovingPrimeData ℓ hZ rmov amov chimov)
    (hId : TateModelIdentification (Ecurve ℓ) K P.S P.W P.hFull)
    (i : ℕ) (v : ZInQ.Manuscript.RC.SelmerComplex.Places K P.S) (σ : Gloc K v.1)
    (hv : ((rmov : ℕ) : 𝓞 K) ∈ v.1.asIdeal) (hq : Nat.card (𝓞 K ⧸ v.1.asIdeal) = rmov)
    (hσ : IsArithFrobenius σ rmov) :
    FrobMatrixModel P.W i (centralChar i P.s P.hs P.hs0) v σ chimov
      (localTateMatrix (Ecurve ℓ) v σ) := by
  haveI : HasFullTwoTorsion K P.S P.W := ⟨P.hFull⟩
  have hQ := tateComparison_of_identification (Ecurve ℓ) P.hFull hId P.hW
  rw [(Classical.choose_spec hQ) v σ]
  exact FrobMatrixModel.conj (frobMatrixModel_of_stage P.W i (centralChar i P.s P.hs P.hs0) v σ
    chimov (centralChar_frobenius (centralCharFrobenius_proved P.S) M i P.s P.hs P.hs0 v σ hv hq
      hσ)) (Classical.choose hQ)

/-- **`LocalPresentations` for the Tate-module Frobenius `FrZ = localTateMatrix E w_mov φ`** (tex
4029–4034, 4062–4078), from the prints `UnramifiedQuotientPrint` (both moving places) and
`ActiveQuotientPrint` (active places), the local side conditions, arithmetic Frobenius elements
`φ`, `φ'` at the two moving places, the conjugacy of their Tate-module Frobenius matrices
(`hconj`; e.g. `localTate_conj_of_inertia`), and the GLUE statement `TateModelIdentification`.
Kind: definition. -/
def localPresentations_genuine (hK : finrank ℚ K = 2) {ℓ : ℕ} [(Ecurve ℓ).IsElliptic]
    (P : LocalPlaces K (Ecurve ℓ) hZ rmov ω) (M : MovingPrimeData ℓ hZ rmov amov chimov)
    (φ : Gloc K P.wmov.1) (φ' : Gloc K P.wmov'.1)
    (hU : ∀ i : ℕ, UnramifiedQuotientPrint P.W i (centralChar i P.s P.hs P.hs0) P.wmov P.s P.hs
      P.hs0 (P.hFull i) (isLocallyQuadAt_centralChar i P.s P.hs P.hs0 P.wmov.1))
    (hU' : ∀ i : ℕ, UnramifiedQuotientPrint P.W i (centralChar i P.s P.hs P.hs0) P.wmov' P.s P.hs
      P.hs0 (P.hFull i) (isLocallyQuadAt_centralChar i P.s P.hs P.hs0 P.wmov'.1))
    (h2 : (2 : 𝓞 K) ∉ P.wmov.1.asIdeal) (h2' : (2 : 𝓞 K) ∉ P.wmov'.1.asIdeal)
    (hgood : GoodReductionV (localTwist P.W (hZ : K) P.wmov.1))
    (hgood' : GoodReductionV (localTwist P.W (hZ : K) P.wmov'.1))
    (hσ : IsArithFrobenius φ rmov) (hσ' : IsArithFrobenius φ' rmov)
    (hA : ∀ (i : ℕ) (a : Fin (2 * ω)), ActiveQuotientPrint P.W i (centralChar i P.s P.hs P.hs0)
      (P.act a) P.s P.hs P.hs0 (P.hFull i) (isLocallyQuadAt_centralChar i P.s P.hs P.hs0
        (P.act a).1))
    (h2a : ∀ a, (2 : 𝓞 K) ∉ (P.act a).1.asIdeal)
    (hgooda : ∀ a, GoodReductionV (P.W.baseChange ((P.act a).1.adicCompletion K)))
    (hE2 : Nat.card (AddSubgroup.torsionBy P.W.toAffine.Point (2 : ℤ)) = 4)
    (hval : ∀ a, ∃ hO : 𝓞 K, algebraMap (𝓞 K) K hO = (hZ : K) ∧ hO ∈ (P.act a).1.asIdeal ∧
      hO ∉ (P.act a).1.asIdeal ^ 2)
    (hId : TateModelIdentification (Ecurve ℓ) K P.S P.W P.hFull)
    (hconj : ∃ R : (Matrix (Fin 2) (Fin 2) ℤ_[2])ˣ,
      localTateMatrix (Ecurve ℓ) P.wmov φ = (R : Matrix (Fin 2) (Fin 2) ℤ_[2]) *
        localTateMatrix (Ecurve ℓ) P.wmov' φ' *
          ((R⁻¹ : (Matrix (Fin 2) (Fin 2) ℤ_[2])ˣ) : Matrix (Fin 2) (Fin 2) ℤ_[2])) :
    LocalPresentations P chimov (localTateMatrix (Ecurve ℓ) P.wmov φ) :=
  have hq : Nat.card (𝓞 K ⧸ P.wmov.1.asIdeal) = rmov :=
    card_residue_eq_of_split hK M.hprime P.hwmov P.hwmov' (fun e => P.hwne (Subtype.ext e))
  have hq' : Nat.card (𝓞 K ⧸ P.wmov'.1.asIdeal) = rmov :=
    card_residue_eq_of_split hK M.hprime P.hwmov' P.hwmov (fun e => P.hwne (Subtype.ext e).symm)
  ZInQ.Contrib.OneProof.Ms2Calibration.localPresentations_of_prints hK P M.hprime chimov
    (localTateMatrix (Ecurve ℓ) P.wmov φ) φ φ' hU hU' h2 h2' hgood hgood' hσ hσ'
    (fun i => frobMatrixModel_localTate P M hId i P.wmov φ P.hwmov hq hσ)
    (fun i => by
      rw [Classical.choose_spec hconj]
      exact FrobMatrixModel.conj
        (frobMatrixModel_localTate P M hId i P.wmov' φ' P.hwmov' hq' hσ')
        (Classical.choose hconj))
    hA h2a hgooda hE2 hval

/-- **`LocalPresentations` for the Tate-module Frobenius, with the second-place conjugacy from the
inertia print** `TateInertiaTrivialPrint` (PRINT, UNREAD; Silverman AEC VII.7.1) through
`secondPlaceFrobeniusConj_of_inertia`, for Frobenius lifts `φ`, `φ'` (`urRes = frobElt`) which
are also arithmetic Frobenius elements. Kind: definition. -/
def localPresentations_genuine_of_inertia (hK : finrank ℚ K = 2) {ℓ : ℕ} [(Ecurve ℓ).IsElliptic]
    (P : LocalPlaces K (Ecurve ℓ) hZ rmov ω) (M : MovingPrimeData ℓ hZ rmov amov chimov)
    (φ : Gloc K P.wmov.1) (φ' : Gloc K P.wmov'.1)
    (hφ : urRes K P.wmov.1 φ = ZInQ.Contrib.CloudB3RC53.UnramifiedComplex.frobElt
      (ZInQ.Contrib.CloudB3RC53.UnramifiedComplex.eUr K P.wmov.1))
    (hφ' : urRes K P.wmov'.1 φ' = ZInQ.Contrib.CloudB3RC53.UnramifiedComplex.frobElt
      (ZInQ.Contrib.CloudB3RC53.UnramifiedComplex.eUr K P.wmov'.1))
    (hU : ∀ i : ℕ, UnramifiedQuotientPrint P.W i (centralChar i P.s P.hs P.hs0) P.wmov P.s P.hs
      P.hs0 (P.hFull i) (isLocallyQuadAt_centralChar i P.s P.hs P.hs0 P.wmov.1))
    (hU' : ∀ i : ℕ, UnramifiedQuotientPrint P.W i (centralChar i P.s P.hs P.hs0) P.wmov' P.s P.hs
      P.hs0 (P.hFull i) (isLocallyQuadAt_centralChar i P.s P.hs P.hs0 P.wmov'.1))
    (h2 : (2 : 𝓞 K) ∉ P.wmov.1.asIdeal) (h2' : (2 : 𝓞 K) ∉ P.wmov'.1.asIdeal)
    (hgood : GoodReductionV (localTwist P.W (hZ : K) P.wmov.1))
    (hgood' : GoodReductionV (localTwist P.W (hZ : K) P.wmov'.1))
    (hσ : IsArithFrobenius φ rmov) (hσ' : IsArithFrobenius φ' rmov)
    (hA : ∀ (i : ℕ) (a : Fin (2 * ω)), ActiveQuotientPrint P.W i (centralChar i P.s P.hs P.hs0)
      (P.act a) P.s P.hs P.hs0 (P.hFull i) (isLocallyQuadAt_centralChar i P.s P.hs P.hs0
        (P.act a).1))
    (h2a : ∀ a, (2 : 𝓞 K) ∉ (P.act a).1.asIdeal)
    (hgooda : ∀ a, GoodReductionV (P.W.baseChange ((P.act a).1.adicCompletion K)))
    (hE2 : Nat.card (AddSubgroup.torsionBy P.W.toAffine.Point (2 : ℤ)) = 4)
    (hval : ∀ a, ∃ hO : 𝓞 K, algebraMap (𝓞 K) K hO = (hZ : K) ∧ hO ∈ (P.act a).1.asIdeal ∧
      hO ∉ (P.act a).1.asIdeal ^ 2)
    (hId : TateModelIdentification (Ecurve ℓ) K P.S P.W P.hFull)
    (hI : ZInQ.Contrib.OneProof.Ms2Calibration.Blocks.TateInertiaTrivialPrint) :
    LocalPresentations P chimov (localTateMatrix (Ecurve ℓ) P.wmov φ) :=
  have hq : Nat.card (𝓞 K ⧸ P.wmov.1.asIdeal) = rmov :=
    card_residue_eq_of_split hK M.hprime P.hwmov P.hwmov' (fun e => P.hwne (Subtype.ext e))
  have hq' : Nat.card (𝓞 K ⧸ P.wmov'.1.asIdeal) = rmov :=
    card_residue_eq_of_split hK M.hprime P.hwmov' P.hwmov (fun e => P.hwne (Subtype.ext e).symm)
  have hΔ : ¬ (rmov : ℤ) ∣ (ZInQ.Contrib.CloudB3RC53.Calibration.E0Z ℓ 1).Δ := by
    rw [ZInQ.Contrib.OneProof.Ms2Calibration.Blocks.discriminant_E0Z]
    intro hd
    have hp : Prime (rmov : ℤ) := Nat.prime_iff_prime_int.mp M.hprime
    apply M.hgood
    rcases hp.dvd_or_dvd hd with h1 | h1
    · have h6 : (rmov : ℤ) ∣ 6 := hp.dvd_of_dvd_pow (n := 8) (h1.trans (by norm_num))
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_right h6 _) _
    · exact Dvd.dvd.mul_left (hp.dvd_of_dvd_pow h1) _
  localPresentations_genuine hK P M φ φ' hU hU' h2 h2' hgood hgood' hσ hσ' hA h2a hgooda hE2 hval
    hId (ZInQ.Contrib.OneProof.Ms2Calibration.Blocks.secondPlaceFrobeniusConj_of_inertia hI ℓ
      K P.S rmov M.hprime hΔ P.wmov P.wmov' φ φ' P.hwmov P.hwmov' hq hq' hφ hφ')

end Assemble


end ZInQ.Contrib.OneProof.Ms3Calibration
