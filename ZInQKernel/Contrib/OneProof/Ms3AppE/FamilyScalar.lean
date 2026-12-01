import ZInQKernel.Contrib.OneProof.Ms2AppE.Assembly32
import ZInQKernel.Contrib.OneProof.Ms3AppE.FramedCoord
import ZInQKernel.Contrib.OneProof.Ms3AppE.CentralInvariance
import ZInQKernel.Contrib.OneProof.Ms3AppE.Inversion

/-!
# The family scalar `u^{ev}` of (E.4), constructed from framed `Λ`-models

Manuscript App. E, Proposition `ex:app-even-scalar` (tex 7367–7385) and its proof (tex 7386–7611),
with the central specialization (tex 7537–7543, 7653–7658, 7776–7779).

## The construction

For one admissible family and one character `x` of `G = 𝔽₂^b`, a **framed `Λ`-model**
(`FramedLambdaModel`) is a finite free complex `Λ^σ → Λ^{(2 ⊕ σ) ⊕ ρ} → Λ^ρ` (`Λ = ℤ₂[[t]]`) with
two degree-one cocycles `a, b`: the `χ_x`-component of the `Λ[G]`-perfect positive complex
(tex 7369–7428) and the frame of (E.4) (tex 7511–7526: `a` the connecting class of the real
invariant generator, `b` the positive lift of `2^{c_E+1} F_E Z_F`). Its **coordinate**
(`FramedLambdaModel.coord`) is the coordinate of `a ∧ b` on the inverse determinant line, computed
over `ℚ₂((t))` by `framedCoord` (`FramedCoord.lean`). The family scalar is

`u^{ev} := ofComponents (x ↦ coord(F_x))`, i.e. `u_g = 2^{−b} Σ_x x(g) coord(F_x)`

(`familyScalar`; the character idempotents lie in `A[G]` since `|G|` is a power of two,
tex 7593–7597), with the scalar normalization `u' = 2^{c_E} u^{ev}` of `FamilyDeterminantScalar`
(the frame `b` lifts `2^{c_E+1} F_E Z_F`, whose central value is `2 · zRet`).

## What is proved here

* `CentralFrame.coord_eq` / `central_familyScalar` — **derived central specialization**
  (tex 7539–7541): if the central reduction of `F_x` is a Smith model `M` of `C_h⁺` and the frame
  reduces to `(a t, w)` with `t` a generator and `w` a lift of `2 · zRet`, then `coord(F_x)` is a
  power series, its central value is the framed coordinate of `M`, its valuation is
  `vuCentral M (a t) w`, and it vanishes exactly when `zRet` is torsion;
* `familyDeterminantScalar_of_models` — **`FamilyDeterminantScalar` from `FamilyScalarModels`**:
  the scalar is `familyScalar`, the zero clause and the valuation clause are proved for every
  model, generator and lift (`vuCentral_indep`).

## The isolated statement

`FamilyScalarModels` asserts, with one `C` fixed before the family, framed `Λ`-models at every
character, each a model of the constituent positive complex at every level and precision
(`ModelPinned`, the tree's `ModelAt` for `primTower`), whose scalar satisfies (E.5)
(`2^C u_g ∈ Λ`), and whose central reduction at every corank-zero constituent is a Smith model of
`C_h⁺` with the frame reducing to the genuine `(a t, w)` (`CentralFrame`). (E.5) enters as a
statement about the constructed scalar: it is not derived here from (E.3) and (E.4a). See its
docstring for the tex lines and what deriving it requires.

Kinds: definitions, PROVED theorems, and one isolated statement (`FamilyScalarModels`).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3AppE

open ZInQ.Manuscript.Ms2AppE
open CategoryTheory NumberField IsDedekindDomain WeierstrassCurve Matrix
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.AppEK1
  ZInQ.Manuscript.RC.LambdaCoef ZInQ.Manuscript.RC.Even
  ZInQ.Manuscript.AppEK1 ZInQ.Manuscript.MsAppELengths

/-- `Λ → ℚ₂[[t]]`. -/
abbrev lamToQ : PowerSeries ℤ_[2] →+* PowerSeries ℚ_[2] := PowerSeries.map PadicInt.Coe.ringHom

/-- `ℚ₂[[t]] → ℚ₂((t))`. -/
abbrev qToK : PowerSeries ℚ_[2] →+* LaurentSeries ℚ_[2] := HahnSeries.ofPowerSeries ℤ ℚ_[2]

/-- `Λ → ℚ₂((t))`. -/
abbrev lamToK : PowerSeries ℤ_[2] →+* LaurentSeries ℚ_[2] := qToK.comp lamToQ

/-- **A framed finite free `Λ`-model** in degrees `0, 1, 2` with frame `a, b`. -/
structure FramedLambdaModel (σ ρ : Type) [Fintype σ] [Fintype ρ] where
  D₀ : Matrix (Deg1 σ ρ) σ (PowerSeries ℤ_[2])
  D₁ : Matrix ρ (Deg1 σ ρ) (PowerSeries ℤ_[2])
  hD : D₁ * D₀ = 0
  a : Deg1 σ ρ → PowerSeries ℤ_[2]
  b : Deg1 σ ρ → PowerSeries ℤ_[2]
  ha : D₁ *ᵥ a = 0
  hb : D₁ *ᵥ b = 0

namespace FramedLambdaModel

variable {σ ρ : Type} [Fintype σ] [Fintype ρ] [DecidableEq σ] [DecidableEq ρ]

/-- **The coordinate of `a ∧ b`** on the inverse determinant line of the model, over `ℚ₂((t))`. -/
def coord (F : FramedLambdaModel σ ρ) : LaurentSeries ℚ_[2] :=
  framedCoord (F.D₀.map lamToK) (F.D₁.map lamToK) (lamToK ∘ F.a) (lamToK ∘ F.b)

end FramedLambdaModel

theorem cc_lamToQ (p : PowerSeries ℤ_[2]) :
    PowerSeries.constantCoeff (lamToQ p) = ((PowerSeries.constantCoeff p : ℤ_[2]) : ℚ_[2]) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rfl

/-- The power-series part of a Laurent series (the coefficients of index `≥ 0`). -/
def psPart (L : LaurentSeries ℚ_[2]) : PowerSeries ℚ_[2] :=
  PowerSeries.mk fun n => L.coeff (n : ℤ)

theorem psPart_ofPowerSeries (p : PowerSeries ℚ_[2]) : psPart (qToK p) = p := by
  ext n
  simp [psPart, HahnSeries.ofPowerSeries_apply_coeff]

/-- The degree-one cocycle `(ℤ₂^σ ⊕ ℤ₂²)` of a central vector of the Smith model. -/
def cocOf {σ ρ : Type} (v : Deg1 σ ρ → ℤ_[2]) : Coc1 σ :=
  (fun s => v (Sum.inl (Sum.inr s)), fun i => v (Sum.inl (Sum.inl i)))

/-! ### The central frame -/

section Central

variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {N : ℕ} {fam : BinaryFamily N} {hN : N ≠ 0}
  {x : Fin fam.b → ZMod 2} {σ ρ : Type} [Fintype σ] [Fintype ρ] [DecidableEq σ] [DecidableEq ρ]

variable (E fam hN x) in
/-- **The derived central specialization of a framed `Λ`-model** (tex 7537–7543, 7653–7658): the
reduction `t ↦ 0` of the model is a Smith model `M` of the central positive complex `C_h⁺`
(degree-zero matrix `diag e`, degree-one matrix `diag d` onto degree two), and the reduction of
the frame represents `(a t, w)`: `t` a nonzero generator of the real invariant lattice
`H⁰(ℝ, T)` and `w` a lift of `2 · zRet` along the positive cone. -/
structure CentralFrame (hM : MilneADTI415All (familyPlaces fam))
    [Finite (H0Dloc E fam hN x placeTwo)] (D : FEData E N) (P : KatoRetainedPrint E N)
    (F : FramedLambdaModel σ ρ) where
  M : CentralPosModel E fam hN x σ ρ
  hD₀ : F.D₀.map PowerSeries.constantCoeff = smithMat₀ M.e
  hD₁ : F.D₁.map PowerSeries.constantCoeff = smithMat₁ M.d
  t : HReal E fam hN x 0
  ht : Submodule.span ℤ_[2] {t} = ⊤
  ht0 : t ≠ 0
  w : PosH E fam hN x 1
  hw : (posConeOne E fam hN x hM).b w =
    2 • zRet E fam hN x D P (one_le_eRet N) (factorization_le_eRet N)
  hca : cls M.e (cocOf (PowerSeries.constantCoeff ∘ F.a)) =
    M.iso1.symm ((posConeOne E fam hN x hM).a t)
  hcb : cls M.e (cocOf (PowerSeries.constantCoeff ∘ F.b)) = M.iso1.symm w

variable {hM : MilneADTI415All (familyPlaces fam)} [Finite (H0Dloc E fam hN x placeTwo)]
  {D : FEData E N} {P : KatoRetainedPrint E N} {F : FramedLambdaModel σ ρ}

omit [E.IsElliptic] [DecidableEq σ] [DecidableEq ρ] [Finite (H0Dloc E fam hN x placeTwo)] in
/-- The free part of the reduced frame is `piM` of its class. -/
theorem cocOf_snd_eq (M : CentralPosModel E fam hN x σ ρ) {v : Deg1 σ ρ → ℤ_[2]}
    {p : PosH E fam hN x 1} (h : cls M.e (cocOf v) = M.iso1.symm p) :
    (fun i => v (Sum.inl (Sum.inl i))) = piM M p := by
  have := congrArg Prod.snd h
  rw [snd_cls] at this
  exact this

/-- **Derived central specialization** (tex 7539–7541, 7776–7777). The coordinate of a framed
`Λ`-model with a central frame is a power series whose central value is
`det(π(a t), π w) · ∏ e / ∏ d`. PROVED. -/
theorem CentralFrame.coord_eq (C : CentralFrame E fam hN x hM D P F) :
    ∃ u : PowerSeries ℚ_[2], F.coord = qToK u ∧
      PowerSeries.constantCoeff u =
        (((det2 (piM C.M ((posConeOne E fam hN x hM).a C.t)) (piM C.M C.w) * ∏ s, C.M.e s :
          ℤ_[2]) : ℚ_[2]) * ((∏ i, C.M.d i : ℤ_[2]) : ℚ_[2])⁻¹) := by
  -- the model over `ℚ₂[[t]]`
  set D₀' := F.D₀.map lamToQ
  set D₁' := F.D₁.map lamToQ
  have hD' : D₁' * D₀' = 0 := by
    rw [← Matrix.map_mul, F.hD, Matrix.map_zero _ (map_zero _)]
  have hv : ∀ v : Deg1 σ ρ → PowerSeries ℤ_[2], F.D₁ *ᵥ v = 0 → D₁' *ᵥ (lamToQ ∘ v) = 0 := by
    intro v hv
    funext i
    rw [Pi.zero_apply, ← RingHom.map_mulVec, hv]
    simp
  have hc : ∀ (A : Matrix ρ (Deg1 σ ρ) (PowerSeries ℤ_[2])),
      (A.map lamToQ).map PowerSeries.constantCoeff =
        (A.map PowerSeries.constantCoeff).map PadicInt.Coe.ringHom := by
    intro A; ext i j; simp only [Matrix.map_apply]; exact cc_lamToQ _
  have hc₀ : ∀ (A : Matrix (Deg1 σ ρ) σ (PowerSeries ℤ_[2])),
      (A.map lamToQ).map PowerSeries.constantCoeff =
        (A.map PowerSeries.constantCoeff).map PadicInt.Coe.ringHom := by
    intro A; ext i j; simp only [Matrix.map_apply]; exact cc_lamToQ _
  have hD₁0 : D₁'.map PowerSeries.constantCoeff = smithMat₁ (fun i => (C.M.d i : ℚ_[2])) := by
    rw [hc, C.hD₁]; ext r j; rcases j with j | j <;> simp [smithMat₁]; split_ifs <;> simp
  have hD₀0 : D₀'.map PowerSeries.constantCoeff = smithMat₀ (fun s => (C.M.e s : ℚ_[2])) := by
    rw [hc₀, C.hD₀]; ext i s; rcases i with (i | i) | i <;> simp [smithMat₀]; split_ifs <;> simp
  have hdne : ∀ i, (C.M.d i : ℚ_[2]) ≠ 0 := fun i => PadicInt.coe_ne_zero.2 (C.M.hd i)
  -- a right inverse of the central degree-one matrix
  obtain ⟨S₀, hS₀⟩ : ∃ S₀ : Matrix (Deg1 σ ρ) ρ ℚ_[2],
      D₁'.map PowerSeries.constantCoeff * S₀ = 1 := by
    rw [hD₁0]
    refine ⟨Matrix.of fun j r => Sum.elim (fun _ => 0)
      (fun r' => if r' = r then ((C.M.d r : ℚ_[2]))⁻¹ else 0) j, ?_⟩
    ext r r'
    by_cases h : r = r'
    · subst h; simp [Matrix.mul_apply, smithMat₁, Fintype.sum_sum_type, hdne r]
    · simp [Matrix.mul_apply, smithMat₁, Fintype.sum_sum_type, h]
      intro h'; exact absurd h'.symm h
  obtain ⟨u, hu, hu0⟩ := framedCoord_powerSeries qToK D₀' D₁' (lamToQ ∘ F.a) (lamToQ ∘ F.b) hD'
    (hv _ F.ha) (hv _ F.hb) ⟨S₀, hS₀⟩
  refine ⟨u, ?_, ?_⟩
  · rw [FramedLambdaModel.coord, ← hu]
    simp only [D₀', D₁', Matrix.map_map, lamToK, RingHom.coe_comp]
    rfl
  · rw [hu0, hD₀0, hD₁0]
    have hca := cocOf_snd_eq C.M C.hca
    have hcb := cocOf_snd_eq C.M C.hcb
    have hsa : ∀ r, PowerSeries.constantCoeff (F.a (Sum.inr r)) = 0 := by
      intro r
      have h1 : smithMat₁ C.M.d *ᵥ (PowerSeries.constantCoeff ∘ F.a) = 0 := by
        rw [← C.hD₁]; funext i; rw [Pi.zero_apply, ← RingHom.map_mulVec, F.ha]; simp
      exact smith_cocycle C.M.hd h1 r
    have h1a : smithMat₁ (fun i => (C.M.d i : ℚ_[2])) *ᵥ
        (PowerSeries.constantCoeff ∘ (lamToQ ∘ F.a)) = 0 := by
      rw [← hD₁0]; funext i; rw [Pi.zero_apply, ← RingHom.map_mulVec, hv _ F.ha]; simp
    have h1b : smithMat₁ (fun i => (C.M.d i : ℚ_[2])) *ᵥ
        (PowerSeries.constantCoeff ∘ (lamToQ ∘ F.b)) = 0 := by
      rw [← hD₁0]; funext i; rw [Pi.zero_apply, ← RingHom.map_mulVec, hv _ F.hb]; simp
    rw [framedCoord_smith _ _ hdne _ _ h1a h1b]
    have ea : ∀ i, PowerSeries.constantCoeff ((lamToQ ∘ F.a) (Sum.inl (Sum.inl i))) =
        (piM C.M ((posConeOne E fam hN x hM).a C.t) i : ℚ_[2]) := by
      intro i
      rw [← congrFun hca i]
      exact cc_lamToQ _
    have eb : ∀ i, PowerSeries.constantCoeff ((lamToQ ∘ F.b) (Sum.inl (Sum.inl i))) =
        (piM C.M C.w i : ℚ_[2]) := by
      intro i
      rw [← congrFun hcb i]
      exact cc_lamToQ _
    simp only [Function.comp_apply] at ea eb
    have pe : ((∏ s, C.M.e s : ℤ_[2]) : ℚ_[2]) = ∏ s, (C.M.e s : ℚ_[2]) :=
      map_prod PadicInt.Coe.ringHom _ _
    have pd : ((∏ i, C.M.d i : ℤ_[2]) : ℚ_[2]) = ∏ i, (C.M.d i : ℚ_[2]) :=
      map_prod PadicInt.Coe.ringHom _ _
    simp only [Function.comp_apply, ea, eb, det2]
    rw [PadicInt.coe_mul, pe, pd]
    push_cast
    ring

/-- **The central value of a framed model with a central frame**: its valuation is
`vuCentral M (a t) w`, and it vanishes exactly when `zRet` is torsion. PROVED. -/
theorem CentralFrame.central_spec (C : CentralFrame E fam hN x hM D P F) :
    ∃ u : PowerSeries ℚ_[2], F.coord = qToK u ∧
      (central u = 0 ↔ zRet E fam hN x D P (one_le_eRet N) (factorization_le_eRet N) ∈
        Submodule.torsion ℤ (HGlob E fam hN x 1)) ∧
      (central u).valuation = vuCentral C.M ((posConeOne E fam hN x hM).a C.t) C.w := by
  obtain ⟨u, hu, hu0⟩ := C.coord_eq
  refine ⟨u, hu, ?_, ?_⟩
  · have hcen : central u = PowerSeries.constantCoeff u := by
      simp [central, PowerSeries.coeff_zero_eq_constantCoeff]
    rw [hcen, hu0, ← det2_eq_zero_iff (posConeOne E fam hN x hM) C.M C.ht C.ht0 C.hw]
    have hE : (∏ s, C.M.e s) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ => C.M.he s
    have hDd : ((∏ i, C.M.d i : ℤ_[2]) : ℚ_[2])⁻¹ ≠ 0 :=
      inv_ne_zero (PadicInt.coe_ne_zero.2 (Finset.prod_ne_zero_iff.mpr fun i _ => C.M.hd i))
    rw [mul_eq_zero, or_iff_left hDd, PadicInt.coe_eq_zero, mul_eq_zero, or_iff_left hE]
  · have hcen : central u = PowerSeries.constantCoeff u := by
      simp [central, PowerSeries.coeff_zero_eq_constantCoeff]
    rw [hcen, hu0, vuCentral_eq_det]

end Central

/-! ### The model is the constituent positive complex at every level and precision -/

section Pin

attribute [local instance] towerModule

/-- The Galois action on the coefficient modules of a tower commutes with the group-ring action
(the field `gam_smul` of the tower). PROVED. -/
theorem towerSMulComm {G : Type} [Group G] [TopologicalSpace G] (T : IwTower G) (k i : ℕ) :
    SMulCommClass G (GRing k i) (T.M k i) :=
  ⟨fun σ r m => (T.gam_smul k i r σ m).symm⟩

variable (E : WeierstrassCurve ℚ) {N : ℕ} (fam : BinaryFamily N) (hN : N ≠ 0)
  (x : Fin fam.b → ZMod 2)

/-- **The framed `Λ`-model is a model of the constituent positive complex** (tex 7369–7372,
7386–7428): its matrices, as the degree `0 → 1 → 2` part of a bounded complex of finite free
`Λ`-modules in degrees `[0, 3]` with nothing in degree three, reduce at every level `k` and
precision `i` to a finite free model of `C⁺(M_{k,i})` for the constituent tower `primTower`
(the tree's condition `ModelAt` of `PosLambdaPerfect`), up to an ordering of the bases. -/
def ModelPinned {m n : ℕ} (F : FramedLambdaModel (Fin m) (Fin n)) : Prop :=
  ∃ (r : ℤ → ℕ) (D : ∀ a b : ℤ, a + 1 = b → Matrix (Fin (r b)) (Fin (r a)) (PowerSeries ℤ_[2])),
    (∀ a, a < 0 ∨ 3 < a → r a = 0) ∧ r 3 = 0 ∧
    (∀ k i, ZInQ.Contrib.MsAppEPerfect.ModelAt (T := primTower E fam hN x)
      (fun k i => towerSMulComm _ k i) r D k i) ∧
    ∃ (e₀ : Fin (r 0) ≃ Fin m) (e₁ : Fin (r 1) ≃ Deg1 (Fin m) (Fin n)) (e₂ : Fin (r 2) ≃ Fin n),
      D 0 1 rfl = F.D₀.submatrix e₁ e₀ ∧ D 1 2 rfl = F.D₁.submatrix e₂ e₁

end Pin

/-! ### The family scalar and the reduction -/

/-- **The family scalar** `u' = 2^{c_E} u^{ev}` (E.4): group-basis coefficients from the
coordinates of the framed models at the characters. -/
def familyScalar {b : ℕ} (m n : (Fin b → ZMod 2) → ℕ)
    (F : ∀ x, FramedLambdaModel (Fin (m x)) (Fin (n x))) :
    (Fin b → ZMod 2) → PowerSeries ℚ_[2] :=
  ofComponents fun x => psPart (F x).coord

theorem charEval_familyScalar {b : ℕ} (m n : (Fin b → ZMod 2) → ℕ)
    (F : ∀ x, FramedLambdaModel (Fin (m x)) (Fin (n x))) (x : Fin b → ZMod 2) :
    charEval (familyScalar m n F) x = psPart (F x).coord :=
  charEval_ofComponents _ x

/-- **The isolated statement: the framed constituent models, (E.5), and the central frame**
(Proposition `ex:app-even-scalar`, tex 7367–7385; proof tex 7386–7611; central form tex 7537–7543,
7653–7658, 7776–7779). With `C` fixed before the family: for every admissible family, framed
`Λ`-models `F_x` at the characters `x` such that
* `ModelPinned`: each `F_x` is a finite free model of the constituent positive complex at every
  level and precision (tex 7369–7372, 7386–7428);
* (E.5): the scalar `familyScalar` (`u_g = 2^{−b} Σ_x x(g) coord(F_x)`) has `2^C u_g ∈ Λ`
  (tex 7545–7611);
* at every corank-zero constituent, the reduction `t ↦ 0` of `F_x` is a Smith model of `C_h⁺` and
  its frame reduces to the genuine `(a t, w)` (`CentralFrame`; tex 7511–7543).

What is not derived here, and why. (1) The frame: the tree has the central classes `a t` and
`2 · zRet`, but no family real generator and no family positive lift of `Z_F` on the constituent
tower, so the frame is pinned only at the centre. (2) (E.5) is the manuscript's conclusion from
(E.3) and (E.4a): (E.4a) needs (K2) at every height-one prime of `Λ` (tex 7545–7590); the uniform
exponent needs the `Λ[G]`-model (`famTower_lambdaGPerfect`) with (E.3), `C⁺ ⊗ 𝒪[G] ≃ 𝒪[G]²[−1]`
(tex 7429–7518), whose integral frame has integral wedge over `𝒪[G]`, and the character
evaluation from the family tower to the constituent towers; neither (E.3) nor that evaluation is
in the tree. (3) The Smith normalization at the centre is the elementary divisor theorem over
`ℤ₂` for the reduction of the model, which is torsion free in degree one since the model has
nothing in degree zero when `H⁰` of the residual positive complex vanishes (tex 7473–7478). -/
def FamilyScalarModels (E : WeierstrassCurve ℚ) [E.IsElliptic] (N : ℕ) (hN : N ≠ 0)
    (D : FEData E N) (P : KatoRetainedPrint E N)
    (hM : ∀ fam : BinaryFamily N, MilneADTI415All (familyPlaces fam))
    (hfin2 : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2),
      Finite (H0Dloc E fam hN x placeTwo)) : Prop :=
  ∃ C : ℕ, ∀ fam : BinaryFamily N, ∃ (m n : (Fin fam.b → ZMod 2) → ℕ)
    (F : ∀ x, FramedLambdaModel (Fin (m x)) (Fin (n x))),
    (∀ x, ModelPinned E fam hN x (F x)) ∧
    (∀ g, InLam ((2 : ℚ_[2]) ^ C • familyScalar m n F g)) ∧
    ∀ x : Fin fam.b → ZMod 2, CorankZero E (fam.h x) →
      Nonempty (@CentralFrame E _ N fam hN x _ _ _ _ _ _ (hM fam) (hfin2 fam x) D P (F x))

/-- **`FamilyDeterminantScalar` from the framed models** (Proposition `ex:app-even-scalar` with its
central specialization). The scalar is the constructed `familyScalar`; (E.5) is the model
statement; the zero clause and the valuation clause, for every Smith model `M`, generator `t` and
lift `w`, are PROVED from the central frame (`CentralFrame.central_spec`, `vuCentral_indep`). -/
theorem familyDeterminantScalar_of_models (E : WeierstrassCurve ℚ) [E.IsElliptic] (N : ℕ)
    (hN : N ≠ 0) (D : FEData E N) (P : KatoRetainedPrint E N)
    (hM : ∀ fam : BinaryFamily N, MilneADTI415All (familyPlaces fam))
    (hfin2 : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2),
      Finite (H0Dloc E fam hN x placeTwo))
    (h : FamilyScalarModels E N hN D P hM hfin2) :
    FamilyDeterminantScalar E N hN D P hM hfin2 := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun fam => ?_⟩
  obtain ⟨m, n, F, -, hint, hcen⟩ := hC fam
  refine ⟨familyScalar m n F, hint, fun x hcz => ?_⟩
  obtain ⟨CF⟩ := hcen x hcz
  have := hfin2 fam x
  obtain ⟨u, hu, hzero, hval⟩ := CF.central_spec
  have hux : charEval (familyScalar m n F) x = u := by
    rw [charEval_familyScalar, hu, psPart_ofPowerSeries]
  refine ⟨by rw [hux]; exact hzero, ?_⟩
  intro σ ρ _ _ _ _ M' t' w' ht' hw'
  rw [CentralScalarIsDeterminant, hux, hval]
  exact vuCentral_indep (posConeOne E fam hN x (hM fam)) CF.M M' CF.ht ht' CF.hw hw'

end ZInQ.Contrib.OneProof.Ms3AppE
