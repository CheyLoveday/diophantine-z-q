import ZInQKernel.Contrib.OneProof.Ms7Mx.LimFun.Basic
import ZInQKernel.Contrib.OneProof.Ms7Mx.LimFun.UprimReg
import ZInQKernel.Contrib.OneProof.Ms7Mx.LimFun.UprimTransfer

/-!
# The class-level start datum `ClassStart`

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-paired-functional` (tex 3705–3722,
3750–3774, 3837–3872) and the coordinate of `[z] ⊗ [λ]` (tex 2758–2759, 3877–3892, 4153).

The start functional of the text is not one `Λ`-valued cochain. It is the limit functional over the
generic point, integral over `𝒪` with `a = 0` (tex 3864–3866), together with separate integral
representatives at the height-one primes `𝔭 ≠ (2)`, all with the same generic value
(tex 3715–3718, 3750–3756, 3759–3769). A `ClassStart` on an integral limit model `X` over `Λ`
carries exactly that: the retained class `z` (a cycle over `Λ`), the limit functional `lam` over
`KHat = Frac 𝒪`, `a = 0`, and the representatives (`hrep`).

The coordinate is read from any closed representative over `Frac Λ` with the same generic value
(`uprim`). It does not depend on the representative (`kmCoord_generic_eq`): two such
representatives differ by a `KHat`-coboundary between `Frac Λ`-vectors, hence by a
`Frac Λ`-coboundary (`vecMul_descent`), and the coordinate depends on the functional only modulo
coboundaries.

* `vecMul_descent` (PROVED): a solution over an extension field descends;
* `IsRepAt`, `IsGenericRep` (definitions); **`ClassStart X`** (data);
* **`ClassStart.uprim`** (definition) and **`ClassStart.uprim_eq`**, **`uprim_eq_rep`** (PROVED):
  every representative, generic or at a height-one prime, gives `uprim`;
* `ClassStart.regularAt_of_fiberDim` (PROVED): regularity at `𝔭` from the start stage at `𝔭`;
* **`ClassStart.ofLambda`** (definition), **`uprim_ofLambda`** (PROVED): the old case of one
  closed `Λ`-valued functional, with the old coordinate.

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView

open Matrix
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Contrib.CloudB3RC53.Torsion (FourCx kmCoord)
open ZInQ.Contrib.CloudB3RC53.UniformSwitch (TwoTermStage toFracAt)
open ZInQ.Contrib.OneProof.MsProp96 (fcMap fcMap_hz fcMap_hlam kmCoord_congr' RegularAt)
open ZInQ.Manuscript.RC.Wiring (resAt)
open ZInQ.Contrib.OneProof.Ms7Mx.LimFun
open scoped ZInQ.Contrib.OneProof.Ms7Mx.LimFun

/-! ### Descent of a linear system along a field extension -/

/-- **A solution over an extension field descends** (row space of a matrix over `K`, read in
`L`): if `v = ν ᵥ* M` over `L` with `v` and `M` over `K`, then `v = μ ᵥ* M` over `K` (apply a
`K`-linear left inverse of `K → L`). PROVED. -/
theorem vecMul_descent {K L : Type} [Field K] [Field L] [Algebra K L] {ι2 ι3 : Type}
    [Fintype ι3] (M : Matrix ι3 ι2 K) (v : ι2 → K) (ν : ι3 → L)
    (h : (algebraMap K L ∘ v) = ν ᵥ* M.map (algebraMap K L)) :
    ∃ μ : ι3 → K, v = μ ᵥ* M := by
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap K L)
    (LinearMap.ker_eq_bot.mpr (algebraMap K L).injective)
  refine ⟨fun i => π (ν i), funext fun j => ?_⟩
  have hj := congrFun h j
  simp only [Function.comp_apply, vecMul, dotProduct, Matrix.map_apply] at hj ⊢
  have e : v j = π (algebraMap K L (v j)) := by
    have := LinearMap.congr_fun hπ (v j)
    simpa using this.symm
  rw [e, hj, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

/-! ### The datum -/

section ClassStart

variable {ι0 ι1 ι2 ι3 : Type} [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3]
  [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]

/-- **A representative at a prime `𝔭`** of a functional `lam` over `KHat` on the limit model `X`:
a functional over `Λ_𝔭`, closed on the localized model, equal to `lam` over `KHat` up to a
coboundary (tex 3715–3718, 3750–3756). Definition. -/
def IsRepAt (X : FourCx Lambda ι0 ι1 ι2 ι3) (lam : ι2 → KHat) (P : Ideal Lambda) [P.IsPrime]
    (lamP : ι2 → Localization.AtPrime P) : Prop :=
  lamP ᵥ* X.d1.map (algebraMap Lambda (Localization.AtPrime P)) = 0 ∧
    ∃ ν : ι3 → KHat, (fun b => algebraMap (FractionRing Lambda) KHat (toFracAt P (lamP b))) =
      lam + ν ᵥ* X.d2.map (algebraMap Lambda KHat)

/-- **A generic representative** of `lam`: a functional over `Frac Λ`, closed on the generic
model, equal to `lam` over `KHat` up to a coboundary. Definition. -/
def IsGenericRep (X : FourCx Lambda ι0 ι1 ι2 ι3) (lam : ι2 → KHat)
    (v : ι2 → FractionRing Lambda) : Prop :=
  v ᵥ* X.d1.map (algebraMap Lambda (FractionRing Lambda)) = 0 ∧
    ∃ ν : ι3 → KHat, (algebraMap (FractionRing Lambda) KHat ∘ v) =
      lam + ν ᵥ* X.d2.map (algebraMap Lambda KHat)

/-- **The class-level start datum** on the integral limit model `X` (tex 3705–3722, 3837–3872,
3877–3892): the retained class `z`, a cycle over `Λ`; the limit functional over `KHat`, closed and
integral over `𝒪` with `a = 0` (tex 3864–3866); a representative at every height-one prime
`𝔭 ≠ (2)` with the same generic value (tex 3715–3718, 3759–3769; the form of
`SPF.StartPinLim.hrep`). No `Λ`-valued functional is asserted. Definition (data). -/
structure ClassStart (X : FourCx Lambda ι0 ι1 ι2 ι3) : Type where
  /-- the retained class -/
  z : ι1 → Lambda
  /-- it is a cycle -/
  hz : X.d1 *ᵥ z = 0
  /-- the limit functional over `KHat`, closed and integral after `2^a` -/
  lam : LimClosedFunctional KHat OAt2 X
  /-- `a = 0` (tex 3864–3866) -/
  ha : lam.a = 0
  /-- the representatives at the height-one primes `𝔭 ≠ (2)` -/
  hrep : ∀ (P : Ideal Lambda) [P.IsPrime], P.height = 1 → P ≠ Ideal.span {(2 : Lambda)} →
    ∃ lamP : ι2 → Localization.AtPrime P, IsRepAt X lam.lam P lamP

namespace ClassStart

variable {X : FourCx Lambda ι0 ι1 ι2 ι3} (S : ClassStart X)
  (σ : (ι0 ⊕ Unit) ⊕ ι2 ≃ ι1 ⊕ ι3 ⊕ Unit)

/-- The algebra map `Λ → Frac Λ`. -/
local notation "φF" => algebraMap Lambda (FractionRing Lambda)

/-- **The start coordinate** (tex 3886–3888, 4153): the Knudsen–Mumford coordinate of
`[z] ⊗ [λ]` over `Frac Λ`, read from a generic representative of the limit functional (zero if
there is none). Definition. -/
def uprim : FractionRing Lambda := by
  classical
  exact if h : ∃ v, IsGenericRep X S.lam.lam v then
    kmCoord (fcMap X φF) (φF ∘ S.z) h.choose (fcMap_hz X _ S.hz) h.choose_spec.1 σ
  else 0

/-- **Two generic representatives give the same coordinate.** PROVED. -/
theorem kmCoord_generic_eq {v w : ι2 → FractionRing Lambda} (hv : IsGenericRep X S.lam.lam v)
    (hw : IsGenericRep X S.lam.lam w) :
    kmCoord (fcMap X φF) (φF ∘ S.z) v (fcMap_hz X _ S.hz) hv.1 σ =
      kmCoord (fcMap X φF) (φF ∘ S.z) w (fcMap_hz X _ S.hz) hw.1 σ := by
  obtain ⟨νv, hνv⟩ := hv.2
  obtain ⟨νw, hνw⟩ := hw.2
  have hd2 : X.d2.map (algebraMap Lambda KHat) =
      (X.d2.map φF).map (algebraMap (FractionRing Lambda) KHat) := by
    ext i j
    rfl
  have hdiff : (algebraMap (FractionRing Lambda) KHat ∘ (v - w)) =
      (νv - νw) ᵥ* (X.d2.map φF).map (algebraMap (FractionRing Lambda) KHat) := by
    rw [← hd2, sub_vecMul]
    funext b
    have h1 := congrFun hνv b
    have h2 := congrFun hνw b
    simp only [Function.comp_apply, Pi.add_apply] at h1 h2
    rw [Function.comp_apply, Pi.sub_apply, map_sub, h1, h2, Pi.sub_apply]
    abel
  obtain ⟨μ, hμ⟩ := vecMul_descent _ _ _ hdiff
  have hvw : v = w + μ ᵥ* (fcMap X φF).d2 := by
    show v = w + μ ᵥ* X.d2.map φF
    rw [← hμ, add_sub_cancel]
  have hw' : (w + μ ᵥ* (fcMap X φF).d2) ᵥ* (fcMap X φF).d1 = 0 := by
    rw [← hvw]
    exact hv.1
  rw [kmCoord_congr_lam _ _ hvw _ hv.1 hw']
  exact ZInQ.Manuscript.RC.Wiring.KmIdent.kmCoord_add_boundary_functional _ _ _ _ hw.1 _ σ

/-- **Every generic representative gives `uprim`.** PROVED. -/
theorem uprim_eq {v : ι2 → FractionRing Lambda} (hv : IsGenericRep X S.lam.lam v) :
    S.uprim σ = kmCoord (fcMap X φF) (φF ∘ S.z) v (fcMap_hz X _ S.hz) hv.1 σ := by
  have h : ∃ v, IsGenericRep X S.lam.lam v := ⟨v, hv⟩
  unfold uprim
  simp only [h, ↓reduceDIte]
  exact S.kmCoord_generic_eq σ (Exists.choose_spec _) hv

omit [Fintype ι0] [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3] in
/-- A representative at `𝔭` gives a generic representative. PROVED. -/
theorem isGenericRep_of_rep (P : Ideal Lambda) [P.IsPrime] {lamP : ι2 → Localization.AtPrime P}
    (h : IsRepAt X S.lam.lam P lamP) :
    IsGenericRep X S.lam.lam (algebraMap (Localization.AtPrime P) (FractionRing Lambda) ∘ lamP) :=
  ⟨uprimAt_hlam X (Localization.AtPrime P) (FractionRing Lambda) h.1, h.2⟩

/-- **Every representative at a height-one prime gives `uprim`** (the coordinate is independent
of the representative; tex 3750–3756). PROVED. -/
theorem uprim_eq_rep (P : Ideal Lambda) [P.IsPrime] {lamP : ι2 → Localization.AtPrime P}
    (h : IsRepAt X S.lam.lam P lamP) :
    uprimAt X σ S.z S.hz (Localization.AtPrime P) (FractionRing Lambda) lamP h.1 = S.uprim σ := by
  rw [S.uprim_eq σ (S.isGenericRep_of_rep P h)]
  rfl

/-- **Regularity at a height-one prime `𝔭 ≠ (2)`** (tex 4976–4993): if the start stage of a
representative at `𝔭` has fibre dimension one whenever the coordinate is nonzero, `uprim` is
regular at `𝔭`. PROVED. -/
theorem regularAt_of_fiberDim (P : Ideal Lambda) [P.IsPrime] (hP : P.height = 1)
    (h2 : P ≠ Ideal.span {(2 : Lambda)}) (m : ℕ)
    (h1c : Fintype.card ι1 = Fintype.card ι0 + (m + 1))
    (h2c : Fintype.card ι2 = Fintype.card ι3 + (m + 1))
    (hfib : ∀ (lamP : ι2 → Localization.AtPrime P) (h : IsRepAt X S.lam.lam P lamP)
      (hne : uprimAt X σ S.z S.hz (Localization.AtPrime P) (FractionRing Lambda) lamP h.1 ≠ 0),
      TwoTermStage.fiberDim (resAt P)
        (startStageAt P X σ S.z S.hz lamP h.1 hP m h1c h2c hne) = 1) :
    RegularAt P (S.uprim σ) := by
  obtain ⟨lamP, h⟩ := S.hrep P hP h2
  rw [← S.uprim_eq_rep σ P h]
  exact uprimAt_regularAt P X σ S.z S.hz lamP h.1 hP m h1c h2c (hfib lamP h)

end ClassStart

/-! ### The old case: one closed `Λ`-valued functional -/

/-- The limit functional of a closed `Λ`-valued functional (`a = 0`). Definition. -/
def limOfLambda (X : FourCx Lambda ι0 ι1 ι2 ι3) (l : ι2 → Lambda) (hl : l ᵥ* X.d1 = 0) :
    LimClosedFunctional KHat OAt2 X where
  a := 0
  lam := algebraMap Lambda KHat ∘ l
  closed := by
    have h := fcMap_hlam X (algebraMap Lambda KHat) hl
    exact h
  integral b := by
    rw [pow_zero, one_mul]
    exact algebraMap_lambda_mem_OAt2 (l b)

/-- **The old case** (tex 4153, 4185–4193): the class start of one closed `Λ`-valued functional
`l`, with the images of `l` as its representatives. Definition. -/
def ofLambda (X : FourCx Lambda ι0 ι1 ι2 ι3) (z : ι1 → Lambda) (hz : X.d1 *ᵥ z = 0)
    (l : ι2 → Lambda) (hl : l ᵥ* X.d1 = 0) : ClassStart X where
  z := z
  hz := hz
  lam := limOfLambda X l hl
  ha := rfl
  hrep P _ _ _ := ⟨algebraMap Lambda (Localization.AtPrime P) ∘ l,
    fcMap_hlam X (algebraMap Lambda (Localization.AtPrime P)) hl, 0, by
      rw [zero_vecMul, add_zero]
      funext b
      change algebraMap (FractionRing Lambda) KHat
          (algebraMap (Localization.AtPrime P) (FractionRing Lambda)
            (algebraMap Lambda (Localization.AtPrime P) (l b))) =
        algebraMap (FractionRing Lambda) KHat (algebraMap Lambda (FractionRing Lambda) (l b))
      rw [← IsScalarTower.algebraMap_apply Lambda (Localization.AtPrime P)
        (FractionRing Lambda)]⟩

/-- **The old case gives the old coordinate**: the coordinate of `ofLambda` is `uprimAt` of the
`Λ`-valued functional over `R = Λ` (with `UprimTransfer.uPrimL_eq_uprimAt`, the old `uPrimL`).
PROVED. -/
theorem uprim_ofLambda (X : FourCx Lambda ι0 ι1 ι2 ι3) (z : ι1 → Lambda) (hz : X.d1 *ᵥ z = 0)
    (l : ι2 → Lambda) (hl : l ᵥ* X.d1 = 0) (σ : (ι0 ⊕ Unit) ⊕ ι2 ≃ ι1 ⊕ ι3 ⊕ Unit)
    (hl' : l ᵥ* (fcMap X (algebraMap Lambda Lambda)).d1 = 0) :
    (ofLambda X z hz l hl).uprim σ =
      uprimAt X σ z hz Lambda (FractionRing Lambda) l hl' := by
  have hv : IsGenericRep X (ofLambda X z hz l hl).lam.lam
      (algebraMap Lambda (FractionRing Lambda) ∘ l) :=
    ⟨fcMap_hlam X _ hl, 0, by rw [zero_vecMul, add_zero]; rfl⟩
  rw [ClassStart.uprim_eq _ σ hv]
  rfl

end ClassStart

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView
