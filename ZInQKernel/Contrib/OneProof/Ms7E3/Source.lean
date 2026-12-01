import ZInQKernel.Contrib.OneProof.Ms7E3.Padding.Homotopy
import ZInQKernel.Contrib.OneProof.Ms2Retained.FamModels

/-!
# Family models retained up to homotopy

External unit disks change the finite free model but not its homotopy
type. This source retains the actual stage complex, cycle and functional,
while requiring only homotopy equivalence of its bounded free model.
The new index may be the two Tate generators at each graph place.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E3

open CategoryTheory Filter Matrix
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx)
open ZInQ.Contrib.CloudB3RC53.ClearingComplex
open ZInQ.Manuscript.RC.Limits (toCC_d_hom_eq)
open ZInQ.Manuscript.RC.Wiring (FourFree RetainedModel matIn matIn_comp matIn_zero)
open ZInQ.Contrib.OneProof.Ms2Retained (Ix1 Ix2 famToStageA sum_single_mulG RetainedFamilySource)
open ZInQ.Contrib.OneProof.MsFamilySelmer (FamModels)
open ZInQ.Manuscript.RC.MsFamilySelmer (FamRing)
open ZInQ.Contrib.OneProof.Ms7E3.Padding (HomotopyRetainedModel)

section HomotopyTransport

variable {A : Type} [CommRing A] {X Y : GCx A}

/-- A comparison map carries an actual cycle to a cycle. -/
theorem ccMap_cycle (f : X.toCC ⟶ Y.toCC) (z : X.X 1)
    (hz : X.d 1 2 rfl z = 0) : Y.d 1 2 rfl ((f.f 1).hom z) = 0 := by
  have hc := congrArg (fun k => k.hom z) (f.comm 1 2).symm
  change (f.f 2).hom ((X.toCC.d 1 2).hom z) =
    (Y.toCC.d 1 2).hom ((f.f 1).hom z) at hc
  erw [toCC_d_hom_eq X 1 2 rfl, toCC_d_hom_eq Y 1 2 rfl, hz, map_zero] at hc
  exact hc.symm

/-- Pullback of the actual closed functional remains closed. -/
theorem ccMap_functional (f : Y.toCC ⟶ X.toCC) (lam : X.X 2 →ₗ[A] A)
    (hlam : lam ∘ₗ X.d 1 2 rfl = 0) :
    (lam ∘ₗ (f.f 2).hom) ∘ₗ Y.d 1 2 rfl = 0 := by
  apply LinearMap.ext
  intro v
  have hc := congrArg (fun k => k.hom v) (f.comm 1 2).symm
  change (f.f 2).hom ((Y.toCC.d 1 2).hom v) =
    (X.toCC.d 1 2).hom ((f.f 1).hom v) at hc
  erw [toCC_d_hom_eq Y 1 2 rfl, toCC_d_hom_eq X 1 2 rfl] at hc
  change lam ((f.f 2).hom (Y.d 1 2 rfl v)) = 0
  erw [hc]
  exact LinearMap.congr_fun hlam ((f.f 1).hom v)

variable {B0 B1 B2 B3 : Type}

/-- The transported cycle in the model's actual finite coordinates. -/
def homotopyZ (RM : HomotopyRetainedModel X B0 B1 B2 B3) (z : X.X 1) : B1 → A :=
  RM.b.e1 (RM.R.p.f 1 1 rfl z)

/-- The transported functional in the model's actual finite coordinates. -/
def homotopyRow [DecidableEq B2] (RM : HomotopyRetainedModel X B0 B1 B2 B3)
    (lam : X.X 2 →ₗ[A] A) : B2 → A :=
  fun j => lam (RM.R.i.f 2 2 rfl (RM.b.e2.symm (Pi.single j 1)))

/-- Finite-coordinate closedness is a consequence of the retained comparison. -/
theorem homotopyZ_closed [Fintype B1] [DecidableEq B1]
    (RM : HomotopyRetainedModel X B0 B1 B2 B3) (z : X.X 1) (hz : X.d 1 2 rfl z = 0) :
    matIn RM.b.e1 RM.b.e2 (RM.Y.d 1 2 rfl) *ᵥ homotopyZ RM z = 0 := by
  unfold homotopyZ
  rw [ZInQ.Manuscript.MsEq35.matIn_mulVec, RM.R.project_cycle z hz, map_zero]

/-- The matrix row is closed, because it is the actual functional pulled
back along a chain map. -/
theorem homotopyRow_closed [Fintype B1] [DecidableEq B1] [Fintype B2] [DecidableEq B2]
    (RM : HomotopyRetainedModel X B0 B1 B2 B3) (lam : X.X 2 →ₗ[A] A)
    (hlam : lam ∘ₗ X.d 1 2 rfl = 0) :
    homotopyRow RM lam ᵥ* matIn RM.b.e1 RM.b.e2 (RM.Y.d 1 2 rfl) = 0 := by
  funext j
  let L : (B2 → A) →ₗ[A] A :=
    lam ∘ₗ (RM.R.i.f 2 2 rfl) ∘ₗ RM.b.e2.symm.toLinearMap
  have hM : ∀ i, matIn RM.b.e1 RM.b.e2 (RM.Y.d 1 2 rfl) i j =
      RM.b.e2 (RM.Y.d 1 2 rfl (RM.b.e1.symm (Pi.single j 1))) i := by
    intro i
    rw [matIn, LinearMap.toMatrix'_apply]
    rfl
  change ∑ i, homotopyRow RM lam i * matIn RM.b.e1 RM.b.e2 (RM.Y.d 1 2 rfl) i j = 0
  simp only [hM]
  have hT : ∀ i, homotopyRow RM lam i = L (Pi.single i 1) := fun _ => rfl
  simp only [hT]
  rw [sum_single_mulG L]
  simp only [L, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearEquiv.symm_apply_apply]
  exact LinearMap.congr_fun (RM.R.transport_functional_closed lam hlam)
    (RM.b.e1.symm (Pi.single j 1))

end HomotopyTransport

/-- A homotopy source in the full-condition coordinate shape. The
original complexes and their cochains are retained, not replaced. -/
structure HomotopyFamilySource (b : ℕ) (N : Type) [Fintype N] [DecidableEq N] : Type 1 where
  X : ∀ i, GCx (FamRing i b)
  G : Set ℕ
  m0 : ℕ
  m1 : ℕ
  m2 : ℕ
  RM : ∀ i, i ∈ G → HomotopyRetainedModel (X i) (Fin m0) (Ix1 m0 m1 N) (Ix2 m1 m2 N) (Fin m2)
  z : ∀ i, ((X i).X 1 : Type)
  hz : ∀ i, (X i).d 1 2 rfl (z i) = 0
  lam : ∀ i, (X i).X 2 →ₗ[FamRing i b] FamRing i b
  hlam : ∀ i, lam i ∘ₗ (X i).d 1 2 rfl = 0

namespace HomotopyFamilySource

variable {b : ℕ} {N : Type} [Fintype N] [DecidableEq N] (S : HomotopyFamilySource b N)

open scoped Classical in
/-- The matrix of the retained degree-zero differential, in its actual bases. -/
def d0 (i : ℕ) : Matrix (Ix1 S.m0 S.m1 N) (Fin S.m0)
    (MonoidAlgebra (ZInQ.Manuscript.RC.Limits.StageA i) (ZInQ.Manuscript.RC.Determinant.SignGroup b)) :=
  if h : i ∈ S.G then
    (matIn (S.RM i h).b.e0 (S.RM i h).b.e1 ((S.RM i h).Y.d 0 1 rfl)).map (famToStageA i b)
  else 0

open scoped Classical in
/-- The matrix of the retained degree-one differential. -/
def d1 (i : ℕ) : Matrix (Ix2 S.m1 S.m2 N) (Ix1 S.m0 S.m1 N)
    (MonoidAlgebra (ZInQ.Manuscript.RC.Limits.StageA i) (ZInQ.Manuscript.RC.Determinant.SignGroup b)) :=
  if h : i ∈ S.G then
    (matIn (S.RM i h).b.e1 (S.RM i h).b.e2 ((S.RM i h).Y.d 1 2 rfl)).map (famToStageA i b)
  else 0

open scoped Classical in
/-- The matrix of the retained degree-two differential. -/
def d2 (i : ℕ) : Matrix (Fin S.m2) (Ix2 S.m1 S.m2 N)
    (MonoidAlgebra (ZInQ.Manuscript.RC.Limits.StageA i) (ZInQ.Manuscript.RC.Determinant.SignGroup b)) :=
  if h : i ∈ S.G then
    (matIn (S.RM i h).b.e2 (S.RM i h).b.e3 ((S.RM i h).Y.d 2 3 rfl)).map (famToStageA i b)
  else 0

open scoped Classical in
/-- Only the actual transported cycle is used at a retained stage. -/
def cycle (i : ℕ) : Ix1 S.m0 S.m1 N →
    MonoidAlgebra (ZInQ.Manuscript.RC.Limits.StageA i) (ZInQ.Manuscript.RC.Determinant.SignGroup b) :=
  if h : i ∈ S.G then famToStageA i b ∘ homotopyZ (S.RM i h) (S.z i) else 0

open scoped Classical in
/-- Only the actual pulled-back functional is used at a retained stage. -/
def row (i : ℕ) : Ix2 S.m1 S.m2 N →
    MonoidAlgebra (ZInQ.Manuscript.RC.Limits.StageA i) (ZInQ.Manuscript.RC.Determinant.SignGroup b) :=
  if h : i ∈ S.G then famToStageA i b ∘ homotopyRow (S.RM i h) (S.lam i) else 0

/-- The retained finite diagram preserves the square-zero identities. -/
theorem d10 (i : ℕ) : S.d1 i * S.d0 i = 0 := by
  unfold d1 d0
  split_ifs with h
  · rw [← Matrix.map_mul, matIn_comp]
    have he : ((S.RM i h).Y.d 1 2 rfl) ∘ₗ ((S.RM i h).Y.d 0 1 rfl) = 0 :=
      LinearMap.ext fun v => (S.RM i h).Y.d_d 0 1 2 rfl rfl v
    rw [he, matIn_zero, Matrix.map_zero _ (map_zero _)]
  · simp

/-- The second square-zero identity is retained as well. -/
theorem d21 (i : ℕ) : S.d2 i * S.d1 i = 0 := by
  unfold d2 d1
  split_ifs with h
  · rw [← Matrix.map_mul, matIn_comp]
    have he : ((S.RM i h).Y.d 2 3 rfl) ∘ₗ ((S.RM i h).Y.d 1 2 rfl) = 0 :=
      LinearMap.ext fun v => (S.RM i h).Y.d_d 1 2 3 rfl rfl v
    rw [he, matIn_zero, Matrix.map_zero _ (map_zero _)]
  · simp

/-- Transported cycles are closed before taking the limit. -/
theorem cycle_closed (i : ℕ) : S.d1 i *ᵥ S.cycle i = 0 := by
  unfold d1 cycle
  split_ifs with h
  · funext j
    rw [← RingHom.map_mulVec, homotopyZ_closed (S.RM i h) (S.z i) (S.hz i)]
    simp
  · simp

/-- Transported functionals are closed before taking the limit. -/
theorem row_closed (i : ℕ) : S.row i ᵥ* S.d1 i = 0 := by
  unfold d1 row
  split_ifs with h
  · funext j
    rw [← RingHom.map_vecMul, homotopyRow_closed (S.RM i h) (S.lam i) (S.hlam i)]
    simp
  · simp

/-- The family matrices and cochains computed from the actual homotopy
models. Off the retained set they vanish only because that set is not
used by the nonprincipal limit. -/
def models : FamModels b where
  m0 := S.m0
  m1 := S.m1
  m2 := S.m2
  N := N
  c0 i := (S.d0 i).toRows₁
  Y i := (S.d0 i).toRows₂
  P i := (S.d1 i).toBlocks₁₁
  Q i := (S.d1 i).toBlocks₁₂
  T i := (S.d1 i).toBlocks₂₁
  B i := (S.d1 i).toBlocks₂₂
  U i := (S.d2 i).toCols₁
  V i := (S.d2 i).toCols₂
  c1_c0 i := by rw [Matrix.fromBlocks_toBlocks, Matrix.fromRows_toRows]; exact S.d10 i
  c2_c1 i := by rw [Matrix.fromBlocks_toBlocks, Matrix.fromCols_toCols]; exact S.d21 i
  z i := S.cycle i
  hz i := by rw [Matrix.fromBlocks_toBlocks]; exact S.cycle_closed i
  lam i := S.row i
  hlam i := by rw [Matrix.fromBlocks_toBlocks]; exact S.row_closed i

/-- A source with two Tate generators per new place has exactly that
new index in its computed family model. -/
theorem models_newIndex : S.models.N = N := rfl

/-- Every existing genuine retained source gives a homotopy source,
without altering its complexes, cochains, or coordinate ranks. -/
def ofRetained (R : RetainedFamilySource b N) : HomotopyFamilySource b N where
  X := R.X
  G := R.G
  m0 := R.m0
  m1 := R.m1
  m2 := R.m2
  RM i hi := { Y := (R.RM i hi).Y
               R := ZInQ.Contrib.OneProof.Ms7E3.Padding.GModelEquivalence.ofRetraction (R.RM i hi).R
               b := (R.RM i hi).b }
  z := R.x
  hz := R.hx
  lam := R.lam
  hlam := R.hlam

/-- General non-vacuity retains every actual source, including empty
families and zero-dimensional binary groups. -/
theorem ofRetained_nonempty (R : RetainedFamilySource b N) :
    Nonempty (HomotopyFamilySource b N) := ⟨ofRetained R⟩

end HomotopyFamilySource

end ZInQ.Contrib.OneProof.Ms7E3
