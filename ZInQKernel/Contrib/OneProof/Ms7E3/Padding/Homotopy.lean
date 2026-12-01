import ZInQKernel.Contrib.OneProof.Ms3Clearing.PaddedSource
import ZInQKernel.Contrib.OneProof.ClearingLeaf.MinimalModelLocal

/-!
# External unit disks and homotopy models

Lemma 9.7, tex 5394–5420, adds contractible disks to a finite free model. It does
not assert that the original complex contains those disks. The construction
below enlarges both sides of a retained retract, and then forgets the external
disks by an explicit normalized contraction. Consequently the padded finite
free model is a homotopy model of the original complex, with no internal disk
supply assumption. Cycles and closed functionals are transported from the
original complex, not replaced by unrelated data.

The finite-support cone and the comparison of the actual minimal complexes
are separate data interfaces. Their empty-support witnesses retain the input
complex itself. The algebraic matrix-lifting and conjugation identities are
proved, but no arithmetic cone comparison is asserted here.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E3.Padding

open CategoryTheory
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx GHom)
open ZInQ.Manuscript.RC.Limits (GRetract)
open ZInQ.Manuscript.RC.Wiring (FourFree RetainedModel)
open ZInQ.Contrib.OneProof.Ms2Retained (AdaptedModel)
open ZInQ.Contrib.OneProof.Ms3Clearing

variable {A : Type} [CommRing A] {X Y : GCx A}

/-! ## Enlarge both sides of a retained retract -/

/-- A chain map extended by the identity on the external disks. -/
def padHom (f : GHom X Y) (k : ℕ) : GHom (padCx X k) (padCx Y k) where
  f a b hab := castX (padCx Y k) hab ∘ₗ
    (f.f a a rfl).prodMap (LinearMap.id : (DiskIx k a → A) →ₗ[A] _)
  comm a b c d hac hab hcd hbd x := by
    subst hac hbd
    change (f.f b b rfl (X.d a b hab x.1), diskD (A := A) k a b x.2) =
      (Y.d a b hcd (f.f a a rfl x.1), diskD (A := A) k a b x.2)
    exact Prod.ext (f.comm a b a b rfl hab hcd rfl x.1) rfl

/-- Simultaneous padding retains the disks on both sides; its homotopy is `h ⊕ 0`. -/
def padBothRetract (R : GRetract X Y) (k : ℕ) :
    GRetract (padCx X k) (padCx Y k) where
  i := padHom R.i k
  p := padHom R.p k
  h a b hab := (R.h a b hab).prodMap
    (0 : (DiskIx k a → A) →ₗ[A] (DiskIx k b → A))
  p_i n y := by
    change (R.p.f n n rfl (R.i.f n n rfl y.1), y.2) = y
    exact Prod.ext (R.p_i n y.1) rfl
  homotopy n x := by
    change (x.1 - R.i.f n n rfl (R.p.f n n rfl x.1), x.2 - x.2) =
      (X.d (n - 1) n (by omega) (R.h n (n - 1) (by omega) x.1) +
        R.h (n + 1) n rfl (X.d n (n + 1) rfl x.1),
        diskD (A := A) k (n - 1) n 0 + 0)
    exact Prod.ext (R.homotopy n x.1) (by simp)
  h_h a b c hab hbc x := by
    change (R.h b c hbc (R.h a b hab x.1), 0) = (0, 0)
    exact Prod.ext (R.h_h a b c hab hbc x.1) rfl
  h_i a b hab y := by
    change (R.h a b hab (R.i.f a a rfl y.1), 0) = (0, 0)
    exact Prod.ext (R.h_i a b hab y.1) rfl
  p_h a b hab x := by
    change (R.p.f b b rfl (R.h a b hab x.1), 0) = (0, 0)
    exact Prod.ext (R.p_h a b hab x.1) rfl

/-- An external disk exists without any room hypothesis on the original complex. -/
def padBothRetained {B0 B1 B2 B3 : Type}
    (RM : RetainedModel X B0 B1 B2 B3) (k : ℕ) :
    RetainedModel (padCx X k) B0 (B1 ⊕ Fin k) (B2 ⊕ Fin k) B3 where
  Y := padCx RM.Y k
  R := padBothRetract RM.R k
  b := padFree k RM.b

/-- The original retained model is still the first factor of the new model. -/
theorem padBothRetained_Y {B0 B1 B2 B3 : Type}
    (RM : RetainedModel X B0 B1 B2 B3) (k : ℕ) :
    (padBothRetained RM k).Y = padCx RM.Y k := rfl

/-- General non-vacuity: every supplied genuine retained model admits external padding. -/
theorem padBothRetained_nonempty {B0 B1 B2 B3 : Type}
    (RM : RetainedModel X B0 B1 B2 B3) (k : ℕ) :
    Nonempty (RetainedModel (padCx X k) B0 (B1 ⊕ Fin k) (B2 ⊕ Fin k) B3) :=
  ⟨padBothRetained RM k⟩

/-! ## Explicit contraction of the external disks -/

/-- The disk contraction is the identity from degree two to degree one, zero elsewhere. -/
def diskH (k : ℕ) (a b : ℤ) :
    (DiskIx k a → A) →ₗ[A] (DiskIx k b → A) :=
  LinearMap.pi fun l => if ha : a = 2 then
    LinearMap.proj (⟨l.1, Or.inr ha⟩ : DiskIx k a) else 0

theorem diskH_apply_two (k : ℕ) (b : ℤ) (v : DiskIx k 2 → A) (l : DiskIx k b) :
    diskH k 2 b v l = v ⟨l.1, Or.inr rfl⟩ := by
  rw [diskH, LinearMap.pi_apply, dite_eq_left rfl]
  rfl

theorem diskH_eq_zero (k : ℕ) {a : ℤ} (b : ℤ) (ha : a ≠ 2) :
    (diskH k a b : (DiskIx k a → A) →ₗ[A] _) = 0 := by
  ext v l
  simp [diskH, ha]

/-- The unit disks are contractible in every degree, including degrees with no generators. -/
theorem disk_contraction (k : ℕ) (n : ℤ) (v : DiskIx k n → A) :
    v = diskD (A := A) k (n - 1) n (diskH k n (n - 1) v) +
      diskH k (n + 1) n (diskD (A := A) k n (n + 1) v) := by
  rcases (show n = 1 ∨ n = 2 ∨ (n ≠ 1 ∧ n ≠ 2) by omega) with
    rfl | rfl | ⟨h1, h2⟩
  · funext l
    have hprev : (1 : ℤ) - 1 ≠ 1 := by norm_num
    rw [diskD_eq_zero k 1 hprev]
    change v l = 0 + diskH k 2 1 (diskD (A := A) k 1 2 v) l
    rw [zero_add, diskH_apply_two, diskD_apply_one]
  · funext l
    change v l = diskD (A := A) k 1 2 (diskH k 2 1 v) l +
      diskH k 3 2 (diskD (A := A) k 2 3 v) l
    rw [diskH_eq_zero k 2 (by norm_num), LinearMap.zero_apply,
      Pi.zero_apply, add_zero, diskD_apply_one, diskH_apply_two]
  · funext l
    exact False.elim (absurd l.2 (by omega))

/-- The normalized disk homotopy squares to zero. -/
theorem diskH_square_zero (k : ℕ) (a b c : ℤ)
    (hab : b + 1 = a) (_hbc : c + 1 = b) (v : DiskIx k a → A) :
    diskH k b c (diskH k a b v) = 0 := by
  by_cases ha : a = 2
  · have hb : b ≠ 2 := by omega
    rw [diskH_eq_zero k c hb]
    rfl
  · rw [diskH_eq_zero k b ha]
    simp

/-- Inclusion of the original complex as the first factor. -/
def unpadI (X : GCx A) (k : ℕ) : GHom X (padCx X k) where
  f a b hab := castX (padCx X k) hab ∘ₗ
    (LinearMap.id : X.X a →ₗ[A] X.X a).prod (0 : X.X a →ₗ[A] (DiskIx k a → A))
  comm a b c d hac hab hcd hbd x := by
    subst hac hbd
    change (X.d a b hab x, 0) = (X.d a b hcd x, diskD (A := A) k a b 0)
    exact Prod.ext rfl (map_zero _).symm

/-- Projection forgetting only the new, external contractible factors. -/
def unpadP (X : GCx A) (k : ℕ) : GHom (padCx X k) X where
  f a b hab := castX X hab ∘ₗ LinearMap.fst A (X.X a) (DiskIx k a → A)
  comm a b c d hac hab hcd hbd x := by
    subst hac hbd
    rfl

/-- Forgetting external unit disks is a normalized deformation retract. -/
def unpadRetract (X : GCx A) (k : ℕ) : GRetract (padCx X k) X where
  i := unpadI X k
  p := unpadP X k
  h a b _ := (0 : X.X a →ₗ[A] X.X b).prodMap (diskH k a b)
  p_i _ _ := rfl
  homotopy n x := by
    change (x.1 - x.1, x.2 - 0) =
      (X.d (n - 1) n (by omega) 0 + 0,
        diskD (A := A) k (n - 1) n (diskH k n (n - 1) x.2) +
          diskH k (n + 1) n (diskD (A := A) k n (n + 1) x.2))
    exact Prod.ext (by simp) (by simpa using disk_contraction k n x.2)
  h_h a b c hab hbc x := by
    change (0, diskH k b c (diskH k a b x.2)) = (0, 0)
    exact Prod.ext rfl (diskH_square_zero k a b c hab hbc x.2)
  h_i a b _ y := by
    change (0, diskH k a b 0) = (0, 0)
    exact Prod.ext rfl (map_zero _)
  p_h _ _ _ _ := rfl

/-- The enlarged genuine complex is homotopy equivalent to the original complex. -/
def unpadHomotopyEquiv (X : GCx A) (k : ℕ) :
    HomotopyEquiv X.toCC (padCx X k).toCC :=
  (unpadRetract X k).homotopyEquiv

/-- Zero padding has strict inverse maps, not merely homotopy inverse maps. -/
theorem zero_disks_inverse (X : GCx A) (n : ℤ) (v : (padCx X 0).X n) :
    (unpadI X 0).f n n rfl ((unpadP X 0).f n n rfl v) = v := by
  change (v.1, (0 : DiskIx 0 n → A)) = v
  refine Prod.ext ?_ ?_
  · rfl
  · funext l
    exact Fin.elim0 l.1

/-- In zero padding each term is actually the original term, in canonical coordinates. -/
def zeroDisksEquiv (X : GCx A) (n : ℤ) : (padCx X 0).X n ≃ₗ[A] X.X n :=
  LinearEquiv.ofLinearMap ((unpadP X 0).f n n rfl) ((unpadI X 0).f n n rfl)
    (LinearMap.ext fun _ => rfl)
    (LinearMap.ext fun v => zero_disks_inverse X n v)

/-! ## The weaker, manuscript-faithful model interface -/

/-- Concrete inverse chain maps with both composite homotopies. The order of arguments
is the genuine complex followed by its model, as for a retained retract. -/
structure GModelEquivalence (X Y : GCx A) where
  i : GHom Y X
  p : GHom X Y
  hX : ∀ a b : ℤ, b + 1 = a → X.X a →ₗ[A] X.X b
  hY : ∀ a b : ℤ, b + 1 = a → Y.X a →ₗ[A] Y.X b
  homotopyX : ∀ n : ℤ, ∀ x : X.X n,
    x - i.f n n rfl (p.f n n rfl x) =
      X.d (n - 1) n (by omega) (hX n (n - 1) (by omega) x) +
        hX (n + 1) n rfl (X.d n (n + 1) rfl x)
  homotopyY : ∀ n : ℤ, ∀ y : Y.X n,
    y - p.f n n rfl (i.f n n rfl y) =
      Y.d (n - 1) n (by omega) (hY n (n - 1) (by omega) y) +
        hY (n + 1) n rfl (Y.d n (n + 1) rfl y)

/-- An existing strict retained retract supplies a concrete homotopy equivalence. -/
def GModelEquivalence.ofRetraction (R : GRetract X Y) : GModelEquivalence X Y where
  i := R.i
  p := R.p
  hX := R.h
  hY _ _ _ := 0
  homotopyX := R.homotopy
  homotopyY n y := by
    rw [R.p_i]
    simp

/-- Both explicit homotopies assemble into the corresponding cochain homotopy equivalence. -/
def GModelEquivalence.toMathlib (H : GModelEquivalence X Y) :
    HomotopyEquiv Y.toCC X.toCC where
  hom := ZInQ.Contrib.CloudB3RC53.SelmerDuality.GHom.toCC H.i
  inv := ZInQ.Contrib.CloudB3RC53.SelmerDuality.GHom.toCC H.p
  homotopyHomInvId := ZInQ.Manuscript.RC.Limits.homotopyOfIdentities _ _
    (fun a b hab => -(H.hY a b hab)) (by
      intro a
      erw [ZInQ.Manuscript.RC.Limits.toCC_d_hom_eq Y a (a + 1) rfl,
        ZInQ.Manuscript.RC.Limits.toCC_d_hom_eq Y (a - 1) a (by omega)]
      apply LinearMap.ext
      intro (y : Y.X a)
      change H.p.f a a rfl (H.i.f a a rfl y) =
        -(H.hY (a + 1) a rfl (Y.d a (a + 1) rfl y)) +
          Y.d (a - 1) a (by omega) (-(H.hY a (a - 1) (by omega) y)) + y
      rw [map_neg]
      linear_combination (norm := abel) -(H.homotopyY a y))
  homotopyInvHomId := ZInQ.Manuscript.RC.Limits.homotopyOfIdentities _ _
    (fun a b hab => -(H.hX a b hab)) (by
      intro a
      erw [ZInQ.Manuscript.RC.Limits.toCC_d_hom_eq X a (a + 1) rfl,
        ZInQ.Manuscript.RC.Limits.toCC_d_hom_eq X (a - 1) a (by omega)]
      apply LinearMap.ext
      intro (x : X.X a)
      change H.i.f a a rfl (H.p.f a a rfl x) =
        -(H.hX (a + 1) a rfl (X.d a (a + 1) rfl x)) +
          X.d (a - 1) a (by omega) (-(H.hX a (a - 1) (by omega) x)) + x
      rw [map_neg]
      linear_combination (norm := abel) -(H.homotopyX a x))

/-- From the padded model to the actual original complex, ignoring only the external disks. -/
def paddedToOriginal (R : GRetract X Y) (k : ℕ) : GHom (padCx Y k) X where
  f a b hab := R.i.f a b hab ∘ₗ LinearMap.fst A (Y.X a) (DiskIx k a → A)
  comm a b c d hac hab hcd hbd v := by
    subst hac hbd
    exact R.i.comm a b a b rfl hab hcd rfl v.1

/-- From the actual original complex to the padded model, with zero external disk coordinates. -/
def originalToPadded (R : GRetract X Y) (k : ℕ) : GHom X (padCx Y k) where
  f a b hab := castX (padCx Y k) hab ∘ₗ
    (R.p.f a a rfl).prod (0 : X.X a →ₗ[A] (DiskIx k a → A))
  comm a b c d hac hab hcd hbd x := by
    subst hac hbd
    change (R.p.f b b rfl (X.d a b hab x), 0) =
      (Y.d a b hcd (R.p.f a a rfl x), diskD (A := A) k a b 0)
    exact Prod.ext (R.p.comm a b a b rfl hab hcd rfl x) (map_zero _).symm

/-- Explicit two-sided homotopy equivalence between the padded retained model and X.
The model-side homotopy contracts exactly the external disks; the X-side homotopy is original. -/
def paddedModelEquivalence (R : GRetract X Y) (k : ℕ) :
    GModelEquivalence X (padCx Y k) where
  i := paddedToOriginal R k
  p := originalToPadded R k
  hX := R.h
  hY a b _ := (0 : Y.X a →ₗ[A] Y.X b).prodMap (diskH k a b)
  homotopyX n x := R.homotopy n x
  homotopyY n v := by
    change (v.1 - R.p.f n n rfl (R.i.f n n rfl v.1), v.2 - 0) =
      (Y.d (n - 1) n (by omega) 0 + 0,
        diskD (A := A) k (n - 1) n (diskH k n (n - 1) v.2) +
          diskH k (n + 1) n (diskD (A := A) k n (n + 1) v.2))
    rw [R.p_i]
    exact Prod.ext (by simp) (by simpa using disk_contraction k n v.2)

/-- A concrete finite free homotopy model with the same map-field names as a retained model. -/
structure HomotopyRetainedModel (X : GCx A) (B0 B1 B2 B3 : Type) where
  Y : GCx A
  R : GModelEquivalence X Y
  b : FourFree Y B0 B1 B2 B3

/-- Concrete padded homotopy model for source pinning to the actual unpadded X. -/
def concretePaddedModel {B0 B1 B2 B3 : Type}
    (RM : RetainedModel X B0 B1 B2 B3) (k : ℕ) :
    HomotopyRetainedModel X B0 (B1 ⊕ Fin k) (B2 ⊕ Fin k) B3 where
  Y := padCx RM.Y k
  R := paddedModelEquivalence RM.R k
  b := padFree k RM.b

/-- Reindex only the actual model bases, preserving both comparison maps and homotopies. -/
def homotopyModelReindex {B0 B1 B2 B3 D0 D1 D2 D3 : Type}
    (RM : HomotopyRetainedModel X B0 B1 B2 B3)
    (e0 : B0 ≃ D0) (e1 : B1 ≃ D1) (e2 : B2 ≃ D2) (e3 : B3 ≃ D3) :
    HomotopyRetainedModel X D0 D1 D2 D3 where
  Y := RM.Y
  R := RM.R
  b := ZInQ.Contrib.CloudB3E1Torsion.fourFreeReindex RM.b e0 e1 e2 e3

/-- The concrete comparison projects actual cycles to closed cycles of the model. -/
theorem GModelEquivalence.project_cycle (H : GModelEquivalence X Y)
    (z : X.X 1) (hz : X.d 1 2 rfl z = 0) :
    Y.d 1 2 rfl (H.p.f 1 1 rfl z) = 0 := by
  rw [← H.p.comm 1 2 1 2 rfl rfl rfl rfl z, hz, map_zero]

/-- The concrete comparison transports an actual closed functional to the model. -/
theorem GModelEquivalence.transport_functional_closed (H : GModelEquivalence X Y)
    (lam : X.X 2 →ₗ[A] A) (hlam : lam ∘ₗ X.d 1 2 rfl = 0) :
    (lam ∘ₗ H.i.f 2 2 rfl) ∘ₗ Y.d 1 2 rfl = 0 := by
  apply LinearMap.ext
  intro v
  change lam (H.i.f 2 2 rfl (Y.d 1 2 rfl v)) = 0
  rw [H.i.comm 1 2 1 2 rfl rfl rfl rfl v]
  exact LinearMap.congr_fun hlam (H.i.f 1 1 rfl v)

/-- Concrete non-vacuity at every disk count, including zero, over the same actual input. -/
theorem concretePaddedModel_nonempty {B0 B1 B2 B3 : Type}
    (RM : RetainedModel X B0 B1 B2 B3) (k : ℕ) :
    Nonempty (HomotopyRetainedModel X B0 (B1 ⊕ Fin k) (B2 ⊕ Fin k) B3) :=
  ⟨concretePaddedModel RM k⟩

/-- A bounded free homotopy model does not require a strict retract of the original complex. -/
structure HomotopyModel (X : GCx A) (B0 B1 B2 B3 : Type) where
  Y : GCx A
  b : FourFree Y B0 B1 B2 B3
  comparison : HomotopyEquiv Y.toCC X.toCC

/-- The padded model is a homotopy model of the original, unpadded complex. -/
def paddedHomotopyModel {B0 B1 B2 B3 : Type}
    (RM : RetainedModel X B0 B1 B2 B3) (k : ℕ) :
    HomotopyModel X B0 (B1 ⊕ Fin k) (B2 ⊕ Fin k) B3 where
  Y := padCx RM.Y k
  b := padFree k RM.b
  comparison := ((unpadRetract RM.Y k).homotopyEquiv.symm).trans RM.R.homotopyEquiv

/-- This holds for every supplied retained model, even for zero disk count. -/
theorem paddedHomotopyModel_nonempty {B0 B1 B2 B3 : Type}
    (RM : RetainedModel X B0 B1 B2 B3) (k : ℕ) :
    Nonempty (HomotopyModel X B0 (B1 ⊕ Fin k) (B2 ⊕ Fin k) B3) :=
  ⟨paddedHomotopyModel RM k⟩

/-- Finite-coordinate external padding with exactly the indicated rank increments. -/
def padBothFin (r : Fin 4 → ℕ)
    (RM : RetainedModel X (Fin (r 0)) (Fin (r 1)) (Fin (r 2)) (Fin (r 3))) (k : ℕ) :
    RetainedModel (padCx X k) (Fin (r 0)) (Fin (r 1 + k)) (Fin (r 2 + k)) (Fin (r 3)) where
  Y := (padBothRetained RM k).Y
  R := (padBothRetained RM k).R
  b := ZInQ.Contrib.CloudB3E1Torsion.fourFreeReindex (padBothRetained RM k).b
    (Equiv.refl _) finSumFinEquiv finSumFinEquiv (Equiv.refl _)

/-- External padding can produce the coordinate shape without an internal rank budget.
This is a shape theorem only, not the actual support-change cone comparison. -/
def externalAdapted (r : Fin 4 → ℕ) (N : Type) [Fintype N] [DecidableEq N]
    (RM : RetainedModel X (Fin (r 0)) (Fin (r 1)) (Fin (r 2)) (Fin (r 3)))
    (he : r 1 + r 3 = r 0 + r 2) :
    AdaptedModel (padCx X (r 0 + 1 + Fintype.card N)) (r 0) (r 1) (r 3) N := by
  let k := r 0 + 1 + Fintype.card N
  have hb : padRanks r k 0 + 1 + Fintype.card N ≤ padRanks r k 1 := by
    simp only [padRanks, Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  have hE : padRanks r k 1 + padRanks r k 3 = padRanks r k 0 + padRanks r k 2 := by
    change r 1 + k + r 3 = r 0 + (r 2 + k)
    omega
  have RM' : RetainedModel (padCx X k) (Fin (padRanks r k 0)) (Fin (padRanks r k 1))
      (Fin (padRanks r k 2)) (Fin (padRanks r k 3)) := padBothFin r RM k
  have T := ZInQ.Contrib.OneProof.Ms2Retained.adaptOfRetained (padRanks r k) N hb hE RM'
  change AdaptedModel (padCx X k) (r 0)
    (ZInQ.Contrib.OneProof.Ms2Retained.shapeM1 (padRanks r k) (Fintype.card N)) (r 3) N at T
  have hs : ZInQ.Contrib.OneProof.Ms2Retained.shapeM1 (padRanks r k) (Fintype.card N) = r 1 :=
    shapeM1_padRanks r (Fintype.card N)
  rw [hs] at T
  exact T

/-- The coordinate-shape construction has an empty-new-place witness over the same input model. -/
theorem externalAdapted_empty (r : Fin 4 → ℕ)
    (RM : RetainedModel X (Fin (r 0)) (Fin (r 1)) (Fin (r 2)) (Fin (r 3)))
    (he : r 1 + r 3 = r 0 + r 2) :
    Nonempty (AdaptedModel (padCx X (r 0 + 1)) (r 0) (r 1) (r 3) Empty) := by
  simpa using (show Nonempty (AdaptedModel
    (padCx X (r 0 + 1 + Fintype.card Empty)) (r 0) (r 1) (r 3) Empty) from
    ⟨externalAdapted r Empty RM he⟩)

/-! ## Retain the actual cycle and closed functional -/

/-- Extend an actual degree-one class by zero only in the contractible external factor. -/
def padCycle (k : ℕ) (z : X.X 1) : (padCx X k).X 1 := (z, 0)

/-- Extend the actual functional by forgetting only the external disk factor. -/
def padFunctional (k : ℕ) (lam : X.X 2 →ₗ[A] A) : (padCx X k).X 2 →ₗ[A] A :=
  lam ∘ₗ LinearMap.fst A (X.X 2) (DiskIx k 2 → A)

/-- Closedness of the cycle is preserved without any new arithmetic assumption. -/
theorem padCycle_closed (k : ℕ) (z : X.X 1) (hz : X.d 1 2 rfl z = 0) :
    (padCx X k).d 1 2 rfl (padCycle k z) = 0 := by
  change (X.d 1 2 rfl z, diskD (A := A) k 1 2 0) = (0, 0)
  exact Prod.ext hz (map_zero _)

/-- Closedness of the functional is preserved. -/
theorem padFunctional_closed (k : ℕ) (lam : X.X 2 →ₗ[A] A)
    (hlam : lam ∘ₗ X.d 1 2 rfl = 0) :
    padFunctional k lam ∘ₗ (padCx X k).d 1 2 rfl = 0 := by
  apply LinearMap.ext
  intro v
  change lam (X.d 1 2 rfl v.1) = 0
  exact LinearMap.congr_fun hlam v.1

/-- The padded retained cycle has exactly the original retained cycle as its first factor. -/
theorem transported_cycle (R : GRetract X Y) (k : ℕ) (z : X.X 1) :
    (padBothRetract R k).p.f 1 1 rfl (padCycle k z) = (R.p.f 1 1 rfl z, 0) := rfl

/-- The padded retained functional has exactly the original retained functional as first factor. -/
theorem transported_functional (R : GRetract X Y) (k : ℕ) (lam : X.X 2 →ₗ[A] A)
    (v : (padCx Y k).X 2) :
    padFunctional k lam ((padBothRetract R k).i.f 2 2 rfl v) = lam (R.i.f 2 2 rfl v.1) := rfl

/-- Padded projection followed by forgetting the disks recovers the original element strictly. -/
theorem original_cycle_recovered (k : ℕ) (z : X.X 1) :
    (unpadP X k).f 1 1 rfl (padCycle k z) = z := rfl

/-- Evaluation on the genuine factor is unchanged, for arbitrary actual degree-two elements. -/
theorem original_functional_recovered (k : ℕ) (lam : X.X 2 →ₗ[A] A) (y : X.X 2) :
    padFunctional k lam ((unpadI X k).f 2 2 rfl y) = lam y := rfl

/-- The original cycle and its retracted representative differ by the actual retained boundary. -/
theorem retained_cycle_boundary (R : GRetract X Y) (z : X.X 1) (hz : X.d 1 2 rfl z = 0) :
    z - R.i.f 1 1 rfl (R.p.f 1 1 rfl z) = X.d 0 1 rfl (R.h 1 0 rfl z) := by
  have e := R.homotopy 1 z
  change z - R.i.f 1 1 rfl (R.p.f 1 1 rfl z) =
    X.d 0 1 rfl (R.h 1 0 rfl z) + R.h 2 1 rfl (X.d 1 2 rfl z) at e
  simpa only [hz, map_zero, add_zero] using e

/-- A closed actual functional has unchanged value on a retracted degree-two cycle. -/
theorem retained_functional_on_cycle (R : GRetract X Y) (lam : X.X 2 →ₗ[A] A)
    (hlam : lam ∘ₗ X.d 1 2 rfl = 0) (y : X.X 2) (hy : X.d 2 3 rfl y = 0) :
    lam (R.i.f 2 2 rfl (R.p.f 2 2 rfl y)) = lam y := by
  have e := R.homotopy 2 y
  change y - R.i.f 2 2 rfl (R.p.f 2 2 rfl y) =
    X.d 1 2 rfl (R.h 2 1 rfl y) + R.h 3 2 rfl (X.d 2 3 rfl y) at e
  have ez : lam (X.d 1 2 rfl (R.h 2 1 rfl y)) = 0 :=
    LinearMap.congr_fun hlam (R.h 2 1 rfl y)
  have h := congrArg lam e
  simp only [map_sub, hy, map_zero, add_zero, ez] at h
  exact (sub_eq_zero.mp h).symm

/-- Guarded non-vacuity with any given actual cycle and functional, also at disk count zero. -/
theorem transported_data_nonempty {B0 B1 B2 B3 : Type}
    (RM : RetainedModel X B0 B1 B2 B3) (k : ℕ)
    (z : X.X 1) (hz : X.d 1 2 rfl z = 0)
    (lam : X.X 2 →ₗ[A] A) (hlam : lam ∘ₗ X.d 1 2 rfl = 0) :
    ∃ (z' : (padCx X k).X 1) (lam' : (padCx X k).X 2 →ₗ[A] A),
      (padCx X k).d 1 2 rfl z' = 0 ∧ lam' ∘ₗ (padCx X k).d 1 2 rfl = 0 ∧
      (padBothRetained RM k).R.p.f 1 1 rfl z' = (RM.R.p.f 1 1 rfl z, 0) ∧
      (∀ v : (padCx RM.Y k).X 2,
        lam' ((padBothRetained RM k).R.i.f 2 2 rfl v) =
          lam (RM.R.i.f 2 2 rfl v.1)) :=
  ⟨padCycle k z, padFunctional k lam,
    padCycle_closed k z hz, padFunctional_closed k lam hlam,
    transported_cycle RM.R k z, transported_functional RM.R k lam⟩

/-! ## A full-rank retained model has no nonempty internal disk supply -/

/-- A full-rank strict retained model cannot contain even one additional internal unit disk. -/
theorem no_internal_disks_of_full_rank {B0 B1 B2 B3 : Type}
    [Fintype B1] [Nontrivial A] [Module.Finite A (X.X 1)]
    (RM : RetainedModel X B0 B1 B2 B3)
    (hfull : Module.finrank A (X.X 1) = Fintype.card B1) {k : ℕ} (hk : 0 < k) :
    ¬ Nonempty (DiskSupply RM.R k) := by
  rintro ⟨S⟩
  have h := diskSupply_card_add_le_finrank RM S
  rw [hfull] at h
  omega

/-- At full rank, the internal disk-supply type is inhabited exactly for zero disks. -/
theorem internal_disks_iff_zero_of_full_rank {B0 B1 B2 B3 : Type}
    [Fintype B1] [Nontrivial A] [Module.Finite A (X.X 1)]
    (RM : RetainedModel X B0 B1 B2 B3)
    (hfull : Module.finrank A (X.X 1) = Fintype.card B1) (k : ℕ) :
    Nonempty (DiskSupply RM.R k) ↔ k = 0 := by
  constructor
  · intro hs
    by_contra hk
    exact no_internal_disks_of_full_rank RM hfull (Nat.pos_of_ne_zero hk) hs
  · rintro rfl
    exact ⟨{ w := fun l => Fin.elim0 l
             ψ := fun l => Fin.elim0 l
             hψ := fun j => Fin.elim0 j }⟩

/-- The count formerly requested for the full-condition shape is always obstructed at full rank,
even if the set of new places is empty. -/
theorem no_shape_disk_supply_of_full_rank (r : Fin 4 → ℕ)
    [Nontrivial A] [Module.Finite A (X.X 1)]
    (RM : RetainedModel X (Fin (r 0)) (Fin (r 1)) (Fin (r 2)) (Fin (r 3)))
    (hfull : Module.finrank A (X.X 1) = r 1) (N : Type) [Fintype N] :
    ¬ Nonempty (DiskSupply RM.R (r 0 + 1 + Fintype.card N)) :=
  no_internal_disks_of_full_rank RM (by simpa using hfull) (by omega)

/-! ## The actual finite-support cone is a separate comparison leaf -/

/-- An upper-triangular model of the actual scalar complex, with the specified old
complex and local quotients. The lower-left block is literally zero. Tex 5394–5402. -/
structure SupportConeData (C0 old : GCx A) (Q : Type) (L : Q → GCx A) where
  D : GCx A
  comparison : HomotopyEquiv D.toCC C0.toCC
  graded : ∀ n : ℤ, D.X n ≃ₗ[A] (old.X n × ((q : Q) → (L q).X n))
  upper : ∀ a b : ℤ, a + 1 = b → ((q : Q) → (L q).X a) →ₗ[A] old.X b
  differential : ∀ a b : ℤ, ∀ hab : a + 1 = b, ∀ v : D.X a,
    graded b (D.d a b hab v) =
      (old.d a b hab (graded a v).1 + upper a b hab (graded a v).2,
        fun q => (L q).d a b hab ((graded a v).2 q))

/-- Remaining arithmetic leaf: produce this comparison for the actual augmented
retained family model, actual fixed old support, and actual finite local quotients.
It is not an internal disk-supply assertion. -/
def ManuscriptSupportConeLeaf (C0 old : GCx A) (Q : Type) [Fintype Q] (L : Q → GCx A) : Prop :=
  Nonempty (SupportConeData C0 old Q L)

/-- Canonical coordinates when the local-quotient family is empty. -/
def emptyFamilyEquiv (V : Type) [AddCommGroup V] [Module A V]
    (Q : Type) [IsEmpty Q] (L : Q → Type) [∀ q, AddCommGroup (L q)] [∀ q, Module A (L q)] :
    V ≃ₗ[A] (V × ((q : Q) → L q)) :=
  LinearEquiv.ofLinearMap
    (LinearMap.id.prod (0 : V →ₗ[A] ((q : Q) → L q)))
    (LinearMap.fst A V ((q : Q) → L q))
    (LinearMap.ext fun v => by
      change (v.1, (0 : (q : Q) → L q)) = v
      refine Prod.ext ?_ ?_
      · rfl
      · funext q
        exact isEmptyElim q)
    (LinearMap.ext fun _ => rfl)

/-- Empty-support satisfiability uses the original scalar complex, without a surrogate. -/
def supportCone_empty (C0 : GCx A) (Q : Type) [IsEmpty Q] (L : Q → GCx A) :
    SupportConeData C0 C0 Q L where
  D := C0
  comparison := HomotopyEquiv.refl C0.toCC
  graded n := emptyFamilyEquiv (C0.X n) Q (fun q => (L q).X n)
  upper _ _ _ := 0
  differential a b hab v := by
    apply Prod.ext
    · change C0.d a b hab v = C0.d a b hab v + 0
      exact (add_zero _).symm
    · funext q
      exact isEmptyElim q

/-- The exact cone leaf is inhabited in the empty-family specialization of every actual input. -/
theorem manuscriptSupportConeLeaf_empty (C0 : GCx A) (Q : Type)
    [Fintype Q] [IsEmpty Q] (L : Q → GCx A) : ManuscriptSupportConeLeaf C0 C0 Q L :=
  ⟨supportCone_empty C0 Q L⟩

/-! ## Minimal comparison and matrix lifting -/

open ZInQ.Contrib.OneProof.ClearingLeaf (MatComplex MatChainMap)

/-- The actual comparison of the two minimal complexes after unit cancellations.
Tex 5404–5411. All maps and both inverse homotopies are retained. -/
structure MinimalComparison (C D : MatComplex A) where
  forward : MatChainMap C D
  backward : MatChainMap D C
  left : C.HomotopicToId (fun n => backward.mat n * forward.mat n)
  right : D.HomotopicToId (fun n => forward.mat n * backward.mat n)

/-- The remaining minimal-model leaf asks for homotopy inverse maps between the actual
minimalized augmentation and the actual minimal part of the support-cone model. -/
def ManuscriptMinimalComparisonLeaf (C D : MatComplex A) : Prop :=
  Nonempty (MinimalComparison C D)

/-- Identity comparison for any supplied actual complex; no positivity or nonzero-rank guard. -/
def minimalComparison_self (C : MatComplex A) : MinimalComparison C C where
  forward := { mat := fun _ => 1
               comm := fun _ => by simp }
  backward := { mat := fun _ => 1
                comm := fun _ => by simp }
  left := ⟨fun _ => 0, by simp, fun _ => by simp⟩
  right := ⟨fun _ => 0, by simp, fun _ => by simp⟩

/-- General guarded non-vacuity of the comparison leaf, including zero ranks. -/
theorem manuscriptMinimalComparisonLeaf_self (C : MatComplex A) :
    ManuscriptMinimalComparisonLeaf C C := ⟨minimalComparison_self C⟩

/-- The manuscript's minimal-complex argument gives degreewise equal ranks and units.
This uses an actual comparison, not an internal supply of contractible summands. -/
theorem minimalComparison_degreewise_units [IsLocalRing A] {C D : MatComplex A}
    (hC : C.IsMinimal) (hD : D.IsMinimal) (H : MinimalComparison C D) (n : ℕ) :
    ∃ e : C.rk n = D.rk n,
      IsUnit ((H.forward.mat n).submatrix id (finCongr e.symm)).det ∧
      IsUnit (H.backward.mat n * H.forward.mat n) ∧
      IsUnit (H.forward.mat n * H.backward.mat n) :=
  ZInQ.Contrib.OneProof.ClearingLeaf.homotopyEquiv_minimal_isIso
    hC hD H.forward H.backward H.left H.right n

section MatrixLift

variable {R : Type} [CommRing R]

/-- Entrywise lifting through a ring section retains an actual invertible matrix
and its inverse. This includes the coefficient section of group-ring augmentation. -/
theorem lift_invertible_matrix {ι : Type} [Fintype ι] [DecidableEq ι]
    (φ : R →+* A) (s : A →+* R) (hs : ∀ a, φ (s a) = a)
    (M : Matrix ι ι A) (hM : IsUnit M.det) :
    ∃ G H : Matrix ι ι R,
      G.map φ = M ∧ H.map φ = M⁻¹ ∧ G * H = 1 ∧ H * G = 1 ∧ IsUnit G.det := by
  refine ⟨M.map s, (M⁻¹).map s, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    exact hs (M i j)
  · ext i j
    exact hs (M⁻¹ i j)
  · rw [← Matrix.map_mul, Matrix.mul_nonsing_inv M hM]
    exact Matrix.map_one _ (map_zero s) (map_one s)
  · rw [← Matrix.map_mul, Matrix.nonsing_inv_mul M hM]
    exact Matrix.map_one _ (map_zero s) (map_one s)
  · rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hM.map s

/-- Conjugating a family differential by lifted graded coordinates makes augmentation
literally equal to the specified cone differential. Tex 5412–5416. -/
theorem conjugated_augmentation_exact {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (φ : R →+* A)
    (d : Matrix κ ι R) (D : Matrix κ ι A)
    (G0 H0 : Matrix ι ι R) (G1 : Matrix κ κ R)
    (g0 : Matrix ι ι A) (g1 : Matrix κ κ A)
    (h0 : G0.map φ = g0) (h1 : G1.map φ = g1)
    (hinv : G0 * H0 = 1) (hchain : g1 * d.map φ = D * g0) :
    (G1 * d * H0).map φ = D := by
  have hi : g0 * H0.map φ = 1 := by
    rw [← h0, ← Matrix.map_mul, hinv]
    exact Matrix.map_one _ (map_zero φ) (map_one φ)
  rw [Matrix.map_mul, Matrix.map_mul, h1, hchain, Matrix.mul_assoc, hi, Matrix.mul_one]

/-- Conjugation retains the square-zero identity whenever the middle inverse is actual. -/
theorem conjugated_differentials_square_zero {ι κ ν : Type}
    [Fintype ι] [Fintype κ] [Fintype ν] [DecidableEq κ]
    (d0 : Matrix κ ι R) (d1 : Matrix ν κ R)
    (G1 H1 : Matrix κ κ R) (G2 : Matrix ν ν R) (H0 : Matrix ι ι R)
    (hinv : H1 * G1 = 1) (hsq : d1 * d0 = 0) :
    (G2 * d1 * H1) * (G1 * d0 * H0) = 0 := by
  calc
    (G2 * d1 * H1) * (G1 * d0 * H0) = G2 * d1 * (H1 * G1) * d0 * H0 := by
      simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hinv, Matrix.mul_one, Matrix.mul_assoc G2 d1 d0, hsq,
      Matrix.mul_zero, Matrix.zero_mul]

end MatrixLift

/-- Augmented unit determinants detect units over the actual elementary binary group ring.
The assertion also covers binary dimension zero. Tex 5404–5406, 5413–5414. -/
theorem groupRing_augmented_det_unit (b : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι
      (MonoidAlgebra (PowerSeries ℤ_[2]) (Multiplicative (Fin b → ZMod 2))))
    (hG : IsUnit (G.map
      (ZInQ.Contrib.OneProof.ClearingLeaf.aug (PowerSeries ℤ_[2])
        (Multiplicative (Fin b → ZMod 2)))).det) : IsUnit G.det := by
  apply (ZInQ.Contrib.OneProof.ClearingLeaf.isUnit_iff_isUnit_aug
    ZInQ.Contrib.OneProof.ClearingLeaf.two_mem_maximalIdeal_powerSeries
    ZInQ.Contrib.OneProof.ClearingLeaf.mul_self_eq_one_signGroup G.det).mpr
  change IsUnit ((ZInQ.Contrib.OneProof.ClearingLeaf.aug (PowerSeries ℤ_[2])
    (Multiplicative (Fin b → ZMod 2))).toRingHom G.det)
  rw [RingHom.map_det]
  exact hG

/-! ## Arbitrary external contractible disk complexes

The unit disks appearing in the scalar cone need not all be in degrees one and
two. This version pads by the actual finite contractible summand, in all four
degrees, without changing the original complex in the comparison interface.
-/

/-- Direct sum of two relation-indexed complexes. -/
def directSumCx (X E : GCx A) : GCx A where
  X n := ModuleCat.of A (X.X n × E.X n)
  d a b hab := (X.d a b hab).prodMap (E.d a b hab)
  d_d a b c hab hbc v := Prod.ext
    (X.d_d a b c hab hbc v.1) (E.d_d a b c hab hbc v.2)

/-- Normalized contraction data for the external summand, not for an arithmetic model. -/
structure ContractibleDisks (E : GCx A) where
  h : ∀ a b : ℤ, b + 1 = a → E.X a →ₗ[A] E.X b
  contraction : ∀ n : ℤ, ∀ v : E.X n,
    v = E.d (n - 1) n (by omega) (h n (n - 1) (by omega) v) +
      h (n + 1) n rfl (E.d n (n + 1) rfl v)
  square_zero : ∀ a b c : ℤ, ∀ hab : b + 1 = a, ∀ hbc : c + 1 = b,
    ∀ v : E.X a, h b c hbc (h a b hab v) = 0

/-- The explicit unit-disk complex is satisfiable for every disk count, including zero. -/
def unitDiskCx (k : ℕ) : GCx A where
  X n := ModuleCat.of A (DiskIx k n → A)
  d a b _ := diskD (A := A) k a b
  d_d a b c hab hbc v := by
    by_cases hb : b = 1
    · have ha : a ≠ 1 := by omega
      rw [diskD_eq_zero k b ha]
      simp
    · rw [diskD_eq_zero k c hb]
      rfl

/-- These contraction data are proved, not a new disk-supply premise about the genuine complex. -/
def unitDiskContraction (k : ℕ) : ContractibleDisks (unitDiskCx (A := A) k) where
  h a b _ := diskH k a b
  contraction := disk_contraction k
  square_zero := diskH_square_zero k

/-- Extend a map by the identity on any external summand. -/
def directSumHom (E : GCx A) (f : GHom X Y) :
    GHom (directSumCx X E) (directSumCx Y E) where
  f a b hab := castX (directSumCx Y E) hab ∘ₗ
    (f.f a a rfl).prodMap (LinearMap.id : E.X a →ₗ[A] E.X a)
  comm a b c d hac hab hcd hbd v := by
    subst hac hbd
    change (f.f b b rfl (X.d a b hab v.1), E.d a b hab v.2) =
      (Y.d a b hcd (f.f a a rfl v.1), E.d a b hcd v.2)
    exact Prod.ext (f.comm a b a b rfl hab hcd rfl v.1) rfl

/-- Simultaneous external padding works for any disk complex, without an internal supply. -/
def directSumRetract (E : GCx A) (R : GRetract X Y) :
    GRetract (directSumCx X E) (directSumCx Y E) where
  i := directSumHom E R.i
  p := directSumHom E R.p
  h a b hab := (R.h a b hab).prodMap (0 : E.X a →ₗ[A] E.X b)
  p_i n v := by
    change (R.p.f n n rfl (R.i.f n n rfl v.1), v.2) = v
    exact Prod.ext (R.p_i n v.1) rfl
  homotopy n v := by
    change (v.1 - R.i.f n n rfl (R.p.f n n rfl v.1), v.2 - v.2) =
      (X.d (n - 1) n (by omega) (R.h n (n - 1) (by omega) v.1) +
        R.h (n + 1) n rfl (X.d n (n + 1) rfl v.1), E.d (n - 1) n (by omega) 0 + 0)
    exact Prod.ext (R.homotopy n v.1) (by simp)
  h_h a b c hab hbc v := by
    change (R.h b c hbc (R.h a b hab v.1), 0) = (0, 0)
    exact Prod.ext (R.h_h a b c hab hbc v.1) rfl
  h_i a b hab v := by
    change (R.h a b hab (R.i.f a a rfl v.1), 0) = (0, 0)
    exact Prod.ext (R.h_i a b hab v.1) rfl
  p_h a b hab v := by
    change (R.p.f b b rfl (R.h a b hab v.1), 0) = (0, 0)
    exact Prod.ext (R.p_h a b hab v.1) rfl

/-- Inclusion of the original complex into a direct sum. -/
def directSumI (X E : GCx A) : GHom X (directSumCx X E) where
  f a b hab := castX (directSumCx X E) hab ∘ₗ
    (LinearMap.id : X.X a →ₗ[A] X.X a).prod (0 : X.X a →ₗ[A] E.X a)
  comm a b c d hac hab hcd hbd v := by
    subst hac hbd
    change (X.d a b hab v, 0) = (X.d a b hcd v, E.d a b hcd 0)
    exact Prod.ext rfl (map_zero _).symm

/-- Forget only the external summand. -/
def directSumP (X E : GCx A) : GHom (directSumCx X E) X where
  f a b hab := castX X hab ∘ₗ LinearMap.fst A (X.X a) (E.X a)
  comm a b c d hac hab hcd hbd v := by
    subst hac hbd
    rfl

/-- From an arbitrary padded model to the actual X, ignoring only the external summand. -/
def directSumToOriginal (R : GRetract X Y) (E : GCx A) : GHom (directSumCx Y E) X where
  f a b hab := R.i.f a b hab ∘ₗ LinearMap.fst A (Y.X a) (E.X a)
  comm a b c d hac hab hcd hbd v := by
    subst hac hbd
    exact R.i.comm a b a b rfl hab hcd rfl v.1

/-- From the actual X to an arbitrary padded model, with zero external coordinates. -/
def originalToDirectSum (R : GRetract X Y) (E : GCx A) : GHom X (directSumCx Y E) where
  f a b hab := castX (directSumCx Y E) hab ∘ₗ
    (R.p.f a a rfl).prod (0 : X.X a →ₗ[A] E.X a)
  comm a b c d hac hab hcd hbd x := by
    subst hac hbd
    change (R.p.f b b rfl (X.d a b hab x), 0) =
      (Y.d a b hcd (R.p.f a a rfl x), E.d a b hcd 0)
    exact Prod.ext (R.p.comm a b a b rfl hab hcd rfl x) (map_zero _).symm

/-- Concrete two-composite homotopies for any external contractible summand. -/
def directSumModelEquivalence (R : GRetract X Y) (E : GCx A) (H : ContractibleDisks E) :
    GModelEquivalence X (directSumCx Y E) where
  i := directSumToOriginal R E
  p := originalToDirectSum R E
  hX := R.h
  hY a b hab := (0 : Y.X a →ₗ[A] Y.X b).prodMap (H.h a b hab)
  homotopyX n x := R.homotopy n x
  homotopyY n v := by
    change (v.1 - R.p.f n n rfl (R.i.f n n rfl v.1), v.2 - 0) =
      (Y.d (n - 1) n (by omega) 0 + 0,
        E.d (n - 1) n (by omega) (H.h n (n - 1) (by omega) v.2) +
          H.h (n + 1) n rfl (E.d n (n + 1) rfl v.2))
    rw [R.p_i]
    exact Prod.ext (by simp) (by simpa using H.contraction n v.2)

/-- An explicit contraction proves that external padding does not change homotopy type. -/
def forgetContractible (X E : GCx A) (H : ContractibleDisks E) :
    GRetract (directSumCx X E) X where
  i := directSumI X E
  p := directSumP X E
  h a b hab := (0 : X.X a →ₗ[A] X.X b).prodMap (H.h a b hab)
  p_i _ _ := rfl
  homotopy n v := by
    change (v.1 - v.1, v.2 - 0) =
      (X.d (n - 1) n (by omega) 0 + 0,
        E.d (n - 1) n (by omega) (H.h n (n - 1) (by omega) v.2) +
          H.h (n + 1) n rfl (E.d n (n + 1) rfl v.2))
    exact Prod.ext (by simp) (by simpa using H.contraction n v.2)
  h_h a b c hab hbc v := by
    change (0, H.h b c hbc (H.h a b hab v.2)) = (0, 0)
    exact Prod.ext rfl (H.square_zero a b c hab hbc v.2)
  h_i a b hab v := by
    change (0, H.h a b hab 0) = (0, 0)
    exact Prod.ext rfl (map_zero _)
  p_h _ _ _ _ := rfl

/-- The actual bases of two four-term complexes give bases of their direct sum. -/
def directSumFree {B0 B1 B2 B3 D0 D1 D2 D3 : Type} {E : GCx A}
    (b : FourFree Y B0 B1 B2 B3) (e : FourFree E D0 D1 D2 D3) :
    FourFree (directSumCx Y E) (B0 ⊕ D0) (B1 ⊕ D1) (B2 ⊕ D2) (B3 ⊕ D3) where
  e0 := (b.e0.prodCongr e.e0).trans
    (LinearEquiv.sumArrowLequivProdArrow B0 D0 A A).symm
  e1 := (b.e1.prodCongr e.e1).trans
    (LinearEquiv.sumArrowLequivProdArrow B1 D1 A A).symm
  e2 := (b.e2.prodCongr e.e2).trans
    (LinearEquiv.sumArrowLequivProdArrow B2 D2 A A).symm
  e3 := (b.e3.prodCongr e.e3).trans
    (LinearEquiv.sumArrowLequivProdArrow B3 D3 A A).symm
  lo v := Prod.ext (b.lo v.1) (e.lo v.2)
  hi v := Prod.ext (b.hi v.1) (e.hi v.2)

/-- Pad by the actual finite contractible disk complex in any of the four degrees. -/
def padByRetained {B0 B1 B2 B3 D0 D1 D2 D3 : Type}
    (RM : RetainedModel X B0 B1 B2 B3) (E : GCx A) (e : FourFree E D0 D1 D2 D3) :
    RetainedModel (directSumCx X E) (B0 ⊕ D0) (B1 ⊕ D1) (B2 ⊕ D2) (B3 ⊕ D3) where
  Y := directSumCx RM.Y E
  R := directSumRetract E RM.R
  b := directSumFree RM.b e

/-- Concrete source-pinned padding by the actual external disk complex in all four degrees. -/
def concretePadByModel {B0 B1 B2 B3 D0 D1 D2 D3 : Type}
    (RM : RetainedModel X B0 B1 B2 B3) (E : GCx A) (e : FourFree E D0 D1 D2 D3)
    (H : ContractibleDisks E) :
    HomotopyRetainedModel X (B0 ⊕ D0) (B1 ⊕ D1) (B2 ⊕ D2) (B3 ⊕ D3) where
  Y := directSumCx RM.Y E
  R := directSumModelEquivalence RM.R E H
  b := directSumFree RM.b e

/-- Pad any already retained homotopy equivalence, including a minimalized model,
without upgrading it to an unjustified strict retract. -/
def GModelEquivalence.padBy (R : GModelEquivalence X Y) (E : GCx A)
    (H : ContractibleDisks E) : GModelEquivalence X (directSumCx Y E) where
  i :=
    { f := fun a b hab => R.i.f a b hab ∘ₗ LinearMap.fst A (Y.X a) (E.X a)
      comm := by
        intro a b c d hac hab hcd hbd v
        subst hac hbd
        exact R.i.comm a b a b rfl hab hcd rfl v.1 }
  p :=
    { f := fun a b hab => castX (directSumCx Y E) hab ∘ₗ
        (R.p.f a a rfl).prod (0 : X.X a →ₗ[A] E.X a)
      comm := by
        intro a b c d hac hab hcd hbd x
        subst hac hbd
        change (R.p.f b b rfl (X.d a b hab x), 0) =
          (Y.d a b hcd (R.p.f a a rfl x), E.d a b hcd 0)
        exact Prod.ext (R.p.comm a b a b rfl hab hcd rfl x) (map_zero _).symm }
  hX := R.hX
  hY a b hab := (R.hY a b hab).prodMap (H.h a b hab)
  homotopyX n x := R.homotopyX n x
  homotopyY n v := by
    change (v.1 - R.p.f n n rfl (R.i.f n n rfl v.1), v.2 - 0) =
      (Y.d (n - 1) n (by omega) (R.hY n (n - 1) (by omega) v.1) +
        R.hY (n + 1) n rfl (Y.d n (n + 1) rfl v.1),
        E.d (n - 1) n (by omega) (H.h n (n - 1) (by omega) v.2) +
          H.h (n + 1) n rfl (E.d n (n + 1) rfl v.2))
    exact Prod.ext (R.homotopyY n v.1) (by simpa using H.contraction n v.2)

/-- Preserve the genuine source pin after minimal-model operations and external padding. -/
def HomotopyRetainedModel.padBy {B0 B1 B2 B3 D0 D1 D2 D3 : Type}
    (RM : HomotopyRetainedModel X B0 B1 B2 B3) (E : GCx A)
    (e : FourFree E D0 D1 D2 D3) (H : ContractibleDisks E) :
    HomotopyRetainedModel X (B0 ⊕ D0) (B1 ⊕ D1) (B2 ⊕ D2) (B3 ⊕ D3) where
  Y := directSumCx RM.Y E
  R := RM.R.padBy E H
  b := directSumFree RM.b e

/-- The padded finite free model still models the original genuine complex up to homotopy.
The padding may be the actual disk summand of the scalar cone, not an arbitrary rank budget. -/
def padByHomotopyModel {B0 B1 B2 B3 D0 D1 D2 D3 : Type}
    (RM : RetainedModel X B0 B1 B2 B3) (E : GCx A) (e : FourFree E D0 D1 D2 D3)
    (H : ContractibleDisks E) :
    HomotopyModel X (B0 ⊕ D0) (B1 ⊕ D1) (B2 ⊕ D2) (B3 ⊕ D3) where
  Y := directSumCx RM.Y E
  b := directSumFree RM.b e
  comparison := ((forgetContractible RM.Y E H).homotopyEquiv.symm).trans RM.R.homotopyEquiv

/-- No restrictions on arithmetic parameters or the disk ranks are added by this construction. -/
theorem padByHomotopyModel_nonempty {B0 B1 B2 B3 D0 D1 D2 D3 : Type}
    (RM : RetainedModel X B0 B1 B2 B3) (E : GCx A) (e : FourFree E D0 D1 D2 D3)
    (H : ContractibleDisks E) :
    Nonempty (HomotopyModel X (B0 ⊕ D0) (B1 ⊕ D1) (B2 ⊕ D2) (B3 ⊕ D3)) :=
  ⟨padByHomotopyModel RM E e H⟩

/-- The actual cycle extends by zero in the external summand in any disk degrees. -/
def directSumCycle (E : GCx A) (z : X.X 1) : (directSumCx X E).X 1 := (z, 0)

/-- The actual closed functional extends by projection to the genuine factor. -/
def directSumFunctional (E : GCx A) (lam : X.X 2 →ₗ[A] A) :
    (directSumCx X E).X 2 →ₗ[A] A := lam ∘ₗ LinearMap.fst A (X.X 2) (E.X 2)

/-- Every actual cycle and closed functional is retained by padding in arbitrary degrees. -/
theorem padBy_transported_data {B0 B1 B2 B3 D0 D1 D2 D3 : Type}
    (RM : RetainedModel X B0 B1 B2 B3) (E : GCx A) (e : FourFree E D0 D1 D2 D3)
    (z : X.X 1) (hz : X.d 1 2 rfl z = 0)
    (lam : X.X 2 →ₗ[A] A) (hlam : lam ∘ₗ X.d 1 2 rfl = 0) :
    (directSumCx X E).d 1 2 rfl (directSumCycle E z) = 0 ∧
    directSumFunctional E lam ∘ₗ (directSumCx X E).d 1 2 rfl = 0 ∧
    (padByRetained RM E e).R.p.f 1 1 rfl (directSumCycle E z) =
      (RM.R.p.f 1 1 rfl z, 0) ∧
    (∀ v : (directSumCx RM.Y E).X 2,
      directSumFunctional E lam ((padByRetained RM E e).R.i.f 2 2 rfl v) =
        lam (RM.R.i.f 2 2 rfl v.1)) := by
  refine ⟨?_, ?_, rfl, fun _ => rfl⟩
  · change (X.d 1 2 rfl z, E.d 1 2 rfl 0) = (0, 0)
    exact Prod.ext hz (map_zero _)
  · apply LinearMap.ext
    intro v
    change lam (X.d 1 2 rfl v.1) = 0
    exact LinearMap.congr_fun hlam v.1

/-- Equivalence of function modules over empty index types. -/
def emptyFunctionEquiv (I J : Type) [IsEmpty I] [IsEmpty J] : (I → A) ≃ₗ[A] (J → A) :=
  LinearEquiv.ofLinearMap (0 : (I → A) →ₗ[A] (J → A)) (0 : (J → A) →ₗ[A] (I → A))
    (LinearMap.ext fun _ => funext fun j => isEmptyElim j)
    (LinearMap.ext fun _ => funext fun i => isEmptyElim i)

/-- Coordinates of unit-disk generators in degree one. -/
def diskOneCoordinates (k : ℕ) : (DiskIx k 1 → A) ≃ₗ[A] (Fin k → A) where
  toFun v l := v ⟨l, Or.inl rfl⟩
  invFun v l := v l.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _v := funext fun _l => rfl
  right_inv _v := funext fun _l => rfl

/-- Coordinates of unit-disk generators in degree two. -/
def diskTwoCoordinates (k : ℕ) : (DiskIx k 2 → A) ≃ₗ[A] (Fin k → A) where
  toFun v l := v ⟨l, Or.inr rfl⟩
  invFun v l := v l.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _v := funext fun _l => rfl
  right_inv _v := funext fun _l => rfl

/-- The external disk complex is bounded finite free, including at disk count zero. -/
def unitDiskFree (k : ℕ) :
    FourFree (unitDiskCx (A := A) k) Empty (Fin k) (Fin k) Empty where
  e0 := emptyFunctionEquiv (DiskIx k 0) Empty
  e1 := diskOneCoordinates k
  e2 := diskTwoCoordinates k
  e3 := emptyFunctionEquiv (DiskIx k 3) Empty
  lo v := by
    funext l
    exact False.elim (absurd l.2 (by omega))
  hi v := by
    funext l
    exact False.elim (absurd l.2 (by omega))

/-- Explicit non-vacuity of arbitrary-degree padding on any actual retained model.
The original complex remains the same input; only the external unit disks are new. -/
theorem unitDisks_homotopyModel_nonempty {B0 B1 B2 B3 : Type}
    (RM : RetainedModel X B0 B1 B2 B3) (k : ℕ) :
    Nonempty (HomotopyModel X (B0 ⊕ Empty) (B1 ⊕ Fin k) (B2 ⊕ Fin k) (B3 ⊕ Empty)) :=
  padByHomotopyModel_nonempty RM (unitDiskCx k) (unitDiskFree k) (unitDiskContraction k)

end ZInQ.Contrib.OneProof.Ms7E3.Padding
