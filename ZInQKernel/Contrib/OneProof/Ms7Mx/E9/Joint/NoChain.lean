import ZInQKernel.Contrib.OneProof.Ms7Mx.E9.Joint.Scale

/-!
# Joint witness (B): scaling the start pins of the no-chain cores

The shape, the retained stages and the retained starting states of the no-chain cores
(`Ms7Mx.E9.noChainCoreOf`) do not depend on the start pins: `exists_ncShape` states nothing about
them, so its chosen witness is the same for every pin family; only the retained functional `λ`
(`ncLam`) reads the pins. Scaling the trace `tr` of every pin by a stage scalar scales `λ`, hence
the primitive functional of the stage chains modulo the stage ideal, hence the primitive coordinate
of the limit chain (`Joint.fracChain_chainV_scale`):

* `pinScale` (definition): the pin with its trace multiplied by a scalar;
* `scalePins` (definition): every pin scaled by the reduction of one `t ∈ Λ`;
* `ncLam_scalePins` (PROVED): `λ` scales;
* `ncC_scalePins`, `ncC_lP0_scalePins` (PROVED): the stage chains agree except in the
  primitive functional, which scales modulo the stage ideal;
* **`noChainCoreOf_uP_scalePins`** (PROVED): `u′(scaled pins) = t · u′(pins)`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E9.Joint

open Filter IsLocalRing NumberField IsDedekindDomain
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.Limits
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx selCx)
open ZInQ.Contrib.CloudB3RC53.CommonCoordinate (pairedFun)
open ZInQ.Contrib.CloudB3E2.NormCochain (stageIsoA)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf (CompanionFact)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.StartShape (MovingPrimesSplit)
open ZInQ.Contrib.OneProof.Ms7E9 (NoChainPres cx0 st0Mat)
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain (NoChainCore)
open ZInQ.Contrib.OneProof.Ms4Repair (CCLData)
open ZInQ.Contrib.OneProof.Ms7Mx.E9 (StartPin0 NoChainInputs NoChainPrints noChainPresOf ncLam
  ncShape ncGs ncSt ncC noChainCoreOf)
open scoped Classical
open scoped PowerSeries.WithPiTopology

attribute [local instance] acoefTop acoefTop_discrete stageIsoA

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {F : Family} {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}

/-- **A start pin with its trace multiplied by a scalar** (the class, the pairing and the paired
class kept). Definition. -/
def pinScale {N : NoChainPres C D F x G.toFamily} {s : ℕ} (P : StartPin0 N s)
    (a : StageRing s) : StartPin0 N s where
  R := { P.R with
    tr := a • P.R.tr
    htr := fun y => by rw [LinearMap.smul_apply, P.R.htr y, smul_zero] }
  hzP := P.hzP

/-- **Every pin scaled by the reduction of `t ∈ Λ`.** Definition. -/
def scalePins {N : NoChainPres C D F x G.toFamily} (P : ∀ s, StartPin0 N s) (t : LamI) :
    ∀ s, StartPin0 N s :=
  fun s => pinScale (P s) (Ideal.Quotient.mk (stageIdeal s) t)

/-- A lift along the stage quotient of a product with `t` is `t` times a lift, modulo the stage
ideal. PROVED. -/
theorem lift_sub_mem (s : ℕ) (hπ : Function.Surjective (Ideal.Quotient.mk (stageIdeal s)))
    (t : LamI) {y y' : StageRing s} (h : y' = Ideal.Quotient.mk (stageIdeal s) t * y) :
    Function.surjInv hπ y' - t * Function.surjInv hπ y ∈ stageIdeal s := by
  rw [← Ideal.Quotient.eq, map_mul, Function.surjInv_eq hπ, Function.surjInv_eq hπ, h]

/-- The primitive functional of a patched starting state is linear in the patched functional.
PROVED. -/
theorem st0Mat_cmPatch_lP0 {A : Type} [CommRing A] {m0 m1 m2 : ℕ} {X : GCx A}
    (st : CMState m0 m1 m2 X 0) (z : X.X 1) (hz : X.d 1 2 rfl z = 0)
    (lam lam' : X.X 2 →ₗ[A] A) (hlam : lam ∘ₗ X.d 1 2 rfl = 0)
    (hlam' : lam' ∘ₗ X.d 1 2 rfl = 0) (c : A) (hl : lam' = c • lam) :
    (st0Mat (ZInQ.Contrib.OneProof.Ms7Mx.E9.cmPatch st z hz lam' hlam')).lP0 =
      c • (st0Mat (ZInQ.Contrib.OneProof.Ms7Mx.E9.cmPatch st z hz lam hlam)).lP0 := by
  subst hl
  rfl

section Build

variable (I : NoChainInputs (D := D) (x := x) G) (cd : CCLData C) (hcomp : CompanionFact D)
  (hrk : ∀ t, ¬ ((G.r (t + 1) : ℕ) : ℤ) ∣ D.kfin)
  (P : ∀ s, StartPin0 (noChainPresOf I) s)
  (pr : NoChainPrints) (hsplit : MovingPrimesSplit G.toFamily) (U : Ultrafilter ℕ)
  (hU : (U : Filter ℕ) ≤ cofinite) (t : LamI)

/-- **The retained functionals of the scaled pins are the scaled retained functionals.**
PROVED. -/
theorem ncLam_scalePins (s : ℕ) :
    ncLam I (scalePins P t) s = Ideal.Quotient.mk (stageIdeal s) t • ncLam I P s :=
  LinearMap.ext fun _ => rfl

/-- **The stage chains of the scaled pins agree with those of the pins except in the primitive
functional.** PROVED. -/
theorem ncC_scalePins (s : ℕ) :
    ncC I cd hcomp hrk (scalePins P t) pr hsplit U hU s =
      withLP0 (ncC I cd hcomp hrk P pr hsplit U hU s)
        (ncC I cd hcomp hrk (scalePins P t) pr hsplit U hU s).lP0 := by
  by_cases h : s ∈ ncGs I cd hcomp hrk P pr hsplit U hU
  · have h' : s ∈ ncGs I cd hcomp hrk (scalePins P t) pr hsplit U hU := h
    unfold ncC
    rw [dite_eq_left_of_eq_true (eq_true h'), dite_eq_left_of_eq_true (eq_true h)]
    rfl
  · have h' : s ∉ ncGs I cd hcomp hrk (scalePins P t) pr hsplit U hU := h
    unfold ncC
    rw [dite_eq_right_of_eq_false (eq_false h'), dite_eq_right_of_eq_false (eq_false h)]
    rfl

/-- **The primitive functional of the stage chains of the scaled pins is `t` times that of the
pins, modulo the stage ideal.** PROVED. -/
theorem ncC_lP0_scalePins (s : ℕ) (a : cD2 (ncShape I cd hcomp hrk P pr hsplit U hU).2.1
      (ncShape I cd hcomp hrk P pr hsplit U hU).2.2 0) :
    (ncC I cd hcomp hrk (scalePins P t) pr hsplit U hU s).lP0 a -
        t * (ncC I cd hcomp hrk P pr hsplit U hU s).lP0 a ∈ stageIdeal s := by
  by_cases h : s ∈ ncGs I cd hcomp hrk P pr hsplit U hU
  · have h' : s ∈ ncGs I cd hcomp hrk (scalePins P t) pr hsplit U hU := h
    unfold ncC
    rw [dite_eq_left_of_eq_true (eq_true h'), dite_eq_left_of_eq_true (eq_true h)]
    exact lift_sub_mem s _ t (congrFun (st0Mat_cmPatch_lP0 _ _ _ _ _ _ _ _
      (ncLam_scalePins I P t s)) a)
  · have h' : s ∉ ncGs I cd hcomp hrk (scalePins P t) pr hsplit U hU := h
    unfold ncC
    rw [dite_eq_right_of_eq_false (eq_false h'), dite_eq_right_of_eq_false (eq_false h)]
    show (0 : LamI) - t * 0 ∈ stageIdeal s
    rw [mul_zero, sub_zero]
    exact Ideal.zero_mem _

/-- **Scaling the start pins by `t ∈ Λ` scales the primitive coordinate of the no-chain core by
`t`.** PROVED. -/
theorem noChainCoreOf_uP_scalePins :
    (noChainCoreOf I cd hcomp hrk (scalePins P t) pr hsplit U hU).uP =
      lamToF t * (noChainCoreOf I cd hcomp hrk P pr hsplit U hU).uP :=
  fracChain_chainV_scale (ncC I cd hcomp hrk P pr hsplit U hU)
    (ncC I cd hcomp hrk (scalePins P t) pr hsplit U hU) hU t
    (ncC_scalePins I cd hcomp hrk P pr hsplit U hU t)
    (Eventually.of_forall fun s a => ncC_lP0_scalePins I cd hcomp hrk P pr hsplit U hU t s a) _ _

end Build

end ZInQ.Contrib.OneProof.Ms7Mx.E9.Joint
