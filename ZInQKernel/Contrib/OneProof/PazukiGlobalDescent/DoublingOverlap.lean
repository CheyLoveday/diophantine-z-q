import ZInQKernel.Contrib.AbVarBC.Main
import ZInQKernel.Contrib.OneProof.PhiAmpleIsogenyOpen
import Mathlib.Tactic.NormNum

/-!
LP4. The whole overlap of the constant-family doubling cover, over the
original kernel and the chosen parameter scheme. Uncompiled research source.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj

namespace ZInQ.PazukiGlobalDescent

open ZInQ.Contrib.AbVarBC (mulIsogeny)
open ZInQ.Contrib.AbVarBC.Tangent (mulN KerN)

variable {k : Type} [Field k] (A : PkgI3.AbVar k)

abbrev doubling : A.X ⟶ A.X := mulN A 2
abbrev kernel : Over (Spec (.of k)) := KerN A 2
abbrev kernelIncl : kernel A ⟶ A.X := pullback.fst (doubling A) η[A.X]

/-- The kernel inclusion is killed by doubling. -/
theorem kernelIncl_doubling : kernelIncl A ≫ doubling A = 1 := by
  change pullback.fst (doubling A) η[A.X] ≫ doubling A = 1
  rw [pullback.condition, toUnit_unique (pullback.snd (doubling A) η[A.X]) (toUnit _)] <;> rfl

/-- The kernel is finite by genuine scheme base change of the finite isogeny. -/
theorem kernel_finite [CharZero k] : IsFinite (kernel A).hom := by
  let p := pullback.snd (doubling A) η[A.X]
  have h := (Over.forget _).map_isPullback (IsPullback.of_hasPullback (doubling A) η[A.X])
  have hp : p.left = (kernel A).hom := by
    simpa only [Over.tensorUnit_hom, Category.comp_id] using Over.w p
  rw [← hp]
  exact MorphismProperty.of_isPullback (P := @IsFinite) h (mulIsogeny k A 2 (by decide)).1

variable (T : Over (Spec (.of k)))

abbrev cover : A.X ⊗ T ⟶ A.X ⊗ T := doubling A ⊗ₘ 𝟙 T
abbrev overlap : Over (Spec (.of k)) := A.X ⊗ (T ⊗ kernel A)
abbrev toKernelParameter : overlap A T ⟶ T ⊗ kernel A := snd _ _

private abbrev toA : overlap A T ⟶ A.X := fst _ _
private abbrev toKernel : overlap A T ⟶ kernel A := toKernelParameter A T ≫ snd _ _
private abbrev toParameter : overlap A T ⟶ T := toKernelParameter A T ≫ fst _ _

abbrev firstProjection : overlap A T ⟶ A.X ⊗ T := lift (toA A T) (toParameter A T)
abbrev secondProjection : overlap A T ⟶ A.X ⊗ T :=
  lift (toA A T * (toKernel A T ≫ kernelIncl A)) (toParameter A T)

theorem overlap_condition : firstProjection A T ≫ cover A T = secondProjection A T ≫ cover A T := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, tensorHom_fst, lift_fst_assoc, MonObj.mul_comp,
      kernelIncl_doubling, MonObj.comp_one, mul_one]
  · simp only [Category.assoc, tensorHom_snd, lift_snd_assoc, Category.comp_id]

private theorem kernel_hom_ext {Y : Over (Spec (.of k))} {p q : Y ⟶ kernel A}
    (h : p ≫ kernelIncl A = q ≫ kernelIncl A) : p = q := by
  apply pullback.hom_ext h
  exact toUnit_unique _ _

private def difference {Y : Over (Spec (.of k))} (x y : Y ⟶ A.X)
    (h : x ≫ doubling A = y ≫ doubling A) : Y ⟶ kernel A :=
  pullback.lift x y h ≫ ZInQ.Contrib.AbVarBC.MulRigidity.diffKer A (doubling A)

@[reassoc, simp]
private theorem difference_incl {Y : Over (Spec (.of k))} (x y : Y ⟶ A.X)
    (h : x ≫ doubling A = y ≫ doubling A) :
    difference A x y h ≫ kernelIncl A = x⁻¹ * y := by
  simp only [difference, ZInQ.Contrib.AbVarBC.MulRigidity.diffKer, Category.assoc,
    pullback.lift_fst, MonObj.comp_mul, GrpObj.comp_inv, pullback.lift_snd]

private theorem comp_doubling_eq {Y : Over (Spec (.of k))} {x y : Y ⟶ A.X ⊗ T}
    (h : x ≫ cover A T = y ≫ cover A T) :
    (x ≫ fst _ _) ≫ doubling A = (y ≫ fst _ _) ≫ doubling A := by
  simpa only [Category.assoc, tensorHom_fst] using
    congrArg (fun f => f ≫ fst A.X T) h

private theorem comp_parameter_eq {Y : Over (Spec (.of k))} {x y : Y ⟶ A.X ⊗ T}
    (h : x ≫ cover A T = y ≫ cover A T) : x ≫ snd _ _ = y ≫ snd _ _ := by
  simpa only [Category.assoc, tensorHom_snd, Category.comp_id] using
    congrArg (fun f => f ≫ snd A.X T) h

private def overlapLift {Y : Over (Spec (.of k))} (x y : Y ⟶ A.X ⊗ T)
    (h : x ≫ cover A T = y ≫ cover A T) : Y ⟶ overlap A T :=
  lift (x ≫ fst _ _) (lift (x ≫ snd _ _) (difference A (x ≫ fst _ _) (y ≫ fst _ _)
    (comp_doubling_eq A T h)))

/-- Unique factorization of a pair holds for arbitrary test schemes over k.
This cone represents the entire overlap. -/
theorem overlap_isPullback :
    IsPullback (firstProjection A T) (secondProjection A T) (cover A T) (cover A T) := by
  refine ⟨⟨overlap_condition A T⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => overlapLift A T s.fst s.snd s.condition) ?_ ?_ ?_⟩⟩
  · intro s
    apply CartesianMonoidalCategory.hom_ext <;> simp [overlapLift, Category.assoc]
  · intro s
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, MonObj.comp_mul, overlapLift, lift_fst_assoc,
        lift_snd_assoc, difference_incl, mul_inv_cancel_left]
    · simpa only [Category.assoc, lift_snd, overlapLift, lift_snd_assoc, lift_fst] using
        comp_parameter_eq A T s.condition
  · intro s m hm₁ hm₂
    have ha : m ≫ toA A T = s.fst ≫ fst _ _ := by
      simpa only [Category.assoc, lift_fst] using congrArg (fun f => f ≫ fst A.X T) hm₁
    have ht : m ≫ toParameter A T = s.fst ≫ snd _ _ := by
      simpa only [Category.assoc, lift_snd] using congrArg (fun f => f ≫ snd A.X T) hm₁
    have hb : (m ≫ toA A T) * (m ≫ toKernel A T ≫ kernelIncl A) = s.snd ≫ fst _ _ := by
      simpa only [Category.assoc, lift_fst, MonObj.comp_mul] using
        congrArg (fun f => f ≫ fst A.X T) hm₂
    apply CartesianMonoidalCategory.hom_ext
    · simpa only [overlapLift, lift_fst] using ha
    · apply CartesianMonoidalCategory.hom_ext
      · simpa only [Category.assoc, overlapLift, lift_snd_assoc, lift_fst] using ht
      · apply kernel_hom_ext A
        have hk : m ≫ toKernel A T ≫ kernelIncl A =
            (s.fst ≫ fst A.X T)⁻¹ * (s.snd ≫ fst A.X T) := by
          rw [← ha, ← hb, inv_mul_cancel_left]
        simpa only [Category.assoc, overlapLift, lift_snd_assoc,
          difference_incl] using hk

theorem overlap_isPullback_scheme :
    IsPullback (firstProjection A T).left (secondProjection A T).left (cover A T).left (cover A T).left :=
  (Over.forget _).map_isPullback (overlap_isPullback A T)

/-- The represented overlap is the chosen self-pullback in Scheme. -/
def overlapIso :
    (overlap A T).left ≅ pullback (cover A T).left (cover A T).left :=
  (overlap_isPullback_scheme A T).isoPullback

private theorem kernel_square {Y : Over (Spec (.of k))} (x : Y ⟶ kernel A) :
    (x ≫ kernelIncl A) * (x ≫ kernelIncl A) = 1 := by
  calc
    _ = (x ≫ kernelIncl A) ^ 2 := (pow_two _).symm
    _ = (x ≫ kernelIncl A) ≫ doubling A :=
      (ZInQ.Contrib.AbVarBC.comp_natCast_hom A (x ≫ kernelIncl A) 2).symm
    _ = 1 := by rw [Category.assoc, kernelIncl_doubling, MonObj.comp_one]

/-- In kernel coordinates the swap is (a,h,t) ↦ (a+h,h,t). -/
def swap : overlap A T ⟶ overlap A T :=
  lift (toA A T * (toKernel A T ≫ kernelIncl A)) (toKernelParameter A T)

@[reassoc, simp]
theorem swap_toKernelParameter :
    swap A T ≫ toKernelParameter A T = toKernelParameter A T := lift_snd _ _

@[reassoc, simp]
theorem swap_first : swap A T ≫ firstProjection A T = secondProjection A T := by
  simp only [comp_lift, swap, lift_fst, Category.assoc, lift_snd_assoc]

@[reassoc, simp]
theorem swap_second : swap A T ≫ secondProjection A T = firstProjection A T := by
  simp only [comp_lift, MonObj.comp_mul, Category.assoc, swap_toKernelParameter_assoc]
  rw [show swap A T ≫ toA A T = toA A T * (toKernel A T ≫ kernelIncl A) from lift_fst _ _,
    mul_assoc, kernel_square, mul_one]

/-- The square with the projections to A is cartesian. -/
private theorem cover_baseChange :
    IsPullback (fst A.X T) (cover A T) (doubling A) (fst A.X T) := by
  refine ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => lift s.fst (s.snd ≫ snd A.X T)) ?_ ?_ ?_⟩⟩
  · intro s
    exact lift_fst _ _
  · intro s
    apply CartesianMonoidalCategory.hom_ext
    · simpa only [Category.assoc, tensorHom_fst, lift_fst_assoc] using s.condition
    · simp
  · intro s m h₁ h₂
    exact CartesianMonoidalCategory.hom_ext _ _ (h₁.trans (lift_fst _ _).symm) (by
      simpa only [Category.assoc, tensorHom_snd, Category.comp_id, lift_snd] using
        congrArg (fun f => f ≫ snd A.X T) h₂)

/-- The actual family cover is fpqc for the algebraically closed char-zero field
used by the spread argument. -/
theorem cover_fpqc [IsAlgClosed k] [CharZero k] :
    Sieve.ofArrows (fun _ : PUnit.{1} => (A.X ⊗ T).left)
      (fun _ => (cover A T).left) ∈ Scheme.fpqcTopology (A.X ⊗ T).left := by
  have hdouble : doubling A = PicDict.AC.mul A 2 := by
    simpa only [Category.id_comp, PicDict.AC.mul] using
      ZInQ.Contrib.AbVarBC.comp_natCast_hom A (𝟙 A.X) 2
  obtain ⟨hE, hS, hP⟩ := PhiSurj.AVDesc.mul_props A 2 (by norm_num : (2 : k) ≠ 0)
  rw [← hdouble] at hE hS hP
  have hsquare := (Over.forget _).map_isPullback (cover_baseChange A T)
  haveI : Etale (cover A T).left :=
    MorphismProperty.of_isPullback (P := @Etale) hsquare hE
  haveI : Surjective (cover A T).left :=
    MorphismProperty.of_isPullback (P := @Surjective) hsquare hS
  haveI : IsProper (cover A T).left :=
    MorphismProperty.of_isPullback (P := @IsProper) hsquare hP
  change Sieve.generate (Presieve.ofArrows _ _) ∈ _
  rw [Presieve.ofArrows_pUnit]
  exact Precoverage.generate_mem_toGrothendieck (Scheme.Hom.singleton_mem_fpqcPrecoverage _)

end ZInQ.PazukiGlobalDescent
