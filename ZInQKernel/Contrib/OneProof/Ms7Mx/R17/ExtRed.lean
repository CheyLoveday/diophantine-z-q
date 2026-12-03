import ZInQKernel.Contrib.OneProof.Ms7Mx.R17.ExtQI
import ZInQKernel.Contrib.OneProof.Ms7Mx.R17.RedGCx

/-!
# Extension of scalars of relation-indexed complexes and reductions

`E₂` applied degreewise to a complex over `ℤ₂`, its comparison with the extension of scalars of
the associated cochain complex, and the descent of a reduction `X → Y` to a degreewise bijective
chain map `E₂ X → Y`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R17.ExtRed

open CategoryTheory TensorProduct
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Contrib.RC53Assist.IntegralDuality
open ZInQ.Contrib.OneProof.Ms7Mx.R17.RedPair ZInQ.Contrib.OneProof.Ms7Mx.R17.RedGCx
open ZInQ.Contrib.OneProof.Ms7Mx.R17.ExtQI

/-- The extension of scalars functor on modules. -/
abbrev ext := ModuleCat.extendScalars (PadicInt.toZMod (p := 2))

/-- `m ↦ 1 ⊗ m`. -/
def tm (M : ModuleCat ℤ_[2]) : M →+ ext.obj M :=
  letI : Algebra ℤ_[2] (ZMod 2) := (PadicInt.toZMod (p := 2)).toAlgebra
  { toFun := fun m => ((1 : ZMod 2) ⊗ₜ[ℤ_[2]] m : ZMod 2 ⊗[ℤ_[2]] M)
    map_zero' := TensorProduct.tmul_zero _ _
    map_add' := fun _ _ => TensorProduct.tmul_add _ _ _ }

theorem tm_isRed (M : ModuleCat ℤ_[2]) : IsRed (tm M) := by
  let : Algebra ℤ_[2] (ZMod 2) := (PadicInt.toZMod (p := 2)).toAlgebra
  refine ⟨fun t => ?_, fun r m => ?_, fun m hm => ?_⟩
  · exact exists_one_tmul_eq toZMod_two_surjective (M := M) t
  · change ((1 : ZMod 2) ⊗ₜ[ℤ_[2]] (r • m) : ZMod 2 ⊗[ℤ_[2]] M) =
      PadicInt.toZMod r • ((1 : ZMod 2) ⊗ₜ[ℤ_[2]] m : ZMod 2 ⊗[ℤ_[2]] M)
    rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one,
      smul_eq_mul, mul_one]
    rfl
  · exact exists_eq_smul_of_one_tmul_eq_zero toZMod_two_surjective ker_toZMod_two hm

theorem map_tm {M N : ModuleCat ℤ_[2]} (f : M →ₗ[ℤ_[2]] N) (m : M) :
    (ext.map (ModuleCat.ofHom f)).hom (tm M m) = tm N (f m) := rfl

theorem linearMap_ext_tm {M : ModuleCat ℤ_[2]} {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    (u v : ext.obj M →ₗ[ZMod 2] V) (h : ∀ m, u (tm M m) = v (tm M m)) : u = v :=
  LinearMap.ext fun t => by
    obtain ⟨m, rfl⟩ := (tm_isRed M).surj t
    exact h m

/-- `E₂` applied degreewise. -/
def extG (X : GCx ℤ_[2]) : GCx (ZMod 2) where
  X n := ext.obj (X.X n)
  d i j h := (ext.map (ModuleCat.ofHom (X.d i j h))).hom
  d_d i j k hij hjk x := by
    obtain ⟨m, rfl⟩ := (tm_isRed (X.X i)).surj x
    rw [map_tm, map_tm, X.d_d, map_zero]

/-- `E₂` on chain maps. -/
def extH {X Y : GCx ℤ_[2]} (F : GHom X Y) : GHom (extG X) (extG Y) where
  f i j h := (ext.map (ModuleCat.ofHom (F.f i j h))).hom
  comm i i₁ j j₁ hij h₁ h₂ hj x := by
    obtain ⟨m, rfl⟩ := (tm_isRed (X.X i)).surj x
    change (ext.map (ModuleCat.ofHom (F.f i₁ j₁ hj))).hom
        ((ext.map (ModuleCat.ofHom (X.d i i₁ h₁))).hom (tm _ m)) =
      (ext.map (ModuleCat.ofHom (Y.d j j₁ h₂))).hom ((ext.map (ModuleCat.ofHom (F.f i j hij))).hom
        (tm _ m))
    rw [map_tm, map_tm, map_tm, map_tm, F.comm]

/-- The comparison of `E₂` on cochain complexes. -/
def isoCC (X : GCx ℤ_[2]) : extMap.obj X.toCC ≅ (extG X).toCC :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (fun i j hij => by
    obtain rfl : i + 1 = j := hij
    change 𝟙 _ ≫ (if h : i + 1 = i + 1 then ModuleCat.ofHom ((extG X).d i (i + 1) h) else 0) =
      ext.map (if h : i + 1 = i + 1 then ModuleCat.ofHom (X.d i (i + 1) h) else 0) ≫ 𝟙 _
    split_ifs with hh
    · rw [Category.id_comp, Category.comp_id]
      rfl
    · exact absurd rfl hh)

/-- **Quasi-isomorphisms transfer** between the two extensions. -/
theorem quasiIso_ext_iff {X Y : GCx ℤ_[2]} (F : GHom X Y) :
    QuasiIso (extMap.map (GHom.toCC F)) ↔ QuasiIso (GHom.toCC (extH F)) :=
  quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (isoCC X) (isoCC Y) (by
    ext n : 2
    rfl))

section Desc

variable {M : ModuleCat ℤ_[2]} {Y : Type} [AddCommGroup Y] [Module (ZMod 2) Y]

/-- The descent of a semilinear map along `M → E₂ M`. -/
def desc (σ : M →ₛₗ[PadicInt.toZMod (p := 2)] Y) : ext.obj M →ₗ[ZMod 2] Y :=
  letI : Algebra ℤ_[2] (ZMod 2) := (PadicInt.toZMod (p := 2)).toAlgebra
  letI : Module ℤ_[2] Y := Module.compHom Y (PadicInt.toZMod (p := 2))
  haveI : IsScalarTower ℤ_[2] (ZMod 2) Y := ⟨fun r c y => mul_smul (PadicInt.toZMod r) c y⟩
  LinearMap.liftBaseChange (ZMod 2)
    ({ toFun := σ, map_add' := σ.map_add, map_smul' := fun r x => σ.map_smulₛₗ r x } :
      M →ₗ[ℤ_[2]] Y)

theorem desc_tm (σ : M →ₛₗ[PadicInt.toZMod (p := 2)] Y) (m : M) : desc σ (tm M m) = σ m := by
  let : Algebra ℤ_[2] (ZMod 2) := (PadicInt.toZMod (p := 2)).toAlgebra
  let : Module ℤ_[2] Y := Module.compHom Y (PadicInt.toZMod (p := 2))
  have : IsScalarTower ℤ_[2] (ZMod 2) Y := ⟨fun r c y => mul_smul (PadicInt.toZMod r) c y⟩
  exact (LinearMap.liftBaseChange_tmul _ _ _ _).trans (one_smul _ _)

theorem desc_bijective (σ : M →ₛₗ[PadicInt.toZMod (p := 2)] Y) (hs : Function.Surjective σ)
    (hk : ∀ m, σ m = 0 → ∃ w, m = (2 : ℤ_[2]) • w) : Function.Bijective (desc σ) := by
  refine ⟨?_, fun y => ?_⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro t ht
    obtain ⟨m, rfl⟩ := (tm_isRed M).surj t
    rw [desc_tm] at ht
    obtain ⟨w, rfl⟩ := hk m ht
    exact (tm_isRed M).two_smul w
  · obtain ⟨m, rfl⟩ := hs y
    exact ⟨tm M m, desc_tm σ m⟩

end Desc

/-- **The descent of a reduction**, degreewise bijective. -/
def extRed {X : GCx ℤ_[2]} {Y : GCx (ZMod 2)} (r : RedHom X Y) : GHom (extG X) Y where
  f i j h := by subst h; exact desc (r.f i)
  comm i i₁ j j₁ hij h₁ h₂ hj x := by
    subst hij hj
    obtain ⟨m, rfl⟩ := (tm_isRed (X.X i)).surj x
    change desc (r.f i₁) ((ext.map (ModuleCat.ofHom (X.d i i₁ h₁))).hom (tm _ m)) =
      Y.d i i₁ h₂ (desc (r.f i) (tm _ m))
    rw [map_tm, desc_tm, desc_tm, r.comm]

theorem extRed_bijective {X : GCx ℤ_[2]} {Y : GCx (ZMod 2)} (r : RedHom X Y) (n : ℤ) :
    Function.Bijective ((extRed r).f n n rfl) :=
  desc_bijective (r.f n) (r.surj n) (r.ker n)

theorem extRed_tm {X : GCx ℤ_[2]} {Y : GCx (ZMod 2)} (r : RedHom X Y) (n : ℤ) (m : X.X n) :
    (extRed r).f n n rfl (tm _ m) = r.f n m :=
  desc_tm (r.f n) m

/-- `ℤ₂ → ℤ/2` is a reduction. -/
theorem toZMod_isRed : IsRed (PadicInt.toZMod (p := 2)).toAddMonoidHom :=
  ⟨toZMod_two_surjective, fun r s => map_mul (PadicInt.toZMod (p := 2)) r s, fun r hr => by
    have h : r ∈ RingHom.ker (PadicInt.toZMod (p := 2)) := hr
    rw [ker_toZMod_two, Ideal.mem_span_singleton'] at h
    obtain ⟨a, ha⟩ := h
    exact ⟨a, by rw [← ha, smul_eq_mul, mul_comm]⟩⟩

section DualRed

variable (P : GCx ℤ_[2]) (hP : ∀ n, Module.Free ℤ_[2] (P.X n) ∧ Module.Finite ℤ_[2] (P.X n))
  (m : ℤ)

/-- The pairing of `E₂(P^∨)` with `E₂(P)`, `(1 ⊗ φ, 1 ⊗ p) ↦ φ(p) mod 2`. -/
abbrev dualPair (k : ℤ) :=
  redPair (tm_isRed (ModuleCat.of ℤ_[2] (Module.Dual ℤ_[2] (P.X k)))) (tm_isRed (P.X k))
    toZMod_isRed LinearMap.id

/-- The reduction of a functional, `φ ↦ (1 ⊗ p ↦ φ(p) mod 2)`. -/
def redDual (n : ℤ) : (dualCx P m).X n →ₛₗ[PadicInt.toZMod (p := 2)] (dualCx (extG P) m).X n where
  toFun φ := dualPair P (m - n) (tm (ModuleCat.of ℤ_[2] (Module.Dual ℤ_[2] (P.X (m - n)))) φ)
  map_add' φ ψ := (congrArg (dualPair P (m - n))
    (map_add (tm (ModuleCat.of ℤ_[2] (Module.Dual ℤ_[2] (P.X (m - n))))) φ ψ)).trans
      (map_add _ _ _)
  map_smul' r φ := (congrArg (dualPair P (m - n))
    ((tm_isRed (ModuleCat.of ℤ_[2] (Module.Dual ℤ_[2] (P.X (m - n))))).smul r φ)).trans
      (map_smul _ _ _)

theorem redDual_apply (n : ℤ) (φ : (dualCx P m).X n) (p : P.X (m - n)) :
    asDual (redDual P m n φ) (tm _ p) = PadicInt.toZMod (asDual φ p) :=
  redPair_apply (tm_isRed (ModuleCat.of ℤ_[2] (Module.Dual ℤ_[2] (P.X (m - n)))))
    (tm_isRed (P.X (m - n))) toZMod_isRed LinearMap.id φ p

include hP in
/-- **Reduction of the dual of a finite free complex.** -/
def dualRed : RedHom (dualCx P m) (dualCx (extG P) m) where
  f := redDual P m
  comm i j h φ := dualCx_ext fun x => by
    obtain ⟨p, rfl⟩ := (tm_isRed _).surj x
    refine (redDual_apply P m j _ p).trans ?_
    rw [dualCx_d_apply]
    refine Eq.trans ?_ (dualCx_d_apply (extG P) m i j h _ _).symm
    rw [map_zsmul]
    exact congrArg _ (redDual_apply P m i φ _).symm
  surj n ψ := by
    have := (hP (m - n)).1
    have := (hP (m - n)).2
    obtain ⟨a, ha⟩ := (redPair_bijective
      (tm_isRed (ModuleCat.of ℤ_[2] (Module.Dual ℤ_[2] (P.X (m - n))))) (tm_isRed (P.X (m - n)))
      toZMod_isRed LinearMap.id ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩).2 ψ
    obtain ⟨φ, rfl⟩ := (tm_isRed _).surj a
    exact ⟨φ, ha⟩
  ker n φ hφ := by
    have := (hP (m - n)).1
    have := (hP (m - n)).2
    have h0 : dualPair P (m - n) (tm (ModuleCat.of ℤ_[2] (Module.Dual ℤ_[2] (P.X (m - n)))) φ) =
        dualPair P (m - n) 0 := by
      rw [map_zero]; exact hφ
    exact (tm_isRed _).ker φ ((redPair_bijective
      (tm_isRed (ModuleCat.of ℤ_[2] (Module.Dual ℤ_[2] (P.X (m - n))))) (tm_isRed (P.X (m - n)))
      toZMod_isRed LinearMap.id ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩).1 h0)

end DualRed

end ZInQ.Contrib.OneProof.Ms7Mx.R17.ExtRed
