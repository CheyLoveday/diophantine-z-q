import ZInQKernel.Contrib.OneProof.K16ActivePlaceErrorCone
import ZInQKernel.Contrib.OneProof.K16ActivePlaceErrorTensor
import ZInQKernel.Contrib.OneProof.K16ActivePlaceErrorLimit

/-! # Level systems of local-cone cohomology

Let `M : ℕ → DiscMod D` be a system of coefficient modules with reduction morphisms
`red n : M (n + 1) ⟶ M n`. Applying `activeConeH I i` (cohomology of the local
Hochschild–Serre cone, functorial in the coefficient):

* `errTrans I M red i n : H^i(cone(M (n+1))) →ₗ[ℤ] H^i(cone(M n))`, the transition maps, and
  `errLim I M red i = seqLim (errTrans I M red i)`, the inverse limit (lane L3's `seqLim`);
* `errTrans_isSeqHom`: a morphism of coefficient systems induces a morphism of the systems;
* `errLim_two_nsmul`, `errLim_tensor_subsingleton`: if every term is killed by `2`, so is the
  limit, and `S ⊗_ℤ lim = 0` whenever `2` is a unit in `S`;
* for a commutative ring `Λ` acting on each `M n` by `D`-endomorphisms compatibly with `red`:
  the `Λ`-module structures `errModule`, the `Λ`-linear transitions `errTransΛ`, the
  `Λ`-module limit `errLimΛ`, and `errLimΛ_tensor_subsingleton` (`S ⊗_Λ lim = 0` for a
  `Λ`-algebra `S` with `2` a unit);
* the coefficient form `M n = N n ⊗ P n` (`levelErr`), with reduction `tensMapBoth (rN n) (rP n)`
  and `Λ` acting on the factor `P n` (`tensAct`, `tensAct_comm`).
-/

open CategoryTheory Limits DerivedCategory ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.HochschildSerre ZInQ.Contrib.DiscreteTensor ZInQ.Manuscript.RC.IwasawaLimit

noncomputable section

universe w u v t

namespace ZInQ.Contrib.K16LocalCone

variable [HasDerivedCategory.{w} AddCommGrpCat.{u}]
  {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] (I : Subgroup D) [I.Normal]

section System

variable (M : ℕ → DiscMod D) (red : ∀ n, M (n + 1) ⟶ M n)

/-- The transition map `H^i(cone(M (n+1))) → H^i(cone(M n))` induced by `red n`. -/
def errTrans (i : ℤ) (n : ℕ) :
    (activeConeH I i).obj (M (n + 1)) →ₗ[ℤ] (activeConeH I i).obj (M n) :=
  ((activeConeH I i).map (red n)).hom.toIntLinearMap

lemma errTrans_apply (i : ℤ) (n : ℕ) (x : (activeConeH I i).obj (M (n + 1))) :
    errTrans I M red i n x = ((activeConeH I i).map (red n)).hom x := rfl

/-- The inverse limit `lim_n H^i(cone(M n))` (as lane L3's `seqLim`). -/
abbrev errLim (i : ℤ) : Submodule ℤ (∀ n, (activeConeH I i).obj (M n)) :=
  seqLim (errTrans I M red i)

/-- Functoriality: a morphism of coefficient systems `φ` (`red n ≫ φ n = φ (n+1) ≫ red' n`)
induces a morphism of the cohomology systems. -/
lemma errTrans_isSeqHom (i : ℤ) (M' : ℕ → DiscMod D) (red' : ∀ n, M' (n + 1) ⟶ M' n)
    (φ : ∀ n, M n ⟶ M' n) (hφ : ∀ n, red n ≫ φ n = φ (n + 1) ≫ red' n) :
    IsSeqHom (errTrans I M red i) (errTrans I M' red' i)
      (fun n => ((activeConeH I i).map (φ n)).hom.toIntLinearMap) := by
  intro n x
  change ((activeConeH I i).map (φ n)).hom (((activeConeH I i).map (red n)).hom x) =
    ((activeConeH I i).map (red' n)).hom (((activeConeH I i).map (φ (n + 1))).hom x)
  rw [← AddCommGrpCat.comp_apply, ← AddCommGrpCat.comp_apply,
    ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, hφ n]

/-- The induced map of limits. -/
def errLimMap (i : ℤ) (M' : ℕ → DiscMod D) (red' : ∀ n, M' (n + 1) ⟶ M' n)
    (φ : ∀ n, M n ⟶ M' n) (hφ : ∀ n, red n ≫ φ n = φ (n + 1) ≫ red' n) :
    errLim I M red i →ₗ[ℤ] errLim I M' red' i :=
  seqLimMap _ _ _ (errTrans_isSeqHom I M red i M' red' φ hφ)

/-- **The limit of a system of local-cone cohomology groups killed by `2` is killed by `2`.** -/
theorem errLim_two_nsmul (i : ℤ) (h : ∀ n (x : (activeConeH I i).obj (M n)), 2 • x = 0)
    (y : errLim I M red i) : 2 • y = 0 :=
  twoTorsion_seqLim_two_nsmul _ h y

/-- **`S ⊗_ℤ lim = 0`** for a commutative ring `S` in which `2` is a unit. -/
theorem errLim_tensor_subsingleton (i : ℤ)
    (h : ∀ n (x : (activeConeH I i).obj (M n)), 2 • x = 0) {S : Type t} [CommRing S]
    (h2 : IsUnit (2 : S)) : Subsingleton (TensorProduct ℤ S (errLim I M red i)) :=
  seqLim_tensor_subsingleton_int _ h h2

section Lambda

variable {Λ : Type v} [CommRing Λ] (act : ∀ n, Λ →+* End (M n))
  (hact : ∀ n a, (act (n + 1) a).asHom ≫ red n = red n ≫ (act n a).asHom)

/-- The `Λ`-module structure on `H^i(cone(M n))` from `act n`. -/
abbrev errModule (i : ℤ) (n : ℕ) : Module Λ ((activeConeH I i).obj (M n)) :=
  activeConeHModule I i (M n) (act n)

/-- The transition maps are `Λ`-linear. -/
def errTransΛ (i : ℤ) (n : ℕ) :
    @LinearMap Λ Λ _ _ (RingHom.id Λ) _ _ _ _ (errModule I M act i (n + 1))
      (errModule I M act i n) :=
  activeConeHLinearMap I i (act (n + 1)) (act n) (red n) (hact n)

lemma errTransΛ_apply (i : ℤ) (n : ℕ) (x : (activeConeH I i).obj (M (n + 1))) :
    errTransΛ I M red act hact i n x = errTrans I M red i n x := rfl

/-- The `Λ`-module inverse limit. -/
abbrev errLimΛ (i : ℤ) :
    @Submodule Λ (∀ n, (activeConeH I i).obj (M n)) _ _
      (@Pi.module ℕ (fun n => (activeConeH I i).obj (M n)) Λ _ _ (errModule I M act i)) :=
  @seqLim Λ _ (fun n => (activeConeH I i).obj (M n)) _ (errModule I M act i)
    (errTransΛ I M red act hact i)

/-- **`S ⊗_Λ lim = 0`** for the `Λ`-module limit, when every term is killed by `2` and `2` is
a unit in the `Λ`-algebra `S`. -/
theorem errLimΛ_tensor_subsingleton (i : ℤ)
    (h : ∀ n (x : (activeConeH I i).obj (M n)), 2 • x = 0) {S : Type t} [CommRing S]
    [Algebra Λ S] (h2 : IsUnit (2 : S)) :
    Subsingleton (TensorProduct Λ S (errLimΛ I M red act hact i)) :=
  @seqLim_tensor_subsingleton Λ _ (fun n => (activeConeH I i).obj (M n)) _ (errModule I M act i)
    (errTransΛ I M red act hact i) h S _ _ h2

/-- The `Λ`-module limit is killed by `2`. -/
theorem errLimΛ_two_nsmul (i : ℤ) (h : ∀ n (x : (activeConeH I i).obj (M n)), 2 • x = 0)
    (y : errLimΛ I M red act hact i) : 2 • y = 0 :=
  @twoTorsion_seqLim_two_nsmul Λ _ (fun n => (activeConeH I i).obj (M n)) _ (errModule I M act i)
    (errTransΛ I M red act hact i) h y

end Lambda

end System

section Tensor

variable (N P : ℕ → DiscMod D)

/-- **The level-`n` error term** `E_n^{(i)} = H^i(cone(N n ⊗ P n))` (used for `i = 1, 2`). -/
abbrev levelErr (i : ℤ) (n : ℕ) : AddCommGrpCat.{u} :=
  (activeConeH I i).obj (tensObj (N n) (P n))

lemma levelErr_eq (i : ℤ) (n : ℕ) :
    levelErr I N P i n = (homologyFunctor AddCommGrpCat.{u} i).obj
      (activeCone I (tensObj (N n) (P n))) := rfl

/-- The coefficient reduction `N (n+1) ⊗ P (n+1) ⟶ N n ⊗ P n` from reductions of the two
factors. -/
abbrev tensRed (rN : ∀ n, N (n + 1) ⟶ N n) (rP : ∀ n, P (n + 1) ⟶ P n) (n : ℕ) :
    tensObj (N (n + 1)) (P (n + 1)) ⟶ tensObj (N n) (P n) :=
  tensMapBoth (rN n) (rP n)

variable {Λ : Type v} [CommRing Λ]

/-- `Λ` acting on `N n ⊗ P n` through its action on the factor `P n`. -/
abbrev tensAct (actP : ∀ n, Λ →+* End (P n)) (n : ℕ) : Λ →+* End (tensObj (N n) (P n)) :=
  (tensMapSndRingHom (N n) (P n)).comp (actP n)

omit [HasDerivedCategory AddCommGrpCat.{u}] in
/-- The reduction commutes with the `Λ`-actions when the reduction of `P` does. -/
lemma tensAct_comm (rN : ∀ n, N (n + 1) ⟶ N n) (rP : ∀ n, P (n + 1) ⟶ P n)
    (actP : ∀ n, Λ →+* End (P n))
    (hrP : ∀ n a, (actP (n + 1) a).asHom ≫ rP n = rP n ≫ (actP n a).asHom) :
    ∀ n a, (tensAct N P actP (n + 1) a).asHom ≫ tensRed N P rN rP n =
      tensRed N P rN rP n ≫ (tensAct N P actP n a).asHom := fun n a =>
  tensMapBoth_comm_tensMapSnd (rN n) (rP n) (actP (n + 1) a).asHom (actP n a).asHom (hrP n a)

end Tensor

end ZInQ.Contrib.K16LocalCone
