import ZInQKernel.Contrib.OneProof.RC.Even.E5MinIso

/-!
# Base change of a level model (E5 (iv), PROVED; replaces the cited Nekovář 8.4.8)

`quasiIso_baseChange` (PROVED): let `R` be Noetherian, `f : R →+* S` a ring homomorphism with `S`
finite over `R`, and `φ : P ⟶ K` a quasi-isomorphism of complexes of flat `R`-modules with a
uniform bound (`H^i(− ⊗ M) = 0` for `i > N` and all finite `M`, on both sides). Then the base change
`S ⊗_R φ` (`baseChangeComplex`) is a quasi-isomorphism.

This is the derived base change of Nekovář, *Selmer complexes*, 8.4.8.1(ii) / 8.4.8.3, in the form
used here: applied to `φ : twoTermComplex D ⟶ K` and composed with lane (c)'s `bcTwoTermHom`, it
identifies `twoTermComplex (D.map f)` with `S ⊗ K`, for every finite coefficient ring `S`
(quotients `R_k → R_j`, and `R_k → 𝒪/2^n` along a character, so twists need no separate step).

Proof: restriction of scalars along `f` preserves homology and reflects isomorphisms, and
`res_f (S ⊗_R M) ≅ M ⊗_R S` naturally (`resExtIso`), so the claim is the way-out theorem
`tcxMap_quasiIso` at the finite module `M = S`.

No local instances.
-/

noncomputable section

open CategoryTheory MonoidalCategory ZInQ.Manuscript.RC.Even.AppE

namespace ZInQ.Manuscript.RC.Even.E5

section BaseChange

variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)

/-- `S` as an `R`-module. -/
abbrev resS : ModuleCat.{0} R := (ModuleCat.restrictScalars f).obj (ModuleCat.of S S)

/-- `res_f (S ⊗_R M) ≃ M ⊗_R S`, `R`-linearly. -/
def resExtEquiv (M : ModuleCat.{0} R) :
    (ModuleCat.restrictScalars f).obj ((ModuleCat.extendScalars f).obj M) ≃ₗ[R]
      TensorProduct R M (resS f) where
  toFun x := TensorProduct.comm R (resS f) M x
  invFun y := (TensorProduct.comm R (resS f) M).symm y
  map_add' x y := map_add _ x y
  map_smul' r x := (TensorProduct.comm R (resS f) M).map_smul r x
  left_inv x := (TensorProduct.comm R (resS f) M).symm_apply_apply x
  right_inv y := (TensorProduct.comm R (resS f) M).apply_symm_apply y

/-- The identity `S ⊗_R M → res_f (S ⊗_R M)`. -/
def resExtId (M : ModuleCat.{0} R) :
    TensorProduct R (resS f) M →ₗ[R]
      (ModuleCat.restrictScalars f).obj ((ModuleCat.extendScalars f).obj M) where
  toFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem resExtEquiv_naturality {M M' : ModuleCat.{0} R} (g : M ⟶ M')
    (x : (ModuleCat.restrictScalars f).obj ((ModuleCat.extendScalars f).obj M)) :
    resExtEquiv f M'
        (((ModuleCat.restrictScalars f).map ((ModuleCat.extendScalars f).map g)).hom x) =
      LinearMap.rTensor (resS f) g.hom (resExtEquiv f M x) := by
  have key : ((resExtEquiv f M').toLinearMap ∘ₗ
      ((ModuleCat.restrictScalars f).map ((ModuleCat.extendScalars f).map g)).hom) ∘ₗ resExtId f M =
      (LinearMap.rTensor (resS f) g.hom ∘ₗ (resExtEquiv f M).toLinearMap) ∘ₗ resExtId f M := by
    refine TensorProduct.ext' fun s m => ?_
    have h1 : ((ModuleCat.restrictScalars f).map ((ModuleCat.extendScalars f).map g)).hom
        (resExtId f M (s ⊗ₜ[R] m)) = resExtId f M' (s ⊗ₜ[R] g.hom m) :=
      ModuleCat.ExtendScalars.map_tmul f g s m
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [h1]
    exact (TensorProduct.comm_tmul R (resS f) M' s (g.hom m)).trans
      (congrArg (LinearMap.rTensor (resS f) g.hom) (TensorProduct.comm_tmul R (resS f) M s m)).symm
  exact LinearMap.congr_fun key x

/-- `res_f (S ⊗_R X) ≅ X ⊗_R S`, termwise, as complexes. -/
def resExtCxIso (X : CochainComplex (ModuleCat.{0} R) ℤ) :
    ((ModuleCat.restrictScalars f).mapHomologicalComplex _).obj (baseChangeComplex f X) ≅
      tcx X (resS f) :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (resExtEquiv f (X.X n)).toModuleIso)
    (fun n m _ => by
      refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
      exact (resExtEquiv_naturality f (X.d n m) x).symm)

variable [IsNoetherianRing R]

/-- **Base change of a quasi-isomorphism to a finite coefficient ring** (PROVED). -/
theorem quasiIso_baseChange {P K : CochainComplex (ModuleCat.{0} R) ℤ} (φ : P ⟶ K) [QuasiIso φ]
    (hP : ∀ n, Module.Flat R (P.X n)) (hK : ∀ n, Module.Flat R (K.X n)) (N : ℤ)
    (hPb : ∀ M : ModuleCat.{0} R, Module.Finite R M → ∀ i, N < i →
      Subsingleton ((tcx P M).homology i))
    (hKb : ∀ M : ModuleCat.{0} R, Module.Finite R M → ∀ i, N < i →
      Subsingleton ((tcx K M).homology i))
    (hS : Module.Finite R (resS f)) :
    QuasiIso (((ModuleCat.extendScalars f).mapHomologicalComplex _).map φ) := by
  have hq := tcxMap_quasiIso φ hP hK N hPb hKb (resS f) hS
  rw [← HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ (ModuleCat.restrictScalars f)]
  refine (quasiIso_iff_of_arrow_mk_iso _ (tcxMap φ (resS f))
    (Arrow.isoMk (resExtCxIso f P) (resExtCxIso f K) ?_)).2 hq
  ext n : 1
  refine ModuleCat.hom_ext (LinearMap.ext fun (x : (ModuleCat.restrictScalars f).obj
    ((ModuleCat.extendScalars f).obj (P.X n))) => ?_)
  exact (resExtEquiv_naturality f (φ.f n) x).symm

end BaseChange

end ZInQ.Manuscript.RC.Even.E5
