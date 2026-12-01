import ZInQKernel.Contrib.OneProof.MsFamilySelmer.FamilyCochains
import ZInQKernel.Contrib.OneProof.RC.Limits.GradedModel

/-!
# Residual cohomology along a surjective semilinear chain map with kernel `ker(φ) · X`

Manuscript `diophantine_zq.tex`, Lemma `ex:limits-inner-limit` (tex 4391–4451: finite free models
need finite residual cohomology), tex 3430–3440 (the family complex specialises to the address
complex: `famCx ⊗_x A_s ≅ stagedCx` degreewise).

Let `φ : R →+* A` be a surjective homomorphism of local rings and `F : X → Y` a `φ`-semilinear
chain map of complexes which is surjective in every degree with kernel inside `ker(φ) · Xⁿ`. Then
`φ` is local, it induces an isomorphism `k_R ≅ k_A` of residue fields, and
`k_R ⊗_R Xⁿ → k_A ⊗_A Yⁿ`, `r ⊗ u ↦ r̄ ⊗ F u`, is a semilinear bijection (its inverse sends
`a ⊗ F u` to `a ⊗ u`; this is well defined because `ker(φ) ⊆ 𝔪_R` kills `k_R`). These bijections
commute with the residual differentials, so they induce semilinear bijections of the residual
cohomology `Hⁿ(k ⊗ X) ≅ Hⁿ(k ⊗ Y)`.

* `isLocalHom_of_surjective`, `resEquiv` (PROVED, definition): `φ` is local and
  `k_R ≃+* k_A`;
* `resTensorEquiv` (definition, PROVED bijective): `k_R ⊗_R M ≃ₛₗ k_A ⊗_A N` for a surjective
  semilinear `f : M → N` with kernel inside `ker(φ) · M`;
* `subqEquiv` (definition): semilinear equivalences commuting with two composable maps induce one
  of the subquotients `ker / im`;
* **`residualCohomologySemiEquiv`** (definition): `Hⁿ(k_R ⊗ X) ≃ₛₗ[k_R ≅ k_A] Hⁿ(k_A ⊗ Y)`;
* **`residual_finite_iff`**, **`residual_finrank_eq`** (PROVED): finiteness of the residual
  cohomology transfers in both directions and the residual ranks agree.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Retained

open IsLocalRing TensorProduct
open ZInQ.Manuscript.RC.Limits (residualCohomologyAt residualDiff subquotientOf)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx)
open ZInQ.Manuscript.RC.MsFamilySelmer (GSHom)

/-! ### Subquotients along semilinear equivalences -/

section Subquotient

variable {k k' : Type*} [Ring k] [Ring k'] {σ : k →+* k'}
  {V W Z V' W' Z' : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup Z] [Module k Z] [AddCommGroup V'] [Module k' V'] [AddCommGroup W'] [Module k' W']
  [AddCommGroup Z'] [Module k' Z']
  (f : V →ₗ[k] W) (g : W →ₗ[k] Z) (f' : V' →ₗ[k'] W') (g' : W' →ₗ[k'] Z')

/-- **The map of subquotients `ker g / im f → ker g' / im f'`** induced by semilinear maps
commuting with `f, f'` and `g, g'`. Kind: definition. -/
def subqMap (eV : V →ₛₗ[σ] V') (eW : W →ₛₗ[σ] W') (eZ : Z →ₛₗ[σ] Z')
    (hf : ∀ v, eW (f v) = f' (eV v)) (hg : ∀ w, eZ (g w) = g' (eW w)) :
    subquotientOf f g →ₛₗ[σ] subquotientOf f' g' :=
  Submodule.mapQ _ _ ((eW.comp (LinearMap.ker g).subtype).codRestrict (LinearMap.ker g')
      (fun w => by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, ← hg,
          LinearMap.mem_ker.1 w.2, map_zero]))
    (by
      rintro ⟨w, hw⟩ hr
      rw [Submodule.mem_comap, Submodule.subtype_apply, LinearMap.mem_range] at hr
      obtain ⟨v, hv⟩ := hr
      show eW w ∈ LinearMap.range f'
      exact ⟨eV v, by rw [← hf, hv]⟩)

theorem subqMap_mk (eV : V →ₛₗ[σ] V') (eW : W →ₛₗ[σ] W') (eZ : Z →ₛₗ[σ] Z')
    (hf : ∀ v, eW (f v) = f' (eV v)) (hg : ∀ w, eZ (g w) = g' (eW w))
    (w : LinearMap.ker g) :
    subqMap f g f' g' eV eW eZ hf hg (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk ⟨eW w, by
        rw [LinearMap.mem_ker, ← hg, LinearMap.mem_ker.1 w.2, map_zero]⟩ := rfl

/-- Two maps of subquotients compose to the identity when the middle maps do. Kind: PROVED. -/
theorem subqMap_comp {σ' : k' →+* k} (eV : V →ₛₗ[σ] V') (eW : W →ₛₗ[σ] W') (eZ : Z →ₛₗ[σ] Z')
    (hf : ∀ v, eW (f v) = f' (eV v)) (hg : ∀ w, eZ (g w) = g' (eW w))
    (eV' : V' →ₛₗ[σ'] V) (eW' : W' →ₛₗ[σ'] W) (eZ' : Z' →ₛₗ[σ'] Z)
    (hf' : ∀ v, eW' (f' v) = f (eV' v)) (hg' : ∀ w, eZ' (g' w) = g (eW' w))
    (hW : ∀ w, eW' (eW w) = w) (q : subquotientOf f g) :
    subqMap f' g' f g eV' eW' eZ' hf' hg' (subqMap f g f' g' eV eW eZ hf hg q) = q := by
  induction q using Submodule.Quotient.induction_on with
  | H w =>
    rw [subqMap_mk, subqMap_mk]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (hW w))

/-- The ring homomorphisms of a ring isomorphism are inverse (the reverse pair). Kind: PROVED. -/
theorem ringHomInvPair_symm' {K K' : Type*} [Semiring K] [Semiring K'] (e : K ≃+* K') :
    RingHomInvPair (e.symm : K' →+* K) (e : K →+* K') :=
  @RingHomInvPair.symm _ _ _ _ _ _ (RingHomInvPair.of_ringEquiv e)

attribute [local instance] RingHomInvPair.of_ringEquiv ringHomInvPair_symm'

variable {K K' : Type*} [Field K] [Field K'] (e : K ≃+* K')
  {V W Z V' W' Z' : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup Z] [Module K Z] [AddCommGroup V'] [Module K' V'] [AddCommGroup W'] [Module K' W']
  [AddCommGroup Z'] [Module K' Z']
  (f : V →ₗ[K] W) (g : W →ₗ[K] Z) (f' : V' →ₗ[K'] W') (g' : W' →ₗ[K'] Z')

/-- **Semilinear equivalences commuting with `f, f'` and `g, g'` induce a semilinear equivalence
of the subquotients.** Kind: definition. -/
def subqEquiv (eV : V ≃ₛₗ[(e : K →+* K')] V') (eW : W ≃ₛₗ[(e : K →+* K')] W')
    (eZ : Z ≃ₛₗ[(e : K →+* K')] Z')
    (hf : ∀ v, eW (f v) = f' (eV v)) (hg : ∀ w, eZ (g w) = g' (eW w)) :
    subquotientOf f g ≃ₛₗ[(e : K →+* K')] subquotientOf f' g' :=
  have hf' : ∀ v, eW.symm (f' v) = f (eV.symm v) := fun v =>
    eW.injective (by rw [LinearEquiv.apply_symm_apply, hf, LinearEquiv.apply_symm_apply])
  have hg' : ∀ w, eZ.symm (g' w) = g (eW.symm w) := fun w =>
    eZ.injective (by rw [LinearEquiv.apply_symm_apply, hg, LinearEquiv.apply_symm_apply])
  { subqMap f g f' g' eV.toLinearMap eW.toLinearMap eZ.toLinearMap hf hg with
    invFun := subqMap f' g' f g eV.symm.toLinearMap eW.symm.toLinearMap eZ.symm.toLinearMap
      hf' hg'
    left_inv := fun q => subqMap_comp f g f' g' _ _ _ hf hg _ _ _ hf' hg'
      (fun w => eW.symm_apply_apply w) q
    right_inv := fun q => subqMap_comp f' g' f g _ _ _ hf' hg' _ _ _ hf hg
      (fun w => eW.apply_symm_apply w) q }

end Subquotient

/-! ### Fields along a semilinear equivalence -/

section Fields

universe u

attribute [local instance] RingHomInvPair.of_ringEquiv ringHomInvPair_symm'

variable {K K' : Type*} [Field K] [Field K'] (e : K ≃+* K') {V V' : Type u} [AddCommGroup V]
  [Module K V] [AddCommGroup V'] [Module K' V']

/-- A semilinear equivalence along a field isomorphism preserves the rank. Kind: PROVED. -/
theorem rank_eq_of_semiEquiv (j : V ≃ₛₗ[(e : K →+* K')] V') :
    Module.rank K V = Module.rank K' V' :=
  rank_eq_of_equiv_equiv e j.toAddEquiv e.bijective fun r m => j.map_smulₛₗ r m

/-- It preserves finiteness, in both directions. Kind: PROVED. -/
theorem finite_iff_of_semiEquiv (j : V ≃ₛₗ[(e : K →+* K')] V') : Module.Finite K V ↔ Module.Finite K' V' := by
  rw [← Module.rank_lt_aleph0_iff, ← Module.rank_lt_aleph0_iff, rank_eq_of_semiEquiv e j]

/-- It preserves `finrank`. Kind: PROVED. -/
theorem finrank_eq_of_semiEquiv (j : V ≃ₛₗ[(e : K →+* K')] V') : Module.finrank K V = Module.finrank K' V' := by
  unfold Module.finrank
  rw [rank_eq_of_semiEquiv e j]

end Fields

/-! ### The residue field isomorphism of a surjection of local rings -/

section Local

attribute [local instance] RingHomInvPair.of_ringEquiv ringHomInvPair_symm'

variable {R A : Type} [CommRing R] [CommRing A] [IsLocalRing R] [IsLocalRing A]
  (φ : R →+* A) (hφ : Function.Surjective φ)

include hφ in
/-- The maximal ideal of `R` is the preimage of that of `A`. Kind: PROVED. -/
theorem comap_maximalIdeal_of_surjective : (maximalIdeal A).comap φ = maximalIdeal R :=
  IsLocalRing.eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective φ hφ)

include hφ in
/-- **A surjection of local rings is local.** Kind: PROVED. -/
theorem isLocalHom_of_surjective : IsLocalHom φ := by
  refine ⟨fun a ha => ?_⟩
  by_contra h
  have h1 : a ∈ maximalIdeal R := (mem_maximalIdeal a).2 h
  rw [← comap_maximalIdeal_of_surjective φ hφ, Ideal.mem_comap, mem_maximalIdeal] at h1
  exact h1 ha

/-- **The isomorphism of residue fields** `k_R ≃+* k_A` induced by a surjection of local rings.
Kind: definition. -/
def resEquiv : ResidueField R ≃+* ResidueField A :=
  haveI := isLocalHom_of_surjective φ hφ
  RingEquiv.ofBijective (ResidueField.map φ)
    ⟨(ResidueField.map φ).injective, fun y => by
      obtain ⟨a, rfl⟩ := residue_surjective y
      obtain ⟨r, rfl⟩ := hφ a
      exact ⟨residue R r, ResidueField.map_residue φ r⟩⟩

theorem resEquiv_residue (r : R) : resEquiv φ hφ (residue R r) = residue A (φ r) :=
  haveI := isLocalHom_of_surjective φ hφ
  ResidueField.map_residue φ r

theorem resEquiv_symm_residue (r : R) : (resEquiv φ hφ).symm (residue A (φ r)) = residue R r := by
  rw [RingEquiv.symm_apply_eq, resEquiv_residue]

theorem resEquiv_smul (a : R) (r : ResidueField R) :
    resEquiv φ hφ (a • r) = φ a • resEquiv φ hφ r := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, ResidueField.algebraMap_eq,
    ResidueField.algebraMap_eq, resEquiv_residue]

include hφ in
/-- `ker φ` lies in the maximal ideal. Kind: PROVED. -/
theorem residue_eq_zero_of_ker {k : R} (hk : k ∈ RingHom.ker φ) : residue R k = 0 := by
  rw [residue_eq_zero_iff, ← comap_maximalIdeal_of_surjective φ hφ, Ideal.mem_comap,
    (RingHom.mem_ker).1 hk]
  exact zero_mem _

/-! ### The residual tensor map -/

variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module A N]
  (f : M →ₛₗ[φ] N)

/-- `(r, u) ↦ r̄ ⊗ f u`. Kind: definition. -/
def resBil : ResidueField R →+ M →+ ResidueField A ⊗[A] N where
  toFun r :=
    { toFun := fun m => resEquiv φ hφ r ⊗ₜ f m
      map_zero' := by rw [map_zero, tmul_zero]
      map_add' := fun m m' => by rw [map_add, tmul_add] }
  map_zero' := AddMonoidHom.ext fun m => by
    change resEquiv φ hφ 0 ⊗ₜ f m = 0
    rw [map_zero, zero_tmul]
  map_add' r r' := AddMonoidHom.ext fun m => by
    change resEquiv φ hφ (r + r') ⊗ₜ f m = resEquiv φ hφ r ⊗ₜ f m + resEquiv φ hφ r' ⊗ₜ f m
    rw [map_add, add_tmul]

/-- **The residual tensor map** `k_R ⊗_R M → k_A ⊗_A N`, `r ⊗ u ↦ r̄ ⊗ f u`, semilinear along
`k_R ≅ k_A`. Kind: definition. -/
def resTensor :
    ResidueField R ⊗[R] M →ₛₗ[(resEquiv φ hφ : ResidueField R →+* ResidueField A)]
      ResidueField A ⊗[A] N where
  toAddHom := (liftAddHom (resBil φ hφ f) (fun a r m => by
    change resEquiv φ hφ (a • r) ⊗ₜ f m = resEquiv φ hφ r ⊗ₜ f (a • m)
    rw [LinearMap.map_smulₛₗ, ← smul_tmul, resEquiv_smul])).toAddHom
  map_smul' c z := by
    induction z using TensorProduct.inductionOn with
    | tmul r m =>
      change liftAddHom _ _ (c • (r ⊗ₜ m)) = resEquiv φ hφ c • liftAddHom _ _ (r ⊗ₜ m)
      rw [smul_tmul', liftAddHom_tmul, liftAddHom_tmul]
      change resEquiv φ hφ (c • r) ⊗ₜ f m = resEquiv φ hφ c • (resEquiv φ hφ r ⊗ₜ f m)
      rw [smul_tmul', smul_eq_mul, smul_eq_mul, map_mul]
    | add z z' hz hz' =>
      change liftAddHom _ _ (c • (z + z')) = resEquiv φ hφ c • liftAddHom _ _ (z + z')
      rw [smul_add, map_add, map_add, smul_add]
      exact congrArg₂ (· + ·) hz hz'

theorem resTensor_tmul (r : ResidueField R) (m : M) :
    resTensor φ hφ f (r ⊗ₜ m) = resEquiv φ hφ r ⊗ₜ f m := rfl

variable {f}

include hφ in
/-- `ker(φ) · M` dies in `k_R ⊗_R M`. Kind: PROVED. -/
theorem tmul_eq_zero_of_mem {m : M} (hm : m ∈ RingHom.ker φ • (⊤ : Submodule R M))
    (r : ResidueField R) : r ⊗ₜ[R] m = 0 := by
  refine Submodule.smul_induction_on (p := fun m => r ⊗ₜ[R] m = 0) hm (fun k hk n _ => ?_)
    (fun x y hx hy => ?_)
  · change r ⊗ₜ[R] (k • n) = 0
    rw [← smul_tmul, Algebra.smul_def, ResidueField.algebraMap_eq,
      residue_eq_zero_of_ker φ hφ hk, zero_mul, zero_tmul]
  · rw [tmul_add, hx, hy, add_zero]

variable (hs : Function.Surjective f)
  (hk : ∀ m, f m = 0 → m ∈ RingHom.ker φ • (⊤ : Submodule R M))

include hk hφ in
theorem one_tmul_eq_of_eq {m m' : M} (h : f m = f m') :
    (1 : ResidueField R) ⊗ₜ[R] m = 1 ⊗ₜ m' := by
  have h0 : f (m - m') = 0 := by rw [map_sub, h, sub_self]
  have := tmul_eq_zero_of_mem φ hφ (hk _ h0) 1
  rwa [tmul_sub, sub_eq_zero] at this

/-- `f u ↦ 1 ⊗ u`, `N → k_R ⊗_R M` (well defined since `ker f ⊆ ker(φ) · M`).
Kind: definition. -/
def resLift : N →+ ResidueField R ⊗[R] M where
  toFun y := (1 : ResidueField R) ⊗ₜ (hs y).choose
  map_zero' := by
    rw [one_tmul_eq_of_eq φ hφ hk ((hs 0).choose_spec.trans (map_zero f).symm), tmul_zero]
  map_add' y y' := by
    have h : f (hs (y + y')).choose = f ((hs y).choose + (hs y').choose) := by
      rw [(hs _).choose_spec, map_add, (hs _).choose_spec, (hs _).choose_spec]
    change (1 : ResidueField R) ⊗ₜ (hs (y + y')).choose =
      (1 : ResidueField R) ⊗ₜ (hs y).choose + (1 : ResidueField R) ⊗ₜ (hs y').choose
    rw [one_tmul_eq_of_eq φ hφ hk h, tmul_add]

theorem resLift_apply (m : M) : resLift φ hφ hs hk (f m) = (1 : ResidueField R) ⊗ₜ m :=
  one_tmul_eq_of_eq φ hφ hk (hs (f m)).choose_spec

/-- `(a, y) ↦ ā · resLift y`. Kind: definition. -/
def resInvBil : ResidueField A →+ N →+ ResidueField R ⊗[R] M where
  toFun a :=
    { toFun := fun y => (resEquiv φ hφ).symm a • resLift φ hφ hs hk y
      map_zero' := by rw [map_zero, smul_zero]
      map_add' := fun y y' => by rw [map_add, smul_add] }
  map_zero' := AddMonoidHom.ext fun y => by
    change (resEquiv φ hφ).symm 0 • resLift φ hφ hs hk y = 0
    rw [map_zero, zero_smul]
  map_add' a a' := AddMonoidHom.ext fun y => by
    change (resEquiv φ hφ).symm (a + a') • resLift φ hφ hs hk y =
      (resEquiv φ hφ).symm a • resLift φ hφ hs hk y + (resEquiv φ hφ).symm a' • resLift φ hφ hs hk y
    rw [map_add, add_smul]

/-- **The inverse residual tensor map** `k_A ⊗_A N → k_R ⊗_R M`, `a ⊗ f u ↦ ā ⊗ u`.
Kind: definition. -/
def resTensorInv : ResidueField A ⊗[A] N →+ ResidueField R ⊗[R] M :=
  liftAddHom (resInvBil φ hφ hs hk) (fun c a y => by
    change (resEquiv φ hφ).symm (c • a) • resLift φ hφ hs hk y =
      (resEquiv φ hφ).symm a • resLift φ hφ hs hk (c • y)
    obtain ⟨r, rfl⟩ := hφ c
    obtain ⟨m, rfl⟩ := hs y
    rw [← LinearMap.map_smulₛₗ, resLift_apply, resLift_apply, Algebra.smul_def,
      ResidueField.algebraMap_eq, map_mul, resEquiv_symm_residue, ← smul_tmul, mul_smul,
      Algebra.smul_def, ResidueField.algebraMap_eq, mul_one, smul_comm, smul_tmul', smul_eq_mul,
      mul_one])

theorem resTensorInv_tmul (a : ResidueField A) (y : N) :
    resTensorInv φ hφ hs hk (a ⊗ₜ y) = (resEquiv φ hφ).symm a • resLift φ hφ hs hk y := rfl

theorem resTensorInv_resTensor (z : ResidueField R ⊗[R] M) :
    resTensorInv φ hφ hs hk (resTensor φ hφ f z) = z := by
  induction z using TensorProduct.inductionOn with
  | tmul r m =>
    rw [resTensor_tmul, resTensorInv_tmul, RingEquiv.symm_apply_apply, resLift_apply, smul_tmul',
      smul_eq_mul, mul_one]
  | add z z' hz hz' => rw [map_add, map_add, hz, hz']

theorem resTensor_resTensorInv (w : ResidueField A ⊗[A] N) :
    resTensor φ hφ f (resTensorInv φ hφ hs hk w) = w := by
  induction w using TensorProduct.inductionOn with
  | tmul a y =>
    obtain ⟨m, rfl⟩ := hs y
    rw [resTensorInv_tmul, resLift_apply, LinearMap.map_smulₛₗ, resTensor_tmul,
      RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply, map_one, smul_tmul', smul_eq_mul,
      mul_one]
  | add w w' hw hw' => rw [map_add, map_add, hw, hw']

/-- **The residual tensor map is a semilinear bijection** `k_R ⊗_R M ≃ k_A ⊗_A N`.
Kind: definition (PROVED bijective). -/
def resTensorEquiv :
    ResidueField R ⊗[R] M ≃ₛₗ[(resEquiv φ hφ : ResidueField R →+* ResidueField A)]
      ResidueField A ⊗[A] N :=
  { resTensor φ hφ f with
    invFun := resTensorInv φ hφ hs hk
    left_inv := resTensorInv_resTensor φ hφ hs hk
    right_inv := resTensor_resTensorInv φ hφ hs hk }

theorem resTensorEquiv_apply (z : ResidueField R ⊗[R] M) :
    resTensorEquiv φ hφ hs hk z = resTensor φ hφ f z := rfl

end Local

/-! ### Residual cohomology along the specialisation -/

section Complexes

attribute [local instance] RingHomInvPair.of_ringEquiv ringHomInvPair_symm'

variable {R A : Type} [CommRing R] [CommRing A] [IsLocalRing R] [IsLocalRing A]
  (φ : R →+* A) (hφ : Function.Surjective φ) {X : GCx R} {Y : GCx A} (F : GSHom φ X Y)
  (hs : ∀ n, Function.Surjective (F.f n))
  (hk : ∀ n (c : X.X n), F.f n c = 0 → c ∈ RingHom.ker φ • (⊤ : Submodule R (X.X n)))

/-- The residual tensor maps commute with the residual differentials. Kind: PROVED. -/
theorem resTensor_residualDiff (a b : ℤ) (h : a + 1 = b) (z : ResidueField R ⊗[R] X.X a) :
    resTensor φ hφ (F.f b) (residualDiff X a b h z) =
      residualDiff Y a b h (resTensor φ hφ (F.f a) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul r m =>
    rw [LinearMap.baseChange_tmul, resTensor_tmul, resTensor_tmul, LinearMap.baseChange_tmul,
      F.comm]
  | add z z' hz hz' => rw [map_add, map_add, hz, hz', map_add, map_add]

/-- **The residual cohomology along the specialisation**: a semilinear bijection
`Hⁿ(k_R ⊗ X) ≃ Hⁿ(k_A ⊗ Y)` along `k_R ≅ k_A` (tex 3430–3440, 4391–4399).
Kind: definition. -/
def residualCohomologySemiEquiv (n : ℤ) :
    residualCohomologyAt X n ≃ₛₗ[(resEquiv φ hφ : ResidueField R →+* ResidueField A)]
      residualCohomologyAt Y n :=
  subqEquiv (resEquiv φ hφ) _ _ _ _ (resTensorEquiv φ hφ (hs (n - 1)) (hk (n - 1)))
    (resTensorEquiv φ hφ (hs n) (hk n)) (resTensorEquiv φ hφ (hs (n + 1)) (hk (n + 1)))
    (fun v => resTensor_residualDiff φ hφ F (n - 1) n (by omega) v)
    (fun w => resTensor_residualDiff φ hφ F n (n + 1) rfl w)

include hφ hs hk in
/-- **Finite residual cohomology transfers in both directions** along the specialisation.
Kind: PROVED. -/
theorem residual_finite_iff (n : ℤ) :
    Module.Finite (ResidueField R) (residualCohomologyAt X n) ↔
      Module.Finite (ResidueField A) (residualCohomologyAt Y n) :=
  finite_iff_of_semiEquiv (resEquiv φ hφ) (residualCohomologySemiEquiv φ hφ F hs hk n)

include hφ hs hk in
/-- **The residual ranks agree** along the specialisation. Kind: PROVED. -/
theorem residual_finrank_eq (n : ℤ) :
    Module.finrank (ResidueField R) (residualCohomologyAt X n) =
      Module.finrank (ResidueField A) (residualCohomologyAt Y n) :=
  finrank_eq_of_semiEquiv (resEquiv φ hφ) (residualCohomologySemiEquiv φ hφ F hs hk n)

end Complexes

end ZInQ.Contrib.OneProof.Ms2Retained
