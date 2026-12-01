import ZInQKernel.Contrib.OneProof.RC.Even.E5Lift
import ZInQKernel.Contrib.OneProof.RC.Even.E5BaseChange
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosTwoTerm

/-!
# Compatible minimal models (E5 (iv), PROVED)

`compat_step`: given a level model `g : [R^{n₁} →D R^{n₂}] ⟶ K` over `R` (minimal, `QuasiIso`) and
any level model `g'` of `K'` over `R'`, together with a surjective local `ρ : R' →+* R` and a
quasi-isomorphism `β : R ⊗_{R'} K' ⟶ K`, there is a level model `gp` of `K'` whose matrix `Dp`
reduces exactly to `D` (`bcMat ρ Dp = D`) and whose transfer `bcTwoTermHom ρ Dp ≫ (R ⊗ gp) ≫ β`
agrees with `g` on cohomology in every degree.

Ingredients: `transfer_quasiIso` (base change, `quasiIso_baseChange`), the lifting lemma
`exists_lift_twoTerm_quasiIso`, `isIso_of_quasiIso_minimal`, matrices of chain maps between two-term
complexes (`matHom`, `exists_matHom_of_isIso`, `rank_eq_of_isIso`), lifting invertible matrices
(`exists_lift_invertible`), and the naturality of lane (c)'s `bcTwoTermHom` in matrix maps
(`bcTwoTermHom_matHom`).

Edition 2 (additions only; every edition-1 declaration is unchanged): `exists_lift_twoTerm_homotopy`
(lane (c)'s statement of the homotopy lift, i.e. `exists_lift_twoTerm`),
`exists_lift_twoTerm_quasiIso_htpy`, **`compat_step_htpy`** (the transfer is chain-homotopic to
`matHom … 1 1 ≫ g`, not only equal on cohomology), and `compat_step_homology` (both).

No local instances.
-/

noncomputable section

open CategoryTheory ZInQ.Manuscript.RC.Even.AppE

namespace ZInQ.Manuscript.RC.Even.E5

section TwoTermFacts

variable {R : Type} [CommRing R] {n₁ n₂ : ℕ} (D : Matrix (Fin n₂) (Fin n₁) R)

theorem twoTerm_free (n : ℤ) : Module.Free R ((twoTermComplex D).X n) := by
  by_cases h1 : n = 1
  · subst h1
    exact Module.Free.of_equiv (tt0 D).toLinearEquiv.symm
  by_cases h2 : n = 2
  · subst h2
    exact Module.Free.of_equiv (tt1 D).toLinearEquiv.symm
  have : Subsingleton ((twoTermComplex D).X n) :=
    ModuleCat.subsingleton_of_isZero (tt_isZero D n h1 h2)
  infer_instance

theorem twoTerm_finite (n : ℤ) : Module.Finite R ((twoTermComplex D).X n) := by
  by_cases h1 : n = 1
  · subst h1
    exact Module.Finite.equiv (tt0 D).toLinearEquiv.symm
  by_cases h2 : n = 2
  · subst h2
    exact Module.Finite.equiv (tt1 D).toLinearEquiv.symm
  have : Subsingleton ((twoTermComplex D).X n) :=
    ModuleCat.subsingleton_of_isZero (tt_isZero D n h1 h2)
  infer_instance

theorem twoTerm_subsingleton (n : ℤ) (h : 2 < n) : Subsingleton ((twoTermComplex D).X n) :=
  ModuleCat.subsingleton_of_isZero (tt_isZero D n (by omega) (by omega))

theorem twoTerm_minimal [IsLocalRing R] (hD : D.map (IsLocalRing.residue R) = 0) :
    IsMinimalCx (twoTermComplex D) := by
  intro n x
  by_cases h1 : n = 1
  · subst h1
    obtain ⟨v, rfl⟩ : ∃ v, x = (tt0 D).inv.hom v :=
      ⟨(tt0 D).hom.hom x, (Iso.hom_inv_id_apply _ _).symm⟩
    change ((twoTermComplex D).d 1 2).hom _ ∈
      (IsLocalRing.maximalIdeal R) • (⊤ : Submodule R ((twoTermComplex D).X 2))
    rw [tt_d12]
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, Iso.inv_hom_id_apply]
    refine map_mem_smul (tt1 D).inv.hom ?_
    change D.mulVec v ∈ (IsLocalRing.maximalIdeal R) • (⊤ : Submodule R (Fin n₂ → R))
    rw [← Finset.univ_sum_single (D.mulVec v)]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hs : Pi.single i ((D.mulVec v) i) = (D.mulVec v) i • (Pi.single i 1 : Fin n₂ → R) := by
      ext j
      by_cases hij : j = i
      · subst hij
        simp
      · simp [Pi.single_eq_of_ne hij]
    rw [hs]
    refine Submodule.smul_mem_smul ?_ Submodule.mem_top
    rw [Matrix.mulVec, dotProduct]
    refine Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ ?_
    have := congrFun (congrFun hD i) j
    rwa [Matrix.map_apply, Matrix.zero_apply, IsLocalRing.residue_eq_zero_iff] at this
  · have : (twoTermComplex D).d n (n + 1) = 0 := by
      by_cases h0 : n = 0
      · subst h0
        exact (tt_isZero D 0 (by decide) (by decide)).eq_of_src _ _
      · exact HomologicalComplex.double_d_eq_zero₀ _ _ _ _ h1
    rw [this]
    exact Submodule.zero_mem _

end TwoTermFacts

section MatIso

variable {R : Type} [CommRing R] {n₁ n₂ : ℕ}

/-- The chain map `[R^{n₁} →D R^{n₂}] ⟶ [R^{n₁} →D' R^{n₂}]` given by matrices `C₁`, `C₂` with
`D' C₁ = C₂ D`. -/
def matHom (D D' : Matrix (Fin n₂) (Fin n₁) R) (C₁ : Matrix (Fin n₁) (Fin n₁) R)
    (C₂ : Matrix (Fin n₂) (Fin n₂) R) (h : D' * C₁ = C₂ * D) :
    twoTermComplex D ⟶ twoTermComplex D' :=
  HomologicalComplex.mkHomFromDouble _ (by decide)
    (ModuleCat.ofHom C₁.mulVecLin ≫ (tt0 D').inv) (ModuleCat.ofHom C₂.mulVecLin ≫ (tt1 D').inv)
    (by
      rw [Category.assoc, tt_d12, Iso.inv_hom_id_assoc, ← Category.assoc, ← Category.assoc]
      congr 1
      refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
      change D'.mulVec (C₁.mulVec v) = C₂.mulVec (D.mulVec v)
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h])
    (fun k hk => by
      change 2 + 1 = k at hk
      obtain rfl : k = 3 := by omega
      rw [Category.assoc, tt_d23, Limits.comp_zero, Limits.comp_zero])

theorem matHom_f1 (D D' : Matrix (Fin n₂) (Fin n₁) R) (C₁ C₂) (h : D' * C₁ = C₂ * D)
    (v : Fin n₁ → R) :
    ((matHom D D' C₁ C₂ h).f 1).hom ((tt0 D).inv.hom v) = (tt0 D').inv.hom (C₁.mulVec v) := by
  rw [matHom, ← ConcreteCategory.comp_apply, HomologicalComplex.mkHomFromDouble_f₀,
    Iso.inv_hom_id_assoc]
  rfl

theorem matHom_f2 (D D' : Matrix (Fin n₂) (Fin n₁) R) (C₁ C₂) (h : D' * C₁ = C₂ * D)
    (v : Fin n₂ → R) :
    ((matHom D D' C₁ C₂ h).f 2).hom ((tt1 D).inv.hom v) = (tt1 D').inv.hom (C₂.mulVec v) := by
  rw [matHom, ← ConcreteCategory.comp_apply, HomologicalComplex.mkHomFromDouble_f₁,
    Iso.inv_hom_id_assoc]
  rfl

theorem matHom_comp (D D' D'' : Matrix (Fin n₂) (Fin n₁) R) (C₁ C₂ C₁' C₂') (h : D' * C₁ = C₂ * D)
    (h' : D'' * C₁' = C₂' * D') :
    matHom D D' C₁ C₂ h ≫ matHom D' D'' C₁' C₂' h' =
      matHom D D'' (C₁' * C₁) (C₂' * C₂) (by
        rw [← Matrix.mul_assoc, h', Matrix.mul_assoc, h, Matrix.mul_assoc]) := by
  ext
  · rename_i x
    obtain ⟨v, rfl⟩ : ∃ v, x = (tt0 D).inv.hom v :=
      ⟨(tt0 D).hom.hom x, (Iso.hom_inv_id_apply _ _).symm⟩
    rw [HomologicalComplex.comp_f, ConcreteCategory.comp_apply, matHom_f1, matHom_f1, matHom_f1,
      Matrix.mulVec_mulVec]
  · rename_i x
    obtain ⟨v, rfl⟩ : ∃ v, x = (tt1 D).inv.hom v :=
      ⟨(tt1 D).hom.hom x, (Iso.hom_inv_id_apply _ _).symm⟩
    rw [HomologicalComplex.comp_f, ConcreteCategory.comp_apply, matHom_f2, matHom_f2, matHom_f2,
      Matrix.mulVec_mulVec]

theorem matHom_one (D : Matrix (Fin n₂) (Fin n₁) R) (h : D * 1 = 1 * D) :
    matHom D D 1 1 h = 𝟙 _ := by
  ext
  · rename_i x
    obtain ⟨v, rfl⟩ : ∃ v, x = (tt0 D).inv.hom v :=
      ⟨(tt0 D).hom.hom x, (Iso.hom_inv_id_apply _ _).symm⟩
    rw [matHom_f1, Matrix.one_mulVec]
    rfl
  · rename_i x
    obtain ⟨v, rfl⟩ : ∃ v, x = (tt1 D).inv.hom v :=
      ⟨(tt1 D).hom.hom x, (Iso.hom_inv_id_apply _ _).symm⟩
    rw [matHom_f2, Matrix.one_mulVec]
    rfl

/-- Every chain map between two-term complexes of the same ranks is given by matrices. -/
theorem exists_matHom (D D' : Matrix (Fin n₂) (Fin n₁) R)
    (u : twoTermComplex D ⟶ twoTermComplex D') :
    ∃ C₁ C₂ h, u = matHom D D' C₁ C₂ h := by
  let L₁ : (Fin n₁ → R) →ₗ[R] (Fin n₁ → R) := ((tt0 D).inv ≫ u.f 1 ≫ (tt0 D').hom).hom
  let L₂ : (Fin n₂ → R) →ₗ[R] (Fin n₂ → R) := ((tt1 D).inv ≫ u.f 2 ≫ (tt1 D').hom).hom
  have e1 : ∀ v, (LinearMap.toMatrix' L₁).mulVec v = L₁ v := fun v =>
    LinearMap.toMatrix'_mulVec L₁ v
  have e2 : ∀ v, (LinearMap.toMatrix' L₂).mulVec v = L₂ v := fun v =>
    LinearMap.toMatrix'_mulVec L₂ v
  have hc : ∀ v, D'.mulVec (L₁ v) = L₂ (D.mulVec v) := by
    intro v
    have h := ConcreteCategory.congr_hom (u.comm 1 2) ((tt0 D).inv.hom v)
    simp only [ConcreteCategory.comp_apply, tt_d12, Iso.inv_hom_id_apply] at h
    have h2 := congrArg (tt1 D').hom.hom h
    simp only [Iso.inv_hom_id_apply] at h2
    exact h2
  refine ⟨LinearMap.toMatrix' L₁, LinearMap.toMatrix' L₂, ?_, ?_⟩
  · apply Matrix.toLin'.injective
    refine LinearMap.ext fun v => ?_
    simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, e1, e2, hc]
  · ext
    · rename_i x
      obtain ⟨v, rfl⟩ : ∃ v, x = (tt0 D).inv.hom v :=
        ⟨(tt0 D).hom.hom x, (Iso.hom_inv_id_apply _ _).symm⟩
      rw [matHom_f1, e1]
      simp [L₁]
    · rename_i x
      obtain ⟨v, rfl⟩ : ∃ v, x = (tt1 D).inv.hom v :=
        ⟨(tt1 D).hom.hom x, (Iso.hom_inv_id_apply _ _).symm⟩
      rw [matHom_f2, e2]
      simp [L₂]

theorem matHom_inj (D D' : Matrix (Fin n₂) (Fin n₁) R) {C₁ C₂ C₁' C₂'} {h : D' * C₁ = C₂ * D}
    {h' : D' * C₁' = C₂' * D} (e : matHom D D' C₁ C₂ h = matHom D D' C₁' C₂' h') :
    C₁ = C₁' ∧ C₂ = C₂' := by
  constructor
  · apply Matrix.toLin'.injective
    refine LinearMap.ext fun v => ?_
    have h1 := congrArg (fun φ : twoTermComplex D ⟶ twoTermComplex D' =>
      ((φ.f 1).hom ((tt0 D).inv.hom v))) e
    simp only at h1
    rw [matHom_f1, matHom_f1] at h1
    simpa using congrArg (tt0 D').hom.hom h1
  · apply Matrix.toLin'.injective
    refine LinearMap.ext fun v => ?_
    have h1 := congrArg (fun φ : twoTermComplex D ⟶ twoTermComplex D' =>
      ((φ.f 2).hom ((tt1 D).inv.hom v))) e
    simp only at h1
    rw [matHom_f2, matHom_f2] at h1
    simpa using congrArg (tt1 D').hom.hom h1

/-- An isomorphism of two-term complexes is given by invertible matrices. -/
theorem exists_matHom_of_isIso (D D' : Matrix (Fin n₂) (Fin n₁) R)
    (u : twoTermComplex D ⟶ twoTermComplex D') [IsIso u] :
    ∃ C₁ C₂ h, u = matHom D D' C₁ C₂ h ∧ IsUnit C₁.det ∧ IsUnit C₂.det := by
  obtain ⟨C₁, C₂, h, rfl⟩ := exists_matHom D D' u
  obtain ⟨C₁', C₂', h', hv⟩ := exists_matHom D' D (inv (matHom D D' C₁ C₂ h))
  have e := IsIso.hom_inv_id (matHom D D' C₁ C₂ h)
  rw [hv, matHom_comp, ← matHom_one D (by simp)] at e
  obtain ⟨e1, e2⟩ := matHom_inj D D e
  refine ⟨C₁, C₂, h, rfl, ?_, ?_⟩
  · exact (Matrix.isUnit_det_of_left_inverse e1)
  · exact (Matrix.isUnit_det_of_left_inverse e2)

end MatIso

section LiftMat

variable {R' R : Type} [CommRing R'] [CommRing R] (ρ : R' →+* R)

/-- **Lifting invertible matrices** along a surjective local homomorphism. -/
theorem exists_lift_invertible (hρ : Function.Surjective ρ) [IsLocalHom ρ] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (hA : IsUnit A.det) :
    ∃ B : Matrix (Fin n) (Fin n) R', B.map ρ = A ∧ IsUnit B.det := by
  let B : Matrix (Fin n) (Fin n) R' := Matrix.of fun i j => Function.surjInv hρ (A i j)
  have hB : B.map ρ = A := by
    ext i j
    exact Function.surjInv_eq hρ (A i j)
  refine ⟨B, hB, isUnit_of_map_unit ρ _ ?_⟩
  rw [RingHom.map_det]
  change IsUnit (B.map ρ).det
  rw [hB]
  exact hA

variable {n₁ n₂ : ℕ}

theorem tt0_inv_matHom_f1 (D D' : Matrix (Fin n₂) (Fin n₁) R') (C₁ C₂) (h : D' * C₁ = C₂ * D) :
    (tt0 D).inv ≫ (matHom D D' C₁ C₂ h).f 1 = ModuleCat.ofHom C₁.mulVecLin ≫ (tt0 D').inv := by
  rw [matHom, HomologicalComplex.mkHomFromDouble_f₀, Iso.inv_hom_id_assoc]

theorem tt1_inv_matHom_f2 (D D' : Matrix (Fin n₂) (Fin n₁) R') (C₁ C₂) (h : D' * C₁ = C₂ * D) :
    (tt1 D).inv ≫ (matHom D D' C₁ C₂ h).f 2 = ModuleCat.ofHom C₂.mulVecLin ≫ (tt1 D').inv := by
  rw [matHom, HomologicalComplex.mkHomFromDouble_f₁, Iso.inv_hom_id_assoc]

theorem bcTwoTermHom_f_two (D : Matrix (Fin n₂) (Fin n₁) R') (v : Fin n₂ → R) :
    ((bcTwoTermHom ρ D).f 2).hom ((tt1 (bcMat ρ D)).inv.hom v) =
      ((ModuleCat.extendScalars ρ).map (tt1 D).inv).hom (bcFinFunEquiv ρ (Fin n₂) v) := by
  rw [bcTwoTermHom, ← ConcreteCategory.comp_apply, HomologicalComplex.mkHomFromDouble_f₁,
    Iso.inv_hom_id_assoc]
  rfl

/-- **Naturality of the base-change comparison** in matrix maps. -/
theorem bcTwoTermHom_matHom (D D' : Matrix (Fin n₂) (Fin n₁) R') (C₁ C₂) (h : D' * C₁ = C₂ * D) :
    bcTwoTermHom ρ D ≫ ((ModuleCat.extendScalars ρ).mapHomologicalComplex _).map
        (matHom D D' C₁ C₂ h) =
      matHom (bcMat ρ D) (bcMat ρ D') (C₁.map ρ) (C₂.map ρ) (by
        simp only [bcMat_eq, ← Matrix.map_mul, h]) ≫ bcTwoTermHom ρ D' := by
  ext
  · rename_i x
    obtain ⟨v, rfl⟩ : ∃ v, x = (tt0 (bcMat ρ D)).inv.hom v :=
      ⟨(tt0 (bcMat ρ D)).hom.hom x, (Iso.hom_inv_id_apply _ _).symm⟩
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, matHom_f1, bcTwoTermHom_f_one, bcTwoTermHom_f_one]
    rw [← ConcreteCategory.comp_apply, Functor.mapHomologicalComplex_map_f, ← Functor.map_comp]
    erw [tt0_inv_matHom_f1]
    rw [Functor.map_comp, ConcreteCategory.comp_apply]
    erw [bcFinFunEquiv_mulVec ρ C₁ v]
    rfl
  · rename_i x
    obtain ⟨v, rfl⟩ : ∃ v, x = (tt1 (bcMat ρ D)).inv.hom v :=
      ⟨(tt1 (bcMat ρ D)).hom.hom x, (Iso.hom_inv_id_apply _ _).symm⟩
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, matHom_f2, bcTwoTermHom_f_two, bcTwoTermHom_f_two]
    rw [← ConcreteCategory.comp_apply, Functor.mapHomologicalComplex_map_f, ← Functor.map_comp]
    erw [tt1_inv_matHom_f2]
    rw [Functor.map_comp, ConcreteCategory.comp_apply]
    erw [bcFinFunEquiv_mulVec ρ C₂ v]
    rfl

end LiftMat

/-- **The homotopy lift** (lane (c)'s statement; this is `exists_lift_twoTerm`): a chain map from
`twoTermComplex D` lifts through a quasi-isomorphism `g'` up to a chain homotopy. -/
theorem exists_lift_twoTerm_homotopy {R : Type} [CommRing R] {n₁ n₂ : ℕ}
    {D : Matrix (Fin n₂) (Fin n₁) R} {Q K : CochainComplex (ModuleCat R) ℤ}
    (g' : Q ⟶ K) [QuasiIso g'] (g : twoTermComplex D ⟶ K) :
    ∃ u : twoTermComplex D ⟶ Q, Nonempty (Homotopy (u ≫ g') g) :=
  exists_lift_twoTerm g' g

/-- The homotopy lift is a quasi-isomorphism when `g` is. -/
theorem exists_lift_twoTerm_quasiIso_htpy {R : Type} [CommRing R] {n₁ n₂ : ℕ}
    {D : Matrix (Fin n₂) (Fin n₁) R} {Q K : CochainComplex (ModuleCat R) ℤ}
    (g' : Q ⟶ K) [QuasiIso g'] (g : twoTermComplex D ⟶ K) [QuasiIso g] :
    ∃ u : twoTermComplex D ⟶ Q, QuasiIso u ∧ Nonempty (Homotopy (u ≫ g') g) := by
  obtain ⟨u, ⟨h⟩⟩ := exists_lift_twoTerm g' g
  refine ⟨u, ⟨fun i => ?_⟩, ⟨h⟩⟩
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have h1 : IsIso (HomologicalComplex.homologyMap g' i) :=
    (quasiIsoAt_iff_isIso_homologyMap g' i).1 inferInstance
  have h2 : IsIso (HomologicalComplex.homologyMap g i) :=
    (quasiIsoAt_iff_isIso_homologyMap g i).1 inferInstance
  have e : HomologicalComplex.homologyMap u i =
      HomologicalComplex.homologyMap g i ≫ inv (HomologicalComplex.homologyMap g' i) := by
    rw [← h.homologyMap_eq, HomologicalComplex.homologyMap_comp, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]
  rw [e]
  infer_instance

section Step

theorem matHom_congr {R : Type} [CommRing R] {n₁ n₂ : ℕ} (D D' : Matrix (Fin n₂) (Fin n₁) R)
    {C₁ C₁' : Matrix (Fin n₁) (Fin n₁) R} {C₂ C₂' : Matrix (Fin n₂) (Fin n₂) R}
    (e₁ : C₁ = C₁') (e₂ : C₂ = C₂') (h : D' * C₁ = C₂ * D) (h' : D' * C₁' = C₂' * D) :
    matHom D D' C₁ C₂ h = matHom D D' C₁' C₂' h' := by
  subst e₁ e₂
  rfl

theorem rank_eq_of_isIso {R : Type} [CommRing R] [Nontrivial R] {m₁ m₂ n₁ n₂ : ℕ}
    (E : Matrix (Fin m₂) (Fin m₁) R) (F : Matrix (Fin n₂) (Fin n₁) R)
    (u : twoTermComplex E ⟶ twoTermComplex F) [IsIso u] : m₁ = n₁ ∧ m₂ = n₂ := by
  let i1 := (tt0 E).symm ≪≫ (HomologicalComplex.eval _ _ 1).mapIso (asIso u) ≪≫ tt0 F
  let i2 := (tt1 E).symm ≪≫ (HomologicalComplex.eval _ _ 2).mapIso (asIso u) ≪≫ tt1 F
  have h1 := i1.toLinearEquiv.finrank_eq
  have h2 := i2.toLinearEquiv.finrank_eq
  simp only [Module.finrank_fin_fun] at h1 h2
  exact ⟨h1, h2⟩

variable {R' R : Type} [CommRing R'] [IsLocalRing R'] [IsNoetherianRing R'] [CommRing R]
  [IsLocalRing R] [IsNoetherianRing R] (ρ : R' →+* R) [IsLocalHom ρ]

omit [IsNoetherianRing R'] [IsNoetherianRing R] in
theorem bcMat_residue {m₁ m₂ : ℕ} (D' : Matrix (Fin m₂) (Fin m₁) R')
    (hD' : D'.map (IsLocalRing.residue R') = 0) : (bcMat ρ D').map (IsLocalRing.residue R) = 0 := by
  ext i j
  have h := congrFun (congrFun hD' i) j
  rw [Matrix.map_apply, Matrix.zero_apply, IsLocalRing.residue_eq_zero_iff] at h ⊢
  exact map_nonunit ρ _ h

omit [IsLocalRing R'] [IsNoetherianRing R'] [IsLocalRing R] [IsNoetherianRing R] [IsLocalHom ρ] in
theorem resS_finite (hρ : Function.Surjective ρ) : Module.Finite R' (resS ρ) := by
  let L : R' →ₗ[R'] resS ρ :=
    { toFun := fun r => (ρ r : R)
      map_add' := fun a b => map_add ρ a b
      map_smul' := fun a b => by
        change ρ (a * b) = ρ a * ρ b
        exact map_mul ρ a b }
  exact Module.Finite.of_surjective L hρ

/-- The transfer of a level model along `ρ`: base change, then the comparison `β`. -/
abbrev transfer {K' : CochainComplex (ModuleCat.{0} R') ℤ} {K : CochainComplex (ModuleCat.{0} R) ℤ}
    (β : baseChangeComplex ρ K' ⟶ K) {m₁ m₂ : ℕ} (D' : Matrix (Fin m₂) (Fin m₁) R')
    (g' : twoTermComplex D' ⟶ K') : twoTermComplex (bcMat ρ D') ⟶ K :=
  bcTwoTermHom ρ D' ≫ ((ModuleCat.extendScalars ρ).mapHomologicalComplex _).map g' ≫ β

omit [IsLocalRing R'] [IsLocalRing R] [IsNoetherianRing R] [IsLocalHom ρ] in
theorem transfer_quasiIso (hρ : Function.Surjective ρ) {K' : CochainComplex (ModuleCat.{0} R') ℤ}
    {K : CochainComplex (ModuleCat.{0} R) ℤ} (β : baseChangeComplex ρ K' ⟶ K) [QuasiIso β]
    (hflat : ∀ n, Module.Flat R' (K'.X n)) (N : ℤ)
    (hbound : ∀ M : ModuleCat.{0} R', Module.Finite R' M → ∀ i, N < i →
      Subsingleton ((tcx K' M).homology i))
    {m₁ m₂ : ℕ} (D' : Matrix (Fin m₂) (Fin m₁) R') (g' : twoTermComplex D' ⟶ K') [QuasiIso g'] :
    QuasiIso (transfer ρ β D' g') := by
  have hT : ∀ n, Module.Flat R' ((twoTermComplex D').X n) := fun n => by
    have := twoTerm_free D' n
    infer_instance
  have hTb : ∀ M : ModuleCat.{0} R', Module.Finite R' M → ∀ i, max N 2 < i →
      Subsingleton ((tcx (twoTermComplex D') M).homology i) := by
    intro M _ i hi
    refine subsingleton_homology_of_X i ?_
    have := twoTerm_subsingleton D' i (by omega)
    change Subsingleton (TensorProduct R' ((twoTermComplex D').X i) M)
    infer_instance
  have hKb : ∀ M : ModuleCat.{0} R', Module.Finite R' M → ∀ i, max N 2 < i →
      Subsingleton ((tcx K' M).homology i) := fun M hM i hi => hbound M hM i (by omega)
  have h1 := quasiIso_baseChange ρ g' hT hflat (max N 2) hTb hKb (resS_finite ρ hρ)
  have h2 : IsIso (bcTwoTermHom ρ D') := isIso_bcTwoTermHom ρ D'
  have h3 : QuasiIso (((ModuleCat.extendScalars ρ).mapHomologicalComplex _).map g' ≫ β) :=
    quasiIso_comp _ _
  exact quasiIso_comp _ _

/-- **One step of compatible models** (PROVED). Given a level model `g : [R^{n₁} →D R^{n₂}] ⟶ K`
over `R` and any level model `g'` of `K'` over `R'`, there is a level model `gp` over `R'` with
matrix `Dp` reducing exactly to `D`, whose transfer agrees with `g` on cohomology. -/
theorem compat_step (hρ : Function.Surjective ρ) {K' : CochainComplex (ModuleCat.{0} R') ℤ}
    {K : CochainComplex (ModuleCat.{0} R) ℤ} (β : baseChangeComplex ρ K' ⟶ K) [QuasiIso β]
    (hflat : ∀ n, Module.Flat R' (K'.X n)) (N : ℤ)
    (hbound : ∀ M : ModuleCat.{0} R', Module.Finite R' M → ∀ i, N < i →
      Subsingleton ((tcx K' M).homology i))
    {n₁ n₂ : ℕ} (D : Matrix (Fin n₂) (Fin n₁) R) (hD : D.map (IsLocalRing.residue R) = 0)
    (g : twoTermComplex D ⟶ K) [QuasiIso g]
    {m₁ m₂ : ℕ} (D' : Matrix (Fin m₂) (Fin m₁) R') (hD' : D'.map (IsLocalRing.residue R') = 0)
    (g' : twoTermComplex D' ⟶ K') [QuasiIso g'] :
    ∃ (Dp : Matrix (Fin n₂) (Fin n₁) R') (hmap : bcMat ρ Dp = D) (gp : twoTermComplex Dp ⟶ K'),
      QuasiIso gp ∧ Dp.map (IsLocalRing.residue R') = 0 ∧ ∀ i,
        HomologicalComplex.homologyMap (transfer ρ β Dp gp) i =
          HomologicalComplex.homologyMap
            (matHom (bcMat ρ Dp) D 1 1 (by rw [hmap, Matrix.mul_one, Matrix.one_mul]) ≫ g) i := by
  have ht := transfer_quasiIso ρ hρ β hflat N hbound D' g'
  obtain ⟨u, hu, hH⟩ := exists_lift_twoTerm_quasiIso g (transfer ρ β D' g')
  have hiso : IsIso u :=
    isIso_of_quasiIso_minimal u (twoTerm_free _) (twoTerm_finite _) (twoTerm_free _)
      (twoTerm_finite _) (twoTerm_minimal _ (bcMat_residue ρ D' hD')) (twoTerm_minimal _ hD) 2
      (twoTerm_subsingleton _) (twoTerm_subsingleton _)
  obtain ⟨rfl, rfl⟩ := rank_eq_of_isIso _ _ u
  obtain ⟨A₁, A₂, hA, rfl, hA₁, hA₂⟩ := exists_matHom_of_isIso _ _ u
  obtain ⟨B₁, hB₁, hB₁u⟩ := exists_lift_invertible ρ hρ A₁ hA₁
  obtain ⟨B₂, hB₂, hB₂u⟩ := exists_lift_invertible ρ hρ A₂ hA₂
  have iB₁ : B₁⁻¹ * B₁ = 1 := Matrix.nonsing_inv_mul B₁ hB₁u
  have iB₂ : B₂⁻¹ * B₂ = 1 := Matrix.nonsing_inv_mul B₂ hB₂u
  have iB₁' : B₁ * B₁⁻¹ = 1 := Matrix.mul_nonsing_inv B₁ hB₁u
  let Dp := B₂ * D' * B₁⁻¹
  -- reductions of the inverses
  have mB₁ : (B₁⁻¹).map ρ * A₁ = 1 := by
    rw [← hB₁, ← Matrix.map_mul, iB₁, Matrix.map_one ρ (map_zero ρ) (map_one ρ)]
  have mB₂ : (B₂⁻¹).map ρ * A₂ = 1 := by
    rw [← hB₂, ← Matrix.map_mul, iB₂, Matrix.map_one ρ (map_zero ρ) (map_one ρ)]
  have rB₁ : A₁ * (B₁⁻¹).map ρ = 1 := mul_eq_one_comm.1 mB₁
  have rB₂ : A₂ * (B₂⁻¹).map ρ = 1 := mul_eq_one_comm.1 mB₂
  have hmap : bcMat ρ Dp = D := by
    simp only [Dp, bcMat_eq, Matrix.map_mul, hB₂]
    rw [← bcMat_eq, ← hA, Matrix.mul_assoc, rB₁, Matrix.mul_one]
  have hV : D' * B₁⁻¹ = B₂⁻¹ * Dp := by
    simp only [Dp, ← Matrix.mul_assoc, iB₂, Matrix.one_mul]
  have hV' : Dp * B₁ = B₂ * D' := by
    simp only [Dp, Matrix.mul_assoc, iB₁, Matrix.mul_one]
  let V := matHom Dp D' B₁⁻¹ B₂⁻¹ hV
  have hVi : IsIso V := ⟨⟨matHom D' Dp B₁ B₂ hV', by
      rw [matHom_comp, ← matHom_one Dp (by simp)]
      exact matHom_congr _ _ iB₁' (Matrix.mul_nonsing_inv B₂ hB₂u) _ _,
    by
      rw [matHom_comp, ← matHom_one D' (by simp)]
      exact matHom_congr _ _ iB₁ iB₂ _ _⟩⟩
  have hgp : QuasiIso (V ≫ g') := quasiIso_comp _ _
  refine ⟨Dp, hmap, V ≫ g', hgp, ?_, fun i => ?_⟩
  · simp only [Dp, Matrix.map_mul, hD', Matrix.mul_zero, Matrix.zero_mul]
  · have e1 : transfer ρ β Dp (V ≫ g') =
        matHom (bcMat ρ Dp) (bcMat ρ D') ((B₁⁻¹).map ρ) ((B₂⁻¹).map ρ)
          (by simp only [bcMat_eq, ← Matrix.map_mul, hV]) ≫ transfer ρ β D' g' := by
      simp only [transfer, Functor.map_comp, ← Category.assoc]
      rw [bcTwoTermHom_matHom]
    have e2 : matHom (bcMat ρ Dp) (bcMat ρ D') ((B₁⁻¹).map ρ) ((B₂⁻¹).map ρ)
          (by simp only [bcMat_eq, ← Matrix.map_mul, hV]) ≫ matHom (bcMat ρ D') D A₁ A₂ hA =
        matHom (bcMat ρ Dp) D 1 1 (by rw [hmap, Matrix.mul_one, Matrix.one_mul]) := by
      rw [matHom_comp]
      exact matHom_congr _ _ rB₁ rB₂ _ _
    rw [e1, HomologicalComplex.homologyMap_comp, ← hH i, ← Category.assoc,
      ← HomologicalComplex.homologyMap_comp, e2, HomologicalComplex.homologyMap_comp]

/-- **One step of compatible models, up to homotopy** (PROVED): as `compat_step`, with the
transfer of `gp` chain-homotopic to `matHom (bcMat ρ Dp) D 1 1 ≫ g` (so the compatibility survives
any further base change). -/
theorem compat_step_htpy (hρ : Function.Surjective ρ) {K' : CochainComplex (ModuleCat.{0} R') ℤ}
    {K : CochainComplex (ModuleCat.{0} R) ℤ} (β : baseChangeComplex ρ K' ⟶ K) [QuasiIso β]
    (hflat : ∀ n, Module.Flat R' (K'.X n)) (N : ℤ)
    (hbound : ∀ M : ModuleCat.{0} R', Module.Finite R' M → ∀ i, N < i →
      Subsingleton ((tcx K' M).homology i))
    {n₁ n₂ : ℕ} (D : Matrix (Fin n₂) (Fin n₁) R) (hD : D.map (IsLocalRing.residue R) = 0)
    (g : twoTermComplex D ⟶ K) [QuasiIso g]
    {m₁ m₂ : ℕ} (D' : Matrix (Fin m₂) (Fin m₁) R') (hD' : D'.map (IsLocalRing.residue R') = 0)
    (g' : twoTermComplex D' ⟶ K') [QuasiIso g'] :
    ∃ (Dp : Matrix (Fin n₂) (Fin n₁) R') (hmap : bcMat ρ Dp = D) (gp : twoTermComplex Dp ⟶ K'),
      QuasiIso gp ∧ Dp.map (IsLocalRing.residue R') = 0 ∧
        Nonempty (Homotopy (transfer ρ β Dp gp)
          (matHom (bcMat ρ Dp) D 1 1 (by rw [hmap, Matrix.mul_one, Matrix.one_mul]) ≫ g)) := by
  have ht := transfer_quasiIso ρ hρ β hflat N hbound D' g'
  obtain ⟨u, hu, ⟨hh⟩⟩ := exists_lift_twoTerm_quasiIso_htpy g (transfer ρ β D' g')
  have hiso : IsIso u :=
    isIso_of_quasiIso_minimal u (twoTerm_free _) (twoTerm_finite _) (twoTerm_free _)
      (twoTerm_finite _) (twoTerm_minimal _ (bcMat_residue ρ D' hD')) (twoTerm_minimal _ hD) 2
      (twoTerm_subsingleton _) (twoTerm_subsingleton _)
  obtain ⟨rfl, rfl⟩ := rank_eq_of_isIso _ _ u
  obtain ⟨A₁, A₂, hA, rfl, hA₁, hA₂⟩ := exists_matHom_of_isIso _ _ u
  obtain ⟨B₁, hB₁, hB₁u⟩ := exists_lift_invertible ρ hρ A₁ hA₁
  obtain ⟨B₂, hB₂, hB₂u⟩ := exists_lift_invertible ρ hρ A₂ hA₂
  have iB₁ : B₁⁻¹ * B₁ = 1 := Matrix.nonsing_inv_mul B₁ hB₁u
  have iB₂ : B₂⁻¹ * B₂ = 1 := Matrix.nonsing_inv_mul B₂ hB₂u
  have iB₁' : B₁ * B₁⁻¹ = 1 := Matrix.mul_nonsing_inv B₁ hB₁u
  let Dp := B₂ * D' * B₁⁻¹
  have mB₁ : (B₁⁻¹).map ρ * A₁ = 1 := by
    rw [← hB₁, ← Matrix.map_mul, iB₁, Matrix.map_one ρ (map_zero ρ) (map_one ρ)]
  have mB₂ : (B₂⁻¹).map ρ * A₂ = 1 := by
    rw [← hB₂, ← Matrix.map_mul, iB₂, Matrix.map_one ρ (map_zero ρ) (map_one ρ)]
  have rB₁ : A₁ * (B₁⁻¹).map ρ = 1 := mul_eq_one_comm.1 mB₁
  have rB₂ : A₂ * (B₂⁻¹).map ρ = 1 := mul_eq_one_comm.1 mB₂
  have hmap : bcMat ρ Dp = D := by
    simp only [Dp, bcMat_eq, Matrix.map_mul, hB₂]
    rw [← bcMat_eq, ← hA, Matrix.mul_assoc, rB₁, Matrix.mul_one]
  have hV : D' * B₁⁻¹ = B₂⁻¹ * Dp := by
    simp only [Dp, ← Matrix.mul_assoc, iB₂, Matrix.one_mul]
  have hV' : Dp * B₁ = B₂ * D' := by
    simp only [Dp, Matrix.mul_assoc, iB₁, Matrix.mul_one]
  let V := matHom Dp D' B₁⁻¹ B₂⁻¹ hV
  have hVi : IsIso V := ⟨⟨matHom D' Dp B₁ B₂ hV', by
      rw [matHom_comp, ← matHom_one Dp (by simp)]
      exact matHom_congr _ _ iB₁' (Matrix.mul_nonsing_inv B₂ hB₂u) _ _,
    by
      rw [matHom_comp, ← matHom_one D' (by simp)]
      exact matHom_congr _ _ iB₁ iB₂ _ _⟩⟩
  have hgp : QuasiIso (V ≫ g') := quasiIso_comp _ _
  refine ⟨Dp, hmap, V ≫ g', hgp, ?_, ⟨?_⟩⟩
  · simp only [Dp, Matrix.map_mul, hD', Matrix.mul_zero, Matrix.zero_mul]
  · have e1 : transfer ρ β Dp (V ≫ g') =
        matHom (bcMat ρ Dp) (bcMat ρ D') ((B₁⁻¹).map ρ) ((B₂⁻¹).map ρ)
          (by simp only [bcMat_eq, ← Matrix.map_mul, hV]) ≫ transfer ρ β D' g' := by
      simp only [transfer, Functor.map_comp, ← Category.assoc]
      rw [bcTwoTermHom_matHom]
    have e2 : matHom (bcMat ρ Dp) (bcMat ρ D') ((B₁⁻¹).map ρ) ((B₂⁻¹).map ρ)
          (by simp only [bcMat_eq, ← Matrix.map_mul, hV]) ≫ matHom (bcMat ρ D') D A₁ A₂ hA =
        matHom (bcMat ρ Dp) D 1 1 (by rw [hmap, Matrix.mul_one, Matrix.one_mul]) := by
      rw [matHom_comp]
      exact matHom_congr _ _ rB₁ rB₂ _ _
    exact (Homotopy.ofEq e1).trans ((hh.compLeft _).symm.trans
      (Homotopy.ofEq (by rw [← Category.assoc, e2])))

/-- The homology form of `compat_step_htpy`. -/
theorem compat_step_homology (hρ : Function.Surjective ρ)
    {K' : CochainComplex (ModuleCat.{0} R') ℤ}
    {K : CochainComplex (ModuleCat.{0} R) ℤ} (β : baseChangeComplex ρ K' ⟶ K) [QuasiIso β]
    (hflat : ∀ n, Module.Flat R' (K'.X n)) (N : ℤ)
    (hbound : ∀ M : ModuleCat.{0} R', Module.Finite R' M → ∀ i, N < i →
      Subsingleton ((tcx K' M).homology i))
    {n₁ n₂ : ℕ} (D : Matrix (Fin n₂) (Fin n₁) R) (hD : D.map (IsLocalRing.residue R) = 0)
    (g : twoTermComplex D ⟶ K) [QuasiIso g]
    {m₁ m₂ : ℕ} (D' : Matrix (Fin m₂) (Fin m₁) R') (hD' : D'.map (IsLocalRing.residue R') = 0)
    (g' : twoTermComplex D' ⟶ K') [QuasiIso g'] :
    ∃ (Dp : Matrix (Fin n₂) (Fin n₁) R') (hmap : bcMat ρ Dp = D) (gp : twoTermComplex Dp ⟶ K'),
      QuasiIso gp ∧ Dp.map (IsLocalRing.residue R') = 0 ∧
        Nonempty (Homotopy (transfer ρ β Dp gp)
          (matHom (bcMat ρ Dp) D 1 1 (by rw [hmap, Matrix.mul_one, Matrix.one_mul]) ≫ g)) ∧ ∀ i,
        HomologicalComplex.homologyMap (transfer ρ β Dp gp) i =
          HomologicalComplex.homologyMap
            (matHom (bcMat ρ Dp) D 1 1 (by rw [hmap, Matrix.mul_one, Matrix.one_mul]) ≫ g) i := by
  obtain ⟨Dp, hmap, gp, hq, hr, ⟨h⟩⟩ :=
    compat_step_htpy ρ hρ β hflat N hbound D hD g D' hD' g'
  exact ⟨Dp, hmap, gp, hq, hr, ⟨h⟩, fun i => h.homologyMap_eq i⟩

end Step



end ZInQ.Manuscript.RC.Even.E5
