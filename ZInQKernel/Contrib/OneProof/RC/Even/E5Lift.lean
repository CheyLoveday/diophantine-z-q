import ZInQKernel.Contrib.OneProof.RC.Even.E5MinIso

/-!
# Lifting maps from two-term free complexes (E5, compatible models: step (i))

`exists_lift_twoTerm` (PROVED): let `g' : Q ⟶ K` be a quasi-isomorphism of complexes of
`R`-modules and `g : twoTermComplex D ⟶ K` any chain map. Then there is a chain map
`u : twoTermComplex D ⟶ Q` with `u ≫ g'` homotopic to `g`.

The lift is built on basis vectors: in degree `2` from surjectivity of `H²(g')`, in degree `1` from
injectivity of `H²(g')` and surjectivity of `H¹(g')`; the homotopy is the null-homotopic map of the
correction terms.

No local instances.
-/

noncomputable section

open CategoryTheory ZInQ.Manuscript.RC.Even.AppE

namespace ZInQ.Manuscript.RC.Even.E5

section Elem

theorem clsOf_sub {R : Type} [Ring R] (S : ShortComplex (ModuleCat.{0} R))
    (a b : LinearMap.ker S.g.hom) : clsOf S a - clsOf S b = clsOf S (a - b) :=
  (LinearMap.map_sub (S.moduleCatCyclesIso.inv ≫ S.homologyπ).hom a b).symm

variable {R : Type} [Ring R] {P K : CochainComplex (ModuleCat.{0} R) ℤ} (f : P ⟶ K)

theorem elem_surj_of_quasiIsoAt (n : ℤ) [QuasiIsoAt f n] (y : K.X n)
    (hy : (K.d n (n + 1)).hom y = 0) :
    ∃ x : P.X n, (P.d n (n + 1)).hom x = 0 ∧ ∃ w : K.X (n - 1),
      (f.f n).hom x - y = (K.d (n - 1) n).hom w := by
  have h := (quasiIsoAt_iff' f (n - 1) n (n + 1) (by simp) (by simp)).1 inferInstance
  rw [ShortComplex.quasiIso_iff, ConcreteCategory.isIso_iff_bijective] at h
  let S₂ := K.sc' (n - 1) n (n + 1)
  let S₁ := P.sc' (n - 1) n (n + 1)
  obtain ⟨c, hc⟩ := h.2 (clsOf S₂ ⟨y, hy⟩)
  obtain ⟨z, rfl⟩ := exists_clsOf_eq S₁ c
  rw [homologyMap_clsOf, ← sub_eq_zero, clsOf_sub] at hc
  obtain ⟨w, hw⟩ := (clsOf_eq_zero_iff _ _).1 hc
  exact ⟨z.1, z.2, w, hw.symm⟩

theorem elem_inj_of_quasiIsoAt (n : ℤ) [QuasiIsoAt f n] (x : P.X n)
    (hx : (P.d n (n + 1)).hom x = 0) (w : K.X (n - 1))
    (hw : (f.f n).hom x = (K.d (n - 1) n).hom w) :
    ∃ v : P.X (n - 1), (P.d (n - 1) n).hom v = x := by
  have h := (quasiIsoAt_iff' f (n - 1) n (n + 1) (by simp) (by simp)).1 inferInstance
  rw [ShortComplex.quasiIso_iff, ConcreteCategory.isIso_iff_bijective] at h
  let S₂ := K.sc' (n - 1) n (n + 1)
  let S₁ := P.sc' (n - 1) n (n + 1)
  have h0 : ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor' _ _ (n - 1) n
      (n + 1)).map f) (clsOf S₁ ⟨x, hx⟩) = 0 := by
    rw [homologyMap_clsOf, clsOf_eq_zero_iff]
    exact ⟨w, hw.symm⟩
  rw [← map_zero (ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor' _ _ (n - 1) n
      (n + 1)).map f)).hom] at h0
  obtain ⟨v, hv⟩ := (clsOf_eq_zero_iff S₁ _).1 (h.1 h0)
  exact ⟨v, hv⟩

theorem elem_surj' (i n k : ℤ) (hi : i + 1 = n) (hk : n + 1 = k) [QuasiIsoAt f n] (y : K.X n)
    (hy : (K.d n k).hom y = 0) :
    ∃ x : P.X n, (P.d n k).hom x = 0 ∧ ∃ w : K.X i, (f.f n).hom x - y = (K.d i n).hom w := by
  subst hi hk
  obtain ⟨x, hx, w, hw⟩ := elem_surj_of_quasiIsoAt f (i + 1) y hy
  refine ⟨x, hx, (K.XIsoOfEq (by omega : i + 1 - 1 = i)).hom w, ?_⟩
  rw [hw, ← ConcreteCategory.comp_apply, HomologicalComplex.XIsoOfEq_hom_comp_d]

theorem elem_inj' (i n k : ℤ) (hi : i + 1 = n) (hk : n + 1 = k) [QuasiIsoAt f n] (x : P.X n)
    (hx : (P.d n k).hom x = 0) (w : K.X i) (hw : (f.f n).hom x = (K.d i n).hom w) :
    ∃ v : P.X i, (P.d i n).hom v = x := by
  subst hi hk
  obtain ⟨v, hv⟩ := elem_inj_of_quasiIsoAt f (i + 1) x hx
    ((K.XIsoOfEq (by omega : i = i + 1 - 1)).hom w)
    (by rw [hw, ← ConcreteCategory.comp_apply, HomologicalComplex.XIsoOfEq_hom_comp_d])
  refine ⟨(P.XIsoOfEq (by omega : i + 1 - 1 = i)).hom v, ?_⟩
  rw [← ConcreteCategory.comp_apply, HomologicalComplex.XIsoOfEq_hom_comp_d, hv]

end Elem

section Lift

variable {R : Type} [CommRing R] {n₁ n₂ : ℕ} (D : Matrix (Fin n₂) (Fin n₁) R)
  {Q K : CochainComplex (ModuleCat.{0} R) ℤ}

/-- `(twoTermComplex D).X 1 ≅ R^{n₁}`. -/
abbrev tt0 : (twoTermComplex D).X 1 ≅ ModuleCat.of R (Fin n₁ → R) :=
  HomologicalComplex.doubleXIso₀ _ _

/-- `(twoTermComplex D).X 2 ≅ R^{n₂}`. -/
abbrev tt1 : (twoTermComplex D).X 2 ≅ ModuleCat.of R (Fin n₂ → R) :=
  HomologicalComplex.doubleXIso₁ _ _ (by decide)

theorem tt_d12 :
    (twoTermComplex D).d 1 2 = (tt0 D).hom ≫ ModuleCat.ofHom D.mulVecLin ≫ (tt1 D).inv :=
  HomologicalComplex.double_d _ _ (by decide)

theorem tt_d23 : (twoTermComplex D).d 2 3 = 0 :=
  HomologicalComplex.double_d_eq_zero₀ _ _ _ _ (by decide)

theorem tt_isZero (n : ℤ) (h1 : n ≠ 1) (h2 : n ≠ 2) : Limits.IsZero ((twoTermComplex D).X n) :=
  HomologicalComplex.isZero_double_X _ _ n h1 h2

/-- The homotopy data `s₂ : R^{n₂} → K^1`, `s₁ : R^{n₁} → K^0`, placed in degrees `2 → 1` and
`1 → 0`. -/
def liftHom (s₁ : (Fin n₁ → R) →ₗ[R] K.X 0) (s₂ : (Fin n₂ → R) →ₗ[R] K.X 1) (a b : ℤ) :
    (twoTermComplex D).X a ⟶ K.X b :=
  if h : a = 2 ∧ b = 1 then
    ((twoTermComplex D).XIsoOfEq h.1).hom ≫ (tt1 D).hom ≫ ModuleCat.ofHom s₂ ≫ (K.XIsoOfEq h.2).inv
  else if h : a = 1 ∧ b = 0 then
    ((twoTermComplex D).XIsoOfEq h.1).hom ≫ (tt0 D).hom ≫ ModuleCat.ofHom s₁ ≫ (K.XIsoOfEq h.2).inv
  else 0

omit [CommRing R] in
theorem lin_ext_single {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M] {n : ℕ}
    {f g : (Fin n → R) →ₗ[R] M} (h : ∀ j, f (Pi.single j 1) = g (Pi.single j 1)) : f = g :=
  LinearMap.pi_ext' fun j => LinearMap.ext_ring (h j)

variable {D}

/-- **Lifting along a quasi-isomorphism** (PROVED): a chain map from `twoTermComplex D` lifts
through a quasi-isomorphism up to homotopy. -/
theorem exists_lift_twoTerm (g' : Q ⟶ K) [QuasiIso g'] (g : twoTermComplex D ⟶ K) :
    ∃ u : twoTermComplex D ⟶ Q, Nonempty (Homotopy (u ≫ g') g) := by
  let g1 : (Fin n₁ → R) →ₗ[R] K.X 1 := ((tt0 D).inv ≫ g.f 1).hom
  let g2 : (Fin n₂ → R) →ₗ[R] K.X 2 := ((tt1 D).inv ≫ g.f 2).hom
  have F1 : ∀ v, (K.d 1 2).hom (g1 v) = g2 (D.mulVecLin v) := by
    intro v
    have h := ConcreteCategory.congr_hom (g.comm 1 2) ((tt0 D).inv.hom v)
    simp only [ConcreteCategory.comp_apply, tt_d12] at h
    rw [Iso.inv_hom_id_apply] at h
    exact h
  have F2 : ∀ v, (K.d 2 3).hom (g2 v) = 0 := by
    intro v
    have h := ConcreteCategory.congr_hom (g.comm 2 3) ((tt1 D).inv.hom v)
    simp only [ConcreteCategory.comp_apply, tt_d23] at h
    exact h.trans (by simp)
  have hq1 : QuasiIsoAt g' 1 := inferInstance
  have hq2 : QuasiIsoAt g' 2 := inferInstance
  have gc12 : ∀ q, (K.d 1 2).hom ((g'.f 1).hom q) = (g'.f 2).hom ((Q.d 1 2).hom q) := fun q => by
    have h := ConcreteCategory.congr_hom (g'.comm 1 2) q
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
    exact h
  -- degree two
  have st2 : ∀ j : Fin n₂, ∃ x : Q.X 2, (Q.d 2 3).hom x = 0 ∧ ∃ w : K.X 1,
      (g'.f 2).hom x - g2 (Pi.single j 1) = (K.d 1 2).hom w :=
    fun j => elem_surj' g' 1 2 3 rfl rfl _ (F2 _)
  choose x2 hx2 w2 hw2 using st2
  let u2 : (Fin n₂ → R) →ₗ[R] Q.X 2 := Fintype.linearCombination R x2
  let s2 : (Fin n₂ → R) →ₗ[R] K.X 1 := Fintype.linearCombination R w2
  have hu2d : (Q.d 2 3).hom ∘ₗ u2 = 0 := lin_ext_single fun j => by
    simp [u2, Fintype.linearCombination_apply_single, hx2]
  have hu2g : (g'.f 2).hom ∘ₗ u2 - g2 = (K.d 1 2).hom ∘ₗ s2 := lin_ext_single fun j => by
    simp [u2, s2, Fintype.linearCombination_apply_single, hw2]
  -- degree one
  have st1 : ∀ i : Fin n₁, ∃ q : Q.X 1, ∃ q' : Q.X 1, ∃ w' : K.X 0,
      (Q.d 1 2).hom q = u2 (D.mulVecLin (Pi.single i 1)) ∧ (Q.d 1 2).hom q' = 0 ∧
      (g'.f 1).hom q' - ((g'.f 1).hom q - g1 (Pi.single i 1) - s2 (D.mulVecLin (Pi.single i 1))) =
        (K.d 0 1).hom w' := by
    intro i
    set z := u2 (D.mulVecLin (Pi.single i 1))
    have hz : (Q.d 2 3).hom z = 0 := LinearMap.congr_fun hu2d _
    have hgz : (g'.f 2).hom z =
        (K.d 1 2).hom (g1 (Pi.single i 1) + s2 (D.mulVecLin (Pi.single i 1))) := by
      have := LinearMap.congr_fun hu2g (D.mulVecLin (Pi.single i 1))
      simp only [LinearMap.sub_apply, LinearMap.comp_apply] at this
      rw [map_add, F1, ← this]
      abel
    obtain ⟨q, hq⟩ := elem_inj' g' 1 2 3 rfl rfl z hz _ hgz
    have hc : (K.d 1 2).hom ((g'.f 1).hom q - g1 (Pi.single i 1) -
        s2 (D.mulVecLin (Pi.single i 1))) = 0 := by
      rw [map_sub, map_sub, gc12, hq, hgz, map_add]
      abel
    obtain ⟨q', hq', w', hw'⟩ := elem_surj' g' 0 1 2 rfl rfl _ hc
    exact ⟨q, q', w', hq, hq', hw'⟩
  choose q1 q1' w1 hq1d hq1'd hw1 using st1
  let u1 : (Fin n₁ → R) →ₗ[R] Q.X 1 := Fintype.linearCombination R (fun i => q1 i - q1' i)
  let s1 : (Fin n₁ → R) →ₗ[R] K.X 0 := Fintype.linearCombination R (fun i => -w1 i)
  have hu1d : (Q.d 1 2).hom ∘ₗ u1 = u2 ∘ₗ D.mulVecLin := lin_ext_single fun i => by
    simp only [u1, LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul, map_sub,
      hq1d, hq1'd, sub_zero]
  have hu1g : (g'.f 1).hom ∘ₗ u1 - g1 = (K.d 0 1).hom ∘ₗ s1 + s2 ∘ₗ D.mulVecLin :=
    lin_ext_single fun i => by
      simp only [u1, s1, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
        Fintype.linearCombination_apply_single, one_smul, map_sub, map_neg]
      have := hw1 i
      rw [← this]
      abel
  -- the chain map
  let u : twoTermComplex D ⟶ Q :=
    HomologicalComplex.mkHomFromDouble _ (by decide) (ModuleCat.ofHom u1) (ModuleCat.ofHom u2)
      (ModuleCat.hom_ext (hu1d.trans rfl))
      (fun k hk => by
        change 2 + 1 = k at hk
        subst hk
        exact ModuleCat.hom_ext hu2d)
  refine ⟨u, ⟨Homotopy.equivSubZero.symm ?_⟩⟩
  have hnull : u ≫ g' - g = Homotopy.nullHomotopicMap (liftHom D s1 s2) := by
    ext
    · rw [Homotopy.nullHomotopicMap_f (k₂ := 0) (k₀ := 2) rfl rfl]
      rename_i x
      obtain ⟨v, rfl⟩ : ∃ v, x = (tt0 D).inv.hom v :=
        ⟨(tt0 D).hom.hom x, (Iso.hom_inv_id_apply _ _).symm⟩
      have e := LinearMap.congr_fun hu1g v
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply] at e
      have hl21 : liftHom D s1 s2 2 1 = (tt1 D).hom ≫ ModuleCat.ofHom s2 := by
        simp [liftHom]
      have hl10 : liftHom D s1 s2 1 0 = (tt0 D).hom ≫ ModuleCat.ofHom s1 := by
        simp [liftHom]
      rw [hl21, hl10]
      erw [tt_d12]
      simp only [HomologicalComplex.sub_f_apply, HomologicalComplex.comp_f, u,
        HomologicalComplex.mkHomFromDouble_f₀, ModuleCat.hom_add, LinearMap.add_apply,
        ModuleCat.hom_sub, LinearMap.sub_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
        Iso.inv_hom_id_apply]
      rw [add_comm]
      exact e
    · rw [Homotopy.nullHomotopicMap_f (k₂ := 1) (k₀ := 3) rfl rfl]
      rename_i x
      obtain ⟨v, rfl⟩ : ∃ v, x = (tt1 D).inv.hom v :=
        ⟨(tt1 D).hom.hom x, (Iso.hom_inv_id_apply _ _).symm⟩
      have e := LinearMap.congr_fun hu2g v
      simp only [LinearMap.sub_apply, LinearMap.comp_apply] at e
      have hl21 : liftHom D s1 s2 2 1 = (tt1 D).hom ≫ ModuleCat.ofHom s2 := by
        simp [liftHom]
      rw [hl21]
      erw [tt_d23]
      simp only [HomologicalComplex.sub_f_apply, HomologicalComplex.comp_f, u,
        HomologicalComplex.mkHomFromDouble_f₁, ModuleCat.hom_sub, LinearMap.sub_apply,
        ModuleCat.hom_comp, LinearMap.comp_apply, Iso.inv_hom_id_apply, Limits.zero_comp, zero_add]
      exact e
  rw [hnull]
  exact Homotopy.nullHomotopy _ fun a b hab => by
    change ¬ b + 1 = a at hab
    rw [liftHom, dite_eq_right (by omega), dite_eq_right (by omega)]

/-- The lift is a quasi-isomorphism when `g` is, and the triangle commutes on cohomology. -/
theorem exists_lift_twoTerm_quasiIso (g' : Q ⟶ K) [QuasiIso g'] (g : twoTermComplex D ⟶ K)
    [QuasiIso g] :
    ∃ u : twoTermComplex D ⟶ Q, QuasiIso u ∧ ∀ i,
      HomologicalComplex.homologyMap u i ≫ HomologicalComplex.homologyMap g' i =
        HomologicalComplex.homologyMap g i := by
  obtain ⟨u, ⟨h⟩⟩ := exists_lift_twoTerm g' g
  have hH : ∀ i, HomologicalComplex.homologyMap u i ≫ HomologicalComplex.homologyMap g' i =
      HomologicalComplex.homologyMap g i := fun i => by
    rw [← HomologicalComplex.homologyMap_comp, h.homologyMap_eq]
  refine ⟨u, ⟨fun i => ?_⟩, hH⟩
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have h1 : IsIso (HomologicalComplex.homologyMap g' i) :=
    (quasiIsoAt_iff_isIso_homologyMap g' i).1 inferInstance
  have h2 : IsIso (HomologicalComplex.homologyMap g i) :=
    (quasiIsoAt_iff_isIso_homologyMap g i).1 inferInstance
  have e : HomologicalComplex.homologyMap u i =
      HomologicalComplex.homologyMap g i ≫ inv (HomologicalComplex.homologyMap g' i) := by
    rw [← hH i, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [e]
  infer_instance

end Lift

end ZInQ.Manuscript.RC.Even.E5
