import ZInQKernel.Contrib.OneProof.RC.Even.E5Compat

/-!
# Compatible two-term models over an inverse system, and the matrix over the limit (E5 (iv))

`exists_compatible_twoTerm_models` (PROVED): for an inverse system of Noetherian local rings
`R k` with surjective local transitions `ρ k : R (k+1) →+* R k`, complexes `K k` satisfying the
level-model hypotheses (a)–(d) of `exists_twoTerm_model`, and quasi-isomorphisms
`β k : R k ⊗ K (k+1) ⟶ K k`, there are matrices `D k` of fixed size with entries in the maximal
ideals, reducing exactly (`bcMat (ρ k) (D (k+1)) = D k`), and quasi-isomorphisms
`g k : twoTermComplex (D k) ⟶ K k` compatible on cohomology:
`H^i(transfer (ρ k) (β k) (D (k+1)) (g (k+1))) = H^i(matHom … 1 1 ≫ g k)`.

`exists_compatible_twoTerm_models_htpy` (PROVED, edition 2): the same with each transfer
chain-homotopic to `matHom … 1 1 ≫ g k` (so the compatibility survives non-flat base change),
and the cohomology identity derived from it.

`exists_limit_matrix` (PROVED): if `A` maps compatibly to the `R k` and `A → lim R k` is bijective,
compatible matrices come from a single matrix over `A`.

Edition 2 adds `exists_next_htpy`, `modelSeqH`, `exists_compatible_twoTerm_models_htpy`; every
edition-1 declaration is unchanged.

No local instances.
-/

noncomputable section

open CategoryTheory ZInQ.Manuscript.RC.Even.AppE

namespace ZInQ.Manuscript.RC.Even.E5

section System

variable {R : ℕ → Type} [∀ k, CommRing (R k)] [∀ k, IsLocalRing (R k)]
  [∀ k, IsNoetherianRing (R k)] (ρ : ∀ k, R (k + 1) →+* R k) [∀ k, IsLocalHom (ρ k)]
  (hρ : ∀ k, Function.Surjective (ρ k)) (K : ∀ k, CochainComplex (ModuleCat.{0} (R k)) ℤ)
  (β : ∀ k, baseChangeComplex (ρ k) (K (k + 1)) ⟶ K k) [∀ k, QuasiIso (β k)]
  (hflat : ∀ k n, Module.Flat (R k) ((K k).X n))
  (hfin : ∀ k i, Module.Finite (R k) ((K k).homology i)) (N : ℤ)
  (hbound : ∀ k (M : ModuleCat.{0} (R k)), Module.Finite (R k) M → ∀ i, N < i →
    Subsingleton ((tcx (K k) M).homology i))
  (hres : ∀ k (i : ℤ), i ≠ 1 → i ≠ 2 → Subsingleton ((tcx (K k) (resMod (R k))).homology i))

/-- A level model of `K k` with matrix of size `n₂ × n₁`. -/
structure LevelModel (k : ℕ) (n₁ n₂ : ℕ) where
  D : Matrix (Fin n₂) (Fin n₁) (R k)
  g : twoTermComplex D ⟶ K k
  qis : QuasiIso g
  res : D.map (IsLocalRing.residue (R k)) = 0

include hflat hfin hbound hres in
theorem exists_levelModel (k : ℕ) : ∃ n₁ n₂ : ℕ, Nonempty (LevelModel K k n₁ n₂) := by
  obtain ⟨n₁, n₂, D, g, hg, hD⟩ := exists_twoTerm_model (K k) (hflat k) (hfin k) N (hbound k)
    (hres k)
  exact ⟨n₁, n₂, ⟨⟨D, g, hg, hD⟩⟩⟩

include hρ hflat hfin hbound hres in
theorem exists_next (k : ℕ) {n₁ n₂ : ℕ} (s : LevelModel K k n₁ n₂) :
    ∃ t : LevelModel K (k + 1) n₁ n₂, ∃ hmap : bcMat (ρ k) t.D = s.D, ∀ i,
      HomologicalComplex.homologyMap (transfer (ρ k) (β k) t.D t.g) i =
        HomologicalComplex.homologyMap
          (matHom (bcMat (ρ k) t.D) s.D 1 1 (by rw [hmap, Matrix.mul_one, Matrix.one_mul]) ≫ s.g)
          i := by
  obtain ⟨m₁, m₂, ⟨s'⟩⟩ := exists_levelModel K hflat hfin N hbound hres (k + 1)
  have := s.qis
  have := s'.qis
  obtain ⟨Dp, hmap, gp, hgp, hres', hH⟩ := compat_step (ρ k) (hρ k) (β k) (hflat (k + 1)) N
    (hbound (k + 1)) s.D s.res s.g s'.D s'.res s'.g
  exact ⟨⟨Dp, gp, hgp, hres'⟩, hmap, hH⟩

/-- The sequence of compatible level models, by recursion. -/
noncomputable def modelSeq {n₁ n₂ : ℕ} (s₀ : LevelModel K 0 n₁ n₂) : ∀ k, LevelModel K k n₁ n₂
  | 0 => s₀
  | k + 1 => (exists_next ρ hρ K β hflat hfin N hbound hres k (modelSeq s₀ k)).choose

include hρ hflat hfin hbound hres in
/-- **Compatible two-term models over an inverse system** (PROVED). -/
theorem exists_compatible_twoTerm_models :
    ∃ (n₁ n₂ : ℕ) (D : ∀ k, Matrix (Fin n₂) (Fin n₁) (R k)) (g : ∀ k, twoTermComplex (D k) ⟶ K k),
      (∀ k, QuasiIso (g k)) ∧ (∀ k, (D k).map (IsLocalRing.residue (R k)) = 0) ∧
      ∃ hmap : ∀ k, bcMat (ρ k) (D (k + 1)) = D k, ∀ k i,
        HomologicalComplex.homologyMap (transfer (ρ k) (β k) (D (k + 1)) (g (k + 1))) i =
          HomologicalComplex.homologyMap
            (matHom (bcMat (ρ k) (D (k + 1))) (D k) 1 1
              (by rw [hmap k, Matrix.mul_one, Matrix.one_mul]) ≫ g k) i := by
  obtain ⟨n₁, n₂, ⟨s₀⟩⟩ := exists_levelModel K hflat hfin N hbound hres 0
  let seq := modelSeq ρ hρ K β hflat hfin N hbound hres s₀
  have hspec : ∀ k, ∃ hmap : bcMat (ρ k) (seq (k + 1)).D = (seq k).D, ∀ i,
      HomologicalComplex.homologyMap (transfer (ρ k) (β k) (seq (k + 1)).D (seq (k + 1)).g) i =
        HomologicalComplex.homologyMap
          (matHom (bcMat (ρ k) (seq (k + 1)).D) (seq k).D 1 1
            (by rw [hmap, Matrix.mul_one, Matrix.one_mul]) ≫ (seq k).g) i := fun k =>
    (exists_next ρ hρ K β hflat hfin N hbound hres k (seq k)).choose_spec
  exact ⟨n₁, n₂, fun k => (seq k).D, fun k => (seq k).g, fun k => (seq k).qis,
    fun k => (seq k).res, fun k => (hspec k).choose, fun k => (hspec k).choose_spec⟩

include hρ hflat hfin hbound hres in
theorem exists_next_htpy (k : ℕ) {n₁ n₂ : ℕ} (s : LevelModel K k n₁ n₂) :
    ∃ t : LevelModel K (k + 1) n₁ n₂, ∃ hmap : bcMat (ρ k) t.D = s.D,
      Nonempty (Homotopy (transfer (ρ k) (β k) t.D t.g)
        (matHom (bcMat (ρ k) t.D) s.D 1 1 (by rw [hmap, Matrix.mul_one, Matrix.one_mul]) ≫
          s.g)) := by
  obtain ⟨m₁, m₂, ⟨s'⟩⟩ := exists_levelModel K hflat hfin N hbound hres (k + 1)
  have := s.qis
  have := s'.qis
  obtain ⟨Dp, hmap, gp, hgp, hres', hH⟩ := compat_step_htpy (ρ k) (hρ k) (β k) (hflat (k + 1)) N
    (hbound (k + 1)) s.D s.res s.g s'.D s'.res s'.g
  exact ⟨⟨Dp, gp, hgp, hres'⟩, hmap, hH⟩

/-- The sequence of compatible level models, up to homotopy, by recursion. -/
noncomputable def modelSeqH {n₁ n₂ : ℕ} (s₀ : LevelModel K 0 n₁ n₂) : ∀ k, LevelModel K k n₁ n₂
  | 0 => s₀
  | k + 1 => (exists_next_htpy ρ hρ K β hflat hfin N hbound hres k (modelSeqH s₀ k)).choose

include hρ hflat hfin hbound hres in
/-- **Compatible two-term models over an inverse system, up to homotopy** (PROVED): as
`exists_compatible_twoTerm_models`, with each transfer chain-homotopic to `matHom … 1 1 ≫ g k`
(hence also equal on cohomology). -/
theorem exists_compatible_twoTerm_models_htpy :
    ∃ (n₁ n₂ : ℕ) (D : ∀ k, Matrix (Fin n₂) (Fin n₁) (R k)) (g : ∀ k, twoTermComplex (D k) ⟶ K k),
      (∀ k, QuasiIso (g k)) ∧ (∀ k, (D k).map (IsLocalRing.residue (R k)) = 0) ∧
      ∃ hmap : ∀ k, bcMat (ρ k) (D (k + 1)) = D k,
        (∀ k, Nonempty (Homotopy (transfer (ρ k) (β k) (D (k + 1)) (g (k + 1)))
          (matHom (bcMat (ρ k) (D (k + 1))) (D k) 1 1
            (by rw [hmap k, Matrix.mul_one, Matrix.one_mul]) ≫ g k))) ∧
        ∀ k i,
          HomologicalComplex.homologyMap (transfer (ρ k) (β k) (D (k + 1)) (g (k + 1))) i =
            HomologicalComplex.homologyMap
              (matHom (bcMat (ρ k) (D (k + 1))) (D k) 1 1
                (by rw [hmap k, Matrix.mul_one, Matrix.one_mul]) ≫ g k) i := by
  obtain ⟨n₁, n₂, ⟨s₀⟩⟩ := exists_levelModel K hflat hfin N hbound hres 0
  let seq := modelSeqH ρ hρ K β hflat hfin N hbound hres s₀
  have hspec : ∀ k, ∃ hmap : bcMat (ρ k) (seq (k + 1)).D = (seq k).D,
      Nonempty (Homotopy (transfer (ρ k) (β k) (seq (k + 1)).D (seq (k + 1)).g)
        (matHom (bcMat (ρ k) (seq (k + 1)).D) (seq k).D 1 1
          (by rw [hmap, Matrix.mul_one, Matrix.one_mul]) ≫ (seq k).g)) := fun k =>
    (exists_next_htpy ρ hρ K β hflat hfin N hbound hres k (seq k)).choose_spec
  refine ⟨n₁, n₂, fun k => (seq k).D, fun k => (seq k).g, fun k => (seq k).qis,
    fun k => (seq k).res, fun k => (hspec k).choose, fun k => (hspec k).choose_spec, fun k i => ?_⟩
  obtain ⟨h⟩ := (hspec k).choose_spec
  exact h.homologyMap_eq i

end System

section Limit

variable {A : Type} [CommRing A] {R : ℕ → Type} [∀ k, CommRing (R k)]
  (ρ : ∀ k, R (k + 1) →+* R k) (π : ∀ k, A →+* R k)

/-- **The matrix over the limit** (PROVED): if every compatible family in `lim R k` comes from a
unique element of `A`, compatible matrices come from a matrix over `A`. -/
theorem exists_limit_matrix
    (hlim : ∀ x : ∀ k, R k, (∀ k, ρ k (x (k + 1)) = x k) → ∃ a : A, ∀ k, π k a = x k)
    {n₁ n₂ : ℕ} (D : ∀ k, Matrix (Fin n₂) (Fin n₁) (R k))
    (hD : ∀ k, (D (k + 1)).map (ρ k) = D k) :
    ∃ DA : Matrix (Fin n₂) (Fin n₁) A, ∀ k, DA.map (π k) = D k := by
  choose a ha using fun i j => hlim (fun k => D k i j) fun k => by
    have := congrFun (congrFun (hD k) i) j
    rwa [Matrix.map_apply] at this
  exact ⟨Matrix.of a, fun k => by
    ext i j
    exact ha i j k⟩

end Limit


end ZInQ.Manuscript.RC.Even.E5
