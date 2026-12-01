import ZInQKernel.Contrib.RC53Assist.CalibrationModel.IntegralReplacement
import ZInQKernel.Contrib.CloudB3RC53.ClearingComplex.SelmerLink
import ZInQKernel.Contrib.CloudB3RC53.SelmerDuality.Dual

/-!
# S1: a finite free model `M_K` of the integral compact Kummer complex `C_K`

Manuscript `diophantine_zq.tex`, the ordinary compact Kummer Selmer complex (tex 5251–5313):
"perfection of `C_K` makes its cohomology finitely generated" (tex 5261–5262), (5.7a)
"a minimal finite free `ℤ₂` model of `C_K`" (tex 5282–5283), `H⁰(C_K) = 0` (tex 5285–5287),
the free ranks one in degrees one and two (tex 5304–5312) and `H³(C_K)` torsion (5.7b); used by
Lemma 8.8 (tex 3951–3968) and by (5.7c) (tex 5336–5353).

Over the principal ideal domain `ℤ₂`, presentations of the (finitely generated) cohomology give
a degreewise finite free complex and an actual quasi-isomorphism to `C_K`
(`RC53Assist.CalibrationModel`: `elementaryComplex`, `elementaryComparison_quasiIso`); with the
cohomology shape of `C_K` it is the integral core-and-disks complex `blockComplex D₁ D₂ D₃`
(`calibrationBlockIso`). This file carries that complex into the block format of the repaired
central fibre (`ClearingComplex.BlockComplex`, terms `Fin m₀`, `Fin m₀ ⊕ Unit ⊕ Fin m₁`,
`Fin m₁ ⊕ Unit ⊕ Fin m₂`, `Fin m₂`) and builds the comparison `j : M_K → C_K` as a chain map of
the repo's complexes.

* `BlockComplex.ofDisks B₁ B₂ B₃` (definition): the block complex of three square disk matrices;
* `ofDisksIso` (definition): its cochain complex is `blockComplex B₁ B₂ B₃` (integral chain
  isomorphism, degreewise a reindexing of coordinates);
* `GHom.ofCC` (definition), `GHom.toCC_ofCC` (PROVED): a morphism of the underlying cochain
  complexes as a chain map of the repo's complexes;
* `KummerPerfect S W hFull` (definition, the inputs): finitely generated integral cohomology of
  `C_K` and its cohomology shape;
* **`kummerModel`, `kummerModelHom`** (definitions) and **`kummerModelHom_quasiIso`** (PROVED):
  the finite free model `M_K` and the quasi-isomorphism `j : M_K → C_K` over `ℤ₂`.

Inputs (`KummerPerfect`): `finite` — P: Nekovář, *Selmer complexes*, Astérisque 310 (2006),
perfectness of Selmer complexes over `ℤ₂` (UNREAD); `shape` — M: tex 5285–5312 (with the Nekovář
duality cited there, UNREAD).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3StageMaps

open CategoryTheory Matrix
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.CloudB3RC53.ClearingComplex (BlockComplex)
open ZInQ.Contrib.CloudB3RC53.SelmerDuality (GHom.toCC GHom.toCC_f_apply)
open ZInQ.Contrib.RC53Assist.CalibrationIntegral (blockComplex blockComplex_d0 blockComplex_d1
  blockComplex_d2 blockD0 blockD1 blockD2)
open ZInQ.Contrib.RC53Assist.CalibrationModel (CalibrationCohomologyShape chosenPresentations
  calibrationDiskMatrix calibrationBlockIso elementaryComplex elementaryComparison
  elementaryComparison_quasiIso)
open ZInQ.Manuscript.RC53Assist.CentralKummer (tateKummerSelData compactKummerComplex)

/-! ### The block complex of three disk matrices -/

section Disks

variable {R : Type} [CommRing R] {m₁ m₂ m₃ : ℕ}

/-- The first differential: the disk `B₁` into the first summand of degree one. -/
def disk0 (B₁ : Matrix (Fin m₁) (Fin m₁) R) : Matrix (Fin m₁ ⊕ Unit ⊕ Fin m₂) (Fin m₁) R :=
  Matrix.of fun r c => Sum.elim (fun i => B₁ i c) (fun _ => 0) r

/-- The middle differential: the disk `B₂` from the last summand of degree one into the first
summand of degree two. -/
def disk1 (B₂ : Matrix (Fin m₂) (Fin m₂) R) :
    Matrix (Fin m₂ ⊕ Unit ⊕ Fin m₃) (Fin m₁ ⊕ Unit ⊕ Fin m₂) R :=
  Matrix.of fun r c =>
    Sum.elim (fun i => Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun j => B₂ i j)) c)
      (fun _ => 0) r

/-- The last differential: the disk `B₃` from the last summand of degree two. -/
def disk2 (B₃ : Matrix (Fin m₃) (Fin m₃) R) : Matrix (Fin m₃) (Fin m₂ ⊕ Unit ⊕ Fin m₃) R :=
  Matrix.of fun r c => Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun j => B₃ r j)) c

theorem disk1_mul_disk0 (B₁ : Matrix (Fin m₁) (Fin m₁) R) (B₂ : Matrix (Fin m₂) (Fin m₂) R) :
    disk1 (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) B₂ * disk0 (m₂ := m₂) B₁ = 0 := by
  ext r c
  rcases r with i | u | i <;>
    simp [disk0, disk1, Matrix.mul_apply, Fintype.sum_sum_type]

theorem disk2_mul_disk1 (B₂ : Matrix (Fin m₂) (Fin m₂) R) (B₃ : Matrix (Fin m₃) (Fin m₃) R) :
    disk2 (m₂ := m₂) B₃ * disk1 (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) B₂ = 0 := by
  ext r c
  simp [disk1, disk2, Matrix.mul_apply, Fintype.sum_sum_type]

/-- **The block complex of three square disk matrices.** Definition. -/
def BlockComplex.ofDisks (B₁ : Matrix (Fin m₁) (Fin m₁) R) (B₂ : Matrix (Fin m₂) (Fin m₂) R)
    (B₃ : Matrix (Fin m₃) (Fin m₃) R) : BlockComplex R where
  m0 := m₁
  m1 := m₂
  m2 := m₃
  d0 := disk0 B₁
  d1 := disk1 B₂
  d2 := disk2 B₃
  d1_d0 := disk1_mul_disk0 B₁ B₂
  d2_d1 := disk2_mul_disk1 B₂ B₃

/-- Coordinates of the middle terms: `(Fin a ⊕ Unit ⊕ Fin b → R) ≃ R × (Fin a → R) × (Fin b → R)`
(line first). Definition. -/
def midEquiv (a b : ℕ) : (Fin a ⊕ Unit ⊕ Fin b → R) ≃ₗ[R] R × (Fin a → R) × (Fin b → R) where
  toFun x := (x (Sum.inr (Sum.inl ())), fun i => x (Sum.inl i), fun i => x (Sum.inr (Sum.inr i)))
  invFun y := Sum.elim y.2.1 (Sum.elim (fun _ => y.1) y.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    funext r
    rcases r with i | u | i
    · rfl
    · rfl
    · rfl
  right_inv _ := rfl

/-- A linear equivalence between two subsingleton modules. -/
def subsingletonEquiv {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Subsingleton M] [Subsingleton N] : M ≃ₗ[R] N where
  toFun _ := 0
  invFun _ := 0
  map_add' _ _ := (add_zero 0).symm
  map_smul' _ _ := (smul_zero _).symm
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

variable (B₁ : Matrix (Fin m₁) (Fin m₁) R) (B₂ : Matrix (Fin m₂) (Fin m₂) R)
  (B₃ : Matrix (Fin m₃) (Fin m₃) R)

theorem ofDisks_X_subsingleton (n : ℤ) (hn : n < 0 ∨ 3 < n) :
    Subsingleton (((BlockComplex.ofDisks B₁ B₂ B₃).toGCx.toCC).X n) := by
  rcases n with n | n
  · rcases n with _ | _ | _ | _ | n
    · norm_num at hn
    · norm_num at hn
    · norm_num at hn
    · norm_num at hn
    · exact inferInstanceAs (Subsingleton (Empty → R))
  · exact inferInstanceAs (Subsingleton (Empty → R))

theorem blockComplex_X_subsingleton (n : ℤ) (hn : n < 0 ∨ 3 < n) :
    Subsingleton ((blockComplex B₁ B₂ B₃).X n) := by
  rcases n with n | n
  · rcases n with _ | _ | _ | _ | n
    · norm_num at hn
    · norm_num at hn
    · norm_num at hn
    · norm_num at hn
    · exact inferInstanceAs (Subsingleton PUnit)
  · exact inferInstanceAs (Subsingleton PUnit)

/-- The degreewise coordinates of `ofDisks` against `blockComplex`. Definition. -/
def ofDisksCoord : (n : ℤ) →
    ((BlockComplex.ofDisks B₁ B₂ B₃).toGCx.toCC).X n ≃ₗ[R] (blockComplex B₁ B₂ B₃).X n
  | .ofNat 0 => LinearEquiv.refl R (Fin m₁ → R)
  | .ofNat 1 => midEquiv m₁ m₂
  | .ofNat 2 => midEquiv m₂ m₃
  | .ofNat 3 => LinearEquiv.refl R (Fin m₃ → R)
  | .ofNat (n + 4) => by
      let := ofDisks_X_subsingleton B₁ B₂ B₃ (.ofNat (n + 4))
        (by simp only [Int.ofNat_eq_natCast]; omega)
      let := blockComplex_X_subsingleton B₁ B₂ B₃ (.ofNat (n + 4))
        (by simp only [Int.ofNat_eq_natCast]; omega)
      exact subsingletonEquiv
  | .negSucc n => by
      let := ofDisks_X_subsingleton B₁ B₂ B₃ (.negSucc n) (by omega)
      let := blockComplex_X_subsingleton B₁ B₂ B₃ (.negSucc n) (by omega)
      exact subsingletonEquiv

/-- **The cochain complex of `ofDisks B₁ B₂ B₃` is `blockComplex B₁ B₂ B₃`** (integral chain
isomorphism). Definition. -/
def ofDisksIso : (BlockComplex.ofDisks B₁ B₂ B₃).toGCx.toCC ≅ blockComplex B₁ B₂ B₃ :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (ofDisksCoord B₁ B₂ B₃ n).toModuleIso) (by
    intro i j hij
    have hj : i + 1 = j := hij
    subst j
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rcases i with n | n
    · rcases n with _ | _ | _ | n
      · change ((blockComplex B₁ B₂ B₃).d 0 1).hom (ofDisksCoord B₁ B₂ B₃ 0 x) =
          ofDisksCoord B₁ B₂ B₃ 1 ((((BlockComplex.ofDisks B₁ B₂ B₃).toGCx.toCC).d 0 1).hom x)
        erw [blockComplex_d0, GCx.toCC_d_hom _ 0 1 rfl]
        change (((0 : R), B₁ *ᵥ x, (0 : Fin m₂ → R)) : R × (Fin m₁ → R) × (Fin m₂ → R)) =
          ((disk0 (m₂ := m₂) B₁ *ᵥ x) (Sum.inr (Sum.inl ())),
            fun i => (disk0 (m₂ := m₂) B₁ *ᵥ x) (Sum.inl i),
            fun i => (disk0 (m₂ := m₂) B₁ *ᵥ x) (Sum.inr (Sum.inr i)))
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · simp [disk0, Matrix.mulVec, dotProduct]
        · funext i
          simp [disk0, Matrix.mulVec, dotProduct]
        · funext i
          simp [disk0, Matrix.mulVec, dotProduct]
      · change ((blockComplex B₁ B₂ B₃).d 1 2).hom (ofDisksCoord B₁ B₂ B₃ 1 x) =
          ofDisksCoord B₁ B₂ B₃ 2 ((((BlockComplex.ofDisks B₁ B₂ B₃).toGCx.toCC).d 1 2).hom x)
        erw [blockComplex_d1, GCx.toCC_d_hom _ 1 2 rfl]
        change (((0 : R), B₂ *ᵥ (fun k => x (Sum.inr (Sum.inr k))), (0 : Fin m₃ → R)) :
            R × (Fin m₂ → R) × (Fin m₃ → R)) =
          ((disk1 (m₁ := m₁) (m₃ := m₃) B₂ *ᵥ x) (Sum.inr (Sum.inl ())),
            fun i => (disk1 (m₁ := m₁) (m₃ := m₃) B₂ *ᵥ x) (Sum.inl i),
            fun i => (disk1 (m₁ := m₁) (m₃ := m₃) B₂ *ᵥ x) (Sum.inr (Sum.inr i)))
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · simp [disk1, Matrix.mulVec, dotProduct]
        · funext i
          simp [disk1, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
          rfl
        · funext i
          simp [disk1, Matrix.mulVec, dotProduct]
      · change ((blockComplex B₁ B₂ B₃).d 2 3).hom (ofDisksCoord B₁ B₂ B₃ 2 x) =
          ofDisksCoord B₁ B₂ B₃ 3 ((((BlockComplex.ofDisks B₁ B₂ B₃).toGCx.toCC).d 2 3).hom x)
        erw [blockComplex_d2, GCx.toCC_d_hom _ 2 3 rfl]
        change B₃ *ᵥ (fun k => x (Sum.inr (Sum.inr k))) = disk2 (m₂ := m₂) B₃ *ᵥ x
        funext i
        simp [disk2, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
        rfl
      · let := blockComplex_X_subsingleton B₁ B₂ B₃ (Int.ofNat (n + 1 + 1 + 1) + 1)
          (by simp only [Int.ofNat_eq_natCast]; omega)
        exact Subsingleton.elim _ _
    · let := ofDisks_X_subsingleton B₁ B₂ B₃ (Int.negSucc n) (by omega)
      have hx : x = 0 := Subsingleton.elim _ _
      simp only [hx, map_zero])

/-- The reindexing is a quasi-isomorphism. PROVED. -/
theorem ofDisksIso_quasiIso : QuasiIso (ofDisksIso B₁ B₂ B₃).hom := quasiIso_of_isIso _

end Disks

/-! ### Chain maps of the repo's complexes from morphisms of cochain complexes -/

section OfCC

variable {S : Type} [CommRing S] {A B : GCx S}

/-- A morphism of the underlying cochain complexes as a chain map of the repo's complexes.
Definition. -/
def GHom.ofCC (φ : A.toCC ⟶ B.toCC) : GHom A B where
  f i j h := by subst h; exact (φ.f i).hom
  comm i i₁ j j₁ hij h₁ h₂ hj x := by
    subst hij hj
    have hA : A.toCC.d i i₁ = ModuleCat.ofHom (A.d i i₁ h₁) := by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro y; exact GCx.toCC_d_hom A i i₁ h₁ y
    have hB : B.toCC.d i i₁ = ModuleCat.ofHom (B.d i i₁ h₂) := by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro y; exact GCx.toCC_d_hom B i i₁ h₂ y
    have e := φ.comm i i₁
    rw [hA, hB] at e
    exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) x).symm

/-- `GHom.toCC (GHom.ofCC φ) = φ`. PROVED. -/
theorem GHom.toCC_ofCC (φ : A.toCC ⟶ B.toCC) : GHom.toCC (GHom.ofCC φ) = φ := by
  ext n x
  rfl

end OfCC

/-! ### The model of `C_K` -/

section Model

variable {K : Type} [Field K] [NumberField K]
  (S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)))
  (W : WeierstrassCurve K) [W.IsElliptic]
  (hFull : ∀ n : ℕ, ZInQ.Manuscript.RC.CoefModules.FullTorsion K S W (2 ^ n))

/-- **The inputs of S1** (tex 5251–5313): the integral cohomology of the compact Kummer complex
`C_K` is finitely generated (perfectness, tex 5261–5262; P: Nekovář, *Selmer complexes*,
Astérisque 310 (2006), UNREAD), and it has the cohomology shape of tex 5285–5312: zero outside
degrees one to three, free rank one in degrees one and two, torsion in degree three (M).
Definition. -/
structure KummerPerfect : Prop where
  /-- finitely generated integral cohomology (perfectness of `C_K`) -/
  finite : ∀ n : ℤ, Module.Finite ℤ_[2] ((compactKummerComplex S W hFull).homology n)
  /-- the cohomology shape of `C_K` -/
  shape : CalibrationCohomologyShape (compactKummerComplex S W hFull)

variable {S W hFull}

/-- **The finite free model `M_K` of `C_K`** (tex 5282–5283): the block complex of the three
integral disk matrices of the chosen Smith presentations of `H¹, H², H³(C_K)`. Definition. -/
def kummerModel (hP : KummerPerfect S W hFull) : BlockComplex ℤ_[2] :=
  BlockComplex.ofDisks (calibrationDiskMatrix (compactKummerComplex S W hFull) hP.finite 1)
    (calibrationDiskMatrix (compactKummerComplex S W hFull) hP.finite 2)
    (calibrationDiskMatrix (compactKummerComplex S W hFull) hP.finite 3)

/-- The comparison `M_K → C_K` as a morphism of cochain complexes: the reindexing to the
core-and-disks complex, the normal form, and the comparison built from the cohomology
presentations. Definition. -/
def kummerModelCC (hP : KummerPerfect S W hFull) :
    (kummerModel hP).toGCx.toCC ⟶ (selCx (tateKummerSelData S W hFull)).toCC :=
  (ofDisksIso _ _ _).hom ≫
    (calibrationBlockIso (compactKummerComplex S W hFull) hP.finite hP.shape).inv ≫
      elementaryComparison (compactKummerComplex S W hFull)
        (chosenPresentations (compactKummerComplex S W hFull) hP.finite)

/-- **The comparison `j : M_K → C_K`** as a chain map of the repo's complexes. Definition. -/
def kummerModelHom (hP : KummerPerfect S W hFull) :
    GHom (kummerModel hP).toGCx (selCx (tateKummerSelData S W hFull)) :=
  GHom.ofCC (kummerModelCC hP)

/-- **`j : M_K → C_K` is a quasi-isomorphism over `ℤ₂`** (S1). PROVED. -/
theorem kummerModelHom_quasiIso (hP : KummerPerfect S W hFull) :
    QuasiIso (GHom.toCC (kummerModelHom hP)) := by
  rw [kummerModelHom, GHom.toCC_ofCC, kummerModelCC]
  have hB : QuasiIso (calibrationBlockIso (compactKummerComplex S W hFull) hP.finite
      hP.shape).inv := quasiIso_of_isIso _
  exact quasiIso_comp _ _ (hφ := ofDisksIso_quasiIso _ _ _)
    (hφ' := quasiIso_comp _ _ (hφ := hB)
      (hφ' := elementaryComparison_quasiIso (compactKummerComplex S W hFull)
        (chosenPresentations (compactKummerComplex S W hFull) hP.finite)))

/-- **S1** (tex 5282–5283): a finite free block model of `C_K` with a quasi-isomorphism to `C_K`
over `ℤ₂`. PROVED. -/
theorem exists_kummerModel (hP : KummerPerfect S W hFull) :
    ∃ (M : BlockComplex ℤ_[2]) (j : GHom M.toGCx (selCx (tateKummerSelData S W hFull))),
      QuasiIso (GHom.toCC j) :=
  ⟨kummerModel hP, kummerModelHom hP, kummerModelHom_quasiIso hP⟩

end Model

end ZInQ.Contrib.OneProof.Ms3StageMaps
