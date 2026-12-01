import ZInQKernel.Contrib.OneProof.RC.Local.TameRingChange

/-!
# Comparisons from a complex with zero differentials, by cohomology

Manuscript `diophantine_zq.tex`, Lemma `ex:limits-derivative-switch` (tex 4834–4933): at a new
inert place the local complex is compared with the split local model
`L_v = D⁰ ⊕ (F ⊕ S)[-1] ⊕ D²[-2]`, a complex with zero differentials (tex 4857–4863). Over any
commutative ring `R`:

* `cohomAt A n` (definition): the cohomology `ker d_n / im d_{n-1}` of a graded complex `A`;
* `linearEquivOfSubsingleton` (definition): the linear equivalence of two zero modules;
* **`exists_quasiIso_of_cohomEquiv`** (PROVED): if `Z` has zero differentials and projective
  terms, and `cohomAt A n ≃ Z.X n` for every `n`, then there is a chain map `Z → A` which is a
  quasi-isomorphism (choose sections of the cocycles onto the cohomology, by projectivity).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E9

open CategoryTheory
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Manuscript.RC.Local

variable {R : Type} [CommRing R]

/-- The coboundaries in degree `n`, as a submodule of the cocycles. Kind: definition. -/
def cobdAt (A : GCx R) (n : ℤ) : Submodule R (LinearMap.ker (A.d n (n + 1) rfl)) :=
  (LinearMap.range (A.d (n - 1) n (by omega))).comap (LinearMap.ker (A.d n (n + 1) rfl)).subtype

/-- **The cohomology of a graded complex in degree `n`**: `ker d_n / im d_{n-1}`.
Kind: definition. -/
abbrev cohomAt (A : GCx R) (n : ℤ) : Type :=
  LinearMap.ker (A.d n (n + 1) rfl) ⧸ cobdAt A n

/-- **The linear equivalence of two zero modules.** Kind: definition. -/
def linearEquivOfSubsingleton (M N : Type) [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] [Subsingleton M] [Subsingleton N] : M ≃ₗ[R] N where
  toFun _ := 0
  invFun _ := 0
  map_add' _ _ := (add_zero 0).symm
  map_smul' _ _ := (smul_zero _).symm
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

/-- The cocycle section in degree `n` along a cohomology identification. Kind: PROVED. -/
theorem exists_cohomSection {Z A : GCx R} (n : ℤ) [Module.Projective R (Z.X n)]
    (e : cohomAt A n ≃ₗ[R] Z.X n) :
    ∃ g : Z.X n →ₗ[R] LinearMap.ker (A.d n (n + 1) rfl),
      ∀ z, e ((cobdAt A n).mkQ (g z)) = z := by
  let f : LinearMap.ker (A.d n (n + 1) rfl) →ₗ[R] Z.X n :=
    e.toLinearMap.comp (cobdAt A n).mkQ
  have hf : Function.Surjective f :=
    e.surjective.comp (Submodule.mkQ_surjective (cobdAt A n))
  obtain ⟨g, hg⟩ := Module.projective_lifting_property f LinearMap.id hf
  exact ⟨g, fun z => LinearMap.congr_fun hg z⟩

/-- The chosen cocycle section. Kind: definition. -/
def cohomSection {Z A : GCx R} (n : ℤ) [Module.Projective R (Z.X n)]
    (e : cohomAt A n ≃ₗ[R] Z.X n) : Z.X n →ₗ[R] LinearMap.ker (A.d n (n + 1) rfl) :=
  Classical.choose (exists_cohomSection n e)

/-- The chosen section is a section. Kind: PROVED. -/
theorem cohomSection_spec {Z A : GCx R} (n : ℤ) [Module.Projective R (Z.X n)]
    (e : cohomAt A n ≃ₗ[R] Z.X n) (z : Z.X n) :
    e ((cobdAt A n).mkQ (cohomSection n e z)) = z :=
  Classical.choose_spec (exists_cohomSection n e) z

/-- **The comparison from a complex with zero differentials**, built from the cocycle sections
(tex 4857–4863). Kind: definition (PROVED chain property). -/
def cohomModelHom {Z A : GCx R} [∀ n, Module.Projective R (Z.X n)]
    (e : ∀ n, cohomAt A n ≃ₗ[R] Z.X n)
    (hZ : ∀ i j (h : i + 1 = j) (z : Z.X i), Z.d i j h z = 0) : GHom Z A where
  f i j h := h ▸ (LinearMap.ker (A.d i (i + 1) rfl)).subtype.comp (cohomSection i (e i))
  comm i i₁ j j₁ hij h₁ h₂ hj x := by
    subst hij hj
    subst h₁
    change ((cohomSection (i + 1) (e (i + 1)) (Z.d i (i + 1) rfl x) : A.X (i + 1))) =
      A.d i (i + 1) rfl (cohomSection i (e i) x)
    rw [hZ, map_zero, (cohomSection i (e i) x).2]
    rfl

/-- **A complex with zero differentials and projective terms, with the cohomology of `A`, maps to
`A` by a quasi-isomorphism** (tex 4857–4863). Kind: PROVED. -/
theorem cohomModelHom_quasiIso {Z A : GCx R} [∀ n, Module.Projective R (Z.X n)]
    (e : ∀ n, cohomAt A n ≃ₗ[R] Z.X n)
    (hZ : ∀ i j (h : i + 1 = j) (z : Z.X i), Z.d i j h z = 0) :
    QuasiIso (GHom.toCC (cohomModelHom e hZ)) := by
  rw [quasiIso_iff]
  intro n
  apply quasiIsoAt_toCC_of_elementwise (cohomModelHom e hZ) (n - 1) n (n + 1) (by omega) rfl
  · intro z _ y hy
    have hmem : cohomSection n (e n) z ∈ cobdAt A n := ⟨y, hy⟩
    have hz : z = 0 := by
      rw [← cohomSection_spec n (e n) z, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero _).mpr hmem, map_zero]
    exact ⟨0, by rw [map_zero, hz]⟩
  · intro w hw
    refine ⟨e n ((cobdAt A n).mkQ ⟨w, hw⟩), hZ _ _ _ _, ?_⟩
    have h1 : (cobdAt A n).mkQ (cohomSection n (e n) (e n ((cobdAt A n).mkQ ⟨w, hw⟩))) =
        (cobdAt A n).mkQ ⟨w, hw⟩ :=
      (e n).injective (cohomSection_spec n (e n) _)
    obtain ⟨y, hy⟩ := (Submodule.Quotient.eq _).mp h1
    exact ⟨y, hy.symm⟩

/-- **The comparison exists** (tex 4857–4863). Kind: PROVED. -/
theorem exists_quasiIso_of_cohomEquiv {Z A : GCx R} [∀ n, Module.Projective R (Z.X n)]
    (e : ∀ n, cohomAt A n ≃ₗ[R] Z.X n)
    (hZ : ∀ i j (h : i + 1 = j) (z : Z.X i), Z.d i j h z = 0) :
    ∃ iL : GHom Z A, QuasiIso (GHom.toCC iL) :=
  ⟨cohomModelHom e hZ, cohomModelHom_quasiIso e hZ⟩

end ZInQ.Contrib.OneProof.Ms7Mx.E9
