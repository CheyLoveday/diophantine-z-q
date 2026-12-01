import Mathlib

/-!
# Finite modules of constant fibre rank over a reduced ring are projective

Let `R` be a reduced Noetherian ring and `M` a finitely generated `R`-module such that the
dimension of the fibre `κ(p) ⊗_R M` over the residue field `κ(p)` is the same number `r` at every
prime `p`. Then `M` is projective (locally free of rank `r`). This is the module form of the
standard fact that a coherent sheaf of constant fibre rank on a reduced Noetherian scheme is
locally free (Hartshorne, *Algebraic Geometry*, II, Exercise 5.8(c)).

The local case carries the content. Over a reduced local ring `A`, lift a basis of the closed fibre
to a surjection `g : Aʳ → N`. At every prime `Q`, the base change of `g` to `κ(Q)` is a surjection
between `κ(Q)`-vector spaces of the same dimension `r`, hence injective; so every coordinate of an
element of the kernel of `g` lies in `Q`. It therefore lies in the nilradical, which is zero.
-/

open TensorProduct

namespace ZInQKernel.OneProof.R16.ConstantFiberRank

section Local

variable {A : Type*} [CommRing A] [IsLocalRing A] [IsReduced A]
  {N : Type*} [AddCommGroup N] [Module A N] [Module.Finite A N]

/-- **Local case.** Over a reduced local ring, a finitely generated module whose fibre at every
prime has the same dimension as its closed fibre is free. -/
theorem free_of_finrank_fiber_eq
    (h : ∀ (Q : Ideal A) [Q.IsPrime], Module.finrank Q.ResidueField (Q.ResidueField ⊗[A] N) =
      Module.finrank (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A ⊗[A] N)) :
    Module.Free A N := by
  set k := IsLocalRing.ResidueField A
  set r := Module.finrank k (k ⊗[A] N)
  let b : Module.Basis (Fin r) k (k ⊗[A] N) := Module.finBasis k (k ⊗[A] N)
  have hlift : ∀ i, ∃ n : N, (1 : k) ⊗ₜ[A] n = b i := fun i =>
    TensorProduct.mk_surjective A N k IsLocalRing.residue_surjective (b i)
  choose f hf using hlift
  have hspan : Submodule.span A (Set.range f) = ⊤ :=
    IsLocalRing.span_eq_top_of_tmul_eq_basis f b hf
  let g : (Fin r → A) →ₗ[A] N := Fintype.linearCombination A f
  have hsurj : Function.Surjective g := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hspan]
  have hinj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    funext i
    have hmem : ∀ (Q : Ideal A), Q.IsPrime → v i ∈ Q := by
      intro Q hQ
      set K := Q.ResidueField
      let gK : K ⊗[A] (Fin r → A) →ₗ[K] K ⊗[A] N := LinearMap.baseChange K g
      have hgKs : Function.Surjective gK := LinearMap.lTensor_surjective K hsurj
      have hdim : Module.finrank K (K ⊗[A] (Fin r → A)) = Module.finrank K (K ⊗[A] N) := by
        rw [Module.finrank_baseChange, Module.finrank_fin_fun, h Q]
      have hgKi : Function.Injective gK :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).2 hgKs
      have h0 : gK ((1 : K) ⊗ₜ[A] v) = 0 := by
        simp only [gK, LinearMap.baseChange_tmul, LinearMap.mem_ker.1 hv, TensorProduct.tmul_zero]
      have h1 : (1 : K) ⊗ₜ[A] v = 0 := hgKi (h0.trans (map_zero gK).symm)
      have h2 := congrArg (fun x => TensorProduct.piScalarRight A K K (Fin r) x i) h1
      simp only [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul, map_zero,
        Pi.zero_apply] at h2
      rw [Algebra.smul_def, mul_one] at h2
      exact Ideal.algebraMap_residueField_eq_zero.1 h2
    have hnil : v i ∈ nilradical A := by
      rw [nilradical_eq_sInf]
      exact Submodule.mem_sInf.2 fun Q hQ => hmem Q hQ
    rw [nilradical_eq_zero] at hnil
    exact hnil
  exact Module.Free.of_equiv (LinearEquiv.ofBijective g ⟨hinj, hsurj⟩)

end Local

section Global

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- The fibre of `R_p ⊗_R M` at a prime `Q` of `R_p` has the dimension of the fibre of `M` at the
prime `q` of `R` below `Q`. -/
theorem finrank_fiber_localization (p : Ideal R) [p.IsPrime] (Q : Ideal (Localization.AtPrime p))
    [Q.IsPrime] :
    Module.finrank Q.ResidueField (Q.ResidueField ⊗[Localization.AtPrime p]
        (Localization.AtPrime p ⊗[R] M)) =
      Module.finrank (Q.comap (algebraMap R (Localization.AtPrime p))).ResidueField
        ((Q.comap (algebraMap R (Localization.AtPrime p))).ResidueField ⊗[R] M) := by
  set q := Q.comap (algebraMap R (Localization.AtPrime p))
  let φ : q.ResidueField →ₐ[R] Q.ResidueField :=
    Ideal.ResidueField.mapₐ q Q (Algebra.ofId R (Localization.AtPrime p)) rfl
  let _ : Algebra q.ResidueField Q.ResidueField := φ.toRingHom.toAlgebra
  have : IsScalarTower R q.ResidueField Q.ResidueField :=
    IsScalarTower.of_algebraMap_eq fun x => (φ.commutes x).symm
  have e1 := TensorProduct.AlgebraTensorModule.cancelBaseChange R (Localization.AtPrime p)
    Q.ResidueField Q.ResidueField M
  have e2 := TensorProduct.AlgebraTensorModule.cancelBaseChange R q.ResidueField
    Q.ResidueField Q.ResidueField M
  rw [e1.finrank_eq, ← e2.finrank_eq, Module.finrank_baseChange]

/-- The closed fibre of `R_p ⊗_R M` is the fibre of `M` at `p`. -/
theorem finrank_closedFiber_localization (p : Ideal R) [p.IsPrime] :
    Module.finrank (IsLocalRing.ResidueField (Localization.AtPrime p))
        (IsLocalRing.ResidueField (Localization.AtPrime p) ⊗[Localization.AtPrime p]
          (Localization.AtPrime p ⊗[R] M)) =
      Module.finrank p.ResidueField (p.ResidueField ⊗[R] M) :=
  (TensorProduct.AlgebraTensorModule.cancelBaseChange R (Localization.AtPrime p)
    (IsLocalRing.ResidueField (Localization.AtPrime p))
    (IsLocalRing.ResidueField (Localization.AtPrime p)) M).finrank_eq

variable [IsReduced R] [Module.Finite R M]

/-- **Constant fibre rank gives free stalks.** Over a reduced ring, if every fibre of the finitely
generated module `M` has dimension `r`, then `R_p ⊗_R M` is free over `R_p` for every prime `p`. -/
theorem free_localization_of_finrank_fiber (r : ℕ)
    (h : ∀ (p : Ideal R) [p.IsPrime], Module.finrank p.ResidueField (p.Fiber M) = r)
    (p : Ideal R) [p.IsPrime] :
    Module.Free (Localization.AtPrime p) (Localization.AtPrime p ⊗[R] M) := by
  refine free_of_finrank_fiber_eq fun Q _ => ?_
  rw [finrank_fiber_localization, finrank_closedFiber_localization]
  exact (h _).trans (h p).symm

/-- **Finite modules of constant fibre rank over a reduced Noetherian ring are projective**
(Hartshorne, *Algebraic Geometry*, II, Exercise 5.8(c), module form): if `R` is reduced and
Noetherian, `M` is finitely generated, and `dim_{κ(p)} κ(p) ⊗_R M = r` for every prime `p`, then `M`
is projective. -/
theorem projective_of_finrank_fiber [IsNoetherianRing R] (r : ℕ)
    (h : ∀ (p : Ideal R) [p.IsPrime], Module.finrank p.ResidueField (p.Fiber M) = r) :
    Module.Projective R M := by
  have : Module.FinitePresentation R M := Module.finitePresentation_of_finite R M
  rw [← Module.freeLocus_eq_univ_iff]
  refine Set.eq_univ_of_forall fun x => ?_
  rw [Module.mem_freeLocus_iff_tensor x (Localization.AtPrime x.asIdeal)]
  exact free_localization_of_finrank_fiber r h x.asIdeal

end Global

end ZInQKernel.OneProof.R16.ConstantFiberRank
