import Mathlib.RingTheory.Length
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Localization.AtPrime.Basic
import ZInQKernel.Contrib.OneProof.RC.Even.KatoJIdeal

/-!
# K16, lane (a): transport of lengths along a ring automorphism

Let `τ : R ≃+* R` be a ring automorphism of a commutative ring and `e : M ≃ₛₗ[τ] N` a
`τ`-semilinear equivalence of `R`-modules. For a prime `𝔮` write `𝔮' := 𝔮.map τ`
(`= 𝔮.comap τ.symm`, see `map_eq_comap_symm`). This file proves (all PROVED, Mathlib-only
besides Kato's ideal `iwasawaJ`):

* `Module.length_eq_of_semilinearEquiv`: length is invariant under a semilinear equivalence
  along a ring isomorphism (the submodule lattices are order-isomorphic);
* `localizedRingEquiv`, `localizedEquiv`: `τ` induces `R_𝔮 ≃+* R_𝔮'` and `e` induces a
  semilinear equivalence `M_𝔮 ≃ₛₗ N_𝔮'` along it;
* `length_localizedModule_eq`: `ℓ_{R_𝔮}(M_𝔮) = ℓ_{R_𝔮'}(N_𝔮')`;
* `coe_submodule_map`, `length_localizedModule_submodule_map_eq`: the same for a submodule
  `K ≤ M` and its image `K.map e = e '' K`;
* `ker_eq_map_ker`: kernels of compatible linear maps correspond under `e`;
* `iwasawaJ_semilinearEquiv`: `J(N, e z) = τ (J(M, z))`;
* `length_quotient_map_eq`: `ℓ(R_𝔮 / I_𝔮) = ℓ(R_𝔮' / (τ I)_𝔮')`;
* `length_le_transport`: the inequality `ℓ(K_𝔮) ≤ ℓ(R_𝔮 / J_𝔮)` at all height-one primes not
  containing `2` transports to `(K.map e, J(N, e z))`.

Local instances (file-scoped, via `attribute [local instance]`):
`RingHomInvPair.of_ringEquiv` and `RingHomInvPair.of_ringEquiv_symm`, so that
`M ≃ₛₗ[(τ : R →+* R)] N` typechecks for a ring equivalence `τ`.
-/

noncomputable section

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-- **Length is invariant under a semilinear equivalence** along a ring isomorphism (PROVED). -/
theorem Module.length_eq_of_semilinearEquiv {R S : Type*} [Ring R] [Ring S] {σ : R →+* S}
    {σ' : S →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ] {M N : Type*} [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module S N] (e : M ≃ₛₗ[σ] N) :
    Module.length R M = Module.length S N := by
  apply WithBot.coe_injective
  rw [Module.coe_length, Module.coe_length,
    Order.krullDim_eq_of_orderIso (Submodule.orderIsoMapComap e)]

namespace ZInQ.Manuscript.RC.Even

section Localized

variable {R R' : Type*} [CommRing R] [CommRing R'] {σ : R →+* R'}
  {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R' N]
  {S : Submonoid R} {T : Submonoid R'}

/-- The map `m / s ↦ f m / σ s` between localized modules. -/
def localizedFun (hST : ∀ s ∈ S, σ s ∈ T) (f : M →ₛₗ[σ] N) :
    LocalizedModule S M → LocalizedModule T N := fun x =>
  x.liftOn (fun p => LocalizedModule.mk (f p.1) ⟨σ p.2, hST _ p.2.2⟩) (by
    rintro ⟨m, s⟩ ⟨m', s'⟩ ⟨u, hu⟩
    rw [LocalizedModule.mk_eq]
    refine ⟨⟨σ u, hST _ u.2⟩, ?_⟩
    have h := congrArg f hu
    simp only [Submonoid.smul_def, map_smulₛₗ] at h ⊢
    exact h)

theorem localizedFun_mk (hST : ∀ s ∈ S, σ s ∈ T) (f : M →ₛₗ[σ] N) (m : M) (s : S) :
    localizedFun hST f (LocalizedModule.mk m s) = LocalizedModule.mk (f m) ⟨σ s, hST _ s.2⟩ :=
  rfl

/-- `localizedFun` is semilinear along any ring map `ρ` with `ρ (r / s) = σ r / σ s`. -/
def localizedMap (hST : ∀ s ∈ S, σ s ∈ T) (f : M →ₛₗ[σ] N)
    (ρ : Localization S →+* Localization T)
    (hρ : ∀ (r : R) (s : S), ρ (Localization.mk r s) = Localization.mk (σ r) ⟨σ s, hST _ s.2⟩) :
    LocalizedModule S M →ₛₗ[ρ] LocalizedModule T N where
  toFun := localizedFun hST f
  map_add' x y := by
    refine LocalizedModule.induction_on (fun m s => ?_) x
    refine LocalizedModule.induction_on (fun m' s' => ?_) y
    rw [LocalizedModule.mk_add_mk, localizedFun_mk, localizedFun_mk, localizedFun_mk,
      LocalizedModule.mk_add_mk]
    congr 1
    · simp only [Submonoid.smul_def, map_add, map_smulₛₗ]
    · ext
      simp
  map_smul' c x := by
    refine Localization.induction_on c (fun p => ?_)
    refine LocalizedModule.induction_on (fun m t => ?_) x
    rw [LocalizedModule.mk_smul_mk, localizedFun_mk, localizedFun_mk, hρ,
      LocalizedModule.mk_smul_mk]
    congr 1
    · simp only [map_smulₛₗ]
    · ext
      simp

variable (τ : R ≃+* R')

theorem mem_of_map_eq (H : S.map τ.toMonoidHom = T) : ∀ s ∈ S, (τ : R →+* R') s ∈ T :=
  fun _ hs => H ▸ Submonoid.mem_map_of_mem τ.toMonoidHom hs

theorem mem_of_map_eq_symm (H : S.map τ.toMonoidHom = T) :
    ∀ t ∈ T, (τ.symm : R' →+* R) t ∈ S := by
  intro t ht
  rw [← H] at ht
  obtain ⟨_, hs, rfl⟩ := ht
  simpa using hs

/-- The ring isomorphism `S⁻¹R ≃+* T⁻¹R'` induced by `τ` when `τ S = T`. -/
def localizedRingEquiv (H : S.map τ.toMonoidHom = T) : Localization S ≃+* Localization T :=
  IsLocalization.ringEquivOfRingEquiv (Localization S) (Localization T) τ H

theorem localizedRingEquiv_mk (H : S.map τ.toMonoidHom = T) (r : R) (s : S) :
    localizedRingEquiv τ H (Localization.mk r s) =
      Localization.mk (τ r) ⟨τ s, mem_of_map_eq τ H s s.2⟩ := by
  rw [Localization.mk_eq_mk'_apply, Localization.mk_eq_mk'_apply, localizedRingEquiv,
    IsLocalization.ringEquivOfRingEquiv_mk']

theorem localizedRingEquiv_algebraMap (H : S.map τ.toMonoidHom = T) (r : R) :
    localizedRingEquiv τ H (algebraMap R (Localization S) r) =
      algebraMap R' (Localization T) (τ r) :=
  IsLocalization.ringEquivOfRingEquiv_eq H r

/-- The semilinear equivalence `S⁻¹M ≃ₛₗ T⁻¹N` induced by `e : M ≃ₛₗ[τ] N`. -/
def localizedEquiv (H : S.map τ.toMonoidHom = T) (e : M ≃ₛₗ[(τ : R →+* R')] N) :
    LocalizedModule S M ≃ₛₗ[(localizedRingEquiv τ H : Localization S →+* Localization T)]
      LocalizedModule T N :=
  { localizedMap (mem_of_map_eq τ H) e.toLinearMap _ (localizedRingEquiv_mk τ H) with
    invFun := localizedFun (mem_of_map_eq_symm τ H) e.symm.toLinearMap
    left_inv := fun x => by
      refine LocalizedModule.induction_on (fun m s => ?_) x
      show localizedFun (mem_of_map_eq_symm τ H) e.symm.toLinearMap
        (localizedFun (mem_of_map_eq τ H) e.toLinearMap (LocalizedModule.mk m s)) = _
      rw [localizedFun_mk, localizedFun_mk]
      congr 1
      · simp
      · ext
        simp
    right_inv := fun x => by
      refine LocalizedModule.induction_on (fun n t => ?_) x
      show localizedFun (mem_of_map_eq τ H) e.toLinearMap
        (localizedFun (mem_of_map_eq_symm τ H) e.symm.toLinearMap (LocalizedModule.mk n t)) = _
      rw [localizedFun_mk, localizedFun_mk]
      congr 1
      · simp
      · ext
        simp }

end Localized

section Prime

variable {R : Type*} [CommRing R] (τ : R ≃+* R)
  {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

theorem map_eq_comap_symm (𝔮 : Ideal R) : 𝔮.map τ = 𝔮.comap τ.symm :=
  (Ideal.comap_symm τ).symm

theorem mem_map_equiv_iff (𝔮 : Ideal R) (x : R) : x ∈ 𝔮.map τ ↔ τ.symm x ∈ 𝔮 := by
  rw [Ideal.mem_map_of_equiv]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro h
    exact ⟨_, h, by simp⟩

theorem primeCompl_map (𝔮 : Ideal R) [𝔮.IsPrime] :
    𝔮.primeCompl.map τ.toMonoidHom = (𝔮.map τ).primeCompl := by
  ext x
  simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff, mem_map_equiv_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro hx
    exact ⟨τ.symm x, hx, by simp⟩

/-- **(length)** `ℓ_{R_𝔮}(M_𝔮) = ℓ_{R_𝔮'}(N_𝔮')` for `𝔮' = 𝔮.map τ` (PROVED). -/
theorem length_localizedModule_eq (e : M ≃ₛₗ[(τ : R →+* R)] N) (𝔮 : Ideal R) [𝔮.IsPrime] :
    Module.length (Localization.AtPrime 𝔮) (LocalizedModule 𝔮.primeCompl M) =
      Module.length (Localization.AtPrime (𝔮.map τ)) (LocalizedModule (𝔮.map τ).primeCompl N) :=
  Module.length_eq_of_semilinearEquiv (localizedEquiv τ (primeCompl_map τ 𝔮) e)

/-- **(submodules)** The image of a submodule is `e '' K` (PROVED). -/
theorem coe_submodule_map (e : M ≃ₛₗ[(τ : R →+* R)] N) (K : Submodule R M) :
    ((K.map (e : M →ₛₗ[(τ : R →+* R)] N) : Submodule R N) : Set N) = e '' (K : Set M) :=
  Submodule.map_coe _ _

/-- **(submodules)** `ℓ_{R_𝔮}(K_𝔮) = ℓ_{R_𝔮'}((e K)_𝔮')` (PROVED). -/
theorem length_localizedModule_submodule_map_eq (e : M ≃ₛₗ[(τ : R →+* R)] N)
    (K : Submodule R M) (𝔮 : Ideal R) [𝔮.IsPrime] :
    Module.length (Localization.AtPrime 𝔮) (LocalizedModule 𝔮.primeCompl K) =
      Module.length (Localization.AtPrime (𝔮.map τ))
        (LocalizedModule (𝔮.map τ).primeCompl (K.map (e : M →ₛₗ[(τ : R →+* R)] N))) :=
  length_localizedModule_eq τ (e.submoduleMap K) 𝔮

/-- **(kernels)** If `f₁ ∘ e = g ∘ f₀` with `g` injective additive, then `ker f₁ = e (ker f₀)`
(PROVED). -/
theorem ker_eq_map_ker {A B : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] (e : M ≃ₛₗ[(τ : R →+* R)] N) (f₀ : M →ₗ[R] A) (f₁ : N →ₗ[R] B) (g : A →+ B)
    (hg : Function.Injective g) (h : ∀ x, f₁ (e x) = g (f₀ x)) :
    LinearMap.ker f₁ = (LinearMap.ker f₀).map (e : M →ₛₗ[(τ : R →+* R)] N) := by
  ext y
  rw [Submodule.mem_map, LinearMap.mem_ker]
  constructor
  · intro hy
    refine ⟨e.symm y, ?_, by simp⟩
    rw [LinearMap.mem_ker]
    apply hg
    rw [← h, map_zero]
    simpa using hy
  · rintro ⟨x, hx, rfl⟩
    rw [LinearMap.mem_ker] at hx
    simp [h, hx]

/-- The `R`-linear form `τ ∘ h ∘ e⁻¹` on `N`. -/
def dualPush (e : M ≃ₛₗ[(τ : R →+* R)] N) (h : M →ₗ[R] R) : N →ₗ[R] R where
  toFun n := τ (h (e.symm n))
  map_add' a b := by simp
  map_smul' r n := by
    rw [map_smulₛₗ]
    simp

/-- The `R`-linear form `τ⁻¹ ∘ h ∘ e` on `M`. -/
def dualPull (e : M ≃ₛₗ[(τ : R →+* R)] N) (h : N →ₗ[R] R) : M →ₗ[R] R where
  toFun m := τ.symm (h (e m))
  map_add' a b := by simp
  map_smul' r m := by
    rw [map_smulₛₗ]
    simp

/-- **(J)** `J(N, e z) = τ (J(M, z))` (PROVED). -/
theorem iwasawaJ_semilinearEquiv (e : M ≃ₛₗ[(τ : R →+* R)] N) (z : M) :
    iwasawaJ N (e z) = (iwasawaJ M z).map τ := by
  rw [iwasawaJ_eq_span, iwasawaJ_eq_span, Ideal.map_span]
  congr 1
  ext a
  simp only [Set.mem_range, Set.mem_image]
  constructor
  · rintro ⟨h', rfl⟩
    refine ⟨τ.symm (h' (e z)), ⟨dualPull τ e h', rfl⟩, by simp⟩
  · rintro ⟨_, ⟨h, rfl⟩, rfl⟩
    exact ⟨dualPush τ e h, by simp [dualPush]⟩

/-- The semilinear equivalence `A ⧸ I ≃ₛₗ B ⧸ J` along `ρ : A ≃+* B` when `J = ρ I`. -/
def quotientSemilinearEquiv {A B : Type*} [CommRing A] [CommRing B] (ρ : A ≃+* B)
    (I : Ideal A) (J : Ideal B) (hIJ : J = I.map (ρ : A →+* B)) :
    (A ⧸ I) ≃ₛₗ[(ρ : A →+* B)] (B ⧸ J) :=
  { Ideal.quotientEquiv I J ρ hIJ with
    map_smul' := fun c x => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      show Ideal.quotientEquiv I J ρ hIJ (c • Ideal.Quotient.mk I x) =
        (ρ : A →+* B) c • Ideal.quotientEquiv I J ρ hIJ (Ideal.Quotient.mk I x)
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, Ideal.Quotient.algebraMap_eq,
        Ideal.Quotient.algebraMap_eq, Ideal.quotientEquiv_mk, Ideal.quotientEquiv_mk]
      rfl }

theorem length_quotient_eq_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B] (ρ : A ≃+* B)
    (I : Ideal A) (J : Ideal B) (hIJ : J = I.map (ρ : A →+* B)) :
    Module.length A (A ⧸ I) = Module.length B (B ⧸ J) :=
  Module.length_eq_of_semilinearEquiv (quotientSemilinearEquiv ρ I J hIJ)

/-- **(quotient length)** `ℓ(R_𝔮 / I_𝔮) = ℓ(R_𝔮' / (τ I)_𝔮')` (PROVED). -/
theorem length_quotient_map_eq (I : Ideal R) (𝔮 : Ideal R) [𝔮.IsPrime] :
    Module.length (Localization.AtPrime 𝔮)
        (Localization.AtPrime 𝔮 ⧸ I.map (algebraMap R (Localization.AtPrime 𝔮))) =
      Module.length (Localization.AtPrime (𝔮.map τ))
        (Localization.AtPrime (𝔮.map τ) ⧸
          (I.map τ).map (algebraMap R (Localization.AtPrime (𝔮.map τ)))) := by
  refine length_quotient_eq_of_ringEquiv (localizedRingEquiv τ (primeCompl_map τ 𝔮)) _ _ ?_
  change (I.map (τ : R →+* R)).map _ = _
  rw [Ideal.map_map, Ideal.map_map]
  congr 1
  ext r
  exact (localizedRingEquiv_algebraMap τ (primeCompl_map τ 𝔮) r).symm

/-- **(combined)** The bound `ℓ(K_𝔮) ≤ ℓ(R_𝔮 / J(M, z)_𝔮)` at every height-one prime with
`2 ∉ 𝔮` transports to `ℓ((e K)_𝔮) ≤ ℓ(R_𝔮 / J(N, e z)_𝔮)` at every such prime (PROVED). -/
theorem length_le_transport (e : M ≃ₛₗ[(τ : R →+* R)] N) (K : Submodule R M) (z : M)
    (hK : ∀ (𝔮 : Ideal R) [𝔮.IsPrime], 𝔮.height = 1 → (2 : R) ∉ 𝔮 →
      Module.length (Localization.AtPrime 𝔮) (LocalizedModule 𝔮.primeCompl K) ≤
        Module.length (Localization.AtPrime 𝔮)
          (Localization.AtPrime 𝔮 ⧸ (iwasawaJ M z).map (algebraMap R (Localization.AtPrime 𝔮)))) :
    ∀ (𝔮 : Ideal R) [𝔮.IsPrime], 𝔮.height = 1 → (2 : R) ∉ 𝔮 →
      Module.length (Localization.AtPrime 𝔮)
          (LocalizedModule 𝔮.primeCompl (K.map (e : M →ₛₗ[(τ : R →+* R)] N))) ≤
        Module.length (Localization.AtPrime 𝔮)
          (Localization.AtPrime 𝔮 ⧸
            (iwasawaJ N (e z)).map (algebraMap R (Localization.AtPrime 𝔮))) := by
  intro 𝔮' _ hh h2
  obtain ⟨𝔮, h𝔮, rfl⟩ : ∃ 𝔮 : Ideal R, 𝔮.IsPrime ∧ 𝔮.map τ = 𝔮' :=
    ⟨𝔮'.comap τ, inferInstance, Ideal.map_comap_of_surjective τ τ.surjective 𝔮'⟩
  have hh' : 𝔮.height = 1 := by rwa [RingEquiv.height_map] at hh
  have h2' : (2 : R) ∉ 𝔮 := fun h => h2 ((mem_map_equiv_iff τ 𝔮 2).2 (by rw [map_ofNat]; exact h))
  have key := hK 𝔮 hh' h2'
  rw [length_localizedModule_submodule_map_eq τ e K 𝔮,
    length_quotient_map_eq τ (iwasawaJ M z) 𝔮] at key
  rw [iwasawaJ_semilinearEquiv τ e z]
  exact key

end Prime

end ZInQ.Manuscript.RC.Even
