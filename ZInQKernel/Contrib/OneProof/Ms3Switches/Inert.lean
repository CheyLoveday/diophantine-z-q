import ZInQKernel.Contrib.OneProof.Ms2Switches.InertChebotarev
import ZInQKernel.Contrib.OneProof.Ms2Switches.Tie

/-!
# The new inert place of a switch, as a place of `K`

Manuscript `diophantine_zq.tex`, Lemma `ex:limits-kernel-detection` (tex 4806–4813: "Include their
quotient, the required Tate precision, ring-class and quadratic fields and old diagrams in one
compositum. The element just found, multiplied by conjugation, is a single actual automorphism of
that compositum. … Choose the new prime and a place above it to realize that representative") and
Proposition `ex:limits-uniform-lower-bound` (tex 5108–5112: "Finite Chebotarev and the exact matrix
identity (5.4) realize this choice by a new inert prime, avoiding every previously used prime").

The Chebotarev step of `InertChebotarev` works inside a Galois number field `M` (the finite
compositum) with the quadratic field as an intermediate field. The switch data (`StageData`) need
the new place as a place `v` of the quadratic field `K` itself, outside a finite set of places
(the support and the earlier derivative places), with `IsInertPlace v`. Here, for an embedding
`ι : K →ₐ[ℚ] M` and `σ ∈ Gal(M/ℚ)` moving `ι K`:

* `placeOf ι Q` (definition): the place of `K` below a nonzero prime `Q` of `𝓞 M`;
* **`isInertPlace_placeOf`** (PROVED): if `Q` is an inert Frobenius place of `σ` over `p`
  (`IsInertFrobPlace`), then `placeOf ι Q` lies over `p` and has `p ^ 2` residues: the `hinert`
  identification;
* **`exists_inertPlace_avoid`** (PROVED): for every finite set `T` of places of `K` there is a new
  inert place `v ∉ T`, above a prime `p`, with a place `Q` of `M` above it at which `σ` is the
  arithmetic Frobenius;
* **`exists_inertPlaces_stagewise`** (PROVED): the same at every stage `s`, with its own
  compositum `M s`, embedding, Frobenius element and finite avoidance set.

Kinds: definitions and PROVED.
-/

noncomputable section

open NumberField IsDedekindDomain

namespace ZInQ.Contrib.OneProof.Ms3Switches

open ZInQ.Contrib.OneProof.Ms2Switches

section Place

variable {K : Type} [Field K] [NumberField K] {M : Type} [Field M] [NumberField M]

/-- The ring map `𝓞 K → 𝓞 M` of an embedding. Kind: definition. -/
abbrev oMap (ι : K →ₐ[ℚ] M) : 𝓞 K →+* 𝓞 M := RingOfIntegers.mapRingHom ι.toRingHom

/-- The prime of `𝓞 K` below a prime of `𝓞 M`. Kind: definition. -/
abbrev below (ι : K →ₐ[ℚ] M) (Q : Ideal (𝓞 M)) : Ideal (𝓞 K) := Q.comap (oMap ι)

theorem below_under (ι : K →ₐ[ℚ] M) (Q : Ideal (𝓞 M)) :
    (below ι Q).comap (algebraMap ℤ (𝓞 K)) = Q.comap (algebraMap ℤ (𝓞 M)) := by
  rw [below, Ideal.comap_comap]
  congr 1
  exact RingHom.ext_int _ _

theorem below_isPrime (ι : K →ₐ[ℚ] M) (Q : Ideal (𝓞 M)) [Q.IsPrime] : (below ι Q).IsPrime :=
  Ideal.comap_isPrime _ _

theorem below_ne_bot (ι : K →ₐ[ℚ] M) (Q : Ideal (𝓞 M)) {p : ℕ} (hp : p.Prime)
    (hQ : Q.comap (algebraMap ℤ (𝓞 M)) = Ideal.span {(p : ℤ)}) : below ι Q ≠ ⊥ := by
  intro h
  have hmem : (p : ℤ) ∈ (below ι Q).comap (algebraMap ℤ (𝓞 K)) := by
    rw [below_under, hQ]; exact Ideal.mem_span_singleton_self _
  rw [h, Ideal.mem_comap, Ideal.mem_bot, eq_intCast, Int.cast_natCast] at hmem
  exact hp.ne_zero (by exact_mod_cast hmem)

/-- **The place of `K` below a prime of `M` over a rational prime.** Kind: definition. -/
def placeOf (ι : K →ₐ[ℚ] M) (Q : Ideal (𝓞 M)) [Q.IsPrime] {p : ℕ} (hp : p.Prime)
    (hQ : Q.comap (algebraMap ℤ (𝓞 M)) = Ideal.span {(p : ℤ)}) : HeightOneSpectrum (𝓞 K) where
  asIdeal := below ι Q
  isPrime := below_isPrime ι Q
  ne_bot := below_ne_bot ι Q hp hQ

end Place

section Inert

variable {K : Type} [Field K] [NumberField K] {M : Type} [Field M] [NumberField M]

/-- The image of `K` in `M`. Kind: definition. -/
abbrev imK (ι : K →ₐ[ℚ] M) : IntermediateField ℚ M := ι.fieldRange

/-- `K ≃ ι K`. Kind: definition. -/
abbrev eK (ι : K →ₐ[ℚ] M) : K ≃ₐ[ℚ] imK ι := AlgEquiv.ofInjectiveField ι

theorem finrank_imK (ι : K →ₐ[ℚ] M) (hK : Module.finrank ℚ K = 2) :
    Module.finrank ℚ (imK ι) = 2 := by
  rw [← (eK ι).toLinearEquiv.finrank_eq, hK]

theorem moves_imK (ι : K →ₐ[ℚ] M) (σ : M ≃ₐ[ℚ] M) (hσ : ∃ x : K, σ (ι x) ≠ ι x) :
    ∃ x ∈ imK ι, σ x ≠ x := by
  obtain ⟨x, hx⟩ := hσ
  exact ⟨ι x, ⟨x, rfl⟩, hx⟩

/-- The ring isomorphism `𝓞 K ≃ 𝓞 (ι K)`. Kind: definition. -/
abbrev eO (ι : K →ₐ[ℚ] M) : 𝓞 K ≃+* 𝓞 (imK ι) := RingOfIntegers.mapRingEquiv (eK ι).toRingEquiv

theorem oMap_eq (ι : K →ₐ[ℚ] M) :
    oMap ι = (algebraMap (𝓞 (imK ι)) (𝓞 M)).comp (eO ι).toRingHom := by
  ext x
  rfl

theorem below_eq (ι : K →ₐ[ℚ] M) (Q : Ideal (𝓞 M)) :
    below ι Q = (Q.comap (algebraMap (𝓞 (imK ι)) (𝓞 M))).comap (eO ι).toRingHom := by
  rw [below, oMap_eq, Ideal.comap_comap]

theorem card_below (ι : K →ₐ[ℚ] M) (Q : Ideal (𝓞 M)) :
    Nat.card (𝓞 K ⧸ below ι Q) =
      Nat.card (𝓞 (imK ι) ⧸ Q.comap (algebraMap (𝓞 (imK ι)) (𝓞 M))) := by
  rw [below_eq]
  refine Nat.card_congr (Ideal.quotientEquiv _ _ (eO ι) ?_).toEquiv
  exact (Ideal.map_comap_of_surjective _ (eO ι).surjective _).symm

/-- **The `hinert` identification**: the place of `K` below an inert Frobenius place of `σ` over
`p` lies over `p` and has `p ^ 2` residues. Kind: PROVED. -/
theorem isInertPlace_placeOf (ι : K →ₐ[ℚ] M) (σ : M ≃ₐ[ℚ] M) {p : ℕ} (Q : Ideal (𝓞 M))
    [Q.IsPrime] (h : IsInertFrobPlace (imK ι) σ p Q) :
    IsInertPlace (placeOf ι Q h.prime h.under_eq) := by
  refine ⟨p, h.prime, ?_, ?_⟩
  · exact (below_under ι Q).trans h.under_eq
  · exact (card_below ι Q).trans h.card_residue

variable [IsGalois ℚ M]

/-- The rational prime below a place (a generator of its contraction to `ℤ`). Kind: definition. -/
def primeBelow (w : HeightOneSpectrum (𝓞 K)) : ℕ :=
  (Submodule.IsPrincipal.generator (w.asIdeal.comap (algebraMap ℤ (𝓞 K)))).natAbs

omit [NumberField K] [IsGalois ℚ M] in
theorem primeBelow_eq {w : HeightOneSpectrum (𝓞 K)} {p : ℕ}
    (hw : w.asIdeal.comap (algebraMap ℤ (𝓞 K)) = Ideal.span {(p : ℤ)}) : primeBelow w = p := by
  unfold primeBelow
  set g := Submodule.IsPrincipal.generator (w.asIdeal.comap (algebraMap ℤ (𝓞 K))) with hgdef
  have hg : Ideal.span {g} = Ideal.span {(p : ℤ)} := by
    rw [← hw]
    exact Submodule.IsPrincipal.span_singleton_generator _
  rw [Ideal.span_singleton_eq_span_singleton] at hg
  rw [Int.natAbs_eq_iff_associated.mpr hg, Int.natAbs_natCast]

/-- **A new inert place outside a finite set of places** (tex 4806–4813, 5108–5112): for an
embedding `ι` of the quadratic field `K` into a Galois number field `M`, an element `σ` moving
`ι K` and a finite set `T` of places of `K`, Chebotarev gives a place `v ∉ T` of `K`, above a
rational prime `p` inert in `K`, and a place `Q` of `M` above `v` at which `σ` is the arithmetic
Frobenius (with all properties of `IsInertFrobPlace`). Kind: PROVED. -/
theorem exists_inertPlace_avoid (ι : K →ₐ[ℚ] M) (hK : Module.finrank ℚ K = 2)
    (σ : M ≃ₐ[ℚ] M) (hσ : ∃ x : K, σ (ι x) ≠ ι x) (T : Set (HeightOneSpectrum (𝓞 K)))
    (hT : T.Finite) (A : Finset ℕ) :
    ∃ v : HeightOneSpectrum (𝓞 K), v ∉ T ∧ IsInertPlace v ∧
      ∃ p : ℕ, p ∉ A ∧ ∃ Q : Ideal (𝓞 M), ∃ _ : Q.IsPrime, IsInertFrobPlace (imK ι) σ p Q ∧
        v.asIdeal = below ι Q := by
  obtain ⟨p, hpS, Q, hQ, h⟩ := exists_inert_prime (finrank_imK ι hK)
    (hT.toFinset.image primeBelow ∪ A) σ (moves_imK ι σ hσ)
  refine ⟨placeOf ι Q h.prime h.under_eq, ?_, isInertPlace_placeOf ι σ Q h, p,
    fun hA => hpS (Finset.mem_union_right _ hA), Q, hQ, h, rfl⟩
  intro hv
  apply hpS
  refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨_, hT.mem_toFinset.2 hv, ?_⟩)
  exact primeBelow_eq ((below_under ι Q).trans h.under_eq)

/-- **New inert places at every stage** (tex 5108–5112): at each stage `s`, with its own
compositum `M s`, embedding `ι s`, Frobenius element `σ s` moving `ι s K` and finite set `T s` of
places to avoid, a new inert place `v s ∉ T s` realizing `σ s`. Kind: PROVED. -/
theorem exists_inertPlaces_stagewise (hK : Module.finrank ℚ K = 2) (Ms : ℕ → Type)
    [∀ s, Field (Ms s)] [∀ s, NumberField (Ms s)] [∀ s, IsGalois ℚ (Ms s)]
    (ι : ∀ s, K →ₐ[ℚ] Ms s) (σ : ∀ s, Ms s ≃ₐ[ℚ] Ms s) (hσ : ∀ s, ∃ x : K, σ s (ι s x) ≠ ι s x)
    (T : ℕ → Set (HeightOneSpectrum (𝓞 K))) (hT : ∀ s, (T s).Finite) :
    ∃ v : ℕ → HeightOneSpectrum (𝓞 K), ∀ s, v s ∉ T s ∧ IsInertPlace (v s) ∧
      ∃ p : ℕ, ∃ Q : Ideal (𝓞 (Ms s)), ∃ _ : Q.IsPrime, IsInertFrobPlace (imK (ι s)) (σ s) p Q ∧
        (v s).asIdeal = below (ι s) Q := by
  choose v hv using fun s => exists_inertPlace_avoid (ι s) hK (σ s) (hσ s) (T s) (hT s) ∅
  refine ⟨v, fun s => ⟨(hv s).1, (hv s).2.1, ?_⟩⟩
  obtain ⟨p, -, Q, hQ, h, he⟩ := (hv s).2.2
  exact ⟨p, Q, hQ, h, he⟩

end Inert

end ZInQ.Contrib.OneProof.Ms3Switches
