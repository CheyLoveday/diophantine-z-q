import ZInQKernel.Contrib.OneProof.RC.SelmerComplex.UnramifiedFactorization
import ZInQKernel.Contrib.TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.Basic

/-!
# Trivial inertia action implies unramified outside `S`

Let `K` be a number field, `S` a set of finite places of `K` and `L ⊆ K̄` a normal extension of
`K`. Suppose that for every finite place `q ∉ S`, every element of `G_{K_q}` acting trivially on
the maximal unramified extension `K_q^{ur}` fixes `L` pointwise through the decomposition map
`G_{K_q} → G_K`. Then `L` lies in the maximal extension `K_S` of `K` unramified outside `S`; for
finite `L` every prime of `L` above a place `q ∉ S` has ramification index one. This is the
converse of the fact that the localization `G_{K_q} → G_{K,S}` kills the inertia group, and it
characterizes `K_S` as the largest normal subextension of `K̄/K` fixed by the images of the
inertia groups at the places outside `S`.

Proof, for `L` finite. Fix `q ∉ S`, a place `w` of `L` above `q`, and a `K_q`-embedding
`j : L_w → K̄_q` with image `E`.
* `L/K` is normal, so the `K`-embeddings `L → L_w → K̄_q` and `L → K̄ → K̄_q` have the same image.
  An element `g ∈ G_{K_q}` fixing `K_q^{ur}` fixes the second image, by the hypothesis and the
  compatibility of the decomposition map with the embedding `K̄ → K̄_q`; hence `g` fixes the first.
* `L_w` is spanned over `K_q` by the image of `L`, since the semi-local map
  `K_q ⊗_K L → ∏_{w ∣ q} L_w` is surjective. So `g` fixes `E` pointwise.
* By Galois theory for `K̄_q / K_q^{ur}`, the field `E` lies in `K_q^{ur}`. So `E/K_q`, and with
  it `L_w/K_q`, is unramified, and the ramification index of `w` over `q` is one, because the
  ramification index of the completed extension is the global one.

For an arbitrary normal `L`, every element of `L` lies in the normal closure of the field it
generates, a finite normal subextension of `L` which inherits the hypothesis.

## Main results

* `urRes_eq_one_of_fix`, `urRes_eq_one_iff`: an element of `G_{K_q}` restricts to the identity
  of `K_q^{ur}` exactly when it fixes `K_q^{ur}` pointwise.
* `isUnramified_adicCompletion_of_fix`, `ramificationIdx_eq_one_of_fix`: the local statement at
  one place `q`.
* `isUnramifiedOutside_of_urRes`: a finite normal `L` satisfying the hypothesis is unramified
  outside `S`.
* `le_unramifiedOutside_of_urRes`: such an `L` lies in `K_S`.
* `le_unramifiedOutside_of_urRes_of_normal`: the same for an arbitrary normal `L`.
* `le_unramifiedOutside_iff`: a normal `L` lies in `K_S` if and only if it satisfies the
  hypothesis.
-/

noncomputable section

open NumberField IsDedekindDomain ZInQ.Contrib.CloudB3RC53.RankCounts
  ZInQ.Manuscript.RC.SelmerComplex
open scoped TensorProduct AdicCompletionExtension

namespace ZInQ.Manuscript.RC53Assist.CentralBridge

variable (K : Type) [Field K] [NumberField K]

/-- An element of `G_{K_q}` fixing `K_q^{ur}` pointwise restricts to the identity of `K_q^{ur}`. -/
theorem urRes_eq_one_of_fix (q : HeightOneSpectrum (𝓞 K)) (g : Gloc K q)
    (hg : ∀ y ∈ TauCeti.maximalUnramifiedExtension (q.adicCompletion K)
      (AlgebraicClosure (q.adicCompletion K)),
      @id (AlgebraicClosure (q.adicCompletion K) ≃ₐ[q.adicCompletion K]
        AlgebraicClosure (q.adicCompletion K)) g y = y) :
    urRes K q g = 1 := by
  refine AlgEquiv.ext fun y => Subtype.ext ?_
  exact (AlgEquiv.restrictNormal_commutes
    (@id (AlgebraicClosure (q.adicCompletion K) ≃ₐ[q.adicCompletion K]
      AlgebraicClosure (q.adicCompletion K)) g)
    (TauCeti.maximalUnramifiedExtension (q.adicCompletion K)
      (AlgebraicClosure (q.adicCompletion K))) y).trans (hg y.1 y.2)

/-- The kernel of `G_{K_q} → Gal(K_q^{ur}/K_q)` is the subgroup fixing `K_q^{ur}` pointwise. -/
theorem urRes_eq_one_iff (q : HeightOneSpectrum (𝓞 K)) (g : Gloc K q) :
    urRes K q g = 1 ↔ ∀ y ∈ TauCeti.maximalUnramifiedExtension (q.adicCompletion K)
      (AlgebraicClosure (q.adicCompletion K)),
      @id (AlgebraicClosure (q.adicCompletion K) ≃ₐ[q.adicCompletion K]
        AlgebraicClosure (q.adicCompletion K)) g y = y :=
  ⟨fun hg y hy => fix_of_urRes_eq_one K q g hg y hy, urRes_eq_one_of_fix K q g⟩

/-- **The local statement.** Let `L ⊆ K̄` be a finite normal extension of `K` such that every
element of `G_{K_q}` acting trivially on `K_q^{ur}` fixes `L` pointwise through the decomposition
map. Then the completion `L_w` at every place `w` above `q` is unramified over `K_q`. -/
theorem isUnramified_adicCompletion_of_fix (q : HeightOneSpectrum (𝓞 K))
    (L : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L] [Normal K L]
    (hL : ∀ g : Gloc K q, urRes K q g = 1 → ∀ x ∈ L,
      @id (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (decompMap K q g) x = x)
    (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver q.asIdeal] :
    TauCeti.IsUnramified (q.adicCompletion K) (w.adicCompletion L) := by
  have : Algebra.IsAlgebraic (q.adicCompletion K) (w.adicCompletion L) :=
    Algebra.IsAlgebraic.of_finite _ _
  -- a `K_q`-embedding `j : L_w → K̄_q` and its image `E`, a finite extension of `K_q`
  let j : w.adicCompletion L →ₐ[q.adicCompletion K] AlgebraicClosure (q.adicCompletion K) :=
    IsAlgClosed.lift
  let E : IntermediateField (q.adicCompletion K) (AlgebraicClosure (q.adicCompletion K)) :=
    j.fieldRange
  let e : w.adicCompletion L ≃ₐ[q.adicCompletion K] E := AlgEquiv.ofInjectiveField j
  have : Module.Finite (q.adicCompletion K) E := Module.Finite.equiv e.toLinearEquiv
  let _ := TauCeti.finiteIntermediateFieldValuativeRel (q.adicCompletion K)
    (AlgebraicClosure (q.adicCompletion K)) E
  let _ := TauCeti.finiteIntermediateFieldTopology (q.adicCompletion K)
    (AlgebraicClosure (q.adicCompletion K)) E
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField (q.adicCompletion K)
    (AlgebraicClosure (q.adicCompletion K)) E
  have := TauCeti.finiteIntermediateField_valuativeExtension (q.adicCompletion K)
    (AlgebraicClosure (q.adicCompletion K)) E
  -- the `K`-embeddings `ψ : L → L_w → K̄_q` and `φ : L → K̄ → K̄_q` have the same image
  let ψ : L →ₐ[K] AlgebraicClosure (q.adicCompletion K) :=
    { toRingHom := j.toRingHom.comp (algebraMap L (w.adicCompletion L))
      commutes' := fun c => by
        change j (algebraMap L (w.adicCompletion L) (algebraMap K L c)) = _
        have h1 : algebraMap L (w.adicCompletion L) (algebraMap K L c) =
            algebraMap (q.adicCompletion K) (w.adicCompletion L)
              (algebraMap K (q.adicCompletion K) c) :=
          (q.adicCompletionExtension_coe K L w c).symm
        rw [h1, AlgHom.commutes, ← IsScalarTower.algebraMap_apply] }
  let φ : L →ₐ[K] AlgebraicClosure (q.adicCompletion K) :=
    { toRingHom := (decompLift K q).comp L.val.toRingHom
      commutes' := fun c => decompLift_algebraMap K q c }
  let eψ : L ≃ₐ[K] ψ.fieldRange := AlgEquiv.ofInjectiveField ψ
  have : Normal K ψ.fieldRange := Normal.of_algEquiv eψ
  have hF := AlgHom.fieldRange_of_normal (φ.comp eψ.symm.toAlgHom)
  -- an element of `G_{K_q}` acting trivially on `K_q^{ur}` fixes `ψ L` pointwise
  have hψ : ∀ g : Gloc K q, urRes K q g = 1 → ∀ x : L,
      @id (AlgebraicClosure (q.adicCompletion K) ≃ₐ[q.adicCompletion K]
        AlgebraicClosure (q.adicCompletion K)) g (ψ x) = ψ x := by
    intro g hg x
    have hmem : ψ x ∈ (φ.comp eψ.symm.toAlgHom).fieldRange := by
      rw [hF]
      exact AlgHom.mem_fieldRange.2 ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := AlgHom.mem_fieldRange.1 hmem
    rw [← hy]
    change @id (AlgebraicClosure (q.adicCompletion K) ≃ₐ[q.adicCompletion K]
        AlgebraicClosure (q.adicCompletion K)) g (decompLift K q (eψ.symm y).1) =
      decompLift K q (eψ.symm y).1
    rw [← decompLift_decompMap, hL g hg _ (eψ.symm y).2]
  -- `E` lies in `K_q^{ur}`: every element of `G_{K_q}` fixing `K_q^{ur}` fixes `E`
  have hE : E ≤ TauCeti.maximalUnramifiedExtension (q.adicCompletion K)
      (AlgebraicClosure (q.adicCompletion K)) := by
    have : IsGalois (TauCeti.maximalUnramifiedExtension (q.adicCompletion K)
        (AlgebraicClosure (q.adicCompletion K))) (AlgebraicClosure (q.adicCompletion K)) :=
      IsGalois.tower_top_intermediateField _
    rw [← IntermediateField.fixedField_fixingSubgroup (TauCeti.maximalUnramifiedExtension
      (q.adicCompletion K) (AlgebraicClosure (q.adicCompletion K))),
      IntermediateField.le_iff_le]
    intro g hg
    rw [IntermediateField.mem_fixingSubgroup_iff] at hg ⊢
    have hg1 : urRes K q g = 1 := urRes_eq_one_of_fix K q g hg
    -- `L_w` is spanned over `K_q` by the image of `L` (semi-local decomposition)
    have key : ∀ t : q.adicCompletion K ⊗[K] L,
        g (j (TauCeti.semilocalEquiv L q t ⟨w, inferInstance⟩)) =
          j (TauCeti.semilocalEquiv L q t ⟨w, inferInstance⟩) := by
      intro t
      induction t using TensorProduct.inductionOn with
      | tmul a x =>
        rw [TauCeti.semilocalEquiv_tmul, map_mul, map_mul, AlgHom.commutes, AlgEquiv.commutes]
        exact congrArg
          (algebraMap (q.adicCompletion K) (AlgebraicClosure (q.adicCompletion K)) a * ·)
          (hψ g hg1 x)
      | add t₁ t₂ h₁ h₂ =>
        simp only [map_add, Pi.add_apply, h₁, h₂]
    intro y hy
    obtain ⟨z, rfl⟩ := AlgHom.mem_fieldRange.1 hy
    obtain ⟨f, hf⟩ := Function.surjective_eval
      (β := fun u : {u : HeightOneSpectrum (𝓞 L) // u.asIdeal.LiesOver q.asIdeal} =>
        u.1.adicCompletion L) ⟨w, inferInstance⟩ z
    obtain ⟨t, rfl⟩ := (TauCeti.semilocalEquiv L q).surjective f
    subst hf
    exact key t
  have : TauCeti.IsUnramified (q.adicCompletion K) E :=
    (E.le_maximalUnramifiedExtension_iff).1 hE
  exact TauCeti.IsUnramified.of_algEquiv e.symm

/-- Under the hypothesis of `isUnramified_adicCompletion_of_fix`, every prime of `𝒪_L` above `q`
has ramification index one over `𝒪_K`. -/
theorem ramificationIdx_eq_one_of_fix (q : HeightOneSpectrum (𝓞 K))
    (L : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L] [Normal K L]
    (hL : ∀ g : Gloc K q, urRes K q g = 1 → ∀ x ∈ L,
      @id (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (decompMap K q g) x = x)
    (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver q.asIdeal] :
    w.asIdeal.ramificationIdx (𝓞 K) = 1 := by
  rw [← HeightOneSpectrum.ramificationIndex_adicCompletion (K := K) (L := L) q w]
  exact (TauCeti.isUnramified_iff_ramificationIndex_eq_one _ _).1
    (isUnramified_adicCompletion_of_fix K q L hL w)

/-- **Trivial inertia action implies unramified outside `S`.** A finite normal extension
`L ⊆ K̄` of `K` such that, for every `q ∉ S`, every element of `G_{K_q}` acting trivially on
`K_q^{ur}` fixes `L` pointwise through the decomposition map, is unramified outside `S`. -/
theorem isUnramifiedOutside_of_urRes (S : Set (HeightOneSpectrum (𝓞 K)))
    (L : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L] [Normal K L]
    (hL : ∀ q : HeightOneSpectrum (𝓞 K), q ∉ S → ∀ g : Gloc K q, urRes K q g = 1 →
      ∀ x ∈ L, @id (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (decompMap K q g) x = x) :
    IsUnramifiedOutside K S L := by
  refine (KummerS.isUnramifiedOutside_iff K S L).2 fun v hv => ?_
  rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
  intro P hP hPv
  have hP0 : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P
  let w : HeightOneSpectrum (𝓞 L) := ⟨P, hP, hP0⟩
  have : w.asIdeal.LiesOver v.asIdeal := hPv
  exact ramificationIdx_eq_one_of_fix K v L (hL v hv) w

/-- **Maximality of `K_S`, finite case.** A finite normal extension `L ⊆ K̄` of `K` satisfying
the hypothesis of `isUnramifiedOutside_of_urRes` lies in `K_S`. -/
theorem le_unramifiedOutside_of_urRes (S : Set (HeightOneSpectrum (𝓞 K)))
    (L : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L] [Normal K L]
    (hL : ∀ q : HeightOneSpectrum (𝓞 K), q ∉ S → ∀ g : Gloc K q, urRes K q g = 1 →
      ∀ x ∈ L, @id (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (decompMap K q g) x = x) :
    L ≤ unramifiedOutside K S :=
  le_iSup₂_of_le L ⟨inferInstance, inferInstance, isUnramifiedOutside_of_urRes K S L hL⟩ le_rfl

/-- **Maximality of `K_S`.** A normal extension `L ⊆ K̄` of `K`, not necessarily finite, such
that for every `q ∉ S` every element of `G_{K_q}` acting trivially on `K_q^{ur}` fixes `L`
pointwise through the decomposition map, lies in `K_S`: each element of `L` lies in a finite
normal subextension of `L`, which inherits the hypothesis. -/
theorem le_unramifiedOutside_of_urRes_of_normal (S : Set (HeightOneSpectrum (𝓞 K)))
    (L : IntermediateField K (AlgebraicClosure K)) [Normal K L]
    (hL : ∀ q : HeightOneSpectrum (𝓞 K), q ∉ S → ∀ g : Gloc K q, urRes K q g = 1 →
      ∀ x ∈ L, @id (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (decompMap K q g) x = x) :
    L ≤ unramifiedOutside K S := by
  intro x hx
  have : FiniteDimensional K (IntermediateField.adjoin K {x}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have : FiniteDimensional K
      (IntermediateField.normalClosure K (IntermediateField.adjoin K {x}) (AlgebraicClosure K)) :=
    normalClosure.is_finiteDimensional K (IntermediateField.adjoin K {x}) (AlgebraicClosure K)
  have : Normal K
      (IntermediateField.normalClosure K (IntermediateField.adjoin K {x}) (AlgebraicClosure K)) :=
    normalClosure.normal K (IntermediateField.adjoin K {x}) (AlgebraicClosure K)
  have hM : IntermediateField.normalClosure K (IntermediateField.adjoin K {x})
      (AlgebraicClosure K) ≤ L :=
    IntermediateField.normalClosure_le_iff_of_normal.2
      (IntermediateField.adjoin_simple_le_iff.2 hx)
  exact le_unramifiedOutside_of_urRes K S _ (fun q hq g hg y hy => hL q hq g hg y (hM hy))
    (IntermediateField.le_normalClosure (IntermediateField.adjoin K {x})
      (IntermediateField.mem_adjoin_simple_self K x))

/-- **`K_S` is the largest normal subextension of `K̄/K` fixed by the inertia images outside
`S`.** A normal extension `L ⊆ K̄` of `K` lies in `K_S` if and only if, for every `q ∉ S`, every
element of `G_{K_q}` acting trivially on `K_q^{ur}` fixes `L` pointwise through the decomposition
map. -/
theorem le_unramifiedOutside_iff (S : Set (HeightOneSpectrum (𝓞 K)))
    (L : IntermediateField K (AlgebraicClosure K)) [Normal K L] :
    L ≤ unramifiedOutside K S ↔ ∀ q : HeightOneSpectrum (𝓞 K), q ∉ S → ∀ g : Gloc K q,
      urRes K q g = 1 → ∀ x ∈ L,
        @id (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (decompMap K q g) x = x :=
  ⟨fun h q hq g hg x hx => decompMap_fix_of_urRes_eq_one K S q hq g hg x (h hx),
    le_unramifiedOutside_of_urRes_of_normal K S L⟩

end ZInQ.Manuscript.RC53Assist.CentralBridge
