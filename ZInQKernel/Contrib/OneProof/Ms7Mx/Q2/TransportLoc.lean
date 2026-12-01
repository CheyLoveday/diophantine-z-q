import ZInQKernel.Contrib.OneProof.Ms7Mx.Q2.TransportGal
import ZInQKernel.Contrib.OneProof.RC.KummerMaps.LocalGlobal

/-!
# Transport of the local Galois groups and of the localization maps

For `σ : K₁ ≃+* K₂`, an isomorphism `τ : K̄₁ ≃+* K̄₂` over `σ`, and finite places `v` of `K₁` and
`w = σ(v)` of `K₂`:
* `trGloc σ hw : G_{K₁,v} ≃ₜ* G_{K₂,w}`, conjugation by the extension `ρ̄ = trLocCl σ hw` of the
  completed isomorphism `ρ = trCompl σ hw : K₁,v ≃+* K₂,w` to algebraic closures;
* the localization maps agree up to an inner automorphism of `G_{K₂,S₂}` (`trLocMap`):
  `p_v(ρ̄⁻¹ y ρ̄) = τ⁻¹ (s⁻¹ p_w(y) s) τ`, where `s = trLocS` is the restriction of the
  automorphism `θ` of `K̄₂` comparing the two embeddings `K̄₂ → K̄₂,w`:
  `j_w ∘ θ = ρ̄ ∘ j_v ∘ τ⁻¹` (`trTheta_spec`), `j` the fixed embeddings `decompEmb` behind the
  decomposition maps. The defect is not removed by one global choice: the embeddings `j_v` are
  chosen independently per place.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.Q2

open NumberField IsDedekindDomain ZInQ.Contrib.CloudB3RC53.RankCounts
  ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.KummerMaps

/-- **Two embeddings of a normal extension differ by an automorphism**: for `E/F` normal and
ring maps `ι, ι' : E → Ω` agreeing on `F`, there is `θ ∈ Gal(E/F)` with `ι ∘ θ = ι'`. -/
theorem trExists_theta {F E Ω : Type*} [Field F] [Field E] [Field Ω] [Algebra F E] [Normal F E]
    (ι ι' : E →+* Ω) (h : ∀ x : F, ι (algebraMap F E x) = ι' (algebraMap F E x)) :
    ∃ θ : Gal(E/F), ∀ u, ι (θ u) = ι' u := by
  let _ : Algebra E Ω := ι.toAlgebra
  let _ : Algebra F Ω := (ι.comp (algebraMap F E)).toAlgebra
  have : IsScalarTower F E Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let ϕ : E →ₐ[F] Ω := { toRingHom := ι', commutes' := fun x => (h x).symm }
  exact ⟨ϕ.restrictNormal' E, fun u => AlgHom.restrictNormal_commutes ϕ E u⟩

section Emb

variable (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

/-- The fixed embedding `j_v : K̄ → K̄_v` extends `K → K_v`. -/
theorem trDecompEmb_alg (x : K) :
    decompEmb K v (algebraMap K (AlgebraicClosure K) x) =
      algebraMap (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K))
        (algebraMap K (v.adicCompletion K) x) :=
  (decompEmb K v).commutes x

/-- `j_v (decompMap g a) = g (j_v a)`. -/
theorem trDecompEmb_map (g : Gloc K v) (a : AlgebraicClosure K) :
    decompEmb K v ((@id Gal(AlgebraicClosure K/K) (decompMap K v g)) a) =
      (@id Gal(AlgebraicClosure (v.adicCompletion K)/(v.adicCompletion K)) g)
        (decompEmb K v a) :=
  decompEmb_decompMap K v g a

end Emb

/-! ### Local Galois groups -/

section Local

variable {K₁ K₂ : Type} [Field K₁] [NumberField K₁] [Field K₂] [NumberField K₂] (σ : K₁ ≃+* K₂)
  {v : HeightOneSpectrum (𝓞 K₁)} {w : HeightOneSpectrum (𝓞 K₂)} (hw : trPlace σ v = w)

/-- The isomorphism `K̄₁,v ≃+* K̄₂,w` of algebraic closures extending `trCompl σ hw`. -/
def trLocCl :
    AlgebraicClosure (v.adicCompletion K₁) ≃+* AlgebraicClosure (w.adicCompletion K₂) :=
  IsAlgClosure.equivOfEquiv _ _ (trCompl σ hw)

theorem trLocCl_algebraMap (x : v.adicCompletion K₁) :
    trLocCl σ hw (algebraMap _ (AlgebraicClosure (v.adicCompletion K₁)) x) =
      algebraMap _ (AlgebraicClosure (w.adicCompletion K₂)) (trCompl σ hw x) :=
  IsAlgClosure.equivOfEquiv_algebraMap _ _ _ x

/-- **`G_{K₁,v} ≃ₜ* G_{K₂,w}`**: conjugation by `trLocCl σ hw`. -/
def trGloc : Gloc K₁ v ≃ₜ* Gloc K₂ w :=
  trGalCont (trCompl σ hw) (trLocCl σ hw) (trLocCl_algebraMap σ hw)

theorem trGloc_apply (g : Gloc K₁ v) (x : AlgebraicClosure (w.adicCompletion K₂)) :
    (@id Gal(AlgebraicClosure (w.adicCompletion K₂)/(w.adicCompletion K₂)) (trGloc σ hw g)) x =
      trLocCl σ hw ((@id Gal(_/(v.adicCompletion K₁)) g) ((trLocCl σ hw).symm x)) :=
  rfl

variable (τ : AlgebraicClosure K₁ ≃+* AlgebraicClosure K₂)
  (hτ : ∀ x : K₁, τ (algebraMap K₁ (AlgebraicClosure K₁) x) =
    algebraMap K₂ (AlgebraicClosure K₂) (σ x))

/-- The second embedding `ρ̄ ∘ j_v ∘ τ⁻¹ : K̄₂ → K̄₂,w`. -/
def trEmb' : AlgebraicClosure K₂ →+* AlgebraicClosure (w.adicCompletion K₂) :=
  ((trLocCl σ hw : _ →+* _).comp (decompEmb K₁ v).toRingHom).comp
    (τ.symm : AlgebraicClosure K₂ →+* AlgebraicClosure K₁)

theorem trEmb'_apply (u : AlgebraicClosure K₂) :
    trEmb' σ hw τ u = trLocCl σ hw (decompEmb K₁ v (τ.symm u)) :=
  rfl

include hτ in
theorem trEmb'_algebraMap (x : K₂) :
    trEmb' σ hw τ (algebraMap K₂ (AlgebraicClosure K₂) x) =
      decompEmb K₂ w (algebraMap K₂ (AlgebraicClosure K₂) x) := by
  rw [trEmb'_apply, trSymm_alg σ τ hτ, trDecompEmb_alg K₁ v, trLocCl_algebraMap,
    trCompl_algebraMap, RingEquiv.apply_symm_apply, trDecompEmb_alg K₂ w]

/-- **The automorphism `θ` of `K̄₂` comparing the two embeddings `K̄₂ → K̄₂,w`.** -/
def trTheta : Gal(AlgebraicClosure K₂/K₂) :=
  Classical.choose (trExists_theta (decompEmb K₂ w).toRingHom
    (trEmb' σ hw τ) fun x => (trEmb'_algebraMap σ hw τ hτ x).symm)

/-- `j_w ∘ θ = ρ̄ ∘ j_v ∘ τ⁻¹`. -/
theorem trTheta_spec (u : AlgebraicClosure K₂) :
    decompEmb K₂ w (trTheta σ hw τ hτ u) = trEmb' σ hw τ u :=
  Classical.choose_spec (trExists_theta (decompEmb K₂ w).toRingHom
    (trEmb' σ hw τ) fun x => (trEmb'_algebraMap σ hw τ hτ x).symm) u

/-- **The decomposition maps up to conjugation**: the decomposition of `ρ̄⁻¹ y ρ̄` at `v` is
`τ⁻¹ θ⁻¹ d θ τ`, `d` the decomposition of `y` at `w`. -/
theorem trDecomp (y : Gloc K₂ w) :
    @id Gal(AlgebraicClosure K₁/K₁) (decompMap K₁ v ((trGloc σ hw).symm y)) =
      (trGal σ τ hτ).symm ((trTheta σ hw τ hτ)⁻¹ *
        @id Gal(AlgebraicClosure K₂/K₂) (decompMap K₂ w y) * trTheta σ hw τ hτ) := by
  apply AlgEquiv.ext
  intro a
  apply (decompEmb K₁ v).toRingHom.injective
  change decompEmb K₁ v _ = decompEmb K₁ v _
  have e1 : ∀ u, decompEmb K₁ v (τ.symm u) = (trLocCl σ hw).symm (trEmb' σ hw τ u) := fun u => by
    rw [trEmb'_apply, RingEquiv.symm_apply_apply]
  rw [trDecompEmb_map, trGal_symm_apply]
  change (trLocCl σ hw).symm ((@id Gal(_/_) y) (trLocCl σ hw (decompEmb K₁ v a))) =
    decompEmb K₁ v (τ.symm ((trTheta σ hw τ hτ).symm
      ((@id Gal(AlgebraicClosure K₂/K₂) (decompMap K₂ w y)) (trTheta σ hw τ hτ (τ a)))))
  rw [e1, ← trTheta_spec σ hw τ hτ, AlgEquiv.apply_symm_apply, trDecompEmb_map, trTheta_spec,
    trEmb'_apply, RingEquiv.symm_apply_apply]

/-- Restriction to `K_S` intertwines the conjugations by `τ` and by its restriction. -/
theorem trResAbs {S₁ : Set (HeightOneSpectrum (𝓞 K₁))} {S₂ : Set (HeightOneSpectrum (𝓞 K₂))}
    (hS : TrPlacesRel σ S₁ S₂) (g : Gal(AlgebraicClosure K₂/K₂)) :
    resAbs K₁ S₁ ((trGal σ τ hτ).symm g) = (trGKS σ τ hτ hS).symm (resAbs K₂ S₂ g) := by
  apply AlgEquiv.ext
  intro x
  apply Subtype.ext
  rw [resAbs_apply_coe]
  change τ.symm (g (τ x)) = τ.symm (((resAbs K₂ S₂ g) (trTauS σ τ hτ hS x) :
    unramifiedOutside K₂ S₂) : AlgebraicClosure K₂)
  rw [resAbs_apply_coe]
  rfl

/-- **The element `s ∈ G_{K₂,S₂}` of the inner defect at `w`**: the restriction of `θ`. -/
def trLocS (S₂ : Set (HeightOneSpectrum (𝓞 K₂))) : GKS K₂ S₂ :=
  resAbsCont K₂ S₂ (trTheta σ hw τ hτ)

/-- **The localization maps agree up to the inner automorphism by `s`**:
`p_v(ρ̄⁻¹ y ρ̄) = τ⁻¹ (s⁻¹ p_w(y) s) τ`. -/
theorem trLocMap {S₁ : Set (HeightOneSpectrum (𝓞 K₁))} {S₂ : Set (HeightOneSpectrum (𝓞 K₂))}
    (hS : TrPlacesRel σ S₁ S₂) (y : Gloc K₂ w) :
    locMap K₁ S₁ v ((trGloc σ hw).symm y) =
      (trGKS σ τ hτ hS).symm ((trLocS σ hw τ hτ S₂)⁻¹ * locMap K₂ S₂ w y *
        trLocS σ hw τ hτ S₂) := by
  change resAbs K₁ S₁ (@id Gal(AlgebraicClosure K₁/K₁) (decompMap K₁ v ((trGloc σ hw).symm y))) =
    _
  rw [trDecomp σ hw τ hτ y, trResAbs σ τ hτ hS]
  congr 1
  change resAbs K₂ S₂ ((trTheta σ hw τ hτ)⁻¹ *
      @id Gal(AlgebraicClosure K₂/K₂) (decompMap K₂ w y) * trTheta σ hw τ hτ) =
    (resAbs K₂ S₂ (trTheta σ hw τ hτ))⁻¹ * resAbs K₂ S₂ (decompMap K₂ w y) *
      resAbs K₂ S₂ (trTheta σ hw τ hτ)
  rw [map_mul, map_mul, map_inv]
  rfl

end Local

end ZInQ.Contrib.OneProof.Ms7Mx.Q2
