import ZInQKernel.Contrib.OneProof.RC.SelmerComplex.Galois
import ZInQKernel.Contrib.OneProof.AppEK1.UnramifiedClasses

/-!
# Decomposition and inertia subgroups of `G_{K,S}`

For a finite place `v` of a number field `K`, the localization map
`locMap K S v : G_{K_v} → G_{K,S}` (Nekovář's `p_v`, for the chosen embedding of algebraic
closures, i.e. a chosen place `w` of `K_S` above `v`) gives

* the **decomposition subgroup** `D_w = p_v(G_{K_v})` (`decompGKS`);
* the **inertia subgroup** `I_w = p_v(I_v)`, where `I_v = ker(G_{K_v} → Gal(K_v^{ur}/K_v))` is the
  local inertia group (`inertiaGKS`).

The decomposition and inertia subgroups at the other places above `v` are the conjugates
`g D_w g⁻¹` and `g I_w g⁻¹` (`decompAt`, `inertiaAt`): changing the place `w` to `g w` conjugates
by `g` (`inertiaAt_mul`, `decompAt_mul`), and the groups depend only on the place, i.e. on the
coset `g D_w` (`inertiaAt_mul_mem_decomp`, `decompAt_mul_mem_decomp`).

Main results:

* `inertiaGKS_le_decompGKS`, `decompGKS_le_normalizer`: `I_w ⊴ D_w`;
* `isClosed_decompGKS`, `isClosed_inertiaGKS`, `isClosed_inertiaAt`, `isClosed_decompAt`: they are
  closed (images of compact groups);
* `map_inflMap_inertiaGKS`, `map_inflMap_inertiaAt`, `map_inflMap_decompGKS`: compatibility with the
  restriction `G_{K,S'} → G_{K,S}` for `S ⊆ S'`;
* `inertiaGKS_eq_bot_of_not_mem`: under `UnramifiedAtFactorization K S`, the inertia groups at
  places outside `S` are trivial;
* `inertiaFamily K S P`: the set of all inertia groups at places above `v ∈ P`, which is stable
  under conjugation (`conjStable_inertiaFamily`);
* for a subgroup `U ≤ G_{K,S}` (e.g. `U = G_{F,S}` for `F ⊂ K_S`), the inertia group of `U` at the
  place `g w` is `g I_w g⁻¹ ∩ U` (`upperInertia`); it is closed in `U` (`isClosed_upperInertia`),
  and the subgroups `V ∩ s U s⁻¹` of the double coset formula (K7) for `V = I_w` correspond to the
  upper inertia groups at `s⁻¹ w` (`upperSub_inertiaAt`).
-/

noncomputable section

namespace ZInQ.Manuscript.AppEK1

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.RankCounts

variable (K : Type) [Field K] [NumberField K]

/-- The local Galois group `G_{K_v}` is compact (the absolute Galois group of a field of
characteristic zero). -/
instance compactSpace_gloc (v : HeightOneSpectrum (𝓞 K)) : CompactSpace (Gloc K v) :=
  inferInstanceAs (CompactSpace Gal(AlgebraicClosure (v.adicCompletion K)/v.adicCompletion K))

/-- `G_{K,S}` is Hausdorff. -/
instance t2Space_gks (S : Set (HeightOneSpectrum (𝓞 K))) : T2Space (GKS K S) :=
  inferInstanceAs (T2Space (GaloisGroupS K S))

/-- **The local inertia group** `I_v = ker(G_{K_v} → Gal(K_v^{ur}/K_v))`. -/
abbrev locInertia (v : HeightOneSpectrum (𝓞 K)) : Subgroup (Gloc K v) :=
  (urRes K v : Gloc K v →* GUr K v).ker

theorem isClosed_locInertia (v : HeightOneSpectrum (𝓞 K)) :
    IsClosed ((locInertia K v : Subgroup (Gloc K v)) : Set (Gloc K v)) := by
  have e : ((locInertia K v : Subgroup (Gloc K v)) : Set (Gloc K v)) = (urRes K v) ⁻¹' {1} := by
    ext g
    rfl
  rw [e]
  have h2 : T2Space (GUr K v) := inferInstance
  exact (@isClosed_singleton (GUr K v) _ (@T2Space.t1Space _ _ h2) 1).preimage
    (urRes K v).continuous

variable (S : Set (HeightOneSpectrum (𝓞 K)))

/-- **The decomposition subgroup** `D_w = p_v(G_{K_v}) ≤ G_{K,S}` at the chosen place `w | v`. -/
def decompGKS (v : HeightOneSpectrum (𝓞 K)) : Subgroup (GKS K S) :=
  (locMap K S v : Gloc K v →* GKS K S).range

/-- **The inertia subgroup** `I_w = p_v(I_v) ≤ G_{K,S}` at the chosen place `w | v`. -/
def inertiaGKS (v : HeightOneSpectrum (𝓞 K)) : Subgroup (GKS K S) :=
  (locInertia K v).map (locMap K S v : Gloc K v →* GKS K S)

theorem mem_inertiaGKS {v : HeightOneSpectrum (𝓞 K)} {x : GKS K S} :
    x ∈ inertiaGKS K S v ↔ ∃ g : Gloc K v, urRes K v g = 1 ∧ locMap K S v g = x := by
  rw [inertiaGKS, Subgroup.mem_map]
  rfl

theorem locMap_mem_inertiaGKS {v : HeightOneSpectrum (𝓞 K)} {g : Gloc K v}
    (hg : urRes K v g = 1) : locMap K S v g ∈ inertiaGKS K S v :=
  (mem_inertiaGKS K S).mpr ⟨g, hg, rfl⟩

theorem locMap_mem_decompGKS (v : HeightOneSpectrum (𝓞 K)) (g : Gloc K v) :
    locMap K S v g ∈ decompGKS K S v :=
  ⟨g, rfl⟩

/-- `I_w ≤ D_w`. -/
theorem inertiaGKS_le_decompGKS (v : HeightOneSpectrum (𝓞 K)) :
    inertiaGKS K S v ≤ decompGKS K S v :=
  Subgroup.map_le_range _ _

/-- **`I_w` is normal in `D_w`**: `D_w` normalizes `I_w`. -/
theorem decompGKS_le_normalizer (v : HeightOneSpectrum (𝓞 K)) :
    decompGKS K S v ≤ Subgroup.normalizer (inertiaGKS K S v : Set (GKS K S)) := by
  rw [decompGKS, MonoidHom.range_eq_map, ← Subgroup.normalizer_eq_top (locInertia K v)]
  exact Subgroup.le_normalizer_map _

/-- `D_w` is closed in `G_{K,S}`. -/
theorem isClosed_decompGKS (v : HeightOneSpectrum (𝓞 K)) :
    IsClosed ((decompGKS K S v : Subgroup (GKS K S)) : Set (GKS K S)) := by
  have e : ((decompGKS K S v : Subgroup (GKS K S)) : Set (GKS K S)) =
      Set.range (locMap K S v) := by
    ext x
    rfl
  rw [e]
  exact (isCompact_range (locMap K S v).continuous).isClosed

/-- `I_w` is closed in `G_{K,S}`. -/
theorem isClosed_inertiaGKS (v : HeightOneSpectrum (𝓞 K)) :
    IsClosed ((inertiaGKS K S v : Subgroup (GKS K S)) : Set (GKS K S)) := by
  rw [inertiaGKS, Subgroup.coe_map]
  exact ((isClosed_locInertia K v).isCompact.image (locMap K S v).continuous).isClosed

/-! ### Conjugate places -/

/-- The inertia subgroup `g I_w g⁻¹` at the place `g w`. -/
def inertiaAt (v : HeightOneSpectrum (𝓞 K)) (g : GKS K S) : Subgroup (GKS K S) :=
  (inertiaGKS K S v).map (MulAut.conj g).toMonoidHom

/-- The decomposition subgroup `g D_w g⁻¹` at the place `g w`. -/
def decompAt (v : HeightOneSpectrum (𝓞 K)) (g : GKS K S) : Subgroup (GKS K S) :=
  (decompGKS K S v).map (MulAut.conj g).toMonoidHom

theorem mem_inertiaAt {v : HeightOneSpectrum (𝓞 K)} {g x : GKS K S} :
    x ∈ inertiaAt K S v g ↔ g⁻¹ * x * g ∈ inertiaGKS K S v :=
  mem_map_conj

theorem mem_decompAt {v : HeightOneSpectrum (𝓞 K)} {g x : GKS K S} :
    x ∈ decompAt K S v g ↔ g⁻¹ * x * g ∈ decompGKS K S v :=
  mem_map_conj

omit [NumberField K] in
theorem map_conj_mul (H : Subgroup (GKS K S)) (g h : GKS K S) :
    H.map (MulAut.conj (g * h)).toMonoidHom =
      (H.map (MulAut.conj h).toMonoidHom).map (MulAut.conj g).toMonoidHom := by
  ext x
  rw [mem_map_conj, mem_map_conj, mem_map_conj]
  simp only [mul_inv_rev, mul_assoc]

omit [NumberField K] in
theorem map_conj_of_mem_normalizer (H : Subgroup (GKS K S)) {d : GKS K S}
    (hd : d ∈ Subgroup.normalizer (H : Set (GKS K S))) : H.map (MulAut.conj d).toMonoidHom = H := by
  ext x
  rw [mem_map_conj]
  have hd' : d⁻¹ ∈ Subgroup.normalizer (H : Set (GKS K S)) :=
    (Subgroup.normalizer (H : Set (GKS K S))).inv_mem hd
  rw [Subgroup.mem_normalizer_iff] at hd'
  rw [inv_inv] at hd'
  exact (hd' x).symm

theorem inertiaAt_one (v : HeightOneSpectrum (𝓞 K)) : inertiaAt K S v 1 = inertiaGKS K S v := by
  ext x
  rw [mem_inertiaAt, inv_one, one_mul, mul_one]

theorem decompAt_one (v : HeightOneSpectrum (𝓞 K)) : decompAt K S v 1 = decompGKS K S v := by
  ext x
  rw [mem_decompAt, inv_one, one_mul, mul_one]

/-- **Change of place conjugates the inertia group**: `I_{h g w} = h I_{g w} h⁻¹`. -/
theorem inertiaAt_mul (v : HeightOneSpectrum (𝓞 K)) (h g : GKS K S) :
    inertiaAt K S v (h * g) = (inertiaAt K S v g).map (MulAut.conj h).toMonoidHom :=
  map_conj_mul K S _ h g

/-- **Change of place conjugates the decomposition group**: `D_{h g w} = h D_{g w} h⁻¹`. -/
theorem decompAt_mul (v : HeightOneSpectrum (𝓞 K)) (h g : GKS K S) :
    decompAt K S v (h * g) = (decompAt K S v g).map (MulAut.conj h).toMonoidHom :=
  map_conj_mul K S _ h g

/-- **The inertia group depends only on the place**: `I_{g d w} = I_{g w}` for `d ∈ D_w`. -/
theorem inertiaAt_mul_mem_decomp (v : HeightOneSpectrum (𝓞 K)) (g : GKS K S) {d : GKS K S}
    (hd : d ∈ decompGKS K S v) : inertiaAt K S v (g * d) = inertiaAt K S v g := by
  rw [inertiaAt, map_conj_mul, map_conj_of_mem_normalizer K S _ (decompGKS_le_normalizer K S v hd)]
  rfl

/-- **The decomposition group depends only on the place**: `D_{g d w} = D_{g w}` for `d ∈ D_w`. -/
theorem decompAt_mul_mem_decomp (v : HeightOneSpectrum (𝓞 K)) (g : GKS K S) {d : GKS K S}
    (hd : d ∈ decompGKS K S v) : decompAt K S v (g * d) = decompAt K S v g := by
  rw [decompAt, map_conj_mul,
    map_conj_of_mem_normalizer K S _ (Subgroup.le_normalizer hd)]
  rfl

theorem inertiaAt_le_decompAt (v : HeightOneSpectrum (𝓞 K)) (g : GKS K S) :
    inertiaAt K S v g ≤ decompAt K S v g :=
  Subgroup.map_mono (inertiaGKS_le_decompGKS K S v)

omit [NumberField K] in
theorem isClosed_map_conj {H : Subgroup (GKS K S)} (hH : IsClosed (H : Set (GKS K S)))
    (g : GKS K S) : IsClosed ((H.map (MulAut.conj g).toMonoidHom : Subgroup (GKS K S)) :
      Set (GKS K S)) := by
  have e : ((H.map (MulAut.conj g).toMonoidHom : Subgroup (GKS K S)) : Set (GKS K S)) =
      (fun x => g⁻¹ * x * g) ⁻¹' (H : Set (GKS K S)) := by
    ext x
    exact mem_map_conj
  rw [e]
  exact hH.preimage ((continuous_const.mul continuous_id).mul continuous_const)

/-- The inertia groups at all places above `v` are closed. -/
theorem isClosed_inertiaAt (v : HeightOneSpectrum (𝓞 K)) (g : GKS K S) :
    IsClosed ((inertiaAt K S v g : Subgroup (GKS K S)) : Set (GKS K S)) :=
  isClosed_map_conj K S (isClosed_inertiaGKS K S v) g

/-- The decomposition groups at all places above `v` are closed. -/
theorem isClosed_decompAt (v : HeightOneSpectrum (𝓞 K)) (g : GKS K S) :
    IsClosed ((decompAt K S v g : Subgroup (GKS K S)) : Set (GKS K S)) :=
  isClosed_map_conj K S (isClosed_decompGKS K S v) g

/-! ### Compatibility with change of support -/

section Infl

variable {K} {S} {S' : Set (HeightOneSpectrum (𝓞 K))}

theorem inflMap_comp_locMap (h : S ⊆ S') (v : HeightOneSpectrum (𝓞 K)) :
    (inflMap K h : GKS K S' →* GKS K S).comp (locMap K S' v : Gloc K v →* GKS K S') =
      (locMap K S v : Gloc K v →* GKS K S) :=
  MonoidHom.ext fun g => locMap_compat K h v g

/-- **The restriction `G_{K,S'} → G_{K,S}` maps `I_w` onto `I_w`** for `S ⊆ S'`. -/
theorem map_inflMap_inertiaGKS (h : S ⊆ S') (v : HeightOneSpectrum (𝓞 K)) :
    (inertiaGKS K S' v).map (inflMap K h : GKS K S' →* GKS K S) = inertiaGKS K S v := by
  rw [inertiaGKS, inertiaGKS, Subgroup.map_map, inflMap_comp_locMap]

/-- **The restriction `G_{K,S'} → G_{K,S}` maps `D_w` onto `D_w`** for `S ⊆ S'`. -/
theorem map_inflMap_decompGKS (h : S ⊆ S') (v : HeightOneSpectrum (𝓞 K)) :
    (decompGKS K S' v).map (inflMap K h : GKS K S' →* GKS K S) = decompGKS K S v := by
  rw [decompGKS, decompGKS, MonoidHom.range_eq_map, MonoidHom.range_eq_map, Subgroup.map_map,
    inflMap_comp_locMap]

/-- The restriction maps the inertia group at `g w` onto the inertia group at `infl(g) w`. -/
theorem map_inflMap_inertiaAt (h : S ⊆ S') (v : HeightOneSpectrum (𝓞 K)) (g : GKS K S') :
    (inertiaAt K S' v g).map (inflMap K h : GKS K S' →* GKS K S) =
      inertiaAt K S v (inflMap K h g) := by
  rw [inertiaAt, inertiaAt, Subgroup.map_map, ← map_inflMap_inertiaGKS h v, Subgroup.map_map]
  congr 1
  ext x
  simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply, map_mul, map_inv]
  rfl

end Infl

/-- **Outside `S` the inertia groups are trivial**, given the factorization of the localization
through the unramified quotient (`UnramifiedAtFactorization`). -/
theorem inertiaGKS_eq_bot_of_not_mem (hS : UnramifiedAtFactorization K S)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S) : inertiaGKS K S v = ⊥ := by
  obtain ⟨ψ, hψ⟩ := hS v hv
  refine (Subgroup.eq_bot_iff_forall _).mpr fun x hx => ?_
  obtain ⟨g, hg, rfl⟩ := (mem_inertiaGKS K S).mp hx
  rw [hψ g, hg, map_one]

/-! ### The family of inertia groups and the upper inertia groups -/

/-- All inertia subgroups `g I_w g⁻¹` of `G_{K,S}` at places above primes `v ∈ P`. -/
def inertiaFamily (P : Set (HeightOneSpectrum (𝓞 K))) : Set (Subgroup (GKS K S)) :=
  {I | ∃ v ∈ P, ∃ g : GKS K S, I = inertiaAt K S v g}

theorem inertiaAt_mem_inertiaFamily {P : Set (HeightOneSpectrum (𝓞 K))}
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∈ P) (g : GKS K S) :
    inertiaAt K S v g ∈ inertiaFamily K S P :=
  ⟨v, hv, g, rfl⟩

/-- **The family of inertia groups is stable under conjugation.** -/
theorem conjStable_inertiaFamily (P : Set (HeightOneSpectrum (𝓞 K))) :
    ConjStable (inertiaFamily K S P) := by
  rintro I ⟨v, hv, g, rfl⟩ h
  exact ⟨v, hv, h * g, (inertiaAt_mul K S v h g).symm⟩

theorem isClosed_of_mem_inertiaFamily {P : Set (HeightOneSpectrum (𝓞 K))}
    {I : Subgroup (GKS K S)} (hI : I ∈ inertiaFamily K S P) :
    IsClosed (I : Set (GKS K S)) := by
  obtain ⟨v, -, g, rfl⟩ := hI
  exact isClosed_inertiaAt K S v g

/-- **The inertia group of `U ≤ G_{K,S}` at the place `g w`**: `g I_w g⁻¹ ∩ U`. -/
abbrev upperInertia (U : Subgroup (GKS K S)) (v : HeightOneSpectrum (𝓞 K)) (g : GKS K S) :
    Subgroup U :=
  (inertiaAt K S v g).subgroupOf U

theorem mem_upperInertia {U : Subgroup (GKS K S)} {v : HeightOneSpectrum (𝓞 K)} {g : GKS K S}
    {u : U} : u ∈ upperInertia K S U v g ↔ g⁻¹ * (u : GKS K S) * g ∈ inertiaGKS K S v := by
  rw [upperInertia, Subgroup.mem_subgroupOf, mem_inertiaAt]

/-- The upper inertia groups are closed in `U`. -/
theorem isClosed_upperInertia (U : Subgroup (GKS K S)) (v : HeightOneSpectrum (𝓞 K))
    (g : GKS K S) :
    IsClosed ((upperInertia K S U v g : Subgroup U) : Set U) := by
  have e : ((upperInertia K S U v g : Subgroup U) : Set U) =
      Subtype.val ⁻¹' ((inertiaAt K S v g : Subgroup (GKS K S)) : Set (GKS K S)) := by
    ext u
    rfl
  rw [e]
  exact (isClosed_inertiaAt K S v g).preimage continuous_subtype_val

/-- **The summands of (K7) for an inertia group are upper inertia groups**: for `V = I_{g w}` the
upper subgroup `s⁻¹ V s ∩ U` of the double coset formula is the inertia group of `U` at the place
`s⁻¹ g w`. -/
theorem upperSub_inertiaAt (U : Subgroup (GKS K S)) (v : HeightOneSpectrum (𝓞 K))
    (g s : GKS K S) :
    upperSub U (inertiaAt K S v g) s = upperInertia K S U v (s⁻¹ * g) := by
  rw [upperSub, upperInertia, inertiaAt_mul]

/-- The family `{I ∩ U}` of upper inertia groups of `U` at the places above `P`. -/
theorem restrictFamily_inertiaFamily (U : Subgroup (GKS K S)) (P : Set (HeightOneSpectrum (𝓞 K)))
    (J : Subgroup U) :
    J ∈ restrictFamily (inertiaFamily K S P) U ↔
      ∃ v ∈ P, ∃ g : GKS K S, J = upperInertia K S U v g := by
  constructor
  · rintro ⟨I, ⟨v, hv, g, rfl⟩, rfl⟩
    exact ⟨v, hv, g, rfl⟩
  · rintro ⟨v, hv, g, rfl⟩
    exact ⟨_, ⟨v, hv, g, rfl⟩, rfl⟩

end ZInQ.Manuscript.AppEK1
