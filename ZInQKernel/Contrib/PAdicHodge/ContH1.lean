import ZInQKernel.Contrib.PAdicHodge.Basic

/-!
# Continuous `H¹` of `G_K`: functoriality, restriction, the explicit model, integral classes

For the interface objects `Z1`, `B1`, `H1` (and their integral versions `Z1Z`, `B1Z`, `H1Z`, all special cases
of `Z1R`, `B1R` over a topological ring `R`):

* `H1R.map`, `H1.map`, `H1Z.map`: functoriality in continuous equivariant linear maps, with `map_id`, `map_comp`;
* `resK`, `H1R.res`, `H1.res`, `H1Z.res`: restriction to `G_{K'} ≤ G_K` for `K ≤ K'` (Mathlib's `TopRep.res`),
  compatible with the coefficient maps (`H1R.res_map`);
* `H1KerOf_mono`, `H1KerOf_map` (naturality along commutative squares), `H1KerOf_res`;
* `H1R.toExplicit`, `H1.toExplicit`, `H1Z.toExplicit`: the additive equivalence with TauCeti's explicit model
  `TauCeti.ContCohomology.H1 (GK p K) V` (whose definition needs the joint continuity `IsContAct V`);
* `rat ι … : H1Z T →+ H1 V` for `ι : T → V` (continuous, equivariant, `rat_smul` for the `ℤ_p`-action),
  `rat_ker_torsion` (`ι` injective and `V = ⋃ p^{-n} ι(T)`: the kernel is `p`-power torsion; `rat_ker_mem_torsion`
  in the form `x ∈ Submodule.torsion ℤ_[p] (H1Z T)`), `rat_natural`, and
  `rat_span` (`ι` an open embedding: every class is integral up to a power of `p`, by compactness of `G_K`).
-/

universe u v w

noncomputable section

namespace ZInQ.Contrib.PAdicHodge

open ZInQ.Contrib.G9.PkgI4

variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}

section Map

variable {R : Type} [CommRing R] [TopologicalSpace R]

theorem mem_Z1R {V : TopRep.{u} R (GK p K)} {c : GK p K → V} :
    c ∈ Z1R V ↔ Continuous c ∧ ∀ g h, c (g * h) = c g + V.ρ g (c h) :=
  Iff.rfl

theorem mem_B1R {V : TopRep.{u} R (GK p K)} {c : Z1R V} :
    c ∈ B1R V ↔ ∃ v : V, ∀ g, (c : GK p K → V) g = V.ρ g v - v :=
  Iff.rfl

variable {V : TopRep.{u} R (GK p K)} {W : TopRep.{v} R (GK p K)}

/-- Postcomposition of continuous cocycles with a continuous equivariant linear map. -/
def Z1R.map (f : V →ₗ[R] W) (hf : ∀ g x, f (V.ρ g x) = W.ρ g (f x)) (hc : Continuous f) :
    Z1R V →ₗ[R] Z1R W where
  toFun c := ⟨fun g => f ((c : GK p K → V) g), hc.comp c.2.1, fun g h => by
    change f ((c : GK p K → V) (g * h)) = f ((c : GK p K → V) g) + W.ρ g (f ((c : GK p K → V) h))
    rw [c.2.2 g h, map_add, hf]⟩
  map_add' c c' := Subtype.ext (funext fun g => map_add f _ _)
  map_smul' r c := Subtype.ext (funext fun g => map_smul f r _)

theorem Z1R.map_apply (f : V →ₗ[R] W) (hf : ∀ g x, f (V.ρ g x) = W.ρ g (f x)) (hc : Continuous f)
    (c : Z1R V) (g : GK p K) : ((Z1R.map f hf hc c : Z1R W) : GK p K → W) g = f ((c : GK p K → V) g) :=
  rfl

theorem Z1R.map_le (f : V →ₗ[R] W) (hf : ∀ g x, f (V.ρ g x) = W.ρ g (f x)) (hc : Continuous f) :
    B1R V ≤ (B1R W).comap (Z1R.map f hf hc) := by
  rintro c ⟨x, hx⟩
  exact ⟨f x, fun g => by rw [Z1R.map_apply, hx g, map_sub, hf]⟩

/-- **Functoriality of continuous `H¹`** in continuous equivariant linear maps, over any topological ring. -/
def H1R.map (f : V →ₗ[R] W) (hf : ∀ g x, f (V.ρ g x) = W.ρ g (f x)) (hc : Continuous f) :
    (Z1R V ⧸ B1R V) →ₗ[R] (Z1R W ⧸ B1R W) :=
  Submodule.mapQ (B1R V) (B1R W) (Z1R.map f hf hc) (Z1R.map_le f hf hc)

theorem H1R.map_mk (f : V →ₗ[R] W) (hf : ∀ g x, f (V.ρ g x) = W.ρ g (f x)) (hc : Continuous f) (c : Z1R V) :
    H1R.map f hf hc (Submodule.Quotient.mk c) = Submodule.Quotient.mk (Z1R.map f hf hc c) :=
  rfl

theorem H1R.map_id : H1R.map (LinearMap.id : V →ₗ[R] V) (fun _ _ => rfl) continuous_id = LinearMap.id :=
  Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl)

theorem H1R.map_comp {U : TopRep.{w} R (GK p K)} (f : U →ₗ[R] V) (hf : ∀ g x, f (U.ρ g x) = V.ρ g (f x))
    (hfc : Continuous f) (f' : V →ₗ[R] W) (hf' : ∀ g x, f' (V.ρ g x) = W.ρ g (f' x)) (hfc' : Continuous f') :
    H1R.map (f' ∘ₗ f) (fun g x => by rw [LinearMap.comp_apply, hf, hf']; rfl) (hfc'.comp hfc) =
      H1R.map f' hf' hfc' ∘ₗ H1R.map f hf hfc :=
  Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl)

end Map

section H1Map

variable {V : TopRep.{u} ℚ_[p] (GK p K)} {W : TopRep.{v} ℚ_[p] (GK p K)}

/-- **`H¹(G_K, –)` on continuous equivariant `ℚ_p`-linear maps.** -/
abbrev H1.map (f : V →ₗ[ℚ_[p]] W) (hf : ∀ g x, f (V.ρ g x) = W.ρ g (f x)) (hc : Continuous f) :
    H1 V →ₗ[ℚ_[p]] H1 W :=
  H1R.map f hf hc

theorem H1.map_id : H1.map (LinearMap.id : V →ₗ[ℚ_[p]] V) (fun _ _ => rfl) continuous_id = LinearMap.id :=
  H1R.map_id

theorem H1.map_comp {U : TopRep.{w} ℚ_[p] (GK p K)} (f : U →ₗ[ℚ_[p]] V)
    (hf : ∀ g x, f (U.ρ g x) = V.ρ g (f x)) (hfc : Continuous f) (f' : V →ₗ[ℚ_[p]] W)
    (hf' : ∀ g x, f' (V.ρ g x) = W.ρ g (f' x)) (hfc' : Continuous f') :
    H1.map (f' ∘ₗ f) (fun g x => by rw [LinearMap.comp_apply, hf, hf']; rfl) (hfc'.comp hfc) =
      H1.map f' hf' hfc' ∘ₗ H1.map f hf hfc :=
  H1R.map_comp f hf hfc f' hf' hfc'

end H1Map

section H1ZMap

variable {T : TopRep.{u} ℤ_[p] (GK p K)} {T' : TopRep.{v} ℤ_[p] (GK p K)}

/-- `H¹(G_K, –)` on continuous equivariant `ℤ_p`-linear maps of integral representations. -/
abbrev H1Z.map (f : T →ₗ[ℤ_[p]] T') (hf : ∀ g x, f (T.ρ g x) = T'.ρ g (f x)) (hc : Continuous f) :
    H1Z T →ₗ[ℤ_[p]] H1Z T' :=
  H1R.map f hf hc

end H1ZMap

section Res

variable {R : Type} [CommRing R] [TopologicalSpace R] {K' : IntermediateField ℚ_[p] (PadicAlgCl p)}

/-- `G_{K'} ≤ G_K` for `K ≤ K'`. -/
theorem GK_le (h : K ≤ K') : GK p K' ≤ GK p K :=
  IntermediateField.fixingSubgroup_antitone h

theorem continuous_GK_inclusion (h : K ≤ K') : Continuous (Subgroup.inclusion (GK_le (p := p) h)) :=
  continuous_subtype_val.subtype_mk _

/-- The restriction of a representation of `G_K` to `G_{K'}`, `K ≤ K'` (Mathlib's `TopRep.res`). -/
abbrev resK (h : K ≤ K') (V : TopRep.{u} R (GK p K)) : TopRep.{u} R (GK p K') :=
  TopRep.res (Subgroup.inclusion (GK_le h)) V

theorem resK_ρ (h : K ≤ K') (V : TopRep.{u} R (GK p K)) (g : GK p K') (x : V) :
    (resK h V).ρ g x = V.ρ (Subgroup.inclusion (GK_le h) g) x :=
  rfl

/-- Restriction of continuous cocycles to `G_{K'}`. -/
def Z1R.res (h : K ≤ K') (V : TopRep.{u} R (GK p K)) : Z1R V →ₗ[R] Z1R (resK h V) where
  toFun c := ⟨fun g => (c : GK p K → V) (Subgroup.inclusion (GK_le h) g),
    c.2.1.comp (continuous_GK_inclusion h), fun g g' => by
      change (c : GK p K → V) (Subgroup.inclusion (GK_le h) (g * g')) =
        (c : GK p K → V) (Subgroup.inclusion (GK_le h) g) +
          V.ρ (Subgroup.inclusion (GK_le h) g) ((c : GK p K → V) (Subgroup.inclusion (GK_le h) g'))
      rw [map_mul, c.2.2]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem Z1R.res_apply (h : K ≤ K') (V : TopRep.{u} R (GK p K)) (c : Z1R V) (g : GK p K') :
    ((Z1R.res h V c : Z1R (resK h V)) : GK p K' → V) g = (c : GK p K → V) (Subgroup.inclusion (GK_le h) g) :=
  rfl

theorem Z1R.res_le (h : K ≤ K') (V : TopRep.{u} R (GK p K)) :
    B1R V ≤ (B1R (resK h V)).comap (Z1R.res h V) := by
  rintro c ⟨x, hx⟩
  exact ⟨x, fun g => hx _⟩

/-- **Restriction** `H¹(G_K, V) → H¹(G_{K'}, V)` for `K ≤ K'`. -/
def H1R.res (h : K ≤ K') (V : TopRep.{u} R (GK p K)) :
    (Z1R V ⧸ B1R V) →ₗ[R] (Z1R (resK h V) ⧸ B1R (resK h V)) :=
  Submodule.mapQ (B1R V) (B1R (resK h V)) (Z1R.res h V) (Z1R.res_le h V)

theorem H1R.res_mk (h : K ≤ K') (V : TopRep.{u} R (GK p K)) (c : Z1R V) :
    H1R.res h V (Submodule.Quotient.mk c) = Submodule.Quotient.mk (Z1R.res h V c) :=
  rfl

/-- Restriction on `H¹(G_K, V)`, `V` a `ℚ_p`-representation. -/
abbrev H1.res (h : K ≤ K') (V : TopRep.{u} ℚ_[p] (GK p K)) : H1 V →ₗ[ℚ_[p]] H1 (resK h V) :=
  H1R.res h V

/-- Restriction on `H¹(G_K, T)`, `T` a `ℤ_p`-representation. -/
abbrev H1Z.res (h : K ≤ K') (T : TopRep.{u} ℤ_[p] (GK p K)) : H1Z T →ₗ[ℤ_[p]] H1Z (resK h T) :=
  H1R.res h T

/-- Restriction commutes with the coefficient maps. -/
theorem H1R.res_map (h : K ≤ K') {V : TopRep.{u} R (GK p K)} {W : TopRep.{v} R (GK p K)} (f : V →ₗ[R] W)
    (hf : ∀ g x, f (V.ρ g x) = W.ρ g (f x)) (hc : Continuous f) :
    H1R.res h W ∘ₗ H1R.map f hf hc =
      H1R.map (V := resK h V) (W := resK h W) f (fun _ x => hf _ x) hc ∘ₗ H1R.res h V :=
  Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl)

end Res

section KerOf

variable {V : TopRep.{u} ℚ_[p] (GK p K)} {M : Type v} [AddCommGroup M] [Module ℚ_[p] M]
  {N : Type w} [AddCommGroup N] [Module ℚ_[p] N]

theorem mem_H1KerOf_mk (ρM : Representation ℚ_[p] (GK p K) M) (f : V →ₗ[ℚ_[p]] M)
    (hf : ∀ g x, f (V.ρ g x) = ρM g (f x)) (c : Z1 V) (m : M)
    (hm : ∀ g, f ((c : GK p K → V) g) = ρM g m - m) :
    (Submodule.Quotient.mk c : H1 V) ∈ H1KerOf ρM f hf :=
  ⟨c, ⟨m, hm⟩, rfl⟩

/-- `H1KerOf` grows along an equivariant map of targets. -/
theorem H1KerOf_mono (ρM : Representation ℚ_[p] (GK p K) M) (ρN : Representation ℚ_[p] (GK p K) N)
    (f : V →ₗ[ℚ_[p]] M) (hf : ∀ g x, f (V.ρ g x) = ρM g (f x)) (φ : M →ₗ[ℚ_[p]] N)
    (hφ : ∀ g m, φ (ρM g m) = ρN g (φ m)) :
    H1KerOf ρM f hf ≤ H1KerOf ρN (φ ∘ₗ f) (fun g x => by rw [LinearMap.comp_apply, hf, hφ]; rfl) := by
  rintro _ ⟨c, ⟨m, hm⟩, rfl⟩
  exact ⟨c, ⟨φ m, fun g => by rw [LinearMap.comp_apply, hm g, map_sub, hφ]⟩, rfl⟩

/-- **Naturality of `H1KerOf` along commutative squares**: for `u : V → W` and `φ : M → N` with
`fW ∘ u = φ ∘ fV`, `H¹(u)` maps `H1KerOf ρM fV` into `H1KerOf ρN fW`. -/
theorem H1KerOf_map {W : TopRep.{w} ℚ_[p] (GK p K)} (u : V →ₗ[ℚ_[p]] W) (hu : ∀ g x, u (V.ρ g x) = W.ρ g (u x))
    (huc : Continuous u) (ρM : Representation ℚ_[p] (GK p K) M) (ρN : Representation ℚ_[p] (GK p K) N)
    (fV : V →ₗ[ℚ_[p]] M) (hfV : ∀ g x, fV (V.ρ g x) = ρM g (fV x)) (fW : W →ₗ[ℚ_[p]] N)
    (hfW : ∀ g x, fW (W.ρ g x) = ρN g (fW x)) (φ : M →ₗ[ℚ_[p]] N) (hφ : ∀ g m, φ (ρM g m) = ρN g (φ m))
    (hsq : ∀ x, fW (u x) = φ (fV x)) :
    (H1KerOf ρM fV hfV).map (H1.map u hu huc) ≤ H1KerOf ρN fW hfW := by
  rintro _ ⟨_, ⟨c, ⟨m, hm⟩, rfl⟩, rfl⟩
  exact ⟨Z1R.map u hu huc c, ⟨φ m, fun g => by rw [Z1R.map_apply, hsq, hm g, map_sub, hφ]⟩, rfl⟩

/-- **`H1KerOf` and restriction** to `G_{K'}`, `K ≤ K'`. -/
theorem H1KerOf_res {K' : IntermediateField ℚ_[p] (PadicAlgCl p)} (h : K ≤ K')
    (ρM : Representation ℚ_[p] (GK p K) M) (f : V →ₗ[ℚ_[p]] M) (hf : ∀ g x, f (V.ρ g x) = ρM g (f x)) :
    (H1KerOf ρM f hf).map (H1.res h V) ≤
      H1KerOf (V := resK h V) (ρM.comp (Subgroup.inclusion (GK_le h))) f (fun _ x => hf _ x) := by
  rintro _ ⟨_, ⟨c, ⟨m, hm⟩, rfl⟩, rfl⟩
  exact ⟨Z1R.res h V c, ⟨m, fun g => hm _⟩, rfl⟩

end KerOf

section Explicit

variable {R : Type} [CommRing R] [TopologicalSpace R] (V : TopRep.{u} R (GK p K))

attribute [local instance] TopRep.distribMulAction

theorem continuousSMul_of_isContAct (hV : IsContAct V) : ContinuousSMul (GK p K) V :=
  ⟨hV⟩

/-- The cocycles of `Z1R` are those of TauCeti's explicit model. -/
theorem Z1R_toAddSubgroup_eq : (Z1R V).toAddSubgroup = TauCeti.ContCohomology.Z1 (GK p K) V := by
  ext c
  rw [Submodule.mem_toAddSubgroup, TauCeti.ContCohomology.mem_Z1_iff]
  constructor
  · rintro ⟨hc, hcoc⟩
    exact ⟨hc, fun g h => by rw [hcoc g h, add_comm]; rfl⟩
  · rintro ⟨hc, hcoc⟩
    exact ⟨hc, fun g h => by rw [hcoc g h, add_comm]; rfl⟩

/-- The cocycle identification `Z1R V ≃+ Z1 (GK p K) V`. -/
def Z1R.toExplicit : Z1R V ≃+ TauCeti.ContCohomology.Z1 (GK p K) V :=
  AddEquiv.addSubgroupCongr (Z1R_toAddSubgroup_eq V)

theorem Z1R.toExplicit_coe (c : Z1R V) :
    ((Z1R.toExplicit V c : TauCeti.ContCohomology.Z1 (GK p K) V) : GK p K → V) = c :=
  rfl

theorem B1R_map_toExplicit :
    (B1R V).toAddSubgroup.map (Z1R.toExplicit V).toAddMonoidHom =
      (TauCeti.ContCohomology.B1 (GK p K) V).addSubgroupOf (TauCeti.ContCohomology.Z1 (GK p K) V) := by
  ext c
  rw [AddSubgroup.mem_map, AddSubgroup.mem_addSubgroupOf]
  constructor
  · rintro ⟨c', ⟨x, hx⟩, rfl⟩
    exact AddMonoidHom.mem_range.2 ⟨x, funext fun g => (hx g).symm⟩
  · intro hc
    obtain ⟨x, hx⟩ := AddMonoidHom.mem_range.1 hc
    refine ⟨(Z1R.toExplicit V).symm c, ⟨x, fun g => ?_⟩, (Z1R.toExplicit V).apply_symm_apply c⟩
    exact (congrFun hx g).symm

/-- **The comparison with TauCeti's explicit model** `H¹(G_K, V) ≃+ Z1/B1` (needs joint continuity of the
action, `IsContAct V`, for the explicit model to be defined). -/
def H1R.toExplicit (hV : IsContAct V) :
    (Z1R V ⧸ B1R V) ≃+
      @TauCeti.ContCohomology.H1 (GK p K) _ _ V _ _ _ _ (continuousSMul_of_isContAct V hV) :=
  QuotientAddGroup.congr (B1R V).toAddSubgroup
    ((TauCeti.ContCohomology.B1 (GK p K) V).addSubgroupOf (TauCeti.ContCohomology.Z1 (GK p K) V))
    (Z1R.toExplicit V) (B1R_map_toExplicit V)

theorem H1R.toExplicit_mk (hV : IsContAct V) (c : Z1R V) :
    H1R.toExplicit V hV (Submodule.Quotient.mk c) = (Z1R.toExplicit V c : TauCeti.ContCohomology.Z1 (GK p K) V) :=
  rfl

/-- `H¹(G_K, V) ≃+` TauCeti's explicit `H¹`, for a `ℚ_p`-representation. -/
abbrev H1.toExplicit (V : TopRep.{u} ℚ_[p] (GK p K)) (hV : IsContAct V) :
    H1 V ≃+ @TauCeti.ContCohomology.H1 (GK p K) _ _ V _ _ _ _ (continuousSMul_of_isContAct V hV) :=
  H1R.toExplicit V hV

/-- `H¹(G_K, T) ≃+` TauCeti's explicit `H¹`, for a `ℤ_p`-representation (the link with Tate (2.2)). -/
abbrev H1Z.toExplicit (T : TopRep.{u} ℤ_[p] (GK p K)) (hT : IsContAct T) :
    H1Z T ≃+ @TauCeti.ContCohomology.H1 (GK p K) _ _ T _ _ _ _ (continuousSMul_of_isContAct T hT) :=
  H1R.toExplicit T hT

end Explicit

section Rat

variable {T : TopRep.{u} ℤ_[p] (GK p K)} {V : TopRep.{v} ℚ_[p] (GK p K)} (ι : T →+ V)
  (hι : ∀ (c : ℤ_[p]) (t : T), ι (c • t) = (c : ℚ_[p]) • ι t) (hιc : Continuous ι)
  (hιe : ∀ g t, ι (T.ρ g t) = V.ρ g (ι t))

/-- Integral cocycles as rational ones, along `ι : T → V`. -/
def ratZ1 : Z1Z T →ₛₗ[algebraMap ℤ_[p] ℚ_[p]] Z1 V where
  toFun c := ⟨fun g => ι ((c : GK p K → T) g), hιc.comp c.2.1, fun g h => by
    change ι ((c : GK p K → T) (g * h)) = ι ((c : GK p K → T) g) + V.ρ g (ι ((c : GK p K → T) h))
    rw [c.2.2 g h, map_add, hιe]⟩
  map_add' c c' := Subtype.ext (funext fun g => map_add ι _ _)
  map_smul' r c := Subtype.ext (funext fun g => hι r _)

theorem ratZ1_apply (c : Z1Z T) (g : GK p K) :
    ((ratZ1 ι hι hιc hιe c : Z1 V) : GK p K → V) g = ι ((c : GK p K → T) g) :=
  rfl

theorem ratZ1_le : B1Z T ≤ (B1 V).comap (ratZ1 ι hι hιc hιe) := by
  rintro c ⟨t, ht⟩
  exact ⟨ι t, fun g => by rw [ratZ1_apply, ht g, map_sub, hιe]⟩

/-- The semilinear map `H¹(G_K, T) → H¹(G_K, V)`. -/
def ratₛₗ : H1Z T →ₛₗ[algebraMap ℤ_[p] ℚ_[p]] H1 V :=
  Submodule.mapQ (B1Z T) (B1 V) (ratZ1 ι hι hιc hιe) (ratZ1_le ι hι hιc hιe)

/-- **`rat : H¹(G_K, T) → H¹(G_K, V)`**, induced by `ι : T → V`. -/
def rat : H1Z T →+ H1 V :=
  (ratₛₗ ι hι hιc hιe).toAddMonoidHom

theorem rat_mk (c : Z1Z T) :
    rat ι hι hιc hιe (Submodule.Quotient.mk c) = Submodule.Quotient.mk (ratZ1 ι hι hιc hιe c) :=
  rfl

theorem rat_smul (c : ℤ_[p]) (x : H1Z T) : rat ι hι hιc hιe (c • x) = (c : ℚ_[p]) • rat ι hι hιc hιe x :=
  (ratₛₗ ι hι hιc hιe).map_smulₛₗ c x

/-- **The kernel of `rat` is torsion** (PROVED), when `ι` is injective and `V = ⋃ p^{-n} ι(T)`. -/
theorem rat_ker_torsion (hιinj : Function.Injective ι)
    (hιspan : ∀ v : V, ∃ (n : ℕ) (t : T), (p : ℚ_[p]) ^ n • v = ι t) (x : H1Z T)
    (hx : rat ι hι hιc hιe x = 0) : ∃ n : ℕ, (p : ℤ_[p]) ^ n • x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | H c =>
    rw [rat_mk, Submodule.Quotient.mk_eq_zero] at hx
    obtain ⟨v, hv⟩ := hx
    obtain ⟨n, t, ht⟩ := hιspan v
    refine ⟨n, ?_⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    refine ⟨t, fun g => hιinj ?_⟩
    change ι ((p : ℤ_[p]) ^ n • (c : GK p K → T) g) = ι (T.ρ g t - t)
    rw [hι, map_sub, hιe, ← ht, map_smul, ← smul_sub]
    have hv' := hv g
    rw [ratZ1_apply] at hv'
    rw [hv', PadicInt.coe_pow, PadicInt.coe_natCast]

/-- `rat_ker_torsion` in the form of a torsion submodule: the kernel of `rat` is `ℤ_p`-torsion. -/
theorem rat_ker_mem_torsion (hιinj : Function.Injective ι)
    (hιspan : ∀ v : V, ∃ (n : ℕ) (t : T), (p : ℚ_[p]) ^ n • v = ι t) (x : H1Z T)
    (hx : rat ι hι hιc hιe x = 0) : x ∈ Submodule.torsion ℤ_[p] (H1Z T) := by
  obtain ⟨n, hn⟩ := rat_ker_torsion ι hι hιc hιe hιinj hιspan x hx
  have hp0 : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  exact (Submodule.mem_torsion_iff x).2 ⟨⟨_, pow_mem (mem_nonZeroDivisors_of_ne_zero hp0) n⟩, hn⟩

/-- **Naturality of `rat`** in compatible maps of lattices and representations. -/
theorem rat_natural {T' : TopRep.{w} ℤ_[p] (GK p K)} {V' : TopRep.{w} ℚ_[p] (GK p K)} (ι' : T' →+ V')
    (hι' : ∀ (c : ℤ_[p]) (t : T'), ι' (c • t) = (c : ℚ_[p]) • ι' t) (hιc' : Continuous ι')
    (hιe' : ∀ g t, ι' (T'.ρ g t) = V'.ρ g (ι' t)) (u : T →ₗ[ℤ_[p]] T') (hu : ∀ g t, u (T.ρ g t) = T'.ρ g (u t))
    (huc : Continuous u) (uV : V →ₗ[ℚ_[p]] V') (huV : ∀ g x, uV (V.ρ g x) = V'.ρ g (uV x))
    (huVc : Continuous uV) (hsq : ∀ t, ι' (u t) = uV (ι t)) (x : H1Z T) :
    rat ι' hι' hιc' hιe' (H1Z.map u hu huc x) = H1.map uV huV huVc (rat ι hι hιc hιe x) := by
  induction x using Submodule.Quotient.induction_on with
  | H c =>
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    congr 1
    exact Subtype.ext (funext fun g => hsq _)

/-- `G_K` is compact (a closed subgroup of the profinite `G_{ℚ_p}`). -/
theorem compactSpace_GK [FiniteDimensional ℚ_[p] K] : CompactSpace (GK p K) :=
  isCompact_iff_compactSpace.1 (IntermediateField.fixingSubgroup_isClosed K).isCompact

/-- **Integral classes span** (PROVED), for `ι` an open embedding with `V = ⋃ p^{-n} ι(T)`: every class
becomes integral after multiplication by a power of `p` (compactness of `G_K`). -/
theorem rat_span [FiniteDimensional ℚ_[p] K] (hιemb : Topology.IsEmbedding ι) (hιopen : IsOpen (Set.range ι))
    (hιspan : ∀ v : V, ∃ (n : ℕ) (t : T), (p : ℚ_[p]) ^ n • v = ι t) (y : H1 V) :
    ∃ (n : ℕ) (x : H1Z T), (p : ℚ_[p]) ^ n • y = rat ι hι hιc hιe x := by
  have hcomp := compactSpace_GK (p := p) (K := K)
  induction y using Submodule.Quotient.induction_on with
  | H c =>
    have hpow : ∀ (n m : ℕ) (v : V), (p : ℚ_[p]) ^ n • v ∈ Set.range ι →
        (p : ℚ_[p]) ^ (n + m) • v ∈ Set.range ι := by
      rintro n m v ⟨t, ht⟩
      refine ⟨(p : ℤ_[p]) ^ m • t, ?_⟩
      rw [hι, ht, PadicInt.coe_pow, PadicInt.coe_natCast, smul_smul, ← pow_add, add_comm]
    have hU : ∀ n : ℕ, IsOpen {v : V | (p : ℚ_[p]) ^ n • v ∈ Set.range ι} := fun n =>
      hιopen.preimage (continuous_const_smul _)
    have hcover : Set.range (c : GK p K → V) ⊆ ⋃ n : ℕ, {v : V | (p : ℚ_[p]) ^ n • v ∈ Set.range ι} := by
      rintro _ ⟨g, rfl⟩
      obtain ⟨n, t, ht⟩ := hιspan ((c : GK p K → V) g)
      exact Set.mem_iUnion.2 ⟨n, t, ht.symm⟩
    obtain ⟨s, hs⟩ := (isCompact_range c.2.1).elim_finite_subcover _ hU hcover
    have hN : ∀ g, (p : ℚ_[p]) ^ (s.sup id) • (c : GK p K → V) g ∈ Set.range ι := by
      intro g
      obtain ⟨n, hn, hnmem⟩ := Set.mem_iUnion₂.1 (hs ⟨g, rfl⟩)
      have hle : n ≤ s.sup id := Finset.le_sup (f := id) hn
      have h := hpow n (s.sup id - n) _ hnmem
      rwa [Nat.add_sub_cancel' hle] at h
    choose t ht using hN
    have htc : Continuous t := by
      rw [hιemb.isInducing.continuous_iff]
      have : (ι ∘ t) = fun g => (p : ℚ_[p]) ^ (s.sup id) • (c : GK p K → V) g := funext ht
      rw [this]
      exact (continuous_const_smul _).comp c.2.1
    have htcoc : ∀ g h, t (g * h) = t g + T.ρ g (t h) := fun g h => hιemb.injective (by
      rw [map_add, hιe, ht, ht, ht, c.2.2 g h, smul_add, map_smul])
    refine ⟨s.sup id, Submodule.Quotient.mk ⟨t, htc, htcoc⟩, ?_⟩
    rw [rat_mk, ← Submodule.Quotient.mk_smul]
    congr 1
    exact Subtype.ext (funext fun g => (ht g).symm)

end Rat

end ZInQ.Contrib.PAdicHodge

end
