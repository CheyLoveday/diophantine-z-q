import ZInQKernel.Contrib.OneProof.AbelianProjective.Interfaces
import ZInQKernel.Contrib.OneProof.AbelianProjective.Bridge
import ZInQKernel.Contrib.OneProof.AbelianProjective.Utils
import ZInQKernel.Contrib.OneProof.AbelianProjective.ZReduction

/-!
# `C1`: constant fibre dimension of a power near a point with the fibre condition

For the restriction `B` of the universal family to an affine open `U` of the moduli scheme, an
invertible sheaf `L` on `T = B.F.left` and a prime `p` of `R = Γ(X, U)` at which `FibreCond` holds,
some power `L ^ (3 (d + 1))` has constant `h0` on the fibres over a basic open containing `p`
(`C1Out`).

Route.
* On the geometric fibre `X' = T ×_R k̄`, the fibre condition gives a projective presentation `P` of
  `L'³` (`L'` the pullback of `L`) whose map `φ` to projective space is finite.
* The pullback `φ^* O(1)` is isomorphic to `L'³`: both have free generators on the charts
  `φ⁻¹ D₊(Xᵢ)` (the pulled-back coordinate sections, and the sections of `P`) with the same
  transition functions `φ^*(Xⱼ / Xᵢ)`.
* Serre vanishing for the finite map `φ` then kills the higher cohomology of
  `L'^(3 (d + 1)) ≅ φ^* O(d + 1)` for `d` large.
* The fibre cohomology of `f` at `p` is the cohomology of the base change to `k̄`, so `p` lies in the
  perfect locus of `L ^ (3 (d + 1))` in degree `0`; that locus is open, and on it the degree-zero
  fibre dimension is constant.
* In degree zero the fibre cohomology dimension is `h0`.

The file ends with the moduli statement in which `ZProp` and `C1Prop` are discharged.
-/

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory

namespace Y3Buzzard.AbProj.C1

/-! ## 1. Points, fibre dimensions and `h0` -/

section Fibres

variable {R : Type} [CommRing R] {T : Scheme.{0}} (f : T ⟶ Spec (CommRingCat.of R))

/-- The unique point of `Spec K` for a field `K`. -/
def closedPt (K : Type) [Field K] : Spec (CommRingCat.of K) := IsLocalRing.closedPoint K

/-- The point of `Spec K` lies over `q` when `R → K` has kernel `q`. -/
theorem specMap_closedPt (K : Type) [Field K] [Algebra R K] (q : PrimeSpectrum R)
    (hker : RingHom.ker (algebraMap R K) = q.asIdeal) :
    (Scheme.TwoAffineOpenCover.specMap R K).base (closedPt K) = q := by
  show PrimeSpectrum.comap (algebraMap R K) (IsLocalRing.closedPoint K) = q
  ext1
  change Ideal.comap (algebraMap R K) (IsLocalRing.maximalIdeal K) = q.asIdeal
  rw [IsLocalRing.maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot, hker]

/-- The map from `R` to the field of the geometric point over `p` has kernel `p`. -/
theorem ker_algebraMap_geomField (p : PrimeSpectrum R) :
    RingHom.ker (algebraMap R (geomField p)) = p.asIdeal := by
  rw [IsScalarTower.algebraMap_eq R p.asIdeal.ResidueField (geomField p),
    RingHom.ker_comp_of_injective _ (algebraMap p.asIdeal.ResidueField (geomField p)).injective,
    Ideal.ker_algebraMap_residueField]

/-- The fibre cohomology dimensions of `f` at `q` are those of the base change to any field `K`
over `q`. -/
theorem hFiber_eq_hFiber_bc [QuasiCompact f] [QuasiSeparated f] (M : T.Modules)
    [SheafOfModules.IsQuasicoherent M] (K : Type) [Field K] [Algebra R K] (q : PrimeSpectrum R)
    (hker : RingHom.ker (algebraMap R K) = q.asIdeal) (n : ℕ) :
    M.hFiber f n q = (bcMod f K M).hFiber (bcSnd f K) n (closedPt K) := by
  calc M.hFiber f n q
      = M.hFiber f n ((Scheme.TwoAffineOpenCover.specMap R K).base (closedPt K)) := by
        rw [specMap_closedPt K q hker]
    _ = _ := (Scheme.Modules.hFiber_pullback_of_isPullback f M _ (bcFst f K) (bcSnd f K)
        (IsPullback.of_hasPullback _ _) n _).symm

/-- The algebra structure on global sections used by `h0` is the one through `ΓSpecIso`. -/
theorem algebraMap_top_eq {K : Type} [Field K] {X : Scheme.{0}}
    (c : X ⟶ Spec (CommRingCat.of K)) :
    @algebraMap K Γ(X, ⊤) _ _ (Scheme.TwoAffineOpenCover.algebraOfHom c ⊤) =
      ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ c.appTop).hom := by
  show ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ c.appLE ⊤ ⊤ _).hom = _
  congr 2
  exact ZInQ.HeightBC.appLE_top_top c _

/-- Over a field, the degree-zero cohomology dimension is the dimension of the global sections
with the module structure used by `h0`. -/
theorem finrankH_zero_eq_finrank_sections {K : Type} [Field K] {X : Scheme.{0}}
    (c : X ⟶ Spec (CommRingCat.of K)) (M : X.Modules) :
    @Scheme.Modules.finrankH K _ X (OverClass.ofHom c) M 0 =
      @Module.finrank K (M.presheaf.obj (Opposite.op ⊤)) _ _
        (Scheme.TwoAffineOpenCover.moduleSectionsOfHom c M ⊤) := by
  let i1 : Module K (M.H 0) := Scheme.Modules.moduleHOfSpec c M 0
  let i2 : Module K (M.presheaf.obj (Opposite.op ⊤)) :=
    Scheme.TwoAffineOpenCover.moduleSectionsOfHom c M ⊤
  let e := Scheme.Modules.H.zeroLinearEquiv M
  let e' : M.H 0 ≃ₗ[K] M.presheaf.obj (Opposite.op ⊤) :=
    { e.toAddEquiv with
      map_smul' := fun a x => by
        change e (((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ c.appTop).hom a • x) =
          (@algebraMap K Γ(X, ⊤) _ _ (Scheme.TwoAffineOpenCover.algebraOfHom c ⊤)) a • e x
        rw [algebraMap_top_eq, e.map_smul] }
  exact e'.finrank_eq

/-- At every prime, the degree-zero fibre cohomology dimension is `h0`. -/
theorem hFiber_zero_eq_h0 [QuasiCompact f] [QuasiSeparated f] (M : T.Modules)
    [SheafOfModules.IsQuasicoherent M] (q : PrimeSpectrum R) :
    M.hFiber f 0 q = h0 f M q := by
  rw [hFiber_eq_hFiber_bc f M q.asIdeal.ResidueField q
      (Ideal.ker_algebraMap_residueField q.asIdeal),
    Scheme.Modules.hFiber_eq_finrankH, finrankH_zero_eq_finrank_sections]
  rfl

/-- The fibre cohomology at `q` vanishes in degree `n` when the degree-`n` cohomology of a sheaf
isomorphic to the base change to a field over `q` is trivial. -/
theorem hFiber_eq_zero_of_subsingleton [QuasiCompact f] [QuasiSeparated f] (M : T.Modules)
    [SheafOfModules.IsQuasicoherent M] (K : Type) [Field K] [Algebra R K] (q : PrimeSpectrum R)
    (hker : RingHom.ker (algebraMap R K) = q.asIdeal) (n : ℕ) (N : (bc f K).Modules)
    (e : bcMod f K M ≅ N) (h : Subsingleton (N.H n)) : M.hFiber f n q = 0 := by
  rw [hFiber_eq_hFiber_bc f M K q hker, Scheme.Modules.hFiber_congr e,
    Scheme.Modules.hFiber_eq_finrankH]
  let _ := Scheme.Modules.moduleHOfSpec (bcSnd f K) N n
  exact Module.finrank_zero_of_subsingleton

end Fibres

/-! ## 2. The pullback of `O(1)` along a projective presentation -/

section Twist

/-- Restriction maps of a sheaf of modules compose. -/
theorem res_res {X : Scheme.{0}} (M : X.Modules) {U V W : X.Opens} (h₁ : W ≤ V) (h₂ : V ≤ U)
    (s : Γ(M, U)) :
    M.presheaf.map (homOfLE h₁).op (M.presheaf.map (homOfLE h₂).op s) =
      M.presheaf.map (homOfLE (h₁.trans h₂)).op s := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

/-- Morphisms of sheaves of modules commute with restriction. -/
theorem app_map {X : Scheme.{0}} {M N : X.Modules} (φ : M ⟶ N) {U V : X.Opens} (h : V ≤ U)
    (s : Γ(M, U)) :
    φ.app V (M.presheaf.map (homOfLE h).op s) = N.presheaf.map (homOfLE h).op (φ.app U s) := by
  have := ConcreteCategory.congr_hom (φ.mapPresheaf.naturality (homOfLE h).op) s
  simpa using this

/-- Restriction in the structure sheaf, viewed as a sheaf of modules, preserves `1`. -/
theorem unit_map_one {X : Scheme.{0}} {U V : X.Opens} (h : V ≤ U) :
    (Scheme.Modules.unit X).presheaf.map (homOfLE h).op (1 : Γ(X, U)) = (1 : Γ(X, V)) :=
  map_one (X.presheaf.map (homOfLE h).op).hom

variable {R : Type} [CommRing R] {N : ℕ}

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R

/-- The coordinate `X i` is homogeneous of degree one. -/
theorem X_mem (i : Fin (N + 1)) : (MvPolynomial.X i : MvPolynomial (Fin (N + 1)) R) ∈ 𝒜 1 :=
  (MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X R i)

/-- The `i`-th coordinate section of `O(1)` on projective space. -/
def coordSection (i : Fin (N + 1)) : Γ(Proj.twist 𝒜 (0 + ((1 : ℕ) : ℤ)), ⊤) :=
  (Proj.unitToTwist (X_mem (R := R) i)).app ⊤ (1 : Γ(Proj 𝒜, ⊤))

/-- The `i`-th coordinate section is a free generator on its chart. -/
theorem isFreeGenerator_coordSection_res (i : Fin (N + 1)) :
    Scheme.Modules.IsFreeGenerator
      ((Proj.twist 𝒜 (0 + ((1 : ℕ) : ℤ))).presheaf.map
        (homOfLE (le_top : Proj.basicOpen 𝒜 (MvPolynomial.X i) ≤ ⊤)).op (coordSection i)) := by
  have h1 := app_map (Proj.unitToTwist (X_mem (R := R) i))
    (le_top : Proj.basicOpen 𝒜 (MvPolynomial.X i) ≤ ⊤) (1 : Γ(Proj 𝒜, ⊤))
  rw [unit_map_one] at h1
  rw [coordSection, ← h1]
  exact Proj.isFreeGenerator_unitToTwist (X_mem (R := R) i)

/-- On the `i`-th chart, the `j`-th coordinate section is the `i`-th one times `Xⱼ / Xᵢ`. -/
theorem coordSection_res (i j : Fin (N + 1)) :
    (Proj.twist 𝒜 (0 + ((1 : ℕ) : ℤ))).presheaf.map
        (homOfLE (le_top : Proj.basicOpen 𝒜 (MvPolynomial.X i) ≤ ⊤)).op (coordSection j) =
      Proj.awayToSection 𝒜 (MvPolynomial.X i) (ProjSpace.ratio R N i j) •
        (Proj.twist 𝒜 (0 + ((1 : ℕ) : ℤ))).presheaf.map
          (homOfLE (le_top : Proj.basicOpen 𝒜 (MvPolynomial.X i) ≤ ⊤)).op (coordSection i) :=
  Proj.map_unitToTwist_eq_smul (X_mem j) (X_mem i) (by rw [one_smul]; exact X_mem j)

variable {X : Scheme.{0}} {c : X ⟶ Spec (CommRingCat.of R)} {M : X.Modules}

/-- For a projective presentation `P` of `M`, the pullback of `O(1)` along `P.toProj` is
isomorphic to `M`: both have free generators on the charts `P.toProj ⁻¹ D₊(Xᵢ)` with the same
transition functions. -/
theorem nonempty_pullback_twist_iso (P : M.ProjPresentation c N) :
    Nonempty ((Scheme.Modules.pullback P.toProj).obj (Proj.twist 𝒜 (0 + ((1 : ℕ) : ℤ))) ≅ M) := by
  refine Scheme.Modules.nonempty_iso_of_isFreeGenerator
    (openSubset := fun i : Fin (N + 1) => P.toProj ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X i))
    (firstGenerators := fun i => Scheme.Modules.pullbackSection P.toProj
      ((Proj.twist 𝒜 (0 + ((1 : ℕ) : ℤ))).presheaf.map
        (homOfLE (le_top : Proj.basicOpen 𝒜 (MvPolynomial.X i) ≤ ⊤)).op (coordSection i)))
    (secondGenerators := fun i => M.presheaf.map
      (homOfLE (le_top : P.toProj ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X i) ≤ ⊤)).op (P.σ i))
    ?_ ?_ ?_ ?_
  · rw [← Scheme.Hom.preimage_iSup, iSup_basicOpen_X_eq_top, Scheme.Hom.preimage_top]
  · exact fun i => Scheme.Modules.IsFreeGenerator.pullbackSection _
      (isFreeGenerator_coordSection_res i)
  · intro i j W hi hj a b hab
    beta_reduce at hab ⊢
    set r : Γ(X, P.toProj ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X i)) :=
      P.toProj.app (Proj.basicOpen 𝒜 (MvPolynomial.X i))
        (Proj.awayToSection 𝒜 (MvPolynomial.X i) (ProjSpace.ratio R N i j)) with hr
    have hle : P.toProj ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X i) ≤ P.toProj ⁻¹ᵁ ⊤ :=
      P.toProj.preimage_mono le_top
    have hF1 :
        ((Scheme.Modules.pullback P.toProj).obj (Proj.twist 𝒜 (0 + ((1 : ℕ) : ℤ)))).presheaf.map
            (homOfLE hj).op (Scheme.Modules.pullbackSection P.toProj
              ((Proj.twist 𝒜 (0 + ((1 : ℕ) : ℤ))).presheaf.map
                (homOfLE (le_top : Proj.basicOpen 𝒜 (MvPolynomial.X j) ≤ ⊤)).op
                (coordSection j))) =
          X.presheaf.map (homOfLE hi).op r •
            ((Scheme.Modules.pullback P.toProj).obj
                (Proj.twist 𝒜 (0 + ((1 : ℕ) : ℤ)))).presheaf.map (homOfLE hi).op
              (Scheme.Modules.pullbackSection P.toProj
                ((Proj.twist 𝒜 (0 + ((1 : ℕ) : ℤ))).presheaf.map
                  (homOfLE (le_top : Proj.basicOpen 𝒜 (MvPolynomial.X i) ≤ ⊤)).op
                  (coordSection i))) := by
      rw [Scheme.Modules.pullbackSection_map, res_res, ← res_res _ hi hle,
        ← Scheme.Modules.pullbackSection_map P.toProj
          (le_top : Proj.basicOpen 𝒜 (MvPolynomial.X i) ≤ ⊤),
        coordSection_res, Scheme.Modules.pullbackSection_smul, Scheme.Modules.map_smul]
    have hF2 : M.presheaf.map (homOfLE hj).op (M.presheaf.map
          (homOfLE (le_top : P.toProj ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X j) ≤ ⊤)).op (P.σ j)) =
        X.presheaf.map (homOfLE hi).op r • M.presheaf.map (homOfLE hi).op (M.presheaf.map
          (homOfLE (le_top : P.toProj ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X i) ≤ ⊤)).op
            (P.σ i)) := by
      rw [res_res, ← res_res M hi
          (le_top : P.toProj ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X i) ≤ ⊤),
        ← P.app_ratio_smul i j, Scheme.Modules.map_smul]
    rw [hF1, smul_smul] at hab
    have hinj := ((Scheme.Modules.IsFreeGenerator.pullbackSection P.toProj
      (isFreeGenerator_coordSection_res i)).map hi).smul_left_injective hab
    rw [hF2, smul_smul, hinj]
  · intro i V hV
    show Function.Bijective fun g => g • M.presheaf.map (homOfLE hV).op (M.presheaf.map
      (homOfLE (le_top : P.toProj ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X i) ≤ ⊤)).op (P.σ i))
    rw [res_res]
    exact P.frame i V hV

end Twist

/-! ## 3. Vanishing of the higher fibre cohomology at the point -/

section Vanishing

/-- Tensor powers respect isomorphisms. -/
def tensorPowFLTCongr {X : Scheme.{0}} {M M' : X.Modules} (e : M ≅ M') :
    ∀ n : ℕ, M.tensorPowFLT n ≅ M'.tensorPowFLT n
  | 0 => eqToIso ((Scheme.Modules.tensorPow_zeroFLT M).trans
      (Scheme.Modules.tensorPow_zeroFLT M').symm)
  | n + 1 => eqToIso (Scheme.Modules.tensorPow_succFLT M n) ≪≫
      tensorIso (tensorPowFLTCongr e n) e ≪≫ eqToIso (Scheme.Modules.tensorPow_succFLT M' n).symm

/-- An invertible sheaf (in the sense of the projective-presentation results) is quasi-coherent. -/
theorem isQuasicoherent_of_isInvertible {X : Scheme.{0}} {M : X.Modules} (hM : M.IsInvertible) :
    SheafOfModules.IsQuasicoherent M :=
  SheafOfModules.IsInvertible.isQuasicoherent
    ((Bridge.isInvertible_iff_sheafOfModules_isInvertible M).1 hM)

variable {R : Type} [CommRing R] {T : Scheme.{0}} (f : T ⟶ Spec (CommRingCat.of R))

/-- Under the fibre condition at `p`, some power `L ^ (3 (d + 1))` has vanishing fibre cohomology
at `p` in all positive degrees. -/
theorem exists_hFiber_eq_zero [QuasiCompact f] [QuasiSeparated f] (L : T.Modules)
    (hL : L.IsInvertible) (p : PrimeSpectrum R) (hF : FibreCond f L p) :
    ∃ d : ℕ, ∀ n : ℕ, 0 < n → (L.tensorPowFLT (3 * (d + 1))).hFiber f n p = 0 := by
  obtain ⟨⟨N, ⟨P⟩⟩, hfin⟩ := hF
  have hφ : IsFinite P.toProj := hfin 0 N P
  obtain ⟨Φ⟩ := nonempty_pullback_twist_iso P
  have : SheafOfModules.IsFinitePresentation (𝟙_ (bc f (geomField p)).Modules) :=
    inferInstanceAs (SheafOfModules.IsFinitePresentation (SheafOfModules.unit _))
  obtain ⟨b, hb⟩ := @Scheme.Modules.exists_subsingleton_H_tensor_pullback_twist_of_isFinite
    (Fin (N + 1)) (geomField p) _ _ _ _ P.toProj hφ (𝟙_ _) _
  refine ⟨b.toNat, fun n hn => ?_⟩
  have hcov : ∀ x : Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) (geomField p)),
      ∃ g ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) (geomField p) 1,
        x ∈ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) (geomField p)) g :=
    Proj.exists_mem_basicOpen_homogeneousSubmodule (Fin (N + 1)) (geomField p)
  have := isQuasicoherent_of_isInvertible (hL.tensorPowFLT (3 * (b.toNat + 1)))
  refine hFiber_eq_zero_of_subsingleton f _ (geomField p) p (ker_algebraMap_geomField p) n
    (𝟙_ _ ⊗ (Scheme.Modules.pullback P.toProj).obj
      (Proj.twist (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) (geomField p))
        ((b.toNat + 1 : ℕ) : ℤ)))
    (pullbackTensorPowFLTIso (bcFst f (geomField p)) L (3 * (b.toNat + 1)) ≪≫
      (tensorPowFLTMulIso (bcMod f (geomField p) L) 3 (b.toNat + 1)).symm ≪≫
      tensorPowFLTCongr Φ.symm (b.toNat + 1) ≪≫
      (pullbackTensorPowFLTIso P.toProj _ (b.toNat + 1)).symm ≪≫
      (Scheme.Modules.pullback P.toProj).mapIso
        ((Bridge.tensorPowIsoTensorPowFLT _ (b.toNat + 1)).symm ≪≫
          (Proj.nonempty_tensorPow_twist_one_iso _ hcov (b.toNat + 1)).some) ≪≫
      (λ_ _).symm) ?_
  exact hb _ ((Int.self_le_toNat b).trans (by exact_mod_cast Nat.le_succ _)) n hn

end Vanishing

/-! ## 4. Openness of the perfect locus and the statement `C1Prop` -/

section Main

variable {R : Type} [CommRing R] {T : Scheme.{0}} (f : T ⟶ Spec (CommRingCat.of R))

/-- For `f` proper, flat and locally of finite presentation, the fibre condition at `p` gives a
power of `L` with constant `h0` on a basic open containing `p`. -/
theorem c1Out_of_fibreCond [IsProper f] [LocallyOfFinitePresentation f] [Flat f] (L : T.Modules)
    (hL : L.IsInvertible) (p : PrimeSpectrum R) (hF : FibreCond f L p) : C1Out f L p := by
  obtain ⟨d, hd⟩ := exists_hFiber_eq_zero f L hL p hF
  have hMinv : SheafOfModules.IsInvertible (L.tensorPowFLT (3 * (d + 1))) :=
    (Bridge.isInvertible_iff_sheafOfModules_isInvertible _).1 (hL.tensorPowFLT _)
  have : SheafOfModules.IsFiniteLocallyFree (L.tensorPowFLT (3 * (d + 1))) :=
    SheafOfModules.IsInvertible.isFiniteLocallyFree _
  have : SheafOfModules.IsFinitePresentation (L.tensorPowFLT (3 * (d + 1))) :=
    SheafOfModules.IsFiniteLocallyFree.isFinitePresentation _
  have : SheafOfModules.IsQuasicoherent (L.tensorPowFLT (3 * (d + 1))) :=
    SheafOfModules.IsInvertible.isQuasicoherent hMinv
  have hflat : (L.tensorPowFLT (3 * (d + 1))).IsFlatOver f :=
    Scheme.Modules.isFlatOver_of_isInvertible f _
  have hopen := Scheme.Modules.isOpen_perfectLocusOfRank f (L.tensorPowFLT (3 * (d + 1))) hflat 0
    ((L.tensorPowFLT (3 * (d + 1))).hFiber f 0 p)
  have hp : p ∈ (L.tensorPowFLT (3 * (d + 1))).perfectLocusOfRank f 0
      ((L.tensorPowFLT (3 * (d + 1))).hFiber f 0 p) :=
    (Scheme.Modules.mem_perfectLocusOfRank _ f 0 _ p).2
      ⟨(Scheme.Modules.mem_perfectLocus _ f 0 p).2 fun q hq => hd q (Nat.pos_of_ne_zero hq), rfl⟩
  obtain ⟨_, ⟨g, rfl⟩, hpg, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hp hopen
  refine ⟨d, g, (PrimeSpectrum.mem_basicOpen g p).1 hpg,
    (L.tensorPowFLT (3 * (d + 1))).hFiber f 0 p, fun q hq => ?_⟩
  have hq' := (Scheme.Modules.mem_perfectLocusOfRank _ f 0 _ q).1
    (hsub ((PrimeSpectrum.mem_basicOpen g q).2 hq))
  rw [← hFiber_zero_eq_h0 f _ q]
  exact hq'.2

/-- `C1`: on the restriction of the universal family to an affine open whose ring of sections is a
domain, the fibre condition at `p` gives a power `L ^ (3 (d + 1))` with constant `h0` on a basic
open containing `p`. -/
theorem c1Prop_holds : C1Prop := by
  intro hB1 U hU _ L hL p hF
  have : IsProper (BU hB1 hU).F.hom := (BU hB1 hU).proper
  have : SmoothOfRelativeDimension 2 (BU hB1 hU).F.hom := (BU hB1 hU).smooth
  have : Smooth (BU hB1 hU).F.hom := SmoothOfRelativeDimension.smooth 2 _
  exact c1Out_of_fibreCond _ L hL p hF

/-- The moduli statement with `ZProp` and `C1Prop` discharged: the remaining interface hypotheses
are `D1Prop`, `D2Prop`, `D3Prop`, `C2Prop`, `C3Prop` and `GProp`. -/
theorem y3FullThreeRepZ30_of_printed_abproj_zc1 (hL : XDV15.BuzzardXDV15Lit)
    (hM3 : MilneProp207 3) (hR : MilneRem84) (hBz : BuzzardLemma22Full5) (hMl : MilneThm125Pts)
    (hB4 : ZeroPreservingIsHomLN) (hD1 : D1Prop) (hD2 : D2Prop) (hD3 : D3Prop)
    (hC2 : C2Prop) (hC3 : C3Prop) (hG : GProp) (hM5 : MilneProp207 5) :
    Y3RouteA.Y3FullThreeRepZ30 :=
  y3FullThreeRepZ30_of_printed_abproj_z hL hM3 hR hBz hMl hB4 hD1 hD2 hD3 c1Prop_holds hC2 hC3
    hG hM5

end Main

end Y3Buzzard.AbProj.C1
