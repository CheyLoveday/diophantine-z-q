import ZInQKernel.Contrib.OneProof.AbelianProjective.G
import ZInQKernel.Contrib.OneProof.AbelianProjective.C1

/-!
# `C2`: a projective presentation over a basic open from constant `h0`

For the restriction `B` of the universal family to an affine open `U` of the moduli scheme, an
invertible sheaf `L` on `T = B.F.left`, and a prime `p` of `R = Γ(X, U)` at which `FibreCond` and
`C1Out` hold (`h0 (L ^ (3 (d + 1))) = r` on the fibres over `D(g)`), some power of `L` has a
projective presentation over a basic open containing `p` (`C2Out`).

Route.
* `R` is noetherian and `R_g = R[1/g]` is a noetherian reduced ring. The base change `X'` of `T` to
  `R_g` is proper and flat over `R_g`, and its `h0` at a prime of `R_g` is `h0` of `T` at the image
  prime (through the fibre cohomology dimensions), so it is constant equal to `r`.
* The geometric fibre condition gives sections of the pullback of `M = L ^ (3 (d + 1))` to the
  fibre of `X'` over the geometric point `k̄` with frames covering (powers of the sections of a
  projective presentation of `L'³`).
* Cohomology and base change for constant `h0` writes these sections as combinations of the
  pullbacks of global sections `m j` of `M` on `X'`. In a combination that is a frame near a point,
  some term is a frame near that point, so the pullbacks of the `m j` have frames covering the
  geometric fibre, and hence the `m j` have frames covering `X'` over a basic open `D(g')` of `R_g`.
* With `g' = a / g ^ n`, the open subscheme of `T` over `D(g a)` maps to `X'` into the part over
  `D(g')`; pulling back the `m j` gives sections of `M` there with frames covering, hence a
  projective presentation.
-/

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits

namespace Y3Buzzard.AbProj

namespace C2Glue

open AlgebraicGeometry.Scheme.Modules (IsFrameOn)
open AlgebraicGeometry.Scheme.TwoAffineOpenCover (specMap)

/-! ## 1. Frames in finite combinations -/

theorem mem_basicOpen_sum {X : Scheme.{0}} {W : X.Opens} {ι : Type} (S : Finset ι)
    (c : ι → Γ(X, W)) {z : X} (hz : z ∈ X.basicOpen (∑ j ∈ S, c j)) :
    ∃ j ∈ S, z ∈ X.basicOpen (c j) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Scheme.basicOpen_zero] at hz
    exact absurd hz (by simp)
  | insert j S hj ih =>
    rw [Finset.sum_insert hj] at hz
    rcases Opens.mem_sup.1 (X.basicOpen_add_le _ _ hz) with h | h
    · exact ⟨j, Finset.mem_insert_self j S, h⟩
    · obtain ⟨k, hk, hk'⟩ := ih h
      exact ⟨k, Finset.mem_insert_of_mem hk, hk'⟩

/-- If a finite combination of global sections of an invertible sheaf is a frame near `z`, one of
the sections is a frame near `z`. -/
theorem exists_isFrameOn_of_isFrameOn_sum {X : Scheme.{0}} {M : X.Modules} (hM : M.IsInvertible)
    {ι : Type} (S : Finset ι) (a : ι → Γ(X, ⊤)) (t : ι → M.presheaf.obj (op ⊤)) {V : X.Opens}
    (hV : IsFrameOn (∑ j ∈ S, a j • t j) V) {z : X} (hz : z ∈ V) :
    ∃ j ∈ S, ∃ W : X.Opens, z ∈ W ∧ IsFrameOn (t j) W := by
  classical
  obtain ⟨U₀, e, hzU₀, he⟩ := hM.exists_isFrameOn z
  have hWU₀ : U₀ ⊓ V ≤ U₀ := inf_le_left
  have hWV : U₀ ⊓ V ≤ V := inf_le_right
  have hb : ∀ j, ∃ b : Γ(X, U₀ ⊓ V), b • M.presheaf.map (homOfLE hWU₀).op e =
      M.presheaf.map (homOfLE (le_top : U₀ ⊓ V ≤ ⊤)).op (t j) := fun j => (he hWU₀ hWU₀).2 _
  choose b hb using hb
  have hsum : M.presheaf.map (homOfLE (le_top : U₀ ⊓ V ≤ ⊤)).op (∑ j ∈ S, a j • t j) =
      (∑ j ∈ S, X.presheaf.map (homOfLE (le_top : U₀ ⊓ V ≤ ⊤)).op (a j) * b j) •
        M.presheaf.map (homOfLE hWU₀).op e := by
    rw [map_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Scheme.Modules.map_smul, ← hb j, smul_smul]
  have hunit := GGlue.isUnit_of_isFrameOn_of_eq_smul M _ e le_top hWU₀
    (GGlue.isFrameOn_mono hV hWV) (GGlue.isFrameOn_mono he hWU₀) hsum
  have hzW : z ∈ X.basicOpen
      (∑ j ∈ S, X.presheaf.map (homOfLE (le_top : U₀ ⊓ V ≤ ⊤)).op (a j) * b j) := by
    rw [Scheme.basicOpen_of_isUnit X hunit]
    exact ⟨hzU₀, hz⟩
  obtain ⟨j, hj, hzj⟩ := mem_basicOpen_sum S _ hzW
  rw [Scheme.basicOpen_mul] at hzj
  have h1 : X.basicOpen (b j) ≤ U₀ ⊓ V := X.basicOpen_le (b j)
  refine ⟨j, hj, X.basicOpen (b j), hzj.2, ?_⟩
  refine (GGlue.isFrameOn_iff_of_eq_smul M (t j) e le_top (h1.trans hWU₀)
    (RingedSpace.isUnit_res_basicOpen X.toRingedSpace (b j)) ?_).2
    (GGlue.isFrameOn_mono he (h1.trans hWU₀))
  rw [← GGlue.mres_mres M (le_top : U₀ ⊓ V ≤ ⊤) h1, ← hb j, Scheme.Modules.map_smul,
    GGlue.mres_mres]
  rfl

/-- Frames of finitely many sections covering a scheme, and sections whose combinations give
them: near every point one of the latter is a frame. -/
theorem exists_frame_of_eq_sum {X : Scheme.{0}} {M : X.Modules} (hM : M.IsInvertible) {k n : ℕ}
    (τ : Fin k → M.presheaf.obj (op ⊤)) (V : Fin k → X.Opens) (hV : iSup V = ⊤)
    (hτ : ∀ i, IsFrameOn (τ i) (V i)) (t : Fin (n + 1) → M.presheaf.obj (op ⊤))
    (a : Fin k → Fin (n + 1) → Γ(X, ⊤)) (h : ∀ i, τ i = ∑ j, a i j • t j) (z : X) :
    ∃ (j : Fin (n + 1)) (W : X.Opens), z ∈ W ∧ ∀ W' ≤ W, Function.Bijective
      fun g : Γ(X, W') => g • M.presheaf.map (homOfLE (le_top : W' ≤ ⊤)).op (t j) := by
  have hz : z ∈ iSup V := by
    rw [hV]
    trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hz
  have hτi := hτ i
  rw [h i] at hτi
  obtain ⟨j, -, W, hzW, hW⟩ := exists_isFrameOn_of_isFrameOn_sum hM Finset.univ (a i) t hτi hi
  exact ⟨j, W, hzW, fun W' hW' => hW le_top hW'⟩

/-! ## 2. Frames on the geometric fibre of a base change -/

section Geom

variable {R : Type} [CommRing R] {T : Scheme.{0}} (f : T ⟶ Spec (CommRingCat.of R))

theorem specMap_comp_specMap (A K : Type) [CommRing A] [Algebra R A] [CommRing K] [Algebra R K]
    [Algebra A K] [IsScalarTower R A K] : specMap A K ≫ specMap R A = specMap R K := by
  change Spec.map (CommRingCat.ofHom (algebraMap A K)) ≫
    Spec.map (CommRingCat.ofHom (algebraMap R A)) = Spec.map (CommRingCat.ofHom (algebraMap R K))
  rw [← Spec.map_comp]
  congr 1
  ext x
  exact (IsScalarTower.algebraMap_apply R A K x).symm

/-- A projective presentation of `L'³` on `bc f K` gives sections of the pullback of
`L ^ (3 (d + 1))` with frames covering `bc f K`. -/
theorem exists_frames_bc (L : T.Modules) (d : ℕ) (K : Type) [Field K] [Algebra R K] {N : ℕ}
    (P : ((bcMod f K L).tensorPowFLT 3).ProjPresentation (bcSnd f K) N) :
    ∃ (τ : Fin (N + 1) → (bcMod f K (L.tensorPowFLT (3 * (d + 1)))).presheaf.obj (op ⊤))
      (V : Fin (N + 1) → (bc f K).Opens), iSup V = ⊤ ∧ ∀ i, IsFrameOn (τ i) (V i) := by
  refine ⟨fun i => (pullbackTensorPowFLTIso (bcFst f K) L (3 * (d + 1))).inv.app ⊤
      ((tensorPowFLTMulIso (bcMod f K L) 3 (d + 1)).hom.app ⊤
        (Scheme.Modules.tensorPowSectionFLT (P.σ i) (d + 1))),
    fun i => P.toProj ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)
      (MvPolynomial.X i), ?_, fun i => ?_⟩
  · rw [← Scheme.Hom.preimage_iSup, iSup_basicOpen_X_eq_top, Scheme.Hom.preimage_top]
  · exact Scheme.Modules.IsFrameOn.map_iso (Scheme.Modules.IsFrameOn.map_iso
      (Scheme.Modules.IsFrameOn.tensorPowSectionFLT (fun W _ hW => P.frame i W hW) (d + 1)) _)
      (pullbackTensorPowFLTIso (bcFst f K) L (3 * (d + 1))).symm

end Geom

/-- Frames covering a scheme pull back to frames covering the source of any morphism, also after
an isomorphism of sheaves of modules. -/
theorem exists_frames_pullback {X Y : Scheme.{0}} (ψ : Y ⟶ X) {M : X.Modules} {N' : Y.Modules}
    (iso : (Scheme.Modules.pullback ψ).obj M ≅ N') {n : ℕ}
    (τ : Fin (n + 1) → M.presheaf.obj (op ⊤)) (V : Fin (n + 1) → X.Opens) (hV : iSup V = ⊤)
    (hτ : ∀ i, IsFrameOn (τ i) (V i)) :
    ∃ (τ' : Fin (n + 1) → N'.presheaf.obj (op ⊤)) (V' : Fin (n + 1) → Y.Opens),
      iSup V' = ⊤ ∧ ∀ i, IsFrameOn (τ' i) (V' i) := by
  refine ⟨fun i => iso.hom.app ⊤ (((Scheme.Modules.pullbackPushforwardAdjunction ψ).unit.app
      M).app ⊤ (τ i)), fun i => ψ ⁻¹ᵁ V i, ?_, fun i => ?_⟩
  · rw [← Scheme.Hom.preimage_iSup, hV, Scheme.Hom.preimage_top]
  · have h4 := Scheme.Modules.bijective_smul_unit_app_of_bijective_smul ψ M (τ i)
      (fun W hW => hτ i le_top hW)
    exact Scheme.Modules.IsFrameOn.map_iso (fun W _ hW => h4 W hW) iso

section Geom2

variable {R : Type} [CommRing R] {T : Scheme.{0}} (f : T ⟶ Spec (CommRingCat.of R))

/-- The geometric fibre condition gives, on the fibre over a field `K` of the base change to an
`R`-algebra `A`, finitely many sections of the pullback of `L ^ (3 (d + 1))` with frames
covering. -/
theorem exists_frames_geom (L : T.Modules) (d : ℕ) (K : Type) [Field K] [Algebra R K]
    (hP : ∃ N : ℕ, Nonempty (((bcMod f K L).tensorPowFLT 3).ProjPresentation (bcSnd f K) N))
    (A : Type) [CommRing A] [Algebra R A] [Algebra A K] [IsScalarTower R A K] :
    ∃ (N : ℕ) (τ : Fin (N + 1) → ((Scheme.Modules.pullback (pullback.fst (bcSnd f A)
        (specMap A K))).obj (bcMod f A (L.tensorPowFLT (3 * (d + 1))))).presheaf.obj (op ⊤))
      (V : Fin (N + 1) → (pullback (bcSnd f A) (specMap A K)).Opens),
      iSup V = ⊤ ∧ ∀ i, IsFrameOn (τ i) (V i) := by
  obtain ⟨N, ⟨P⟩⟩ := hP
  obtain ⟨τ, V, hV, hτ⟩ := exists_frames_bc f L d K P
  have hcomm : (pullback.fst (bcSnd f A) (specMap A K) ≫ bcFst f A) ≫ f =
      pullback.snd (bcSnd f A) (specMap A K) ≫ specMap R K := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition, Category.assoc,
      specMap_comp_specMap]
  have hψ : pullback.lift _ _ hcomm ≫ bcFst f K =
      pullback.fst (bcSnd f A) (specMap A K) ≫ bcFst f A := pullback.lift_fst _ _ _
  exact ⟨N, exists_frames_pullback (pullback.lift _ _ hcomm)
    ((Scheme.Modules.pullbackComp _ (bcFst f K)).app _ ≪≫
      (Scheme.Modules.pullbackCongr hψ).app _ ≪≫
      ((Scheme.Modules.pullbackComp (pullback.fst (bcSnd f A) (specMap A K))
        (bcFst f A)).app _).symm) τ V hV hτ⟩

end Geom2

/-! ## 3. `h0` of the base change to `R_g` -/

section Main

variable {R : Type} [CommRing R] {T : Scheme.{0}} (f : T ⟶ Spec (CommRingCat.of R))

/-- `h0` of the base change to `R_g` at a prime of `R_g` is `h0` at the image prime. -/
theorem h0_bc_away [IsProper f] (M : T.Modules) (hM : M.IsInvertible) (g : R)
    (𝔭 : PrimeSpectrum (Localization.Away g)) :
    h0 (bcSnd f (Localization.Away g)) (bcMod f (Localization.Away g) M) 𝔭 =
      h0 f M ((specMap R (Localization.Away g)).base 𝔭) := by
  have := C1.isQuasicoherent_of_isInvertible hM
  have := C1.isQuasicoherent_of_isInvertible (hM.pullback (bcFst f (Localization.Away g)))
  calc h0 (bcSnd f (Localization.Away g)) (bcMod f (Localization.Away g) M) 𝔭
      = (bcMod f (Localization.Away g) M).hFiber (bcSnd f (Localization.Away g)) 0 𝔭 :=
        (C1.hFiber_zero_eq_h0 _ _ 𝔭).symm
    _ = M.hFiber f 0 ((specMap R (Localization.Away g)).base 𝔭) :=
        Scheme.Modules.hFiber_pullback_of_isPullback f M (specMap R (Localization.Away g))
          (bcFst f (Localization.Away g)) (bcSnd f (Localization.Away g))
          (IsPullback.of_hasPullback f (specMap R (Localization.Away g))) 0 𝔭
    _ = h0 f M ((specMap R (Localization.Away g)).base 𝔭) := C1.hFiber_zero_eq_h0 _ _ _

/-- The image of a prime of `R_g` does not contain `g`. -/
theorem not_mem_specMap_away (g : R) (𝔭 : PrimeSpectrum (Localization.Away g)) :
    g ∉ ((specMap R (Localization.Away g)).base 𝔭).asIdeal := by
  intro h
  have h' : algebraMap R (Localization.Away g) g ∈ 𝔭.asIdeal := h
  exact 𝔭.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h'
    (IsLocalization.Away.algebraMap_isUnit g))

/-! ## 4. The presentation -/

/-- With `h0` of the base change to `R_g` constant, the fibre condition at `p` gives a projective
presentation of `L ^ (3 (d + 1))` over a basic open containing `p`. -/
theorem c2Out_of_h0 [IsNoetherianRing R] [IsDomain R] [IsProper f] [Flat f] (L : T.Modules)
    (hL : L.IsInvertible) (p : PrimeSpectrum R) (hF : FibreCond f L p) (d : ℕ) (g : R)
    (hgp : g ∉ p.asIdeal) (r : ℕ)
    (hconst : ∀ 𝔭 : PrimeSpectrum (Localization.Away g),
      h0 (bcSnd f (Localization.Away g))
        (bcMod f (Localization.Away g) (L.tensorPowFLT (3 * (d + 1)))) 𝔭 = r) :
    C2Out f L p := by
  classical
  have hM' : (bcMod f (Localization.Away g) (L.tensorPowFLT (3 * (d + 1)))).IsInvertible :=
    (hL.tensorPowFLT _).pullback _
  -- the field of the geometric point as an algebra over `R_g`
  have hkerk : RingHom.ker (algebraMap R (geomField p)) = p.asIdeal :=
    C1.ker_algebraMap_geomField p
  have hgk : IsUnit (algebraMap R (geomField p) g) :=
    isUnit_iff_ne_zero.2 fun h => hgp (hkerk ▸ RingHom.mem_ker.2 h)
  let _ : Algebra (Localization.Away g) (geomField p) :=
    (IsLocalization.Away.lift g hgk).toAlgebra
  have : IsScalarTower R (Localization.Away g) (geomField p) :=
    IsScalarTower.of_algebraMap_eq fun x => (IsLocalization.Away.lift_eq g hgk x).symm
  -- sections on the geometric fibre with frames covering, and the lift
  obtain ⟨N, τ, V, hV, hτ⟩ := exists_frames_geom f L d (geomField p) hF.1 (Localization.Away g)
  obtain ⟨N₁, m, c, hmc⟩ :=
    Scheme.Modules.exists_eq_sum_smul_pullbackSection_of_isReduced_of_finrank_eq
      (bcSnd f (Localization.Away g)) _ hM'.exists_trivialization r hconst (geomField p) τ
  -- frames of the `m j` over a basic open of `R_g`
  obtain ⟨g', hg', hspread⟩ :=
    Scheme.Modules.exists_basicOpen_forall_exists_frame_of_frame_pullback
      (bcSnd f (Localization.Away g)) _ hM' m (geomField p)
      ⟨RingHom.ker (algebraMap (Localization.Away g) (geomField p)), RingHom.ker_isPrime _⟩ rfl
      (exists_frame_of_eq_sum (hM'.pullback _) τ V hV hτ
        (fun j => ((Scheme.Modules.pullbackPushforwardAdjunction
          (pullback.fst (bcSnd f (Localization.Away g))
            (specMap (Localization.Away g) (geomField p)))).unit.app _).app ⊤ (m j))
        (fun i j => (pullback.snd (bcSnd f (Localization.Away g))
          (specMap (Localization.Away g) (geomField p))).appTop
            ((Scheme.ΓSpecIso (CommRingCat.of (geomField p))).inv (c i j))) hmc)
  -- write `g' = a / g ^ n`
  obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, ha⟩ := IsLocalization.mk'_surjective (Submonoid.powers g) g'
  dsimp only at ha
  have hap : a ∉ p.asIdeal := by
    intro hap
    apply hg'
    rw [← ha, IsLocalization.mk'_mem_iff]
    show algebraMap R (Localization.Away g) a ∈
      RingHom.ker (algebraMap (Localization.Away g) (geomField p))
    rw [RingHom.mem_ker, ← IsScalarTower.algebraMap_apply, ← RingHom.mem_ker, hkerk]
    exact hap
  have hg''p : g * a ∉ p.asIdeal := fun h => (p.isPrime.mem_or_mem h).elim hgp hap
  -- the open subscheme over `D(g a)` maps to the base change
  have hrange : Set.range (fV f (PrimeSpectrum.basicOpen (g * a))).base ⊆
      Set.range (specMap R (Localization.Away g)).base := by
    rintro _ ⟨y, rfl⟩
    change _ ∈ Set.range (PrimeSpectrum.comap (algebraMap R (Localization.Away g)))
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away g) g]
    exact PrimeSpectrum.basicOpen_mul_le_left g a y.2
  have hlam := IsOpenImmersion.lift_fac (specMap R (Localization.Away g))
    (fV f (PrimeSpectrum.basicOpen (g * a))) hrange
  have hj1 := pullback.lift_fst (f ⁻¹ᵁ PrimeSpectrum.basicOpen (g * a)).ι
    (IsOpenImmersion.lift (specMap R (Localization.Away g))
      (fV f (PrimeSpectrum.basicOpen (g * a))) hrange) hlam.symm
  have hj2 := pullback.lift_snd (f ⁻¹ᵁ PrimeSpectrum.basicOpen (g * a)).ι
    (IsOpenImmersion.lift (specMap R (Localization.Away g))
      (fV f (PrimeSpectrum.basicOpen (g * a))) hrange) hlam.symm
  set j := pullback.lift (f ⁻¹ᵁ PrimeSpectrum.basicOpen (g * a)).ι
    (IsOpenImmersion.lift (specMap R (Localization.Away g))
      (fV f (PrimeSpectrum.basicOpen (g * a))) hrange) hlam.symm with hj
  let isoR : (Scheme.Modules.pullback j).obj
      (bcMod f (Localization.Away g) (L.tensorPowFLT (3 * (d + 1)))) ≅
      resMod f (PrimeSpectrum.basicOpen (g * a)) (L.tensorPowFLT (3 * (d + 1))) :=
    (Scheme.Modules.pullbackComp j (bcFst f (Localization.Away g))).app _ ≪≫
      (Scheme.Modules.pullbackCongr hj1).app _
  let σ : Fin (N₁ + 1) → (resMod f (PrimeSpectrum.basicOpen (g * a))
      (L.tensorPowFLT (3 * (d + 1)))).presheaf.obj (op ⊤) := fun i =>
    isoR.hom.app ⊤ (((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app _).app ⊤ (m i))
  -- near every point one of the pulled back sections is a frame
  have hloc : ∀ y : TV f (PrimeSpectrum.basicOpen (g * a)),
      ∃ (i : Fin (N₁ + 1)) (W : (TV f (PrimeSpectrum.basicOpen (g * a))).Opens), y ∈ W ∧
        IsFrameOn (σ i) W := by
    intro y
    have hmem : (bcSnd f (Localization.Away g)) (j y) ∈ PrimeSpectrum.basicOpen g' := by
      have h1 : (bcSnd f (Localization.Away g)) (j y) =
          (IsOpenImmersion.lift (specMap R (Localization.Away g))
            (fV f (PrimeSpectrum.basicOpen (g * a))) hrange) y := by
        rw [← Scheme.Hom.comp_apply, hj2]
      rw [h1]
      refine (PrimeSpectrum.mem_basicOpen _ _).2 fun h => ?_
      rw [← ha, IsLocalization.mk'_mem_iff] at h
      have h2 : a ∈ ((specMap R (Localization.Away g))
          ((IsOpenImmersion.lift (specMap R (Localization.Away g))
            (fV f (PrimeSpectrum.basicOpen (g * a))) hrange) y)).asIdeal := h
      rw [← Scheme.Hom.comp_apply, hlam] at h2
      have hy : g * a ∉ ((fV f (PrimeSpectrum.basicOpen (g * a))) y).asIdeal := y.2
      exact hy (Ideal.mul_mem_left _ g h2)
    obtain ⟨i, U', hxU', hU'⟩ := hspread _ hmem
    have h4 := Scheme.Modules.bijective_smul_unit_app_of_bijective_smul j _ (m i) hU'
    exact ⟨i, j ⁻¹ᵁ U', hxU', Scheme.Modules.IsFrameOn.map_iso (fun W _ hW => h4 W hW) isoR⟩
  -- maximal frame loci and the presentation
  let Uo : Fin (N₁ + 1) → (TV f (PrimeSpectrum.basicOpen (g * a))).Opens := fun i =>
    sSup {W | IsFrameOn (σ i) W}
  have hUo : ∀ i, IsFrameOn (σ i) (Uo i) := fun i =>
    GGlue.isFrameOn_of_local (σ i) le_top fun x hx => by
      obtain ⟨W, hW, hxW⟩ := Opens.mem_sSup.1 hx
      exact ⟨W, hxW, hW⟩
  have hcov : iSup Uo = ⊤ := eq_top_iff.2 fun y _ => by
    obtain ⟨i, W, hyW, hW⟩ := hloc y
    exact Opens.mem_iSup.2 ⟨i, Opens.mem_sSup.2 ⟨W, hW, hyW⟩⟩
  obtain ⟨𝔓, -, -⟩ := Scheme.Modules.exists_projPresentation_of_iSup_eq_top
    (fV f (PrimeSpectrum.basicOpen (g * a))) _ N₁ σ Uo hcov (fun i V hV => hUo i le_top hV)
  exact ⟨d, g * a, hg''p, N₁, ⟨𝔓⟩⟩

/-- For `f` proper and flat over a noetherian domain, `FibreCond` and `C1Out` at `p` give
`C2Out` at `p`. -/
theorem c2Out_of_fibreCond [IsNoetherianRing R] [IsDomain R] [IsProper f] [Flat f]
    (L : T.Modules) (hL : L.IsInvertible) (p : PrimeSpectrum R) (hF : FibreCond f L p)
    (hC1 : C1Out f L p) : C2Out f L p := by
  obtain ⟨d, g, hgp, r, hr⟩ := hC1
  exact c2Out_of_h0 f L hL p hF d g hgp r fun 𝔭 => by
    rw [h0_bc_away f _ (hL.tensorPowFLT _)]
    exact hr _ (not_mem_specMap_away g 𝔭)

end Main

end C2Glue

/-- `C2`: on the restriction of the universal family to an affine open whose ring of sections is
a domain, the fibre condition and constant `h0` of a power near `p` give a projective presentation
of a power of `L` over a basic open containing `p`. -/
theorem c2Prop_holds : C2Prop := by
  intro hB1 U hU hdom L hL p hF hC1
  have : IsProper (BU hB1 hU).F.hom := (BU hB1 hU).proper
  have : SmoothOfRelativeDimension 2 (BU hB1 hU).F.hom := (BU hB1 hU).smooth
  have : Smooth (BU hB1 hU).F.hom := SmoothOfRelativeDimension.smooth 2 _
  have := SmoothNormal.smooth_leafD hB1
  have : IsLocallyNoetherian Z30Base :=
    inferInstanceAs (IsLocallyNoetherian (Spec (CommRingCat.of Y3RouteA.Z30)))
  have : IsLocallyNoetherian (X1 hB1) := LocallyOfFiniteType.isLocallyNoetherian (leafD hB1).X.hom
  have : IsNoetherianRing Γ(X1 hB1, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  exact C2Glue.c2Out_of_fibreCond _ L hL p hF hC1

end Y3Buzzard.AbProj
