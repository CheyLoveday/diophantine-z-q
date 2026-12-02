import ZInQKernel.Contrib.OneProof.AbelianProjective.Interfaces
import ZInQKernel.Contrib.OneProof.AbelianProjective.Bridge
import ZInQKernel.Contrib.OneProof.AbelianProjective.Utils

/-!
# Local affine frame covers glue to a global one (`GProp`)

Let `f : T ⟶ Spec R` be proper and `L` an invertible sheaf on `T` such that every prime of `R` has
a basic open neighbourhood `D(g)` over which some power of `L` has finitely many sections whose
frame loci are affine and cover `T_g = f⁻¹ D(g)`. Then some power of `L` has finitely many global
sections whose frame loci are affine and cover `T`.

* By compactness finitely many `D(g_k)` cover `Spec R`.
* `T_k = f⁻¹ D(g_k)` is the basic open of a global function `h_k` on `T`. As `T` is quasi-compact
  and quasi-separated, for every section `σ` of a power `M` of `L` over `T_k` some `h_k ^ a • σ` is
  the restriction of a global section `σ'` (`exists_extend`). The global section `h_k • σ'` has the
  same frame locus as `σ`: on `T_k` the two differ by a unit, and `h_k • σ'` is a frame nowhere
  outside `T_k` (`le_basicOpen_of_isFrameOn_smul`).
* For an invertible sheaf, `σ ^ m` and `σ` have the same frame loci (`isFrameOn_of_isFrameOn_pow`),
  so all sections can be moved to the common power `L ^ e`, `e = ∏ (n_k + 1)`.
-/

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace Y3Buzzard.AbProj

namespace GGlue

open AlgebraicGeometry.Scheme.Modules (IsFrameOn)

universe u

variable {X : Scheme.{u}}

/-! ## 1. Restrictions -/

theorem mres_mres (M : X.Modules) {U V W : X.Opens} (h₁ : V ≤ U) (h₂ : W ≤ V)
    (s : M.presheaf.obj (op U)) :
    M.presheaf.map (homOfLE h₂).op (M.presheaf.map (homOfLE h₁).op s) =
      M.presheaf.map (homOfLE (h₂.trans h₁)).op s := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

theorem ores_ores {U V W : X.Opens} (h₁ : V ≤ U) (h₂ : W ≤ V) (s : Γ(X, U)) :
    X.presheaf.map (homOfLE h₂).op (X.presheaf.map (homOfLE h₁).op s) =
      X.presheaf.map (homOfLE (h₂.trans h₁)).op s := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

theorem basicOpen_res_top (h : Γ(X, ⊤)) (V : X.Opens) :
    X.basicOpen (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op h) = V ⊓ X.basicOpen h :=
  Scheme.basicOpen_res X h (homOfLE (le_top : V ≤ ⊤)).op

theorem res_top_res (h : Γ(X, ⊤)) {V W : X.Opens} (hWV : W ≤ V) :
    X.presheaf.map (homOfLE hWV).op (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op h) =
      X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op h :=
  ores_ores _ hWV h

theorem bijective_iso_hom {A B : Ab} (e : A ≅ B) :
    Function.Bijective (ConcreteCategory.hom e.hom) :=
  ConcreteCategory.bijective_of_isIso e.hom

theorem bijective_iso_inv_ring {A B : CommRingCat} (e : A ≅ B) :
    Function.Bijective (ConcreteCategory.hom e.inv) :=
  ConcreteCategory.bijective_of_isIso e.inv

theorem bijective_mul_right_of_isUnit {R : Type*} [CommRing R] {u : R} (hu : IsUnit u) :
    Function.Bijective fun g : R => g * u :=
  (Units.mulRight hu.unit).bijective

/-! ## 2. Frames -/

theorem isFrameOn_mono {M : X.Modules} {U V W : X.Opens} {s : M.presheaf.obj (op U)}
    (hs : IsFrameOn s V) (hWV : W ≤ V) : IsFrameOn s W :=
  fun _ hW'U hW'W => hs hW'U (hW'W.trans hWV)

/-- A section is a frame on `V ⊆ U` exactly when its restriction to `V` is. -/
theorem isFrameOn_res_iff {M : X.Modules} {U V : X.Opens} (s : M.presheaf.obj (op U))
    (hVU : V ≤ U) : IsFrameOn (M.presheaf.map (homOfLE hVU).op s) V ↔ IsFrameOn s V := by
  constructor
  · intro h W _ hWV
    have := h hWV hWV
    rwa [mres_mres] at this
  · intro h W hWV _
    rw [mres_mres]
    exact h (hWV.trans hVU) hWV

/-- Being a frame is local. -/
theorem isFrameOn_of_local {M : X.Modules} {U V : X.Opens} (s : M.presheaf.obj (op U))
    (hVU : V ≤ U) (h : ∀ x ∈ V, ∃ W : X.Opens, x ∈ W ∧ IsFrameOn s W) : IsFrameOn s V := by
  rw [← isFrameOn_res_iff s hVU, Bridge.isFrameOn_self_iff_isFreeGenerator]
  refine Scheme.Modules.isFreeGenerator_of_mem _
    (coveringSieve := ⟨fun W _ => IsFrameOn s W, fun hW g => isFrameOn_mono hW (leOfHom g)⟩)
    ?_ ?_
  · rw [Opens.mem_grothendieckTopology]
    intro x hx
    obtain ⟨W, hxW, hW⟩ := h x hx
    exact ⟨W ⊓ V, homOfLE inf_le_right, isFrameOn_mono hW inf_le_left, ⟨hxW, hx⟩⟩
  · intro W i hW
    have hi : i = homOfLE (leOfHom i) := rfl
    rw [hi, mres_mres, ← Bridge.isFrameOn_self_iff_isFreeGenerator, isFrameOn_res_iff]
    exact hW

theorem bij_congr_open (M : X.Modules) {U : X.Opens} (s : M.presheaf.obj (op U))
    {W₁ W₂ : X.Opens} (e : W₁ = W₂) (h₁ : W₁ ≤ U) (h₂ : W₂ ≤ U) :
    (Function.Bijective fun g : Γ(X, W₁) => g • M.presheaf.map (homOfLE h₁).op s) ↔
      (Function.Bijective fun g : Γ(X, W₂) => g • M.presheaf.map (homOfLE h₂).op s) := by
  subst e
  rfl

/-- Sections differing by a unit on `V` are frames on `V` together. -/
theorem isFrameOn_iff_of_eq_smul (M : X.Modules) {U₁ U₂ V : X.Opens}
    (s₁ : M.presheaf.obj (op U₁)) (s₂ : M.presheaf.obj (op U₂)) (h₁ : V ≤ U₁) (h₂ : V ≤ U₂)
    {u : Γ(X, V)} (hu : IsUnit u)
    (hs : M.presheaf.map (homOfLE h₁).op s₁ = u • M.presheaf.map (homOfLE h₂).op s₂) :
    IsFrameOn s₁ V ↔ IsFrameOn s₂ V := by
  have key : ∀ (W : X.Opens) (hWV : W ≤ V),
      (Function.Bijective fun g : Γ(X, W) => g • M.presheaf.map (homOfLE (hWV.trans h₁)).op s₁) ↔
        (Function.Bijective fun g : Γ(X, W) =>
          g • M.presheaf.map (homOfLE (hWV.trans h₂)).op s₂) := by
    intro W hWV
    have e1 : (fun g : Γ(X, W) => g • M.presheaf.map (homOfLE (hWV.trans h₁)).op s₁) =
        (fun g : Γ(X, W) => g • M.presheaf.map (homOfLE (hWV.trans h₂)).op s₂) ∘
          (fun g => g * X.presheaf.map (homOfLE hWV).op u) := by
      funext g
      simp only [Function.comp_apply]
      rw [← mres_mres M h₁ hWV, hs, Scheme.Modules.map_smul, mres_mres, mul_smul]
    rw [e1]
    exact Function.Bijective.of_comp_iff _ (bijective_mul_right_of_isUnit (hu.map _))
  constructor
  · intro h W _ hWV
    exact (key W hWV).1 (h (hWV.trans h₁) hWV)
  · intro h W _ hWV
    exact (key W hWV).2 (h (hWV.trans h₂) hWV)

/-- The ratio of two frames is a unit. -/
theorem isUnit_of_isFrameOn_of_eq_smul (M : X.Modules) {U₁ U₂ W : X.Opens}
    (s₁ : M.presheaf.obj (op U₁)) (s₂ : M.presheaf.obj (op U₂)) (h₁ : W ≤ U₁) (h₂ : W ≤ U₂)
    (hs₁ : IsFrameOn s₁ W) (hs₂ : IsFrameOn s₂ W) {u : Γ(X, W)}
    (hs : M.presheaf.map (homOfLE h₁).op s₁ = u • M.presheaf.map (homOfLE h₂).op s₂) :
    IsUnit u := by
  obtain ⟨d, hd⟩ := (hs₁ h₁ le_rfl).2 (M.presheaf.map (homOfLE h₂).op s₂)
  have hd' : d • M.presheaf.map (homOfLE h₁).op s₁ = M.presheaf.map (homOfLE h₂).op s₂ := hd
  have hdu : d * u = 1 := by
    apply (hs₂ h₂ le_rfl).1
    show (d * u) • M.presheaf.map (homOfLE h₂).op s₂ =
      (1 : Γ(X, W)) • M.presheaf.map (homOfLE h₂).op s₂
    rw [mul_smul, ← hs, hd', one_smul]
  exact isUnit_iff_exists_inv'.2 ⟨d, hdu⟩

/-- A global section of the form `h • σ` is a frame only inside the basic open of `h`. -/
theorem le_basicOpen_of_isFrameOn_smul (M : X.Modules) (h : Γ(X, ⊤))
    (σ : M.presheaf.obj (op ⊤)) {W : X.Opens} (hW : IsFrameOn (h • σ) W) :
    W ≤ X.basicOpen h := by
  have hb := hW (le_top : W ≤ ⊤) le_rfl
  obtain ⟨c, hc⟩ := hb.2 (M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op σ)
  have hc' : c • M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (h • σ) =
      M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op σ := hc
  have hunit : X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op h * c = 1 := by
    apply hb.1
    show (X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op h * c) • _ = (1 : Γ(X, W)) • _
    rw [mul_smul, hc', one_smul, Scheme.Modules.map_smul]
  have := Scheme.basicOpen_of_isUnit X (isUnit_iff_exists_inv.2 ⟨c, hunit⟩)
  rw [basicOpen_res_top] at this
  exact inf_eq_left.1 this

/-- Frames are transported along isomorphisms of sheaves of modules. -/
theorem isFrameOn_iso_iff {M M' : X.Modules} (e : M ≅ M') {U : X.Opens}
    (s : M.presheaf.obj (op U)) (V : X.Opens) :
    IsFrameOn (e.hom.app U s) V ↔ IsFrameOn s V := by
  refine ⟨fun h => ?_, fun h => Scheme.Modules.IsFrameOn.map_iso h e⟩
  have := Scheme.Modules.IsFrameOn.map_iso h e.symm
  rwa [Iso.symm_hom, ← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
    Iso.hom_inv_id, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at this

/-- Frames of a restriction to an open subscheme are frames over the image. -/
theorem isFrameOn_restrict_iff (M : X.Modules) (D : X.Opens) {W₀ : (D : Scheme).Opens}
    (s' : (M.restrict D.ι).presheaf.obj (op W₀)) (V : (D : Scheme).Opens) :
    IsFrameOn s' V ↔
      IsFrameOn ((Scheme.Modules.restrictAppIso D.ι M W₀).hom s') (D.ι.opensFunctor.obj V) := by
  have key : ∀ (W : (D : Scheme).Opens) (hW : W ≤ W₀),
      (Function.Bijective fun g : Γ((D : Scheme), W) =>
        g • (M.restrict D.ι).presheaf.map (homOfLE hW).op s') ↔
      (Function.Bijective fun g : Γ(X, D.ι.opensFunctor.obj W) =>
        g • M.presheaf.map (homOfLE ((D.ι.image_le_image_iff W W₀).2 hW)).op
          ((Scheme.Modules.restrictAppIso D.ι M W₀).hom s')) := by
    intro W hW
    have e1 : (ConcreteCategory.hom (Scheme.Modules.restrictAppIso D.ι M W).hom) ∘
        (fun g : Γ((D : Scheme), W) => g • (M.restrict D.ι).presheaf.map (homOfLE hW).op s') =
        (fun g : Γ(X, D.ι.opensFunctor.obj W) =>
          g • M.presheaf.map (homOfLE ((D.ι.image_le_image_iff W W₀).2 hW)).op
            ((Scheme.Modules.restrictAppIso D.ι M W₀).hom s')) ∘
          (ConcreteCategory.hom (D.ι.appIso W).inv) := by
      funext g
      simp only [Function.comp_apply, Scheme.Modules.smul_restrictAppIso_hom_apply,
        Scheme.Modules.map_restrictAppIso_hom_apply]
    rw [← Function.Bijective.of_comp_iff' (bijective_iso_hom _), e1]
    exact Function.Bijective.of_comp_iff _ (bijective_iso_inv_ring _)
  constructor
  · intro hs W' hW'U hW'V
    have hD' : D.ι.opensFunctor.obj ((Opens.map D.ι.base).obj W') = W' := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
      exact inf_eq_right.2 (hW'U.trans (Scheme.Opens.ι_image_le D W₀))
    have hW0 : (Opens.map D.ι.base).obj W' ≤ W₀ := by
      rw [← D.ι.image_le_image_iff, hD']
      exact hW'U
    have hWV : (Opens.map D.ι.base).obj W' ≤ V := by
      rw [← D.ι.image_le_image_iff, hD']
      exact hW'V
    exact (bij_congr_open M _ hD' _ _).1 ((key _ hW0).1 (hs hW0 hWV))
  · intro hs W hW hWV
    exact (key W hW).2 (hs ((D.ι.image_le_image_iff W W₀).2 hW)
      ((D.ι.image_le_image_iff W V).2 hWV))

/-- For an invertible sheaf, if `σ ^ m` (`m ≠ 0`) is a frame on `V` then so is `σ`. -/
theorem isFrameOn_of_isFrameOn_pow {M : X.Modules} (hM : M.IsInvertible) {U V : X.Opens}
    (σ : M.presheaf.obj (op U)) (hVU : V ≤ U) {m : ℕ} (hm : m ≠ 0)
    (h : IsFrameOn (Scheme.Modules.tensorPowSectionFLT σ m) V) : IsFrameOn σ V := by
  refine isFrameOn_of_local σ hVU fun x hx => ?_
  obtain ⟨U₀, s, hxU₀, hs⟩ := hM.exists_isFrameOn x
  have hWU : U₀ ⊓ V ≤ U := inf_le_right.trans hVU
  have hWU₀ : U₀ ⊓ V ≤ U₀ := inf_le_left
  obtain ⟨c, hc⟩ := (hs hWU₀ hWU₀).2 (M.presheaf.map (homOfLE hWU).op σ)
  have hc' : M.presheaf.map (homOfLE hWU).op σ = c • M.presheaf.map (homOfLE hWU₀).op s :=
    hc.symm
  have hpow : (M.tensorPowFLT m).presheaf.map (homOfLE hWU).op
      (Scheme.Modules.tensorPowSectionFLT σ m) =
      c ^ m • (M.tensorPowFLT m).presheaf.map (homOfLE hWU₀).op
        (Scheme.Modules.tensorPowSectionFLT s m) := by
    rw [Scheme.Modules.map_tensorPowSection, hc', Scheme.Modules.tensorPowSection_smul,
      Scheme.Modules.map_tensorPowSection]
  have hcu : IsUnit (c ^ m) :=
    isUnit_of_isFrameOn_of_eq_smul _ _ _ hWU hWU₀ (isFrameOn_mono h inf_le_right)
      (isFrameOn_mono (hs.tensorPowSectionFLT m) inf_le_left) hpow
  refine ⟨U₀ ⊓ V, ⟨hxU₀, hx⟩, ?_⟩
  exact (isFrameOn_iff_of_eq_smul M σ s hWU hWU₀ ((isUnit_pow_iff hm).1 hcu) hc').2
    (isFrameOn_mono hs hWU₀)

/-! ## 3. Extension of sections from a basic open -/

theorem exists_finite_affine_frames [CompactSpace X] (M : X.Modules)
    (hfr : ∀ x : X, ∃ (U : X.Opens) (s : M.presheaf.obj (op U)), x ∈ U ∧ IsFrameOn s U) :
    ∃ (ι : Type u) (_ : Fintype ι) (U : ι → X.Opens) (s : ∀ i, M.presheaf.obj (op (U i))),
      (∀ i, IsAffineOpen (U i)) ∧ (∀ i, IsFrameOn (s i) (U i)) ∧ ∀ y : X, ∃ i, y ∈ U i := by
  classical
  have hloc : ∀ x : X, ∃ (U : X.Opens) (s : M.presheaf.obj (op U)), x ∈ U ∧ IsAffineOpen U ∧
      IsFrameOn s U := by
    intro x
    obtain ⟨U, s, hxU, hs⟩ := hfr x
    obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset hxU
    exact ⟨V, _, hxV, hV, (isFrameOn_res_iff s (hVU : V ≤ U)).2 (isFrameOn_mono hs hVU)⟩
  choose U s hxU hUa hs using hloc
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover (fun x => (U x : Set X))
    (fun x => (U x).isOpen) (fun x _ => Set.mem_iUnion.2 ⟨x, hxU x⟩)
  refine ⟨S, inferInstance, fun i => U i.1, fun i => s i.1, fun i => hUa i.1, fun i => hs i.1,
    fun y => ?_⟩
  obtain ⟨x, hx, hy⟩ := Set.mem_iUnion₂.1 (hS (Set.mem_univ y))
  exact ⟨⟨x, hx⟩, hy⟩

theorem exists_local_coeff (M : X.Modules) {U : X.Opens} (hU : IsAffineOpen U)
    {s : M.presheaf.obj (op U)} (hs : IsFrameOn s U) (r : Γ(X, U))
    (t : M.presheaf.obj (op (X.basicOpen r))) :
    ∃ (a : ℕ) (b : Γ(X, U)),
      M.presheaf.map (homOfLE (X.basicOpen_le r)).op (b • s) =
        X.presheaf.map (homOfLE (X.basicOpen_le r)).op r ^ a • t := by
  obtain ⟨c, hc⟩ := (hs (X.basicOpen_le r) (X.basicOpen_le r)).2 t
  have := hU.isLocalization_basicOpen r
  obtain ⟨⟨b, m⟩, hbm⟩ := IsLocalization.surj (Submonoid.powers r) c
  obtain ⟨a, ha⟩ := m.2
  have ha' : r ^ a = (m : Γ(X, U)) := ha
  refine ⟨a, b, ?_⟩
  have hbm' : c * X.presheaf.map (homOfLE (X.basicOpen_le r)).op (r ^ a) =
      X.presheaf.map (homOfLE (X.basicOpen_le r)).op b := by
    rw [ha']
    exact hbm
  rw [map_pow] at hbm'
  rw [Scheme.Modules.map_smul, ← hbm', ← hc, smul_smul, mul_comm c]

theorem exists_pow_smul_eq_zero (M : X.Modules) {V : X.Opens} (hVc : IsCompact (V : Set X))
    (hVq : IsQuasiSeparated (V : Set X)) {s : M.presheaf.obj (op V)} (hs : IsFrameOn s V)
    (r : Γ(X, V)) (δ : M.presheaf.obj (op V))
    (hδ : M.presheaf.map (homOfLE (X.basicOpen_le r)).op δ = 0) :
    ∃ e : ℕ, r ^ e • δ = 0 := by
  obtain ⟨d, rfl⟩ := (hs le_rfl le_rfl).2 δ
  rw [Scheme.Modules.map_smul, mres_mres] at hδ
  have hd : X.presheaf.map (homOfLE (X.basicOpen_le r)).op d = 0 := by
    apply (hs (X.basicOpen_le r) (X.basicOpen_le r)).1
    simp only [zero_smul]
    exact hδ
  have := isLocalization_basicOpen_of_qcqs hVc hVq r
  obtain ⟨⟨m, ⟨e, he⟩⟩, hm⟩ :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers r) Γ(X, X.basicOpen r) d).1 hd
  refine ⟨e, ?_⟩
  have he' : r ^ e = m := he
  rw [smul_smul, he', hm, zero_smul]

theorem exists_glue (M : X.Modules) {ι : Type u} (U : ι → X.Opens) (hU : ∀ y : X, ∃ i, y ∈ U i)
    (f : ∀ i, M.presheaf.obj (op (U i)))
    (hf : ∀ i j, M.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (f i) =
      M.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (f j)) :
    ∃ σ : M.presheaf.obj (op ⊤), ∀ i, M.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op σ = f i := by
  let F : TopCat.Sheaf Ab _ := ⟨M.presheaf, M.isSheaf⟩
  have htop : (⊤ : X.Opens) ≤ iSup U := fun y _ => by
    obtain ⟨i, hi⟩ := hU y
    exact Opens.mem_iSup.2 ⟨i, hi⟩
  obtain ⟨σ, hσ, -⟩ := F.existsUnique_gluing' U ⊤ (fun i => homOfLE le_top) htop f hf
  exact ⟨σ, hσ⟩

theorem eq_of_res_eq (M : X.Modules) {ι : Type u} (W : ι → X.Opens) {D : X.Opens}
    (hW : ∀ i, W i ≤ D) (hD : ∀ y ∈ D, ∃ i, y ∈ W i) (s₁ s₂ : M.presheaf.obj (op D))
    (h : ∀ i, M.presheaf.map (homOfLE (hW i)).op s₁ = M.presheaf.map (homOfLE (hW i)).op s₂) :
    s₁ = s₂ := by
  let F : TopCat.Sheaf Ab _ := ⟨M.presheaf, M.isSheaf⟩
  refine F.eq_of_locally_eq' W D (fun i => homOfLE (hW i)) (fun y hy => ?_) s₁ s₂ h
  obtain ⟨i, hi⟩ := hD y hy
  exact Opens.mem_iSup.2 ⟨i, hi⟩

/-- On a quasi-compact quasi-separated scheme, for a sheaf with local frames everywhere, a power
of `h` times a section over the basic open of `h` extends to a global section. -/
theorem exists_extend [CompactSpace X] [QuasiSeparatedSpace X] (M : X.Modules)
    (hfr : ∀ x : X, ∃ (U : X.Opens) (s : M.presheaf.obj (op U)), x ∈ U ∧ IsFrameOn s U)
    (h : Γ(X, ⊤)) {D : X.Opens} (hD : D = X.basicOpen h) (t : M.presheaf.obj (op D)) :
    ∃ (a : ℕ) (σ : M.presheaf.obj (op ⊤)),
      M.presheaf.map (homOfLE (le_top : D ≤ ⊤)).op σ =
        (X.presheaf.map (homOfLE (le_top : D ≤ ⊤)).op h) ^ a • t := by
  classical
  subst hD
  obtain ⟨ι, _, U, s, hUa, hs, hcov⟩ := exists_finite_affine_frames M hfr
  have hWle : ∀ V : X.Opens,
      X.basicOpen (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op h) ≤ X.basicOpen h :=
    fun V => (basicOpen_res_top h V).le.trans inf_le_right
  choose a b hab using fun i => exists_local_coeff M (hUa i) (hs i)
    (X.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op h)
    (M.presheaf.map (homOfLE (hWle (U i))).op t)
  let A : ℕ := ∑ i, a i
  have haA : ∀ i, a i ≤ A := fun i =>
    Finset.single_le_sum (f := a) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  let ti : ∀ i, M.presheaf.obj (op (U i)) := fun i =>
    (X.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op h ^ (A - a i) * b i) • s i
  have hti : ∀ i (B : X.Opens)
      (hB : B ≤ X.basicOpen (X.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op h)),
      M.presheaf.map (homOfLE (hB.trans (X.basicOpen_le _))).op (ti i) =
        X.presheaf.map (homOfLE (le_top : B ≤ ⊤)).op h ^ A •
          M.presheaf.map (homOfLE (hB.trans (hWle (U i)))).op t := by
    intro i B hB
    rw [← mres_mres M (X.basicOpen_le _) hB]
    simp only [ti]
    rw [mul_smul, Scheme.Modules.map_smul, hab i, map_pow, smul_smul,
      pow_sub_mul_pow _ (haA i), res_top_res, Scheme.Modules.map_smul, map_pow, res_top_res,
      mres_mres]
  have hov : ∀ i j, ∃ e : ℕ, X.presheaf.map (homOfLE (le_top : U i ⊓ U j ≤ ⊤)).op h ^ e •
      (M.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (ti i) -
        M.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (ti j)) = 0 := by
    intro i j
    have hBi : X.basicOpen (X.presheaf.map (homOfLE (le_top : U i ⊓ U j ≤ ⊤)).op h) ≤
        X.basicOpen (X.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op h) := by
      rw [basicOpen_res_top, basicOpen_res_top]
      exact inf_le_inf_right _ inf_le_left
    have hBj : X.basicOpen (X.presheaf.map (homOfLE (le_top : U i ⊓ U j ≤ ⊤)).op h) ≤
        X.basicOpen (X.presheaf.map (homOfLE (le_top : U j ≤ ⊤)).op h) := by
      rw [basicOpen_res_top, basicOpen_res_top]
      exact inf_le_inf_right _ inf_le_right
    refine exists_pow_smul_eq_zero M ?_ ?_
      ((isFrameOn_res_iff (s i) inf_le_left).2 (isFrameOn_mono (hs i) inf_le_left)) _ _ ?_
    · exact QuasiSeparatedSpace.inter_isCompact _ _ (U i).isOpen (hUa i).isCompact (U j).isOpen
        (hUa j).isCompact
    · exact isQuasiSeparated_univ.of_subset (Set.subset_univ _)
    · rw [map_sub, mres_mres, mres_mres, hti i _ hBi, hti j _ hBj]
      exact sub_self _
  choose e he using hov
  let E : ℕ := ∑ i, ∑ j, e i j
  have heE : ∀ i j, e i j ≤ E := fun i j =>
    (Finset.single_le_sum (f := e i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, e i j) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i))
  let fi : ∀ i, M.presheaf.obj (op (U i)) := fun i =>
    X.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op h ^ E • ti i
  obtain ⟨σ, hσ⟩ := exists_glue M U hcov fi (fun i j => by
    rw [← sub_eq_zero]
    simp only [fi, Scheme.Modules.map_smul, map_pow, res_top_res]
    rw [← smul_sub, ← pow_sub_mul_pow _ (heE i j), mul_smul, he i j, smul_zero])
  refine ⟨A + E, σ, eq_of_res_eq M
    (fun i => X.basicOpen (X.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op h))
    (fun i => hWle (U i)) (fun y hy => ?_) _ _ (fun i => ?_)⟩
  · obtain ⟨i, hi⟩ := hcov y
    refine ⟨i, ?_⟩
    rw [basicOpen_res_top]
    exact ⟨hi, hy⟩
  · rw [mres_mres, ← mres_mres M (le_top : U i ≤ ⊤) (X.basicOpen_le _), hσ i]
    simp only [fi, Scheme.Modules.map_smul, map_pow, res_top_res]
    rw [hti i _ le_rfl, smul_smul, ← pow_add, add_comm E A]

/-! ## 4. Affine frame loci -/

theorem isAffineFrameLocus_iso_iff {Y : Scheme.{0}} {M M' : Y.Modules} (e : M ≅ M')
    (σ : M.presheaf.obj (op ⊤)) (V : Y.Opens) :
    IsAffineFrameLocus (e.hom.app ⊤ σ) V ↔ IsAffineFrameLocus σ V := by
  simp only [IsAffineFrameLocus, isFrameOn_iso_iff]

theorem isAffineFrameLocus_pow_iff {Y : Scheme.{0}} {M : Y.Modules} (hM : M.IsInvertible)
    (σ : M.presheaf.obj (op ⊤)) {m : ℕ} (hm : m ≠ 0) (V : Y.Opens) :
    IsAffineFrameLocus (Scheme.Modules.tensorPowSectionFLT σ m) V ↔ IsAffineFrameLocus σ V := by
  have key : ∀ W : Y.Opens,
      IsFrameOn (Scheme.Modules.tensorPowSectionFLT σ m) W ↔ IsFrameOn σ W := fun W =>
    ⟨isFrameOn_of_isFrameOn_pow hM σ le_top hm, fun h => h.tensorPowSectionFLT m⟩
  simp only [IsAffineFrameLocus, key]

/-- An affine frame cover over the basic open of a global function `h` gives global sections whose
affine frame loci cover that basic open. -/
theorem globalize {Y : Scheme.{0}} [CompactSpace Y] [QuasiSeparatedSpace Y] (M : Y.Modules)
    (hM : M.IsInvertible) (D : Y.Opens) (h : Γ(Y, ⊤)) (hD : D = Y.basicOpen h)
    (hA : AffineFrameCover ((Scheme.Modules.pullback D.ι).obj M)) :
    ∃ (N : ℕ) (τ : Fin (N + 1) → M.presheaf.obj (op ⊤)) (V : Fin (N + 1) → Y.Opens),
      (∀ j, IsAffineFrameLocus (τ j) (V j)) ∧ ∀ x ∈ D, ∃ j, x ∈ V j := by
  obtain ⟨N, σ, V, hV, hσ⟩ := hA
  let e := (Scheme.Modules.restrictFunctorIsoPullback D.ι).app M
  let s' : Fin (N + 1) → (M.restrict D.ι).presheaf.obj (op ⊤) := fun j => e.inv.app ⊤ (σ j)
  have hs' : ∀ j, IsAffineFrameLocus (s' j) (V j) := fun j =>
    (isAffineFrameLocus_iso_iff e.symm (σ j) (V j)).2 (hσ j)
  let t : Fin (N + 1) → M.presheaf.obj (op (D.ι.opensFunctor.obj ⊤)) := fun j =>
    (Scheme.Modules.restrictAppIso D.ι M ⊤).hom (s' j)
  have hD' : D.ι.opensFunctor.obj ⊤ = Y.basicOpen h := by
    rw [Scheme.Opens.ι_image_top, hD]
  choose a σ'' hσ'' using fun j => exists_extend M hM.exists_isFrameOn h hD' (t j)
  have hunit : ∀ W : Y.Opens, W ≤ Y.basicOpen h →
      IsUnit (Y.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op h) := by
    intro W hW
    have h0 : IsUnit (Y.presheaf.map (homOfLE (Y.basicOpen_le h)).op h) :=
      RingedSpace.isUnit_res_basicOpen Y.toRingedSpace h
    have h1 := h0.map (Y.presheaf.map (homOfLE hW).op).hom
    rw [← res_top_res h hW]
    exact h1
  have hτ : ∀ j (W : Y.Opens) (hW : W ≤ D.ι.opensFunctor.obj ⊤),
      M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (h • σ'' j) =
        Y.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op h ^ (a j + 1) •
          M.presheaf.map (homOfLE hW).op (t j) := by
    intro j W hW
    rw [Scheme.Modules.map_smul, ← mres_mres M (le_top : D.ι.opensFunctor.obj ⊤ ≤ ⊤) hW,
      hσ'' j, Scheme.Modules.map_smul, map_pow, res_top_res, smul_smul, ← pow_succ']
  have hframe : ∀ j (W : Y.Opens) (hW : W ≤ D.ι.opensFunctor.obj ⊤),
      IsFrameOn (h • σ'' j) W ↔ IsFrameOn (t j) W := fun j W hW =>
    isFrameOn_iff_of_eq_smul M _ _ le_top hW ((hunit W (hW.trans hD'.le)).pow _) (hτ j W hW)
  refine ⟨N, fun j => h • σ'' j, fun j => D.ι.opensFunctor.obj (V j), fun j => ⟨?_, ?_, ?_⟩, ?_⟩
  · exact (hs' j).1.image_of_isOpenImmersion D.ι
  · have hle : D.ι.opensFunctor.obj (V j) ≤ D.ι.opensFunctor.obj ⊤ :=
      (D.ι.image_le_image_iff _ _).2 le_top
    exact (hframe j _ hle).2 ((isFrameOn_restrict_iff M D (s' j) (V j)).1 (hs' j).2.1)
  · intro W hW
    have hWD : W ≤ D.ι.opensFunctor.obj ⊤ :=
      (le_basicOpen_of_isFrameOn_smul M h (σ'' j) hW).trans hD'.ge
    have hW0 : D.ι.opensFunctor.obj ((Opens.map D.ι.base).obj W) = W := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
      exact inf_eq_right.2 (hWD.trans (Scheme.Opens.ι_image_le D ⊤))
    have h1 : IsFrameOn (t j) (D.ι.opensFunctor.obj ((Opens.map D.ι.base).obj W)) := by
      rw [hW0]
      exact (hframe j W hWD).1 hW
    have h2 := (hs' j).2.2 _ ((isFrameOn_restrict_iff M D (s' j) _).2 h1)
    rw [← hW0]
    exact (D.ι.image_le_image_iff _ _).2 h2
  · intro x hx
    have hx' : (⟨x, hx⟩ : (D : Scheme)) ∈ ⨆ j, V j := by
      rw [hV]
      trivial
    obtain ⟨j, hj⟩ := Opens.mem_iSup.1 hx'
    exact ⟨j, ⟨⟨x, hx⟩, hj, rfl⟩⟩

end GGlue

/-- `GProp`: local affine frame covers of powers of `L` over a basic open neighbourhood of every
prime glue to a global affine frame cover of a power of `L`. -/
theorem gProp_holds : GProp := by
  intro hB1 U hU hdom L hL hloc
  classical
  have := hdom
  have := (BU hB1 hU).proper
  have : CompactSpace (BU hB1 hU).F.left :=
    QuasiCompact.compactSpace_of_compactSpace (BU hB1 hU).F.hom
  have : QuasiSeparatedSpace (BU hB1 hU).F.left :=
    quasiSeparatedSpace_of_quasiSeparated (BU hB1 hU).F.hom
  simp only [LocRelAmple] at hloc
  choose n g hg hA using hloc
  have hglob := fun p : PrimeSpectrum Γ(X1 hB1, U) => GGlue.globalize
    (L.tensorPowFLT (n p + 1)) (hL.tensorPowFLT _)
    ((BU hB1 hU).F.hom ⁻¹ᵁ PrimeSpectrum.basicOpen (g p))
    ((BU hB1 hU).F.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of Γ(X1 hB1, U))).inv (g p)))
    (by rw [← Scheme.preimage_basicOpen_top, basicOpen_eq_of_affine]) (hA p)
  choose N τ V hτ hcov using hglob
  obtain ⟨S, hS⟩ := (isCompact_univ :
      IsCompact (Set.univ : Set (PrimeSpectrum Γ(X1 hB1, U)))).elim_finite_subcover
    (fun p => (PrimeSpectrum.basicOpen (g p) : Set (PrimeSpectrum Γ(X1 hB1, U))))
    (fun p => (PrimeSpectrum.basicOpen (g p)).isOpen)
    (fun p _ => Set.mem_iUnion.2 ⟨p, (PrimeSpectrum.mem_basicOpen _ _).2 (hg p)⟩)
  let E : ℕ := ∏ p ∈ S, (n p + 1)
  have hE : 0 < E := Finset.prod_pos fun p _ => Nat.succ_pos _
  have hm : ∀ p ∈ S, (n p + 1) * (E / (n p + 1)) = E - 1 + 1 := fun p hp => by
    have hdvd : n p + 1 ∣ E := Finset.dvd_prod_of_mem (fun q => n q + 1) hp
    rw [Nat.mul_div_cancel' hdvd]
    omega
  have hm0 : ∀ p ∈ S, E / (n p + 1) ≠ 0 := fun p hp h0 => by
    have := hm p hp
    rw [h0, mul_zero] at this
    omega
  let I := Σ p : S, Fin (N p.1 + 1)
  have : Nonempty I := by
    obtain ⟨M, hM⟩ := Ideal.exists_maximal Γ(X1 hB1, U)
    obtain ⟨q, hq, -⟩ := Set.mem_iUnion₂.1 (hS (Set.mem_univ ⟨M, hM.isPrime⟩))
    exact ⟨⟨⟨q, hq⟩, 0⟩⟩
  obtain ⟨K, hK⟩ : ∃ K, Fintype.card I = K + 1 :=
    ⟨Fintype.card I - 1, (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm⟩
  let eI : I ≃ Fin (K + 1) := (Fintype.equivFin I).trans (finCongr hK)
  let iso : ∀ p : S, (L.tensorPowFLT (n p.1 + 1)).tensorPowFLT (E / (n p.1 + 1)) ≅
      L.tensorPowFLT (E - 1 + 1) := fun p =>
    tensorPowFLTMulIso L (n p.1 + 1) (E / (n p.1 + 1)) ≪≫
      eqToIso (congrArg L.tensorPowFLT (hm p.1 p.2))
  let F : I → (L.tensorPowFLT (E - 1 + 1)).presheaf.obj (op ⊤) := fun x =>
    (iso x.1).hom.app ⊤ (Scheme.Modules.tensorPowSectionFLT (τ x.1.1 x.2) (E / (n x.1.1 + 1)))
  let G : I → (BU hB1 hU).F.left.Opens := fun x => V x.1.1 x.2
  have hFG : ∀ x : I, IsAffineFrameLocus (F x) (G x) := fun x => by
    show IsAffineFrameLocus ((iso x.1).hom.app ⊤ _) _
    rw [GGlue.isAffineFrameLocus_iso_iff,
      GGlue.isAffineFrameLocus_pow_iff (hL.tensorPowFLT _) _ (hm0 _ x.1.2)]
    exact hτ x.1.1 x.2
  refine ⟨E - 1, ?_⟩
  unfold AffineFrameCover
  refine ⟨K, fun i => F (eI.symm i), fun i => G (eI.symm i), ?_, fun i => hFG _⟩
  rw [eq_top_iff]
  intro y _
  obtain ⟨p, hp, hfy⟩ := Set.mem_iUnion₂.1 (hS (Set.mem_univ ((BU hB1 hU).F.hom y)))
  obtain ⟨j, hj⟩ := hcov p y hfy
  refine Opens.mem_iSup.2 ⟨eI ⟨⟨p, hp⟩, j⟩, ?_⟩
  simpa only [G, Equiv.symm_apply_apply] using hj

end Y3Buzzard.AbProj
