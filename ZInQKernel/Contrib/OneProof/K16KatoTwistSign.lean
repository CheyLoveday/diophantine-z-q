import ZInQKernel.Contrib.OneProof.K16KatoLocTwistPsi

/-!
# The twist on Kato's levels: comparison with the base-point twist

Notation as in `K16KatoPsiH` and `K16KatoLocTwistPsi`; `ψ = ψ̄ ∘ χ₁ ∘ q₁` factors through
`G_1 = Gal(ℚ(ζ₈)/ℚ)`, `ρ₁ = ψ · ρ₀`, `A_i(m) = T/2^m` with `ρ_i`.

For `n ≥ 1`, `ψ` is trivial on `Gal(Ω/K_n)` (`katoPsi_trivial_phi`), so the identity of `T/2^m` is a
map of `Gal(Ω/K_n)`-modules `Res A₀(m) ⟶ Res A₁(m)` (`katoTwRes`). Through C2's pullback
isomorphism `π_n^{-1} galoisSheaf_ℚ ≅ galoisSheaf_{K_n} ∘ Res` (`katoGBPullbackIso`, built with the
generic point of `U_n` given by the embedding `ι_n = katoGTEmb n`) it gives a map of sheaves on
`U_n` and the **base-point twist on Kato's level** `katoTwKLvl n m : H^q(Y_n, j_* π_n^{-1} Ã₀(m)) →
H^q(Y_n, j_* π_n^{-1} Ã₁(m))`.

* `katoGBInducedIsoTower_hom_app`: C2's induced-sheaf isomorphism is pullback, then push-forward,
  then `galCoindResIso`.
* `katoCoind_twRes` (PROVED): under `galCoindResIso` the coinduced identity is the pointwise
  twist `katoPsiPhi` (`f ↦ (x ↦ ψ̄(x) f(x))`).
* `katoTwKLvl_psiIso` (PROVED): `K_n ≫ katoKOPsiIso₁ = katoKOPsiIso₀ ≫ ψ̄(c_n) • Θ_{n,m}`, with
  `c_n = katoKOC n` the re-normalisation of `katoKOPsiIso`.
* **`katoPsiTwH_eq_sign`** (PROVED): for `n ≥ 1`,
  `K_n ((x)_{n,m}) = ψ̄(c_n) • (katoPsiTwH x)_{n,m}` on Kato's levels.
* `katoTwKC n m`: **Kato's twist relative to the base-point system `C`**, `ψ̄(c_n) · K_n`;
  `katoPsiTwH_eq_twKC` (PROVED): `katoPsiTwH` is `katoTwKC` on every level `n ≥ 1`;
  `katoTwKC_tn` (PROVED): `katoTwKC` commutes with Kato's corestrictions on tower elements.
* **`katoZDDyNat_lvl`** (PROVED): the dyadic class `katoZDDyNat` is, on every level `n ≥ 1`, the
  tower isomorphism of `katoTwKC` of `Φ_ψ(z_D)` — Kato's twisted class relative to `C`, no sign.

The re-normalisation enters only through `katoKOC n` (never unfolded); if `katoKOC` is replaced by
a compatible choice with `katoKOC_res` re-proved, every statement here is unchanged.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.K16KatoTwist
  ZInQ.Contrib.KatoGaloisOpenSubgroup

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

section Triv

/-- `q_{k+1} σ = 1 → q_k σ = 1`. -/
theorem katoGBQ_eq_one_of_succ (k : ℕ) (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega)
    (h : katoGBQ (k + 1) σ = 1) : katoGBQ k σ = 1 := by
  rw [← katoKOB_res_comp_q k, MonoidHom.comp_apply, h, map_one]

theorem katoGBQ_eq_one_of_le (n : ℕ) (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega)
    (h : katoGBQ n σ = 1) : ∀ k ≤ n, katoGBQ k σ = 1 := by
  induction n with
  | zero => intro k hk; rw [Nat.le_zero.mp hk]; exact h
  | succ n ih =>
    intro k hk
    rcases Nat.lt_or_ge k (n + 1) with hlt | hge
    · exact ih (katoGBQ_eq_one_of_succ n σ h) k (by omega)
    · rw [show k = n + 1 by omega]; exact h

/-- `Gal(Ω/K_n) ⊆ Gal(Ω/K_1)` for `n ≥ 1`. -/
theorem katoGBQ_one_phi (n : ℕ) (hn : 1 ≤ n) (g : katoGTOmega ≃ₐ[Kn n] katoGTOmega) :
    katoGBQ 1 (katoGBPhi n g) = 1 := by
  have h : katoGBPhi n g ∈ (katoGBQ n).ker := by
    rw [katoGBQ_ker]
    exact ⟨g, rfl⟩
  exact katoGBQ_eq_one_of_le n _ h 1 hn

variable (ψb : FullGroup 1 →* ℤˣ) (ψ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
  (hψ : ∀ σ, ψ σ = ψb (deltaCChi 1 (katoGBQ 1 σ)))

include hψ in
/-- **`ψ` is trivial on `Gal(Ω/K_n)`** for `n ≥ 1`. -/
theorem katoPsi_trivial_phi (n : ℕ) (hn : 1 ≤ n) (g : katoGTOmega ≃ₐ[Kn n] katoGTOmega) :
    ψ (katoGBPhi n g) = 1 := by
  rw [hψ, katoGBQ_one_phi n hn g, map_one, map_one]

end Triv

section Twist

variable (M : ℕ) [NeZero M] (q : ℕ)

/-- `galoisSheaf` is additive (local instance). -/
local instance katoTwSSheaf_additive : (katoKOSheaf M).Additive := by
  have := (genericAdjunction (katoGTEtaQ M) katoGTOmega).rightAdjoint_preservesLimits
  exact Functor.additive_of_preserves_binary_products _

/-- `H^q(Y, j_*(-))` is additive (local instance). -/
local instance katoTwSHqY_additive : (katoK16HqY ℚ M q).Additive := katoK16HqY_additive ℚ M q

variable (ψb : FullGroup 1 →* ℤˣ) (ψ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
  (hψ : ∀ σ, ψ σ = ψb (deltaCChi 1 (katoGBQ 1 σ)))
  (T : Type) [AddCommGroup T] [Module ℤ_[2] T]
  (ρ₀ ρ₁ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T))
  (hρ : ∀ σ, ρ₁ σ = (((ψ σ : ℤˣ) : ℤ) : ℤ_[2]) • ρ₀ σ)
  (hc₀ : KatoContinuous T ρ₀) (hc₁ : KatoContinuous T ρ₁)

/-- **The identity of `T/2^m` as a map of `Gal(Ω/K_n)`-modules** (`n ≥ 1`). -/
def katoTwRes (n m : ℕ) (hn : 1 ≤ n) :
    (katoGBRes n).obj (katoNATA T ρ₀ hc₀ m) ⟶ (katoGBRes n).obj (katoNATA T ρ₁ hc₁ m) :=
  ObjectProperty.homMk
    { hom := AddCommGrpCat.ofHom (katoTwCast T m ρ₀ ρ₁)
      comm := fun g => by
        ext y
        obtain ⟨t, rfl⟩ := katoNATMk_surjective T ρ₀ m y
        change katoNATMk T ρ₁ m (ρ₀ (katoGBPhi n g) t) = katoNATMk T ρ₁ m (ρ₁ (katoGBPhi n g) t)
        rw [hρ, katoPsi_trivial_phi ψb ψ hψ n hn g, Units.val_one, Int.cast_one, one_smul] }

attribute [local instance] katoGBFiniteIndex

/-- **C2's induced-sheaf isomorphism, first step**: `katoGBInducedCoindIso`, then `galCoindResIso`. -/
theorem katoGBInducedIsoTower_hom_app (n : ℕ) (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (katoGBInducedIsoTower n M).hom.app N =
      (katoGBInducedCoindIso n M (katoGBPhi_isOpenMap n)).hom.app N ≫
        (galoisSheaf (katoGTEtaQ M) katoGTOmega).map
          ((galCoindResIso (katoGBPhi n) (katoGBQ n) (katoGBQ_surjective n) (katoGBQ_ker n)
            (katoGBQ_continuous n) (katoGBPhi_continuous n) (katoGBPhi_isOpenMap n)).hom.app N) :=
  rfl

/-- **C2's induced-sheaf isomorphism, second step**: the whiskered pullback, then the whiskered
push-forward. -/
theorem katoGBInducedCoindIso_hom_app (n : ℕ) (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (katoGBInducedCoindIso n M (katoGBPhi_isOpenMap n)).hom.app N =
      (Functor.isoWhiskerRight (katoGBPullbackIso n M)
          (etaleDirectImage (katoTowPiU n M) AddCommGrpCat.{0})).hom.app N ≫
        (Functor.isoWhiskerLeft (katoGBRes n)
          (katoGBPushforwardIso n M (katoGBPhi_isOpenMap n))).hom.app N := by
  have h : katoGBInducedCoindIso n M (katoGBPhi_isOpenMap n) =
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (katoGBPullbackIso n M)
          (etaleDirectImage (katoTowPiU n M) AddCommGrpCat.{0}) ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (katoGBRes n) (katoGBPushforwardIso n M (katoGBPhi_isOpenMap n)) ≪≫
        (Functor.associator _ _ _).symm := by
    unfold katoGBInducedCoindIso
    rfl
  rw [h]
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Category.id_comp, Category.comp_id]

/-- **The coinduced identity is the pointwise twist** under `galCoindResIso`. -/
theorem katoCoind_twRes (n m : ℕ) (hn : 1 ≤ n) :
    (galCoindResIso (katoGBPhi n) (katoGBQ n) (katoGBQ_surjective n) (katoGBQ_ker n)
        (katoGBQ_continuous n) (katoGBPhi_continuous n) (katoGBPhi_isOpenMap n)).inv.app
          (katoNATA T ρ₀ hc₀ m) ≫
      (katoGBCoind n (katoGBPhi_isOpenMap n)).map (katoTwRes ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ n m hn) ≫
        (galCoindResIso (katoGBPhi n) (katoGBQ n) (katoGBQ_surjective n) (katoGBQ_ker n)
          (katoGBQ_continuous n) (katoGBPhi_continuous n) (katoGBPhi_isOpenMap n)).hom.app
            (katoNATA T ρ₁ hc₁ m) =
      katoPsiPhi ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ n m (Or.inl hn) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  ext f
  funext x
  set s := Function.surjInv (katoGBQ_surjective (k + 1)) x
  have hs : katoGBQ (k + 1) s = x := Function.surjInv_eq (katoGBQ_surjective (k + 1)) x
  obtain ⟨t, ht⟩ := katoNATMk_surjective T ρ₀ m (f x)
  change katoNATLevelMap T ρ₁ s⁻¹ m (katoTwCast T m ρ₀ ρ₁
      (katoNATLevelMap T ρ₀ s m (f (katoGBQ (k + 1) s)))) =
    katoPsiCG ψb (k + 1) x • katoTwCast T m ρ₀ ρ₁ (f x)
  rw [hs, ← ht, katoNATLevelMap_mk, katoTwCast_mk, katoNATLevelMap_mk, katoTwCast_mk, ← hs,
    katoPsiCG_q ψb ψ hψ k s, hρ, LinearMap.smul_apply]
  have hinv : ρ₀ s⁻¹ (ρ₀ s t) = t := by rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel,
    map_one, Module.End.one_apply]
  rw [hinv]
  change (Submodule.Quotient.mk _ : T ⧸ katoNATPow T m) = _ • Submodule.Quotient.mk _
  rw [Submodule.Quotient.mk_smul, Int.cast_smul_eq_zsmul, map_inv, Int.units_inv_eq_self]
  rfl

/-- **The base-point twist on sheaves on `U_n`**: `π_n^{-1} Ã₀(m) ⟶ π_n^{-1} Ã₁(m)`. -/
def katoTwKSheaf (n m : ℕ) (hn : 1 ≤ n) :
    (etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0}).obj
        ((katoKOSheaf M).obj (katoNATA T ρ₀ hc₀ m)) ⟶
      (etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0}).obj
        ((katoKOSheaf M).obj (katoNATA T ρ₁ hc₁ m)) :=
  (katoGBPullbackIso n M).hom.app (katoNATA T ρ₀ hc₀ m) ≫
    (galoisSheaf (katoGTEtaN n M) katoGTOmega).map (katoTwRes ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ n m hn) ≫
      (katoGBPullbackIso n M).inv.app (katoNATA T ρ₁ hc₁ m)

/-- **The base-point twist on Kato's level** `(n, m)`. -/
def katoTwKLvl (n m : ℕ) (hn : 1 ≤ n) :
    katoKOLevel M q (katoNATA T ρ₀ hc₀) n m ⟶ katoKOLevel M q (katoNATA T ρ₁ hc₁) n m :=
  (katoK16HqY (Kn n) M q).map (katoTwKSheaf M ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ n m hn)

/-- Shapiro on cohomology is natural in arbitrary maps of sheaves on `U_n`. -/
theorem katoKOPhi_naturality' (n : ℕ) {F F' : EtaleAb (katoTowU M)}
    (b : (etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0}).obj F ⟶
      (etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0}).obj F') :
    (katoK16HqY (Kn n) M q).map b ≫ (katoKOPhi M q n F').hom =
      (katoKOPhi M q n F).hom ≫ (katoK16HqY ℚ M q).map
        ((etaleDirectImage (katoTowPiU n M) AddCommGrpCat.{0}).map b) := by
  have h := etaleShT_shapiroY_naturality (katoFullOpen ℚ M) (katoFullOpen (Kn n) M)
    (katoTowPiU n M) (katoTowPi n) (katoCyc_hsq n M) (katoTowPi_exact n) b
  have h' := congrArg (fun t => (DerivedCategory.homologyFunctor AddCommGrpCat.{0} q).map
    (DerivedCategory.Plus.ι.map t)) h
  simp only [Functor.map_comp] at h'
  exact h'

/-- **The induced-sheaf isomorphism intertwines the base-point twist and the pointwise twist.** -/
theorem katoInduced_twK (n m : ℕ) (hn : 1 ≤ n) :
    (etaleDirectImage (katoTowPiU n M) AddCommGrpCat.{0}).map
        (katoTwKSheaf M ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ n m hn) ≫
      (katoGBInducedIsoTower n M).hom.app (katoNATA T ρ₁ hc₁ m) =
    (katoGBInducedIsoTower n M).hom.app (katoNATA T ρ₀ hc₀ m) ≫
      (katoKOSheaf M).map (katoPsiPhi ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ n m (Or.inl hn)) := by
  rw [katoGBInducedIsoTower_hom_app, katoGBInducedIsoTower_hom_app, katoGBInducedCoindIso_hom_app,
    katoGBInducedCoindIso_hom_app, ← katoCoind_twRes ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ n m hn]
  have hpf := (katoGBPushforwardIso n M (katoGBPhi_isOpenMap n)).hom.naturality
    (katoTwRes ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ n m hn)
  have hR : ∀ N, (Functor.isoWhiskerRight (katoGBPullbackIso n M)
      (etaleDirectImage (katoTowPiU n M) AddCommGrpCat.{0})).hom.app N =
        (etaleDirectImage (katoTowPiU n M) AddCommGrpCat.{0}).map ((katoGBPullbackIso n M).hom.app N) :=
    fun _ => rfl
  have hL : ∀ N, (Functor.isoWhiskerLeft (katoGBRes n)
      (katoGBPushforwardIso n M (katoGBPhi_isOpenMap n))).hom.app N =
        (katoGBPushforwardIso n M (katoGBPhi_isOpenMap n)).hom.app ((katoGBRes n).obj N) :=
    fun _ => rfl
  rw [hR, hR, hL, hL]
  simp only [katoTwKSheaf, Functor.map_comp, Category.assoc]
  rw [← Functor.map_comp_assoc (etaleDirectImage (katoTowPiU n M) AddCommGrpCat.{0})
    ((katoGBPullbackIso n M).inv.app (katoNATA T ρ₁ hc₁ m)), Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp]
  erw [reassoc_of% hpf]
  congr 2
  have e := Iso.hom_inv_id_app_assoc (galCoindResIso (katoGBPhi n) (katoGBQ n) (katoGBQ_surjective n)
    (katoGBQ_ker n) (katoGBQ_continuous n) (katoGBPhi_continuous n) (katoGBPhi_isOpenMap n))
    (katoNATA T ρ₀ hc₀ m) ((katoGBCoind n (katoGBPhi_isOpenMap n)).map
      (katoTwRes ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ n m hn) ≫
        (galCoindResIso (katoGBPhi n) (katoGBQ n) (katoGBQ_surjective n) (katoGBQ_ker n)
          (katoGBQ_continuous n) (katoGBPhi_continuous n) (katoGBPhi_isOpenMap n)).hom.app
            (katoNATA T ρ₁ hc₁ m))
  have e2 := congrArg (galoisSheaf (katoGTEtaQ M) katoGTOmega).map e
  simp only [Functor.map_comp] at e2 ⊢
  exact e2.symm

/-- **`K_n ≫ katoKOPsiIso₁ = katoKOPsiIso₀ ≫ ψ̄(c_n) • Θ_{n,m}`.** -/
theorem katoTwKLvl_psiIso (n m : ℕ) (hn : 1 ≤ n) :
    katoTwKLvl M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ n m hn ≫ (katoKOPsiIso M q n (katoNATA T ρ₁ hc₁ m)).hom =
      (katoKOPsiIso M q n (katoNATA T ρ₀ hc₀ m)).hom ≫
        (katoPsiCG ψb n (katoKOC n) • katoPsiTheta M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ n m (Or.inl hn)) := by
  have hT := katoPsiPhi_translate ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ n m (Or.inl hn) (katoKOC n)
  have hI := katoInduced_twK M ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ n m hn
  dsimp only [katoTwKLvl, katoKOPsiIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, katoPsiTheta]
  rw [← Category.assoc, katoKOPhi_naturality', Category.assoc, ← Functor.map_comp,
    katoKOInd_hom_app, katoKOInd_hom_app, ← Category.assoc, hI, Category.assoc,
    ← Functor.map_comp (katoKOSheaf M), hT, Functor.map_zsmul, Functor.map_comp, Functor.map_zsmul,
    Functor.map_comp, Functor.map_comp, Preadditive.comp_zsmul, Preadditive.comp_zsmul,
    Preadditive.comp_zsmul]
  simp only [Functor.map_comp, Category.assoc]

/-- **The twist on Kato's levels is `ψ̄(c_n)` times the base-point twist** (`n ≥ 1`). -/
theorem katoPsiTwH_eq_sign (x : katoNATH M T ρ₀ hc₀ q) (n m : ℕ) (hn : 1 ≤ n) :
    (katoTwKLvl M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ n m hn).hom
        ((x : katoKOH M q (katoNATA T ρ₀ hc₀) (katoNATτ T ρ₀ hc₀)).1 n m) =
      katoPsiCG ψb n (katoKOC n) •
        ((katoPsiTwH M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ x : katoNATH M T ρ₁ hc₁ q) :
          katoKOH M q (katoNATA T ρ₁ hc₁) (katoNATτ T ρ₁ hc₁)).1 n m := by
  apply (katoKOPsiIso M q n (katoNATA T ρ₁ hc₁ m)).addCommGroupIsoToAddEquiv.injective
  change ((katoTwKLvl M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ n m hn ≫
    (katoKOPsiIso M q n (katoNATA T ρ₁ hc₁ m)).hom)).hom _ =
      (katoKOPsiIso M q n (katoNATA T ρ₁ hc₁ m)).hom.hom (katoPsiCG ψb n (katoKOC n) • _)
  rw [katoTwKLvl_psiIso, map_zsmul,
    katoPsiTwH_lvl M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ x n m hn]
  rfl

/-- **Kato's twist relative to the base-point system `C`** on level `(n, m)` (`n ≥ 1`): the
base-point twist `K_n` (base point `ι_n`) corrected by `ψ̄(c_n)`, `c_n = katoKOC n`, i.e. the
base-point twist for the re-normalised base point (`ψ(σ)` is the effect of moving the base point by
`σ`). -/
def katoTwKC (n m : ℕ) (hn : 1 ≤ n) :
    katoKOLevel M q (katoNATA T ρ₀ hc₀) n m →+ katoKOLevel M q (katoNATA T ρ₁ hc₁) n m :=
  AddMonoidHom.mk' (fun y => katoPsiCG ψb n (katoKOC n) •
      (katoTwKLvl M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ n m hn).hom y)
    (fun y y' => by rw [map_add, smul_add])

/-- **`katoPsiTwH` is Kato's twist relative to `C`, on every level `n ≥ 1`.** -/
theorem katoPsiTwH_eq_twKC (x : katoNATH M T ρ₀ hc₀ q) (n m : ℕ) (hn : 1 ≤ n) :
    ((katoPsiTwH M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ x : katoNATH M T ρ₁ hc₁ q) :
        katoKOH M q (katoNATA T ρ₁ hc₁) (katoNATτ T ρ₁ hc₁)).1 n m =
      katoTwKC M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ n m hn
        ((x : katoKOH M q (katoNATA T ρ₀ hc₀) (katoNATτ T ρ₀ hc₀)).1 n m) := by
  change _ = katoPsiCG ψb n (katoKOC n) • (katoTwKLvl M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ n m hn).hom _
  rw [katoPsiTwH_eq_sign, smul_smul, katoPsiCG_mul_self, one_smul]

/-- **Compatibility of Kato's twist relative to `C` with Kato's corestrictions** (on tower
elements). -/
theorem katoTwKC_tn (x : katoNATH M T ρ₀ hc₀ q) (n m : ℕ) (hn : 1 ≤ n) :
    katoKOTn M q (katoNATA T ρ₁ hc₁) n m (katoTwKC M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ (n + 1) m
        (by omega) ((x : katoKOH M q (katoNATA T ρ₀ hc₀) (katoNATτ T ρ₀ hc₀)).1 (n + 1) m)) =
      katoTwKC M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ n m hn
        ((x : katoKOH M q (katoNATA T ρ₀ hc₀) (katoNATτ T ρ₀ hc₀)).1 n m) := by
  rw [← katoPsiTwH_eq_twKC, ← katoPsiTwH_eq_twKC]
  exact ((katoPsiTwH M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ x : katoNATH M T ρ₁ hc₁ q) :
    katoKOH M q (katoNATA T ρ₁ hc₁) (katoNATτ T ρ₁ hc₁)).2 n m |>.1

end Twist

section DyC

open ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.K16LocalCone ZInQ.Contrib.K16KatoModular

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} {M : ℕ} [NeZero M]
  (Z : KatoZetaData W M) (χo : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
  (hχo : IsOpen (χo.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))) (ψ₂ : FullGroup 1 →* ℤˣ)
  (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
  (hfac : ∀ σ, χ σ = χo σ * katoDyChar ψ₂ σ)

/-- **The dyadic class is Kato's twisted class relative to `C`**: on Kato's level `(n, m)`,
`n ≥ 1`, the class `katoZDDyNat … D ψ hψ` is the tower isomorphism of Kato's twist relative to `C`
of `Φ_ψ(z_D)`; no sign. -/
theorem katoZDDyNat_lvl (D : ℕ+) (ψ : (ZMod D)ˣ →* ℤˣ) (hψ : ∀ σ, χo σ = ψ (katoCycD D σ))
    (n m : ℕ) (hn : 1 ≤ n) :
    ((katoZDDyNat Z χo hχo ψ₂ χ hχ hfac D ψ hψ :
        katoNAHMod M 1 (concτA E' χ hχ) (katoGL_concA_tors E' χ hχ)) :
          katoKOH M 1 (concA E' χ hχ) (concτA E' χ hχ)).1 n m =
      (katoKOKatoMap M 1 n ((katoKOSheaf M).map (katoDyE χ hχ m).hom)).hom
        (katoTwKC M 1 ψ₂ (katoDyChar ψ₂) (katoDyChar_spec ψ₂) (ellTate E' katoGTOmega)
          (katoRTTwistRep E' χo) (katoRTTwistRep E' χ) (katoDy_hρ χo ψ₂ χ hfac)
          (katoRTTwistRep_cont χo hχo) (katoRTTwistRep_cont χ hχ) n m hn
          ((katoZDPhiH Z χo hχo D ψ hψ (Z.z D) :
            katoKOH M 1 _ (katoNATτ (ellTate E' katoGTOmega) (katoRTTwistRep E' χo)
              (katoRTTwistRep_cont χo hχo))).1 n m)) := by
  rw [← katoPsiTwH_eq_twKC]
  rfl

end DyC

end ZInQ.Manuscript.RC.KatoSupport
