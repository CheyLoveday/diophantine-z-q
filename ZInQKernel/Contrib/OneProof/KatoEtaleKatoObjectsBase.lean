import ZInQKernel.Contrib.OneProof.KatoEtaleRealBridge
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoForm

/-! # Kato's global objects: base definitions

Notation: `K_n = ℚ(ζ_{2^{n+2}})`, `G_n = Gal(K_n/ℚ)`, `U = Spec ℤ[1/(2M)]`,
`U_n = Spec 𝓞_{K_n}[1/(2M)]`, `π_n : U_n ⟶ U`, `ρ_n : U_{n+1} ⟶ U_n` (the layer),
`q_n : Gal(Ω/ℚ) ↠ G_n` (restriction along the chosen embedding `K_n ⟶ Ω`).

* `katoKOB_galois_comm`: `G_n` is commutative.
* `katoKOB_res_comp_q`: `res ∘ q_{n+1} = q_n`. The embeddings `K_n ⟶ Ω` are chosen independently
  for each `n`, so they need not be compatible with `K_n ⟶ K_{n+1}`; they differ by an element of
  `G_n`, which is abelian.
* `katoKOBProj n`: the coefficient projection `M ⊗ ℤ[G_{n+1}] ⟶ M ⊗ ℤ[G_n]`,
  `f ↦ (γ ↦ ∑_{res δ = γ} f δ)`, natural in `M`.
* `katoKOBCorSheaf n M F`: corestriction along the layer on `U`,
  `(ρ_n ≫ π_n)_* (ρ_n ≫ π_n)^{-1} F ⟶ π_{n*} π_n^{-1} F` (`π_{n*}` of the trace of `ρ_n`).
* `katoKOBPushPullCongr`: transport of `f_* f^{-1} F` along an equality `f = g`. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.KatoDeltaComponent

/-- `G_n = Gal(K_n/ℚ)` is commutative (through the cyclotomic character). -/
theorem katoKOB_galois_comm (n : ℕ) (σ τ : katoTowG n) : σ * τ = τ * σ :=
  (deltaCChi n).injective (by rw [map_mul, map_mul, mul_comm])

/-- The embedding `K_n ⟶ Ω` through `K_{n+1}` differs from the chosen one by an element of
`G_n`. -/
theorem katoKOB_emb_twist (n : ℕ) :
    ∃ τ : katoTowG n, ∀ x : Kn n,
      katoGTEmb (n + 1) (katoTowEmb n x) = katoGTEmb n (τ x) := by
  let τ' : Kn n →ₐ[ℚ] Kn n := (katoGTEmb (n + 1)).restrictNormal (Kn n)
  have hτ' : ∀ x, katoGTEmb n (τ' x) = katoGTEmb (n + 1) (katoTowEmb n x) := fun x =>
    (katoGTEmb (n + 1)).restrictNormal_commutes (Kn n) x
  refine ⟨AlgEquiv.ofBijective τ' (τ'.toLinearMap.injective_iff_surjective.mp
    τ'.toRingHom.injective |> fun hs => ⟨τ'.toRingHom.injective, hs⟩), fun x => ?_⟩
  exact (hτ' x).symm

/-- **Restriction is transitive**: `res ∘ q_{n+1} = q_n`. -/
theorem katoKOB_res_comp_q (n : ℕ) : (katoTowRes n).comp (katoGBQ (n + 1)) = katoGBQ n := by
  obtain ⟨τ, hτ⟩ := katoKOB_emb_twist n
  ext σ x
  set r : katoTowG n := katoTowRes n (katoGBQ (n + 1) σ)
  set s : katoTowG n := katoGBQ n σ
  have hr : ∀ y : Kn n, katoGTEmb n (τ (r y)) = σ (katoGTEmb n (τ y)) := by
    intro y
    rw [← hτ, ← hτ]
    have h1 : katoTowEmb n (r y) = katoGBQ (n + 1) σ (katoTowEmb n y) :=
      katoTowRes_commutes n (katoGBQ (n + 1) σ) y
    rw [h1]
    exact (AlgEquiv.restrictNormal_commutes σ (Kn (n + 1)) (katoTowEmb n y))
  have hs : ∀ y : Kn n, katoGTEmb n (s y) = σ (katoGTEmb n y) := fun y =>
    AlgEquiv.restrictNormal_commutes σ (Kn n) y
  have hrs : τ * r = s * τ := by
    ext y
    apply (katoGTEmb n).toRingHom.injective
    change katoGTEmb n (τ (r y)) = katoGTEmb n (s (τ y))
    rw [hr, hs]
  have hrs' : τ * r = τ * s := by rw [hrs, katoKOB_galois_comm]
  have := mul_left_cancel hrs'
  change r x = s x
  rw [this]

/-- Decidable equality on `G_n` (local instance). -/
local instance katoKOBDecEq (n : ℕ) : DecidableEq (katoTowG n) := Classical.decEq _

/-- **The coefficient projection** `M ⊗ ℤ[G_{n+1}] ⟶ M ⊗ ℤ[G_n]`,
`f ↦ (γ ↦ ∑_{res δ = γ} f δ)`, natural in `M`. -/
def katoKOBProj (n : ℕ) :
    galCoindTensor (katoGBQ (n + 1)) (katoGBQ_continuous (n + 1)) ⟶
      galCoindTensor (katoGBQ n) (katoGBQ_continuous n) where
  app N := ObjectProperty.homMk
    { hom := AddCommGrpCat.ofHom (deltaCFibSumHom (katoTowRes n) N.obj)
      comm := fun σ => by
        ext f
        have h := deltaCFibSumHom_shift (katoGBQ (n + 1)) (katoTowRes n) N.obj σ f
        rw [katoKOB_res_comp_q] at h
        exact h }
  naturality N N' α := by
    ext f
    funext y
    change (∑ᶠ x, if katoTowRes n x = y then α.hom.hom.hom (f x) else 0) =
      α.hom.hom.hom (∑ᶠ x, if katoTowRes n x = y then f x else 0)
    rw [α.hom.hom.hom.map_finsum (Set.toFinite _)]
    refine finsum_congr fun x => ?_
    split_ifs
    · rfl
    · rw [map_zero]

theorem katoKOBProj_app_apply (n : ℕ) (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega))
    (f : katoTowG (n + 1) → N.obj.V) (γ : katoTowG n) :
    ((katoKOBProj n).app N).hom.hom.hom f γ = ∑ᶠ δ, if katoTowRes n δ = γ then f δ else 0 :=
  rfl

/-- Transport of `f_* f^{-1} F` along an equality of étale morphisms. -/
def katoKOBPushPullCongr {X Y : Scheme.{0}} {f g : X ⟶ Y} [Etale f] [Etale g] (h : f = g)
    (F : EtaleAb Y) :
    (etaleDirectImage f AddCommGrpCat.{0}).obj ((etaleOrdinaryRestriction f AddCommGrpCat.{0}).obj F) ≅
      (etaleDirectImage g AddCommGrpCat.{0}).obj
        ((etaleOrdinaryRestriction g AddCommGrpCat.{0}).obj F) := by
  subst h
  exact Iso.refl _

variable (n M : ℕ) [NeZero M]

/-- **Corestriction along the layer, on `U`**: `π_{n*}` of the trace of `ρ_n`, from
`(ρ_n ≫ π_n)_* (ρ_n ≫ π_n)^{-1} F` to `π_{n*} π_n^{-1} F`. This is the sheaf map whose
`RΓ(Y, j_* -)` is Kato's transition map (`katoTow_inverseSystemY`). -/
def katoKOBCorSheaf (F : EtaleAb (katoTowU M)) :
    (etaleDirectImage (katoTowRelFull n M ≫ katoTowPiU n M) AddCommGrpCat.{0}).obj
        ((etaleOrdinaryRestriction (katoTowRelFull n M ≫ katoTowPiU n M) AddCommGrpCat.{0}).obj F) ⟶
      (etaleDirectImage (katoTowPiU n M) AddCommGrpCat.{0}).obj
        ((etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0}).obj F) :=
  (etaleTrCompDirectImageIso (katoTowRelFull n M) (katoTowPiU n M) F).hom ≫
    (etaleDirectImage (katoTowPiU n M) AddCommGrpCat.{0}).map
      ((etaleR1Trace (katoTowRelFull n M) (katoTowRelFull_shriekToStar_isIso n M)).app
        ((etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0}).obj F))

end ZInQ.Manuscript.RC.KatoSupport
