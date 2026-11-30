import ZInQKernel.Contrib.OneProof.K16PCoeffModCyc
import ZInQKernel.Contrib.OneProof.K16PlaceInvLiftQinv

/-!
# P-coefficients modulo `2ⁿ` at the K16 place

The K16-place consumers of `K16PlaceInvLiftQinv` (`k16Place_levelCycEquiv_frob_sub_qinv`,
`k16Place_levelCycEquiv_frob_sub_deck_qinv`, `k16Place_levelCycEquiv_frob_sub_tate`), restated for
a coefficient `P_mod` with `ePmod : P_mod ≃+ ℤ/2ⁿ[Γ_n] = cycLevel n` carrying the inverse deck
action through `γ` (`IsModDeckAction`, the shape of `cycLevelDeck`), in the coordinates
`levelCycEquivDeckMod`. `hqinv` and `htame` are discharged as in the base tree.

* `k16Place_levelCycEquivDeckMod_frob_sub_qinv` (general `N`, `eN`, `hFr`, `σ`, mod `hPmod`);
* `k16Place_levelCycEquivDeckMod_frob_sub_deck_qinv` (`γ = deckGamma n χ`, `χ Φ = #κ`);
* **`k16Place_levelCycEquivDeckMod_frob_sub_tate`** (`N = T/2ⁿT`, coordinates
  `tateCoordEquiv b n`, `hFr` from `ρT Φ = Fr₀`, mod `hPmod`);
* `k16Place_levelCycEquivDeckMod_frob_sub_tate_deck` (both: `hPmod` derived from the deck
  hypothesis and `χ Φ = #κ`, `σ = σ_{#κ}`).
-/

universe u

noncomputable section

namespace ZInQ.Contrib.K16LocalCone

open CategoryTheory IsLocalRing ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.TwoAdicCohomology
  ZInQ.Contrib.HochschildSerre ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.TwistedCoefficients
  ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.DiscreteTensor

section Place

variable (K : Type) [Field K] [NumberField K] {M : ℕ} [NeZero M]
variable (v : oddClosedSupport K M)

variable (Ω : Type) [Field Ω] [Algebra (katoOddPlaceLocalRing K v) Ω]
  [Algebra (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsScalarTower (katoOddPlaceLocalRing K v) (ResidueField (katoOddPlaceLocalRing K v)) Ω]

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra

variable (Ω' : Type) [Field Ω'] [Algebra (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (FractionRing (katoOddPlaceLocalRing K v)) Ω']
  [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (katoOddPlaceStrict K v Ω) Ω']
  [IsScalarTower (katoOddPlaceStrict K v Ω) (FractionRing (katoOddPlaceStrict K v Ω)) Ω']

variable [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsSepClosure (FractionRing (katoOddPlaceStrict K v Ω)) Ω']

attribute [local instance] k16Place_compactSpace k16Place_t2Space
  k16Place_totallyDisconnectedSpace

/-- **`k16Place_levelCycEquiv_frob_sub_qinv`, mod form for any integral lift** `f : P_int ⟶ P_mod`. -/
theorem k16Place_levelCycEquivMod_frob_sub_qinv
    {Pint Pmod : DiscMod (katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω')}
    [Module.Free ℤ Pint.obj.V] [Module.Finite ℤ Pint.obj.V]
    {ι : Type} [Fintype ι] (n : ℕ) {W : Type} [AddCommGroup W] [Module ℤ_[2] W] [DecidableEq ι]
    (b : Module.Basis ι ℤ_[2] W) (Fr : W →ₗ[ℤ_[2]] W) (σ : cycIwasawaRingˣ)
    (N : DiscMod (katoOddPlaceD K v Ω Ω'))
    (htriv : ∀ (g : katoOddPlaceI K v Ω Ω') (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (eP : Pint.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (ePmod : Pmod.obj.V ≃+ cycLevel n) (f : Pint ⟶ Pmod)
    (hf : IsPCoeffReduction (katoOddPlaceI K v Ω Ω') n eP ePmod f)
    (Φ : katoOddPlaceD K v Ω Ω')
    (hΦ : (Φ : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω') = katoOddPlaceFrob K v Ω Ω')
    (hFr : ∀ m : N.obj.V, eN (k16PlaceLevelQinv K v n • (N.obj.ρ Φ).asHom.hom m) =
      (frModMatrix b Fr n).mulVec (eN m))
    (hPmod : ∀ p : Pmod.obj.V, ePmod ((Pmod.obj.ρ (Φ : katoOddPlaceD K v Ω Ω' ⧸
        katoOddPlaceI K v Ω Ω')).asHom.hom p) =
      seqRingLimProj cycTransition n ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) * ePmod p)
    (z : (subgroupCoh (katoOddPlaceI K v Ω Ω') 1
      (levelTwist (katoOddPlaceI K v Ω Ω') Pmod N)).obj.V) :
    levelCycEquivMod (katoOddPlaceI K v Ω Ω') n (k16Place_hq K v Ω Ω') N htriv eN eP ePmod f hf
        (((subgroupCoh (katoOddPlaceI K v Ω Ω') 1
          (levelTwist (katoOddPlaceI K v Ω Ω') Pmod N)).obj.ρ
          (Φ : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω')).asHom.hom z - z) =
      -cycConeN b Fr σ n
        (levelCycEquivMod (katoOddPlaceI K v Ω Ω') n (k16Place_hq K v Ω Ω') N htriv eN eP ePmod f
          hf z) := by
  have h1 := levelCycEquivMod_frobSub_eq (katoOddPlaceI K v Ω Ω') n (k16Place_hq K v Ω Ω') N htriv
    eN eP ePmod f hf (Φ : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω') z
  have h2 := k16Place_levelCycEquiv_frob_sub_qinv K v Ω Ω' Pint n b Fr σ N htriv eN eP Φ hΦ hFr
    (pcoeffMod_hP _ n hf _ _ hPmod)
    ((levelCohModEquiv (katoOddPlaceI K v Ω Ω') f hf N (two_pow_smul_eq_zero_of_coord n eN)).symm z)
  exact h1.trans h2

/-- **`k16Place_levelCycEquiv_frob_sub_qinv`, deck mod form.** -/
theorem k16Place_levelCycEquivDeckMod_frob_sub_qinv
    (Pmod : DiscMod (katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω'))
    {ι : Type} [Fintype ι] (n : ℕ) {W : Type} [AddCommGroup W] [Module ℤ_[2] W] [DecidableEq ι]
    (b : Module.Basis ι ℤ_[2] W) (Fr : W →ₗ[ℤ_[2]] W) (σ : cycIwasawaRingˣ)
    (N : DiscMod (katoOddPlaceD K v Ω Ω'))
    (htriv : ∀ (g : katoOddPlaceI K v Ω Ω') (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (ePmod : Pmod.obj.V ≃+ cycLevel n)
    (γ : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω' → CycGroup n)
    (hdeck : IsModDeckAction Pmod ePmod γ)
    (Φ : katoOddPlaceD K v Ω Ω')
    (hΦ : (Φ : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω') = katoOddPlaceFrob K v Ω Ω')
    (hFr : ∀ m : N.obj.V, eN (k16PlaceLevelQinv K v n • (N.obj.ρ Φ).asHom.hom m) =
      (frModMatrix b Fr n).mulVec (eN m))
    (hPmod : ∀ p : Pmod.obj.V, ePmod ((Pmod.obj.ρ (Φ : katoOddPlaceD K v Ω Ω' ⧸
        katoOddPlaceI K v Ω Ω')).asHom.hom p) =
      seqRingLimProj cycTransition n ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) * ePmod p)
    (z : (subgroupCoh (katoOddPlaceI K v Ω Ω') 1
      (levelTwist (katoOddPlaceI K v Ω Ω') Pmod N)).obj.V) :
    levelCycEquivDeckMod (katoOddPlaceI K v Ω Ω') Pmod n (k16Place_hq K v Ω Ω') N htriv eN
        ePmod γ hdeck
        (((subgroupCoh (katoOddPlaceI K v Ω Ω') 1
          (levelTwist (katoOddPlaceI K v Ω Ω') Pmod N)).obj.ρ
          (Φ : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω')).asHom.hom z - z) =
      -cycConeN b Fr σ n
        (levelCycEquivDeckMod (katoOddPlaceI K v Ω Ω') Pmod n (k16Place_hq K v Ω Ω') N htriv eN
          ePmod γ hdeck z) := by
  have := deckIntLift_free n _ (isOpen_ker_pcoeffDeckGamma hdeck)
  have := deckIntLift_finite n _ (isOpen_ker_pcoeffDeckGamma hdeck)
  exact k16Place_levelCycEquivMod_frob_sub_qinv K v Ω Ω' n b Fr σ N htriv eN _ ePmod _
    (isPCoeffReduction_deckIntToMod (katoOddPlaceI K v Ω Ω') Pmod n hdeck) Φ hΦ hFr hPmod z

/-- **`k16Place_levelCycEquiv_frob_sub_deck_qinv`, deck mod form**: `P_mod` is the deck module of
`χ` (`IsModDeckAction Pmod ePmod (deckGamma n χ)`, i.e. `ePmod (g • ePmod.symm y) = deckAct n χ g y`)
and `χ Φ = #κ`. -/
theorem k16Place_levelCycEquivDeckMod_frob_sub_deck_qinv
    (Pmod : DiscMod (katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω'))
    {ι : Type} [Fintype ι] (n : ℕ) {W : Type} [AddCommGroup W] [Module ℤ_[2] W] [DecidableEq ι]
    (b : Module.Basis ι ℤ_[2] W) (Fr : W →ₗ[ℤ_[2]] W)
    (N : DiscMod (katoOddPlaceD K v Ω Ω'))
    (htriv : ∀ (g : katoOddPlaceI K v Ω Ω') (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (ePmod : Pmod.obj.V ≃+ cycLevel n)
    (Φ : katoOddPlaceD K v Ω Ω')
    (hΦ : (Φ : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω') = katoOddPlaceFrob K v Ω Ω')
    (hFr : ∀ m : N.obj.V, eN (k16PlaceLevelQinv K v n • (N.obj.ρ Φ).asHom.hom m) =
      (frModMatrix b Fr n).mulVec (eN m))
    (χ : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω' →* (ZMod (2 ^ (n + 2)))ˣ)
    (hPdeck : IsModDeckAction Pmod ePmod (deckGamma n χ))
    (hχΦ : (χ (Φ : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω') : ZMod (2 ^ (n + 2))) =
      Nat.card (ResidueField (katoOddPlaceLocalRing K v)))
    (z : (subgroupCoh (katoOddPlaceI K v Ω Ω') 1
      (levelTwist (katoOddPlaceI K v Ω Ω') Pmod N)).obj.V) :
    levelCycEquivDeckMod (katoOddPlaceI K v Ω Ω') Pmod n (k16Place_hq K v Ω Ω') N htriv eN
        ePmod (deckGamma n χ) hPdeck
        (((subgroupCoh (katoOddPlaceI K v Ω Ω') 1
          (levelTwist (katoOddPlaceI K v Ω Ω') Pmod N)).obj.ρ
          (Φ : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω')).asHom.hom z - z) =
      -cycConeN b Fr (cycFrobUnit (Nat.card (ResidueField (katoOddPlaceLocalRing K v)) : ℤ)
          ((Int.odd_coe_nat _).2 (k16Place_q_odd K v Ω Ω'))) n
        (levelCycEquivDeckMod (katoOddPlaceI K v Ω Ω') Pmod n (k16Place_hq K v Ω Ω') N htriv eN
          ePmod (deckGamma n χ) hPdeck z) :=
  k16Place_levelCycEquivDeckMod_frob_sub_qinv K v Ω Ω' Pmod n b Fr _ N htriv eN ePmod _ hPdeck Φ
    hΦ hFr (deckMod_hPmod_cycFrobUnit _ Pmod n hPdeck _ _ _
      (deckGamma_eq_cycFrob n χ _ _ ((Int.odd_coe_nat _).2 (k16Place_q_odd K v Ω Ω')) hχΦ)) z

/-- **The level Frobenius statement for `N = T/2ⁿT` with the coefficient mod `2ⁿ`** (deck mod
form of `k16Place_levelCycEquiv_frob_sub_tate`): in the coordinates `tateCoordEquiv b n` and
`ePmod`, `Φ - 1` on `W(T/2ⁿT ⊗ P_mod)` is `-cycConeN b (k16PlaceQinvZ2 • Fr₀) σ n`, with `hPmod`
stated directly on `ℤ/2ⁿ[Γ_n]` (no `intToLevel`). -/
theorem k16Place_levelCycEquivDeckMod_frob_sub_tate
    (Pmod : DiscMod (katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω'))
    {T : Type} [AddCommGroup T] [Module ℤ_[2] T]
    (ρT : katoOddPlaceD K v Ω Ω' →* AddMonoid.End T) (hT : IsTwoAdicContinuous ρT)
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ_[2] T) (Fr₀ : T →ₗ[ℤ_[2]] T)
    (n : ℕ) (σ : cycIwasawaRingˣ)
    (htriv : ∀ (g : katoOddPlaceI K v Ω Ω') (m : (tateLevel ρT hT n).obj.V), g • m = m)
    (ePmod : Pmod.obj.V ≃+ cycLevel n)
    (γ : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω' → CycGroup n)
    (hdeck : IsModDeckAction Pmod ePmod γ)
    (Φ : katoOddPlaceD K v Ω Ω')
    (hΦ : (Φ : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω') = katoOddPlaceFrob K v Ω Ω')
    (hfrob : ∀ x : T, ρT Φ x = Fr₀ x)
    (hPmod : ∀ p : Pmod.obj.V, ePmod ((Pmod.obj.ρ (Φ : katoOddPlaceD K v Ω Ω' ⧸
        katoOddPlaceI K v Ω Ω')).asHom.hom p) =
      seqRingLimProj cycTransition n ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) * ePmod p)
    (z : (subgroupCoh (katoOddPlaceI K v Ω Ω') 1
      (levelTwist (katoOddPlaceI K v Ω Ω') Pmod (tateLevel ρT hT n))).obj.V) :
    levelCycEquivDeckMod (katoOddPlaceI K v Ω Ω') Pmod n (k16Place_hq K v Ω Ω')
        (tateLevel ρT hT n) htriv (tateCoordEquiv b n) ePmod γ hdeck
        (((subgroupCoh (katoOddPlaceI K v Ω Ω') 1
          (levelTwist (katoOddPlaceI K v Ω Ω') Pmod (tateLevel ρT hT n))).obj.ρ
          (Φ : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω')).asHom.hom z - z) =
      -cycConeN b (k16PlaceQinvZ2 K v • Fr₀) σ n
        (levelCycEquivDeckMod (katoOddPlaceI K v Ω Ω') Pmod n (k16Place_hq K v Ω Ω')
          (tateLevel ρT hT n) htriv (tateCoordEquiv b n) ePmod γ hdeck z) :=
  k16Place_levelCycEquivDeckMod_frob_sub_qinv K v Ω Ω' Pmod n b (k16PlaceQinvZ2 K v • Fr₀) σ
    (tateLevel ρT hT n) htriv (tateCoordEquiv b n) ePmod γ hdeck Φ hΦ
    (k16Tate_hFr_levelQinv ρT hT hfrob b _ n) hPmod z

/-- **`N = T/2ⁿT` and the concrete deck coefficient mod `2ⁿ`**: `hPmod` derived from the deck
hypothesis for `χ` and `χ Φ = #κ`; `Φ - 1 ↦ -cycConeN b (k16PlaceQinvZ2 • Fr₀) σ_{#κ} n`. -/
theorem k16Place_levelCycEquivDeckMod_frob_sub_tate_deck
    (Pmod : DiscMod (katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω'))
    {T : Type} [AddCommGroup T] [Module ℤ_[2] T]
    (ρT : katoOddPlaceD K v Ω Ω' →* AddMonoid.End T) (hT : IsTwoAdicContinuous ρT)
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ_[2] T) (Fr₀ : T →ₗ[ℤ_[2]] T)
    (n : ℕ)
    (htriv : ∀ (g : katoOddPlaceI K v Ω Ω') (m : (tateLevel ρT hT n).obj.V), g • m = m)
    (ePmod : Pmod.obj.V ≃+ cycLevel n)
    (χ : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω' →* (ZMod (2 ^ (n + 2)))ˣ)
    (hPdeck : IsModDeckAction Pmod ePmod (deckGamma n χ))
    (Φ : katoOddPlaceD K v Ω Ω')
    (hΦ : (Φ : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω') = katoOddPlaceFrob K v Ω Ω')
    (hfrob : ∀ x : T, ρT Φ x = Fr₀ x)
    (hχΦ : (χ (Φ : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω') : ZMod (2 ^ (n + 2))) =
      Nat.card (ResidueField (katoOddPlaceLocalRing K v)))
    (z : (subgroupCoh (katoOddPlaceI K v Ω Ω') 1
      (levelTwist (katoOddPlaceI K v Ω Ω') Pmod (tateLevel ρT hT n))).obj.V) :
    levelCycEquivDeckMod (katoOddPlaceI K v Ω Ω') Pmod n (k16Place_hq K v Ω Ω')
        (tateLevel ρT hT n) htriv (tateCoordEquiv b n) ePmod (deckGamma n χ) hPdeck
        (((subgroupCoh (katoOddPlaceI K v Ω Ω') 1
          (levelTwist (katoOddPlaceI K v Ω Ω') Pmod (tateLevel ρT hT n))).obj.ρ
          (Φ : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω')).asHom.hom z - z) =
      -cycConeN b (k16PlaceQinvZ2 K v • Fr₀)
          (cycFrobUnit (Nat.card (ResidueField (katoOddPlaceLocalRing K v)) : ℤ)
            ((Int.odd_coe_nat _).2 (k16Place_q_odd K v Ω Ω'))) n
        (levelCycEquivDeckMod (katoOddPlaceI K v Ω Ω') Pmod n (k16Place_hq K v Ω Ω')
          (tateLevel ρT hT n) htriv (tateCoordEquiv b n) ePmod (deckGamma n χ) hPdeck z) :=
  k16Place_levelCycEquivDeckMod_frob_sub_tate K v Ω Ω' Pmod ρT hT b Fr₀ n _ htriv ePmod _ hPdeck
    Φ hΦ hfrob (deckMod_hPmod_cycFrobUnit _ Pmod n hPdeck _ _ _
      (deckGamma_eq_cycFrob n χ _ _ ((Int.odd_coe_nat _).2 (k16Place_q_odd K v Ω Ω')) hχΦ)) z

end Place

end ZInQ.Contrib.K16LocalCone
