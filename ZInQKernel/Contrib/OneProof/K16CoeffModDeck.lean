import ZInQKernel.Contrib.OneProof.K16CoeffFrobenius
import ZInQKernel.Contrib.OneProof.K16PCoeffModPlace

/-! # The `P`-coefficient of the concrete system in the mod-`2ⁿ` deck shape of the local cone

Let `v` be a deleted odd place and let `Em : OddPlaceEmbedding v Ω Ω' Qb` be given. The coefficient
`concPd Em n` is `res_{D_v} ℤ/2ⁿ[Γ_n]` with the inverse deck action, descended to `D_v ⧸ I_v`. This
file states its properties in the hypothesis shapes of the mod-`2ⁿ` local-cone files.

* `concEPmod Em n : (concPd Em n).obj.V ≃+ cycLevel n` is the underlying group-ring element.
* `concPd_isModDeckAction`: `IsModDeckAction (concPd Em n) (concEPmod Em n)
  (deckGamma n (concDeckChar Em n))`.
* `concDeckChar_frob'` is `hχΦ`: `χ(Φ) = Nat.card κ(v)`.
* `conc_hPmod_frob` is `hPmod`: `Φ` acts as multiplication by the level-`n` image of `σ_q⁻¹`,
  `σ_q = cycFrobUnit q`.
* `conc_hcPmod` is `hcPmod`: `ePmod k (πP p) = cycTransition k (ePmod (k + 1) p)`.
* `conc_levelCycEquivDeckMod_frob_sub_tate_deck` applies the local-cone statement
  `k16Place_levelCycEquivDeckMod_frob_sub_tate_deck` with `Pmod = concPd Em n`. The `T`-side
  data stay as in that statement.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open IsLocalRing NumberField
open ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even
  ZInQ.Contrib.HochschildSerre ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.K16LocalCone

noncomputable section

namespace ZInQ.Contrib.K16CoeffSheaf

section ModDeck

variable {M : ℕ} [NeZero M] {v : oddClosedSupport ℚ M}
  {Ω : Type} [Field Ω] [Algebra (katoOddPlaceLocalRing ℚ v) Ω]
  [Algebra (ResidueField (katoOddPlaceLocalRing ℚ v)) Ω]
  [IsScalarTower (katoOddPlaceLocalRing ℚ v) (ResidueField (katoOddPlaceLocalRing ℚ v)) Ω]

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra
  katoGapAResidueTowerAlgebra katoGapAResidueAlgebra

variable {Ω' : Type} [Field Ω'] [Algebra (FractionRing (katoOddPlaceStrict ℚ v Ω)) Ω']
  [Algebra (FractionRing (katoOddPlaceLocalRing ℚ v)) Ω']
  [IsScalarTower (FractionRing (katoOddPlaceLocalRing ℚ v))
    (FractionRing (katoOddPlaceStrict ℚ v Ω)) Ω']
  [Algebra (katoOddPlaceStrict ℚ v Ω) Ω']
  [IsScalarTower (katoOddPlaceStrict ℚ v Ω) (FractionRing (katoOddPlaceStrict ℚ v Ω)) Ω']
  [IsSepClosure (ResidueField (katoOddPlaceLocalRing ℚ v)) Ω]
  [IsSepClosure (FractionRing (katoOddPlaceStrict ℚ v Ω)) Ω']
  [IsSepClosed Ω] [Algebra.IsSeparable (ResidueField (katoOddPlaceHensel ℚ v)) Ω]
  (Em : OddPlaceEmbedding v Ω Ω' Qb)

/-- **`ePmod`**: the underlying group-ring element of `P_n = ℤ/2ⁿ[Γ_n]`. -/
def concEPmod (n : ℕ) : (concPd Em n).obj.V ≃+ cycLevel n where
  toFun x := cycLevelDeck.val (Qbar := Qb) x
  invFun y := cycLevelDeck.mk (Qbar := Qb) y
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

omit [IsSepClosed Ω] [Algebra.IsSeparable (ResidueField (katoOddPlaceHensel ℚ v)) Ω] in
theorem concEPmod_apply (n : ℕ) (x : (concPd Em n).obj.V) :
    concEPmod Em n x = cycLevelDeck.val (Qbar := Qb) x := rfl

omit [IsSepClosed Ω] [Algebra.IsSeparable (ResidueField (katoOddPlaceHensel ℚ v)) Ω] in
/-- **`hPdeck`, mod shape**: `concPd Em n` is the inverse deck module of `concDeckChar Em n`. -/
theorem concPd_isModDeckAction (n : ℕ) :
    IsModDeckAction (concPd Em n) (concEPmod Em n) (deckGamma n (concDeckChar Em n)) := by
  intro g y
  induction g using QuotientGroup.induction_on with
  | H d => rfl

omit [IsSepClosed Ω] [Algebra.IsSeparable (ResidueField (katoOddPlaceHensel ℚ v)) Ω] in
/-- **`hχΦ`** in the local cone's shape. -/
theorem concDeckChar_frob' (Φ : katoOddPlaceD ℚ v Ω Ω')
    (hΦ : (Φ : katoOddPlaceD ℚ v Ω Ω' ⧸ katoOddPlaceI ℚ v Ω Ω') = katoOddPlaceFrob ℚ v Ω Ω')
    (n : ℕ) :
    (concDeckChar Em n (Φ : katoOddPlaceD ℚ v Ω Ω' ⧸ katoOddPlaceI ℚ v Ω Ω') :
      ZMod (2 ^ (n + 2))) = Nat.card (ResidueField (katoOddPlaceLocalRing ℚ v)) :=
  concDeckChar_frob Em Φ hΦ n

omit [IsSepClosed Ω] [Algebra.IsSeparable (ResidueField (katoOddPlaceHensel ℚ v)) Ω] in
/-- **`hPmod`** (Frobenius form, mod shape): `Φ` acts on `concPd Em n` as multiplication by the
level-`n` image of `σ_q⁻¹`. -/
theorem conc_hPmod_frob (Φ : katoOddPlaceD ℚ v Ω Ω')
    (hΦ : (Φ : katoOddPlaceD ℚ v Ω Ω' ⧸ katoOddPlaceI ℚ v Ω Ω') = katoOddPlaceFrob ℚ v Ω Ω')
    (hq : Odd ((Nat.card (ResidueField (katoOddPlaceLocalRing ℚ v)) : ℕ) : ℤ)) (n : ℕ) :
    ∀ p : (concPd Em n).obj.V,
      concEPmod Em n (((concPd Em n).obj.ρ (Φ : katoOddPlaceD ℚ v Ω Ω' ⧸
          katoOddPlaceI ℚ v Ω Ω')).asHom.hom p) =
        seqRingLimProj cycTransition n
            (((cycFrobUnit ((Nat.card (ResidueField (katoOddPlaceLocalRing ℚ v)) : ℕ) : ℤ) hq)⁻¹ :
              cycIwasawaRingˣ) : cycIwasawaRing) * concEPmod Em n p :=
  fun p => conc_hP_frob Em Φ hΦ hq n p

omit [IsSepClosed Ω] [Algebra.IsSeparable (ResidueField (katoOddPlaceHensel ℚ v)) Ω] in
/-- **`hcPmod`**: the transitions of `concPd` are the reductions `cycTransition`. -/
theorem conc_hcPmod :
    ∀ k p, concEPmod Em k ((concπP Em k).hom.hom.hom p) = cycTransition k (concEPmod Em (k + 1) p) :=
  fun k p => conc_hcP Em k p

attribute [local instance] k16Place_compactSpace k16Place_t2Space
  k16Place_totallyDisconnectedSpace

omit [IsSepClosed Ω] [Algebra.IsSeparable (ResidueField (katoOddPlaceHensel ℚ v)) Ω] in
/-- **The level Frobenius statement for the concrete `P`-coefficient**:
`k16Place_levelCycEquivDeckMod_frob_sub_tate_deck` with `Pmod = concPd Em n`,
`ePmod = concEPmod Em n`, `χ = concDeckChar Em n`; `hPdeck` and `hχΦ` are discharged. -/
theorem conc_levelCycEquivDeckMod_frob_sub_tate_deck
    {T : Type} [AddCommGroup T] [Module ℤ_[2] T]
    (ρT : katoOddPlaceD ℚ v Ω Ω' →* AddMonoid.End T) (hT : IsTwoAdicContinuous ρT)
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ_[2] T) (Fr₀ : T →ₗ[ℤ_[2]] T)
    (n : ℕ)
    (htriv : ∀ (g : katoOddPlaceI ℚ v Ω Ω') (m : (tateLevel ρT hT n).obj.V), g • m = m)
    (Φ : katoOddPlaceD ℚ v Ω Ω')
    (hΦ : (Φ : katoOddPlaceD ℚ v Ω Ω' ⧸ katoOddPlaceI ℚ v Ω Ω') = katoOddPlaceFrob ℚ v Ω Ω')
    (hfrob : ∀ x : T, ρT Φ x = Fr₀ x)
    (z : (subgroupCoh (katoOddPlaceI ℚ v Ω Ω') 1
      (levelTwist (katoOddPlaceI ℚ v Ω Ω') (concPd Em n) (tateLevel ρT hT n))).obj.V) :
    levelCycEquivDeckMod (katoOddPlaceI ℚ v Ω Ω') (concPd Em n) n (k16Place_hq ℚ v Ω Ω')
        (tateLevel ρT hT n) htriv (tateCoordEquiv b n) (concEPmod Em n)
        (deckGamma n (concDeckChar Em n)) (concPd_isModDeckAction Em n)
        (((subgroupCoh (katoOddPlaceI ℚ v Ω Ω') 1
          (levelTwist (katoOddPlaceI ℚ v Ω Ω') (concPd Em n) (tateLevel ρT hT n))).obj.ρ
          (Φ : katoOddPlaceD ℚ v Ω Ω' ⧸ katoOddPlaceI ℚ v Ω Ω')).asHom.hom z - z) =
      -cycConeN b (k16PlaceQinvZ2 ℚ v • Fr₀)
          (cycFrobUnit (Nat.card (ResidueField (katoOddPlaceLocalRing ℚ v)) : ℤ)
            ((Int.odd_coe_nat _).2 (k16Place_q_odd ℚ v Ω Ω'))) n
        (levelCycEquivDeckMod (katoOddPlaceI ℚ v Ω Ω') (concPd Em n) n (k16Place_hq ℚ v Ω Ω')
          (tateLevel ρT hT n) htriv (tateCoordEquiv b n) (concEPmod Em n)
          (deckGamma n (concDeckChar Em n)) (concPd_isModDeckAction Em n) z) :=
  k16Place_levelCycEquivDeckMod_frob_sub_tate_deck ℚ v Ω Ω' (concPd Em n) ρT hT b Fr₀ n htriv
    (concEPmod Em n) (concDeckChar Em n) (concPd_isModDeckAction Em n) Φ hΦ hfrob
    (concDeckChar_frob' Em Φ hΦ n) z

end ModDeck

end ZInQ.Contrib.K16CoeffSheaf
