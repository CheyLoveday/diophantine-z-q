import ZInQKernel.Contrib.OneProof.K16CoeffConcrete
import ZInQKernel.Contrib.OneProof.K16PlaceFrobLift
import ZInQKernel.Contrib.OneProof.K16CycProjBridge
import ZInQKernel.Contrib.OneProof.IwasawaLimitCycFrob

/-! # The Frobenius at a deleted odd place on roots of unity and on `P_n`

Let `v` be a deleted odd place, `q = #κ(v)`, and `Φ ∈ D_v` a lift of the arithmetic Frobenius
(`(Φ : D_v ⧸ I_v) = katoOddPlaceFrob`, e.g. `k16PlaceFrobLift`).

* `katoOddPlaceFrob_twoPowRoot`: `Φ z = z ^ q` for every `2`-power root of unity `z ∈ Ω'`. Both
  `Φ z` and `z ^ q` are `2`-power roots of unity in the valuation ring `O_{Ω'}`, congruent modulo
  its maximal ideal by `k16Place_hres`. Their quotient has residue `1`, so it is `1`, since `2`
  is a unit in `O_{Ω'}`.
* `OddPlaceEmbedding.ρ_frob_twoPowRoot`: the same for `ρ_v(Φ)` on `Ω_K`, via `hρε`.
* For `Ω_K = Qbar`, the following hold:
  - `conc_cycCharMod_frob`: `κ(ρ_v Φ) = q` in `(ℤ/2^{n+2})ˣ`.
  - `conc_cycCharMod_inertia`: `κ ∘ ρ_v` is trivial on `I_v`.
  - `concDeckChar n : D_v ⧸ I_v →* (ℤ/2^{n+2})ˣ` is the induced character, with
    `concDeckChar_frob` (L4's `hχΦ`).
  - `conc_hPdeck`: `res P_n`, descended to `D_v ⧸ I_v`, is the inverse-deck module of
    `concDeckChar`; this is L4's `deckAct`.
  - `conc_cycCharLevel_frob`: `κ_n(ρ_v Φ) = cycFrob q n`.
  - `conc_hP_frob`: `Φ` acts on `P_n` as multiplication by the level-`n` image of `σ_q⁻¹`, with
    `σ_q = cycFrobUnit q`.
  - `conc_hcP`: the transitions of `P_n` are the group-ring reductions `cycTransition`.

These are the level-`n` (`ℤ/2ⁿ[Γ_n]`) forms. The integral forms with
`eP : P ≃+ MonoidAlgebra ℤ (CycGroup n)` follow by the adapter `intToLevel`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open IsLocalRing NumberField
open ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even
  ZInQ.Contrib.HochschildSerre ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.K16LocalCone

noncomputable section

namespace ZInQ.Contrib.K16CoeffSheaf

section Frob

variable {K : Type} [Field K] [NumberField K] {M : ℕ} [NeZero M] (v : oddClosedSupport K M)
  (Ω : Type) [Field Ω] [Algebra (katoOddPlaceLocalRing K v) Ω]
  [Algebra (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsScalarTower (katoOddPlaceLocalRing K v) (ResidueField (katoOddPlaceLocalRing K v)) Ω]

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra
  katoGapAResidueTowerAlgebra katoGapAResidueAlgebra

variable (Ω' : Type) [Field Ω'] [Algebra (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (FractionRing (katoOddPlaceLocalRing K v)) Ω']
  [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (katoOddPlaceStrict K v Ω) Ω']
  [IsScalarTower (katoOddPlaceStrict K v Ω) (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsSepClosure (FractionRing (katoOddPlaceStrict K v Ω)) Ω']

/-- **A Frobenius lift raises `2`-power roots of unity to the `q`-th power.** -/
theorem katoOddPlaceFrob_twoPowRoot (Φ : katoOddPlaceD K v Ω Ω')
    (hΦ : (Φ : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω') = katoOddPlaceFrob K v Ω Ω')
    (k : ℕ) (z : Ω') (hz : z ^ (2 ^ k) = 1) :
    (Φ : Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v))) z =
      z ^ Nat.card (ResidueField (katoOddPlaceLocalRing K v)) := by
  set O := StrictHenselizationGalois.integralClosureValuationSubring (katoOddPlaceLocalRing K v) Ω
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω'
  set q := Nat.card (ResidueField (katoOddPlaceLocalRing K v))
  have hmem : ∀ y : Ω', y ^ (2 ^ k) = 1 → y ∈ O := fun y hy => by
    rw [StrictHenselizationGalois.mem_integralClosureValuationSubring_iff]
    refine IsIntegral.of_pow (pow_pos two_pos k) ?_
    rw [hy]
    exact isIntegral_one
  have hzq : (z ^ q) ^ (2 ^ k) = 1 := by rw [← pow_mul, mul_comm, pow_mul, hz, one_pow]
  have hΦz : ((Φ : Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v))) z) ^ (2 ^ k) = 1 := by
    rw [← map_pow, hz, map_one]
  let a : O := ⟨_, hmem _ hΦz⟩
  let b : O := ⟨_, hmem _ hzq⟩
  have ha : a ^ (2 ^ k) = 1 := Subtype.ext (by
    rw [SubmonoidClass.coe_pow]
    exact hΦz)
  have hb : b ^ (2 ^ k) = 1 := Subtype.ext (by
    rw [SubmonoidClass.coe_pow]
    exact hzq)
  have h2 : IsUnit (2 : O) := by
    have h := (katoOddPlaceStrict_two_isUnit K v Ω).map (StrictHenselizationGalois.toO
      (katoOddPlaceLocalRing K v) Ω (FractionRing (katoOddPlaceStrict K v Ω)) Ω')
    rwa [map_ofNat, map_ofNat] at h
  have hval := k16Place_hres K v Ω Ω' Φ hΦ z (hmem z hz)
  have hres : residue O a = residue O b := by
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
    exact hval
  have hn : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hw : residue O (a * b ^ (2 ^ k - 1)) = 1 := by
    rw [map_mul, hres, ← map_mul, ← pow_succ', Nat.sub_add_cancel hn, hb, map_one]
  have hwk : (a * b ^ (2 ^ k - 1)) ^ 2 ^ k = 1 := by
    rw [mul_pow, ha, one_mul, ← pow_mul, mul_comm, pow_mul, hb, one_pow]
  have hw1 := eq_one_of_residue_eq_one_of_pow_two_pow h2 hw k hwk
  have hab : a = b := by
    calc a = a * b ^ 2 ^ k := by rw [hb, mul_one]
      _ = (a * b ^ (2 ^ k - 1)) * b := by rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]
      _ = b := by rw [hw1, one_mul]
  exact congrArg Subtype.val hab

variable {v Ω Ω'} {ΩK : Type} [Field ΩK] [Algebra K ΩK]

/-- **`ρ_v(Φ)` raises the `2`-power roots of unity of `Ω_K` to the `q`-th power.** -/
theorem OddPlaceEmbedding.ρ_frob_twoPowRoot (E : OddPlaceEmbedding v Ω Ω' ΩK)
    (Φ : katoOddPlaceD K v Ω Ω')
    (hΦ : (Φ : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω') = katoOddPlaceFrob K v Ω Ω')
    (k : ℕ) (y : ΩK) (hy : y ^ (2 ^ k) = 1) :
    E.ρ Φ y = y ^ Nat.card (ResidueField (katoOddPlaceLocalRing K v)) := by
  apply E.ε.injective
  rw [E.hρε, katoOddPlaceDecompEquiv_symm_apply, map_pow]
  exact katoOddPlaceFrob_twoPowRoot v Ω Ω' Φ hΦ k (E.ε y) (by rw [← map_pow, hy, map_one])

end Frob

section FrobQ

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

/-- `q = #κ(v)`. -/
abbrev concQ (v : oddClosedSupport ℚ M) : ℕ := Nat.card (ResidueField (katoOddPlaceLocalRing ℚ v))

omit [IsSepClosed Ω] [Algebra.IsSeparable (ResidueField (katoOddPlaceHensel ℚ v)) Ω] in
/-- **`κ(ρ_v Φ) = q`** in `(ℤ/2^{n+2})ˣ`. -/
theorem conc_cycCharMod_frob (Φ : katoOddPlaceD ℚ v Ω Ω')
    (hΦ : (Φ : katoOddPlaceD ℚ v Ω Ω' ⧸ katoOddPlaceI ℚ v Ω Ω') = katoOddPlaceFrob ℚ v Ω Ω')
    (n : ℕ) : ((cycCharMod Qb n (Em.ρ Φ) : (ZMod (2 ^ (n + 2)))ˣ) : ZMod (2 ^ (n + 2))) = concQ v := by
  have : NeZero ((2 ^ (n + 2) : ℕ) : Qb) := ⟨by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact pow_ne_zero _ two_ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Qb (2 ^ (n + 2))
  exact cycCharMod_eq_of_frob Qb n (Em.ρ Φ) hζ (concQ v)
    (Em.ρ_frob_twoPowRoot Φ hΦ (n + 2) ζ hζ.pow_eq_one)

omit [IsSepClosed Ω] [Algebra.IsSeparable (ResidueField (katoOddPlaceHensel ℚ v)) Ω] in
/-- **`κ ∘ ρ_v` is trivial on inertia** (mod `2^{n+2}`). -/
theorem conc_cycCharMod_inertia (n : ℕ) (i : katoOddPlaceD ℚ v Ω Ω')
    (hi : i ∈ katoOddPlaceI ℚ v Ω Ω') : cycCharMod Qb n (Em.ρ i) = 1 := by
  have : NeZero ((2 ^ (n + 2) : ℕ) : Qb) := ⟨by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact pow_ne_zero _ two_ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Qb (2 ^ (n + 2))
  have hσ : Em.ρ i ζ = ζ ^ (1 : ℕ) := by
    rw [pow_one]
    exact Em.ρ_fix_twoPowRoot i hi (n + 2) ζ hζ.pow_eq_one
  have h := cycCharMod_eq_of_frob Qb n (Em.ρ i) hζ 1 hσ
  exact Units.ext (by rw [h, Nat.cast_one, Units.val_one])

/-- **The cyclotomic character of `D_v ⧸ I_v`** mod `2^{n+2}`, through `ρ_v`. -/
def concDeckChar (n : ℕ) :
    katoOddPlaceD ℚ v Ω Ω' ⧸ katoOddPlaceI ℚ v Ω Ω' →* (ZMod (2 ^ (n + 2)))ˣ :=
  QuotientGroup.lift _ ((cycCharMod Qb n).comp Em.ρ) (fun i hi => by
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply]
    exact conc_cycCharMod_inertia Em n i hi)

omit [IsSepClosed Ω] [Algebra.IsSeparable (ResidueField (katoOddPlaceHensel ℚ v)) Ω] in
theorem concDeckChar_mk (n : ℕ) (g : katoOddPlaceD ℚ v Ω Ω') :
    concDeckChar Em n (g : katoOddPlaceD ℚ v Ω Ω' ⧸ katoOddPlaceI ℚ v Ω Ω') =
      cycCharMod Qb n (Em.ρ g) := rfl

omit [IsSepClosed Ω] [Algebra.IsSeparable (ResidueField (katoOddPlaceHensel ℚ v)) Ω] in
/-- **L4's `hχΦ`**: `χ(Φ) = q` for `χ = concDeckChar`. -/
theorem concDeckChar_frob (Φ : katoOddPlaceD ℚ v Ω Ω')
    (hΦ : (Φ : katoOddPlaceD ℚ v Ω Ω' ⧸ katoOddPlaceI ℚ v Ω Ω') = katoOddPlaceFrob ℚ v Ω Ω')
    (n : ℕ) :
    ((concDeckChar Em n (Φ : katoOddPlaceD ℚ v Ω Ω' ⧸ katoOddPlaceI ℚ v Ω Ω') :
      (ZMod (2 ^ (n + 2)))ˣ) : ZMod (2 ^ (n + 2))) = concQ v :=
  conc_cycCharMod_frob Em Φ hΦ n

omit [IsSepClosed Ω] [Algebra.IsSeparable (ResidueField (katoOddPlaceHensel ℚ v)) Ω] in
/-- **`hPdeck`** (level form): on `res P_n` descended to `D_v ⧸ I_v`, `g` acts by L4's inverse deck
action `deckAct n (concDeckChar n) g`. -/
theorem conc_hPdeck (n : ℕ) (g : katoOddPlaceD ℚ v Ω Ω' ⧸ katoOddPlaceI ℚ v Ω Ω')
    (x : cycLevelDeck Qb n) :
    cycLevelDeck.val (Qbar := Qb) (((concPd Em n).obj.ρ g).asHom.hom x) =
      deckAct n (concDeckChar Em n) g x.val := by
  induction g using QuotientGroup.induction_on with
  | H d => rfl

omit [IsSepClosed Ω] [Algebra.IsSeparable (ResidueField (katoOddPlaceHensel ℚ v)) Ω] in
/-- **`κ_n(ρ_v Φ) = cycFrob q n`.** -/
theorem conc_cycCharLevel_frob (Φ : katoOddPlaceD ℚ v Ω Ω')
    (hΦ : (Φ : katoOddPlaceD ℚ v Ω Ω' ⧸ katoOddPlaceI ℚ v Ω Ω') = katoOddPlaceFrob ℚ v Ω Ω')
    (hq : Odd ((concQ v : ℕ) : ℤ)) (n : ℕ) :
    cycCharLevel Qb n (Em.ρ Φ) = cycFrob ((concQ v : ℕ) : ℤ) hq n := by
  have : NeZero ((2 ^ (n + 2) : ℕ) : Qb) := ⟨by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact pow_ne_zero _ two_ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Qb (2 ^ (n + 2))
  exact cycCharLevel_eq_cycFrob Qb n (Em.ρ Φ) hζ (concQ v) hq
    (Em.ρ_frob_twoPowRoot Φ hΦ (n + 2) ζ hζ.pow_eq_one)

omit [IsSepClosed Ω] [Algebra.IsSeparable (ResidueField (katoOddPlaceHensel ℚ v)) Ω] in
/-- **`hP`, Frobenius form** (level form): `Φ` acts on `P_n` as multiplication by the level-`n`
image of `σ_q⁻¹`, `σ_q = cycFrobUnit q`. -/
theorem conc_hP_frob (Φ : katoOddPlaceD ℚ v Ω Ω')
    (hΦ : (Φ : katoOddPlaceD ℚ v Ω Ω' ⧸ katoOddPlaceI ℚ v Ω Ω') = katoOddPlaceFrob ℚ v Ω Ω')
    (hq : Odd ((concQ v : ℕ) : ℤ)) (n : ℕ) (x : cycLevelDeck Qb n) :
    cycLevelDeck.val (Qbar := Qb)
        (((concPd Em n).obj.ρ (Φ : katoOddPlaceD ℚ v Ω Ω' ⧸ katoOddPlaceI ℚ v Ω Ω')).asHom.hom x) =
      seqRingLimProj cycTransition n
          (((cycFrobUnit ((concQ v : ℕ) : ℤ) hq)⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) * x.val := by
  change MonoidAlgebra.single (cycCharLevel Qb n (Em.ρ Φ))⁻¹ 1 * x.val = _
  rw [conc_cycCharLevel_frob Em Φ hΦ hq n]
  rfl

omit [IsSepClosed Ω] [Algebra.IsSeparable (ResidueField (katoOddPlaceHensel ℚ v)) Ω] in
/-- **`hcP`** (level form): the transitions of `P_n` are the reductions `cycTransition`. -/
theorem conc_hcP (n : ℕ) (x : cycLevelDeck Qb (n + 1)) :
    cycLevelDeck.val (Qbar := Qb) ((concπP Em n).hom.hom.hom x) = cycTransition n x.val := rfl

end FrobQ

end ZInQ.Contrib.K16CoeffSheaf
