import ZInQKernel.Contrib.OneProof.K16CoeffTate
import ZInQKernel.Contrib.OneProof.RC.Even.EllMilneLiterature
import ZInQKernel.Contrib.OneProof.K16UnramInertia

/-! # From the elliptic-curve literature nodes to the curve inputs at a deleted odd place

Notation: `v` is a deleted odd place of `ℚ`, `q = #κ(v)`, `Em : OddPlaceEmbedding v Ω Ω' Qb` with
`Qb = AlgebraicClosure ℚ`, and `O = O_{Ω'}` is the integral closure of the strict henselization
in `Ω'`.

* `concQ_prime`: `q` is prime. The integers surject onto `κ(v)`, so `κ(v) ≅ ℤ/char`.
* `concFrobPrime Em`: the prime `𝔓 = ε⁻¹(𝔪_O)` of `integralClosure ℤ Qb`. It contains `q`
  (`concFrobPrime_q_mem`): `q` vanishes in `κ(v)` and `R → R^sh → O` are local homomorphisms.
* **`conc_isGalArithFrobAt'`**: for `Φ ∈ D_v` lifting the arithmetic Frobenius,
  `IsGalArithFrobAt Qb (Em.ρ Φ) q`, with `𝔓 = concFrobPrime Em`.
  - Proof: for integral `x`, `ε(ρ_v Φ x) = Φ(ε x)`, and `Φ y ≡ y ^ q` modulo `𝔪_O` for `y ∈ O`
    (`k16Place_hres`).
  - **`conc_isGalArithFrobAt`** is the case `Φ = k16PlaceFrobLift`.
* `conc_inertia_mod`: for `σ ∈ I_v` and integral `x`, `ρ_v σ x ≡ x` modulo `𝔓`. This holds because
  `σ` acts trivially on the residue field of `O`.
* **`conc_inertia_fix_unramified`** (item (ii)): every `σ ∈ I_v` fixes, through `ρ_v`, every finite
  normal subextension `L ⊆ Qb` that is unramified at `q`. This follows from `conc_inertia_mod` and
  `fix_of_inertia_of_unramified`.
* **`conc_nos_of_milne81`**: from `MilneEC2Prop81 E S` and `q ∉ S`, inertia acts trivially on every
  `T/2ⁿT`. This is the `nos` field for `ρT = concρT`.
* **`conc_charpoly_of_milne83`**: from `MilneEC2Prop83 W S` with `W.map = E` and `q ∉ S`,
  `charpoly(concFr₀) = X² − a_q X + q`. This is the `charpoly` field.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open IsLocalRing NumberField Polynomial
open ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even
  ZInQ.Contrib.HochschildSerre ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.K16LocalCone

noncomputable section

namespace ZInQ.Contrib.K16CoeffSheaf

section Prime

/-- A finite field onto which the integers surject has prime cardinality. -/
theorem natCard_prime_of_intCast_surjective (F : Type) [Field F] [Finite F]
    (h : Function.Surjective (Int.castRingHom F)) : (Nat.card F).Prime := by
  have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  have : Fact (ringChar F).Prime := ⟨hp⟩
  have hs : Function.Surjective (ZMod.castHom (dvd_refl (ringChar F)) F) := by
    intro y
    obtain ⟨n, rfl⟩ := h y
    exact ⟨n, by simp⟩
  have hb : Function.Bijective (ZMod.castHom (dvd_refl (ringChar F)) F) :=
    ⟨(ZMod.castHom (dvd_refl (ringChar F)) F).injective, hs⟩
  rw [← Nat.card_eq_of_bijective _ hb, Nat.card_zmod]
  exact hp

variable {M : ℕ} [NeZero M] (v : oddClosedSupport ℚ M)

/-- **`q = #κ(v)` is prime** at a deleted odd place of `ℚ`. -/
theorem concQ_prime : (Nat.card (ResidueField (katoOddPlaceLocalRing ℚ v))).Prime := by
  apply natCard_prime_of_intCast_surjective
  intro y
  obtain ⟨x, rfl⟩ := (katoOddPlaceQuotientEquiv ℚ v).surjective y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨Rat.ringOfIntegersEquiv a, ?_⟩
  have ha : ((Rat.ringOfIntegersEquiv a : ℤ) : 𝓞 ℚ) = a := by
    rw [← map_intCast Rat.ringOfIntegersEquiv.symm, Int.cast_id, RingEquiv.symm_apply_apply]
  calc Int.castRingHom _ (Rat.ringOfIntegersEquiv a) =
        katoOddPlaceQuotientEquiv ℚ v
          (Ideal.Quotient.mk _ ((Rat.ringOfIntegersEquiv a : ℤ) : 𝓞 ℚ)) := by
        rw [map_intCast, map_intCast, eq_intCast]
    _ = _ := by rw [ha]

end Prime

section Place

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
  (Em : OddPlaceEmbedding v Ω Ω' Qb)

/-- Integral elements of `Qb` land in `O` under `ε`. -/
theorem conc_ε_mem (x : integralClosure ℤ Qb) :
    Em.ε (x : Qb) ∈ StrictHenselizationGalois.integralClosureValuationSubring
      (katoOddPlaceLocalRing ℚ v) Ω (FractionRing (katoOddPlaceStrict ℚ v Ω)) Ω' := by
  rw [StrictHenselizationGalois.mem_integralClosureValuationSubring_iff]
  exact (x.2.map Em.ε.toIntAlgHom).tower_top

/-- `ε` restricted to the integral closure of `ℤ`, with values in `O`. -/
def concεO : integralClosure ℤ Qb →+* StrictHenselizationGalois.integralClosureValuationSubring
    (katoOddPlaceLocalRing ℚ v) Ω (FractionRing (katoOddPlaceStrict ℚ v Ω)) Ω' :=
  (Em.ε.comp (algebraMap (integralClosure ℤ Qb) Qb)).codRestrict _ (conc_ε_mem Em)

theorem concεO_coe (x : integralClosure ℤ Qb) : (concεO Em x : Ω') = Em.ε (x : Qb) := rfl

/-- **The prime `𝔓 = ε⁻¹(𝔪_O)`** of the integral closure of `ℤ` in `Qb`. -/
def concFrobPrime : Ideal (integralClosure ℤ Qb) :=
  (maximalIdeal (StrictHenselizationGalois.integralClosureValuationSubring
    (katoOddPlaceLocalRing ℚ v) Ω (FractionRing (katoOddPlaceStrict ℚ v Ω)) Ω')).comap (concεO Em)

theorem concFrobPrime_isPrime : (concFrobPrime Em).IsPrime :=
  Ideal.comap_isPrime _ _

theorem mem_concFrobPrime (x : integralClosure ℤ Qb) :
    x ∈ concFrobPrime Em ↔
      (StrictHenselizationGalois.integralClosureValuationSubring (katoOddPlaceLocalRing ℚ v) Ω
        (FractionRing (katoOddPlaceStrict ℚ v Ω)) Ω').valuation (Em.ε (x : Qb)) < 1 := by
  rw [concFrobPrime, Ideal.mem_comap, ValuationSubring.valuation_lt_one_iff]
  rfl

/-- **`q ∈ 𝔓`.** -/
theorem concFrobPrime_q_mem :
    (((Nat.card (ResidueField (katoOddPlaceLocalRing ℚ v)) : ℕ) : ℤ) : integralClosure ℤ Qb) ∈
      concFrobPrime Em := by
  have hκ : ((Nat.card (ResidueField (katoOddPlaceLocalRing ℚ v)) : ℕ) :
      ResidueField (katoOddPlaceLocalRing ℚ v)) = 0 := by
    have := Fintype.ofFinite (ResidueField (katoOddPlaceLocalRing ℚ v))
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.cast_card_eq_zero _
  have hR : ¬ IsUnit ((Nat.card (ResidueField (katoOddPlaceLocalRing ℚ v)) : ℕ) :
      katoOddPlaceLocalRing ℚ v) := by
    have hm : ((Nat.card (ResidueField (katoOddPlaceLocalRing ℚ v)) : ℕ) :
        katoOddPlaceLocalRing ℚ v) ∈ maximalIdeal (katoOddPlaceLocalRing ℚ v) := by
      rw [← residue_eq_zero_iff, map_natCast]
      exact hκ
    exact mem_nonunits_iff.mp ((mem_maximalIdeal _).mp hm)
  have hS : ¬ IsUnit ((Nat.card (ResidueField (katoOddPlaceLocalRing ℚ v)) : ℕ) :
      katoOddPlaceStrict ℚ v Ω) := fun hu => hR (by
    rw [← map_natCast (algebraMap (katoOddPlaceLocalRing ℚ v) (katoOddPlaceStrict ℚ v Ω))] at hu
    exact (isUnit_map_iff _ _).mp hu)
  have hO : ¬ IsUnit ((Nat.card (ResidueField (katoOddPlaceLocalRing ℚ v)) : ℕ) :
      StrictHenselizationGalois.integralClosureValuationSubring
      (katoOddPlaceLocalRing ℚ v) Ω (FractionRing (katoOddPlaceStrict ℚ v Ω)) Ω') := fun hu => hS (by
    rw [← map_natCast (StrictHenselizationGalois.toO (katoOddPlaceLocalRing ℚ v) Ω
      (FractionRing (katoOddPlaceStrict ℚ v Ω)) Ω')] at hu
    exact (isUnit_map_iff _ _).mp hu)
  rw [concFrobPrime, Ideal.mem_comap, Int.cast_natCast, map_natCast]
  exact (mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr hO)

/-- **The Frobenius lift is an arithmetic Frobenius at `q`**, for any lift `Φ`. -/
theorem conc_isGalArithFrobAt' (Φ : katoOddPlaceD ℚ v Ω Ω')
    (hΦ : (Φ : katoOddPlaceD ℚ v Ω Ω' ⧸ katoOddPlaceI ℚ v Ω Ω') = katoOddPlaceFrob ℚ v Ω Ω') :
    IsGalArithFrobAt Qb (Em.ρ Φ) (Nat.card (ResidueField (katoOddPlaceLocalRing ℚ v))) := by
  refine ⟨concFrobPrime Em, concFrobPrime_isPrime Em, concFrobPrime_q_mem Em, fun x => ?_⟩
  let y : integralClosure ℤ Qb :=
    ⟨Em.ρ Φ (x : Qb), x.2.map (Em.ρ Φ).toAlgHom.toRingHom.toIntAlgHom⟩
  refine ⟨y, rfl, (mem_concFrobPrime Em _).mpr ?_⟩
  have h := k16Place_hres ℚ v Ω Ω' Φ hΦ (Em.ε (x : Qb)) (conc_ε_mem Em x)
  change (StrictHenselizationGalois.integralClosureValuationSubring (katoOddPlaceLocalRing ℚ v) Ω
    (FractionRing (katoOddPlaceStrict ℚ v Ω)) Ω').valuation
      (Em.ε (Em.ρ Φ (x : Qb) - (x : Qb) ^ Nat.card (ResidueField (katoOddPlaceLocalRing ℚ v)))) < 1
  rw [map_sub, map_pow, Em.hρε, katoOddPlaceDecompEquiv_symm_apply]
  exact h

/-- **`IsGalArithFrobAt` for `k16PlaceFrobLift`.** -/
theorem conc_isGalArithFrobAt :
    IsGalArithFrobAt Qb (Em.ρ (k16PlaceFrobLift ℚ v Ω Ω'))
      (Nat.card (ResidueField (katoOddPlaceLocalRing ℚ v))) :=
  conc_isGalArithFrobAt' Em _ (k16PlaceFrobLift_mk ℚ v Ω Ω')

/-- **Inertia acts trivially modulo `𝔓`.** -/
theorem conc_inertia_mod (σ : katoOddPlaceD ℚ v Ω Ω') (hσ : σ ∈ katoOddPlaceI ℚ v Ω Ω')
    (x : integralClosure ℤ Qb) : ∃ y : integralClosure ℤ Qb,
      (y : Qb) = Em.ρ σ (x : Qb) ∧ y - x ∈ concFrobPrime Em := by
  refine ⟨⟨Em.ρ σ (x : Qb), x.2.map (Em.ρ σ).toAlgHom.toRingHom.toIntAlgHom⟩, rfl, ?_⟩
  have hg : MulSemiringAction.toRingAut (katoOddPlaceD ℚ v Ω Ω')
      (ResidueField (StrictHenselizationGalois.integralClosureValuationSubring
        (katoOddPlaceLocalRing ℚ v) Ω (FractionRing (katoOddPlaceStrict ℚ v Ω)) Ω')) σ = 1 := hσ
  have hres : residue _ (σ • concεO Em x) = residue _ (concεO Em x) := by
    rw [ResidueField.residue_smul]
    exact congrArg (fun e : RingAut _ => e (residue _ (concεO Em x))) hg
  have hm : σ • concεO Em x - concεO Em x ∈ maximalIdeal
      (StrictHenselizationGalois.integralClosureValuationSubring
        (katoOddPlaceLocalRing ℚ v) Ω (FractionRing (katoOddPlaceStrict ℚ v Ω)) Ω') := by
    rw [← residue_eq_zero_iff, map_sub, hres, sub_self]
  rw [concFrobPrime, Ideal.mem_comap]
  convert hm using 1
  apply Subtype.ext
  change Em.ε (Em.ρ σ (x : Qb) - (x : Qb)) = _
  rw [map_sub, Em.hρε, katoOddPlaceDecompEquiv_symm_apply]
  rfl

/-- **(ii) Inertia fixes unramified subextensions**: for `σ ∈ I_v`, `ρ_v σ` fixes every finite
normal `L ⊆ Qb` unramified at `q`. -/
theorem conc_inertia_fix_unramified (σ : katoOddPlaceD ℚ v Ω Ω') (hσ : σ ∈ katoOddPlaceI ℚ v Ω Ω')
    (L : IntermediateField ℚ Qb) [FiniteDimensional ℚ L] [Normal ℚ L]
    (hL : ∀ P : Ideal (NumberField.RingOfIntegers L), P.IsPrime →
      P.LiesOver (Ideal.span {((Nat.card (ResidueField (katoOddPlaceLocalRing ℚ v)) : ℕ) : ℤ)}) →
        Ideal.ramificationIdx P ℤ = 1) :
    ∀ z ∈ L, Em.ρ σ z = z :=
  fix_of_inertia_of_unramified (Em.ρ σ) _ (concQ_prime v) (concFrobPrime Em)
    (concFrobPrime_isPrime Em) (concFrobPrime_q_mem Em) (conc_inertia_mod Em σ hσ) L hL

/-- **`nos` from `MilneEC2Prop81`**: at `q ∉ S`, inertia acts trivially on every `T/2ⁿT`. -/
theorem conc_nos_of_milne81 (E : WeierstrassCurve ℚ) [E.IsElliptic] (S : Finset ℕ)
    (hM : MilneEC2Prop81 E S) (hq : Nat.card (ResidueField (katoOddPlaceLocalRing ℚ v)) ∉ S) :
    ∀ n : ℕ, ∀ σ ∈ katoOddPlaceI ℚ v Ω Ω', ∀ x : ellTate E Qb,
      (concρT E Em) σ x - x ∈ twoPowSub (ellTate E Qb) n := by
  intro n σ hσ x
  have hfix := conc_inertia_fix_unramified Em σ hσ (ellTorsionField E Qb n)
    (hM n _ (concQ_prime v) hq)
  rw [twoPowSub, ← ker_ellTateProj, AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
  change ellTateProj E Qb n (ellTateRep E Qb (Em.ρ σ) x) = _
  rw [ellTateProj_ellTateRep]
  exact ell_smul_eq_self_of_forall_mem E Qb hfix _

/-- **`charpoly` from `MilneEC2Prop83`**: at `q ∉ S`, for an integral model `W` of `E`,
`charpoly(concFr₀ Φ) = X² − a_q X + q`, `Φ = k16PlaceFrobLift`. -/
theorem conc_charpoly_of_milne83 (E : WeierstrassCurve ℚ) [E.IsElliptic] (W : WeierstrassCurve ℤ)
    [(W.map (Int.castRingHom ℚ)).IsElliptic] (hW : W.map (Int.castRingHom ℚ) = E)
    (S : Finset ℕ) (hM : MilneEC2Prop83 W S)
    (hq : Nat.card (ResidueField (katoOddPlaceLocalRing ℚ v)) ∉ S) :
    (concFr₀ E Em (k16PlaceFrobLift ℚ v Ω Ω')).charpoly =
      X ^ 2 - C (((ellTraceOfFrob W (Nat.card (ResidueField (katoOddPlaceLocalRing ℚ v))) : ℤ)) :
        ℤ_[2]) * X + C (((Nat.card (ResidueField (katoOddPlaceLocalRing ℚ v)) : ℕ)) : ℤ_[2]) := by
  subst hW
  exact ellTateRep_charpoly_of_milne W S hM (concQ_prime v) hq _ (conc_isGalArithFrobAt Em)

end Place

end ZInQ.Contrib.K16CoeffSheaf
