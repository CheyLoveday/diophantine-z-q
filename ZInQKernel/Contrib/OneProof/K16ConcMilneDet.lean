import ZInQKernel.Contrib.OneProof.K16ConcDet
import ZInQKernel.Contrib.OneProof.K16CoeffMilne
import ZInQKernel.Contrib.OneProof.K16QuadCharPlaceUnram
import ZInQKernel.Contrib.OneProof.K16LegendreFrob
import ZInQKernel.Contrib.OneProof.RC.Even.EllMilneConstrainedDefs

/-! # Local determinants of the concrete cone at good places, from Milne's nodes (generic curve)

For an elliptic `E/ℚ` with an integral model `W` (`W.map = E`), a finite set `S` with
`MilneEC2Prop81 E S` and `MilneEC2Prop83 W S`, and a quadratic character `χ = quadChar s`,
`s² = h ∈ ℤ` squarefree, the cone `C := katoK16ConeDataConcGen Ω Ω' E χ … R …` satisfies, at a
deleted odd place `v` with `q = #κ(v) ∉ S`:

* `katoK16ConcMilne_det_active`: `det (C.φ v) = 1` if `q ∣ h`;
* `katoK16ConcMilne_det_inactive`: `det (C.φ v) = algebraMap (katoEulerFactor a_q χ(ρ_v Φ) q)` if
  `q ∤ h`, with `a_q = ellTraceOfFrob W q`;
* `katoK16ConcMilne_det_inactive_legendre`: the same with `χ(ρ_v Φ)` replaced by the Legendre
  symbol `(h / q)` (`quadChar_eq_legendreSym` at the arithmetic Frobenius `ρ_v Φ`,
  `conc_isGalArithFrobAt`).

The curve inputs at `v` (`katoK16ConcMilne_curveInputs`) come from the coefficient lane's bridges
`conc_charpoly_of_milne83` and `conc_nos_of_milne81`, and the quadratic-character place data from
L4 (`k16CurveInputs_ofQuadChar_rat`, `k16QuadPlaceChar_unram_padic_rat`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open IsLocalRing NumberField Polynomial
open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.ProcyclicCohomology ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.TwistedCoefficients
  ZInQ.Contrib.K16Finiteness ZInQ.Contrib.K16LocalCone ZInQ.Contrib.TwoAdicCohomology
  ZInQ.Contrib.K16CoeffSheaf

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

section Prime

variable {M : ℕ} [NeZero M]

/-- `q = #κ(v)` lies in `v`. -/
theorem katoK16PlaceQ_mem (v : oddClosedSupport ℚ M) :
    ((Nat.card (ResidueField (katoOddPlaceLocalRing ℚ v)) : ℕ) : 𝓞 ℚ) ∈ v.1.asIdeal := by
  let κ := ResidueField (katoOddPlaceLocalRing ℚ v)
  have h0 : (katoOddPlaceQuotientEquiv ℚ v)
      (Ideal.Quotient.mk v.1.asIdeal ((Nat.card κ : ℕ) : 𝓞 ℚ)) = 0 := by
    rw [map_natCast, map_natCast]
    let : Fintype κ := Fintype.ofFinite κ
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.cast_card_eq_zero κ
  rw [map_eq_zero_iff _ (katoOddPlaceQuotientEquiv ℚ v).injective,
    Ideal.Quotient.eq_zero_iff_mem] at h0
  exact h0

/-- `v_p(h) = 0` for `p ∤ h`. -/
theorem padicValRat_intCast_eq_zero {p : ℕ} [Fact p.Prime] {h : ℤ} (hnd : ¬ (p : ℤ) ∣ h) :
    padicValRat p (h : ℚ) = 0 := by
  rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hnd, Nat.cast_zero]

/-- `v_p(h) = 1` for `p ∣ h`, `h` squarefree. -/
theorem padicValInt_eq_one_of_squarefree {p : ℕ} [hp : Fact p.Prime] {h : ℤ} (hsq : Squarefree h)
    (hd : (p : ℤ) ∣ h) : padicValInt p h = 1 := by
  have h0 : h ≠ 0 := hsq.ne_zero
  have hle : padicValInt p h ≤ 1 := by
    by_contra hlt
    push Not at hlt
    have h2 : (p : ℤ) ^ 2 ∣ h := (padicValInt_dvd_iff (p := p) 2 h).mpr (Or.inr (by omega))
    have hu := hsq (p : ℤ) (by rw [← pow_two]; exact h2)
    exact hp.out.ne_one (by simpa using Int.isUnit_iff_natAbs_eq.mp hu)
  have hpos : 1 ≤ padicValInt p h := by
    rcases (padicValInt_dvd_iff (p := p) 1 h).mp (by simpa using hd) with h' | h'
    · exact absurd h' h0
    · exact h'
  omega

/-- `v_p(h)` is odd for `p ∣ h`, `h` squarefree. -/
theorem odd_padicValRat_intCast {p : ℕ} [Fact p.Prime] {h : ℤ} (hsq : Squarefree h)
    (hd : (p : ℤ) ∣ h) : Odd (padicValRat p (h : ℚ)) := by
  rw [padicValRat.of_int, padicValInt_eq_one_of_squarefree hsq hd, Nat.cast_one]
  exact odd_one

end Prime

section Milne

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra
  katoGapAResidueTowerAlgebra katoGapAResidueAlgebra
  k16Place_compactSpace k16Place_t2Space k16Place_totallyDisconnectedSpace

variable {M : ℕ} [NeZero M]
  {Ω : oddClosedSupport ℚ M → Type} [∀ v, Field (Ω v)]
  [∀ v, Algebra (katoOddPlaceLocalRing ℚ v) (Ω v)]
  [∀ v, Algebra (ResidueField (katoOddPlaceLocalRing ℚ v)) (Ω v)]
  [∀ v, IsScalarTower (katoOddPlaceLocalRing ℚ v) (ResidueField (katoOddPlaceLocalRing ℚ v)) (Ω v)]
  {Ω' : oddClosedSupport ℚ M → Type} [∀ v, Field (Ω' v)]
  [∀ v, Algebra (FractionRing (katoOddPlaceStrict ℚ v (Ω v))) (Ω' v)]
  [∀ v, Algebra (FractionRing (katoOddPlaceLocalRing ℚ v)) (Ω' v)]
  [∀ v, IsScalarTower (FractionRing (katoOddPlaceLocalRing ℚ v))
    (FractionRing (katoOddPlaceStrict ℚ v (Ω v))) (Ω' v)]
  [∀ v, Algebra (katoOddPlaceStrict ℚ v (Ω v)) (Ω' v)]
  [∀ v, IsScalarTower (katoOddPlaceStrict ℚ v (Ω v)) (FractionRing (katoOddPlaceStrict ℚ v (Ω v)))
    (Ω' v)]
  [∀ v, IsSepClosure (ResidueField (katoOddPlaceLocalRing ℚ v)) (Ω v)]
  [∀ v, IsSepClosure (FractionRing (katoOddPlaceStrict ℚ v (Ω v))) (Ω' v)]
  [∀ v, IsSepClosed (Ω v)] [∀ v, Algebra.IsSeparable (ResidueField (katoOddPlaceHensel ℚ v)) (Ω v)]
  [∀ v, IsSepClosed (Ω' v)]
  (E : WeierstrassCurve ℚ) [E.IsElliptic] (W : WeierstrassCurve ℤ)
  [(W.map (Int.castRingHom ℚ)).IsElliptic] (hW : W.map (Int.castRingHom ℚ) = E) (S : Finset ℕ)
  (hM81 : MilneEC2Prop81 E S) (hM83 : MilneEC2Prop83 W S)
  (s : Qb) {h : ℤ} (hs : s ^ 2 = ((h : ℚ) : Qb)) (hs0 : s ≠ 0) (hsq : Squarefree h)

omit [∀ v, IsSepClosed (Ω v)] [∀ v, Algebra.IsSeparable (ResidueField (katoOddPlaceHensel ℚ v)) (Ω v)] in
/-- The isomorphism compatibility `ε ∘ ρ_v(δ) = δ ∘ ε` in L4's form. -/
theorem katoK16GenEmb_hρε (v : oddClosedSupport ℚ M) (δ : katoOddPlaceD ℚ v (Ω v) (Ω' v))
    (y : Qb) : (katoK16GenEmb Ω Ω' v).ε ((katoK16GenEmb Ω Ω' v).ρ δ y) =
      (δ : Gal(Ω' v/FractionRing (katoOddPlaceLocalRing ℚ v))) ((katoK16GenEmb Ω Ω' v).ε y) :=
  ((katoK16GenEmb Ω Ω' v).hρε δ y).trans (katoOddPlaceDecompEquiv_symm_apply v (Ω v) (Ω' v) δ _)

include hW hM81 hM83 hsq in
omit [∀ v, IsSepClosed (Ω v)] [∀ v, Algebra.IsSeparable (ResidueField (katoOddPlaceHensel ℚ v)) (Ω v)] in
/-- **L4's curve inputs at `v`** for `E`, `χ = quadChar s`: `good = (q ∉ S)`, `active = (q ∣ h)`. -/
theorem katoK16ConcMilne_curveInputs (v : oddClosedSupport ℚ M) :
    K16CurveInputs ℚ v (Ω v) (Ω' v) (concρT E (katoK16GenEmb Ω Ω' v))
      (concFr₀ E (katoK16GenEmb Ω Ω' v) (katoK16GenΦ Ω Ω' v))
      (ellTraceOfFrob W (Nat.card (ResidueField (katoOddPlaceLocalRing ℚ v))))
      (Nat.card (ResidueField (katoOddPlaceLocalRing ℚ v))) (katoK16GenΦ Ω Ω' v)
      (Nat.card (ResidueField (katoOddPlaceLocalRing ℚ v)) ∉ S)
      (((Nat.card (ResidueField (katoOddPlaceLocalRing ℚ v)) : ℕ) : ℤ) ∣ h)
      (concχD (quadChar s hs hs0) (katoK16GenEmb Ω Ω' v)) := by
  have : Fact (Nat.card (ResidueField (katoOddPlaceLocalRing ℚ v))).Prime := ⟨concQ_prime v⟩
  exact k16CurveInputs_ofQuadChar_rat (katoK16GenEmb Ω Ω' v).ρ (katoK16GenEmb Ω Ω' v).hρ
    (katoK16GenEmb Ω Ω' v).ε (katoK16GenEmb_hρε v) s hs hs0 (concQ_prime v) (katoK16PlaceQ_mem v)
    (fun ha => odd_padicValRat_intCast hsq ha) (finrank_ellTate E Qb)
    (concρT_cont E (katoK16GenEmb Ω Ω' v))
    (fun hq => conc_charpoly_of_milne83 (katoK16GenEmb Ω Ω' v) E W hW S hM83 hq)
    (fun hq => conc_nos_of_milne81 (katoK16GenEmb Ω Ω' v) E S hM81 hq)
    (fun _ => rfl)

variable (R : Type) [CommRing R] [IsDomain R] [Algebra cycIwasawaRing R]
  [Module.Flat cycIwasawaRing R] (hR : Function.Injective (algebraMap cycIwasawaRing R))
  (h2 : IsUnit (2 : R))

attribute [local instance] katoK16ConcGenAcgW katoK16ConcGenModW

include hW hM81 hM83 hsq in
/-- **Active places (`q ∉ S`, `q ∣ h`): `det (C.φ v) = 1`.** -/
theorem katoK16ConcMilne_det_active (v : oddClosedSupport ℚ M)
    (hq : Nat.card (ResidueField (katoOddPlaceLocalRing ℚ v)) ∉ S)
    (hd : ((Nat.card (ResidueField (katoOddPlaceLocalRing ℚ v)) : ℕ) : ℤ) ∣ h) :
    LinearMap.det ((katoK16ConeDataConcGen Ω Ω' E (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0)
      R hR h2).φ v) = 1 :=
  katoK16ConcGen_det_active E (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0) R hR h2 v
    (katoK16ConcMilne_curveInputs E W hW S hM81 hM83 s hs hs0 hsq v) hq hd

include hW hM81 hM83 hsq in
/-- **Good inactive places (`q ∉ S`, `q ∤ h`):
`det (C.φ v) = algebraMap (katoEulerFactor a_q χ(ρ_v Φ) q)`.** -/
theorem katoK16ConcMilne_det_inactive (v : oddClosedSupport ℚ M)
    (hq : Nat.card (ResidueField (katoOddPlaceLocalRing ℚ v)) ∉ S)
    (hnd : ¬ ((Nat.card (ResidueField (katoOddPlaceLocalRing ℚ v)) : ℕ) : ℤ) ∣ h) :
    LinearMap.det ((katoK16ConeDataConcGen Ω Ω' E (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0)
      R hR h2).φ v) =
      algebraMap cycIwasawaRing R
        (katoEulerFactor (ellTraceOfFrob W (Nat.card (ResidueField (katoOddPlaceLocalRing ℚ v))))
          (concχq (quadChar s hs hs0) (katoK16GenEmb Ω Ω' v) (katoK16GenΦ Ω Ω' v))
          (Nat.card (ResidueField (katoOddPlaceLocalRing ℚ v))) (k16Place_q_odd ℚ v (Ω v) (Ω' v))) := by
  have : Fact (Nat.card (ResidueField (katoOddPlaceLocalRing ℚ v))).Prime := ⟨concQ_prime v⟩
  exact katoK16ConcGen_det_inactive E (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0) R hR h2 v
    (katoK16ConcMilne_curveInputs E W hW S hM81 hM83 s hs hs0 hsq v) hq
    (k16QuadPlaceChar_unram_padic_rat (katoK16GenEmb Ω Ω' v).ρ (katoK16GenEmb Ω Ω' v).ε
      (katoK16GenEmb_hρε v) s hs hs0 (concQ_prime v) (katoK16PlaceQ_mem v)
      (padicValRat_intCast_eq_zero hnd))

omit [∀ v, IsSepClosed (Ω v)] [∀ v, Algebra.IsSeparable (ResidueField (katoOddPlaceHensel ℚ v)) (Ω v)] in
/-- **`χ(ρ_v Φ) = (h / q)`** at a place with `q ∤ h`. -/
theorem katoK16Conc_χq_eq_legendreSym (v : oddClosedSupport ℚ M)
    (hnd : ¬ ((Nat.card (ResidueField (katoOddPlaceLocalRing ℚ v)) : ℕ) : ℤ) ∣ h) :
    haveI : Fact (Nat.card (ResidueField (katoOddPlaceLocalRing ℚ v))).Prime := ⟨concQ_prime v⟩
    concχq (quadChar s hs hs0) (katoK16GenEmb Ω Ω' v) (katoK16GenΦ Ω Ω' v) =
      ((legendreSym (Nat.card (ResidueField (katoOddPlaceLocalRing ℚ v))) h : ℤ) : ℤ_[2]) := by
  have : Fact (Nat.card (ResidueField (katoOddPlaceLocalRing ℚ v))).Prime := ⟨concQ_prime v⟩
  have hq2 : Nat.card (ResidueField (katoOddPlaceLocalRing ℚ v)) ≠ 2 := by
    intro h2'
    have := k16Place_q_odd ℚ v (Ω v) (Ω' v)
    rw [h2'] at this
    exact (Nat.not_even_iff_odd.mpr this) even_two
  change ((((quadChar s hs hs0 ((katoK16GenEmb Ω Ω' v).ρ (katoK16GenΦ Ω Ω' v)) : ℤˣ) : ℤ)) :
    ℤ_[2]) = _
  rw [quadChar_eq_legendreSym s hs hs0 hq2 hnd _ (conc_isGalArithFrobAt (katoK16GenEmb Ω Ω' v))]

include hW hM81 hM83 hsq in
/-- **Good inactive places, Legendre form:
`det (C.φ v) = algebraMap (katoEulerFactor a_q (h/q) q)`.** -/
theorem katoK16ConcMilne_det_inactive_legendre (v : oddClosedSupport ℚ M)
    (hq : Nat.card (ResidueField (katoOddPlaceLocalRing ℚ v)) ∉ S)
    (hnd : ¬ ((Nat.card (ResidueField (katoOddPlaceLocalRing ℚ v)) : ℕ) : ℤ) ∣ h) :
    haveI : Fact (Nat.card (ResidueField (katoOddPlaceLocalRing ℚ v))).Prime := ⟨concQ_prime v⟩
    LinearMap.det ((katoK16ConeDataConcGen Ω Ω' E (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0)
      R hR h2).φ v) =
      algebraMap cycIwasawaRing R
        (katoEulerFactor (ellTraceOfFrob W (Nat.card (ResidueField (katoOddPlaceLocalRing ℚ v))))
          ((legendreSym (Nat.card (ResidueField (katoOddPlaceLocalRing ℚ v))) h : ℤ) : ℤ_[2])
          (Nat.card (ResidueField (katoOddPlaceLocalRing ℚ v))) (k16Place_q_odd ℚ v (Ω v) (Ω' v))) := by
  rw [katoK16ConcMilne_det_inactive E W hW S hM81 hM83 s hs hs0 hsq R hR h2 v hq hnd,
    katoK16Conc_χq_eq_legendreSym s hs hs0 v hnd]

end Milne

section MilneC

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra
  katoGapAResidueTowerAlgebra katoGapAResidueAlgebra
  k16Place_compactSpace k16Place_t2Space k16Place_totallyDisconnectedSpace

variable {M : ℕ} [NeZero M]
  {Ω : oddClosedSupport ℚ M → Type} [∀ v, Field (Ω v)]
  [∀ v, Algebra (katoOddPlaceLocalRing ℚ v) (Ω v)]
  [∀ v, Algebra (ResidueField (katoOddPlaceLocalRing ℚ v)) (Ω v)]
  [∀ v, IsScalarTower (katoOddPlaceLocalRing ℚ v) (ResidueField (katoOddPlaceLocalRing ℚ v)) (Ω v)]
  {Ω' : oddClosedSupport ℚ M → Type} [∀ v, Field (Ω' v)]
  [∀ v, Algebra (FractionRing (katoOddPlaceStrict ℚ v (Ω v))) (Ω' v)]
  [∀ v, Algebra (FractionRing (katoOddPlaceLocalRing ℚ v)) (Ω' v)]
  [∀ v, IsScalarTower (FractionRing (katoOddPlaceLocalRing ℚ v))
    (FractionRing (katoOddPlaceStrict ℚ v (Ω v))) (Ω' v)]
  [∀ v, Algebra (katoOddPlaceStrict ℚ v (Ω v)) (Ω' v)]
  [∀ v, IsScalarTower (katoOddPlaceStrict ℚ v (Ω v)) (FractionRing (katoOddPlaceStrict ℚ v (Ω v)))
    (Ω' v)]
  [∀ v, IsSepClosure (ResidueField (katoOddPlaceLocalRing ℚ v)) (Ω v)]
  [∀ v, IsSepClosure (FractionRing (katoOddPlaceStrict ℚ v (Ω v))) (Ω' v)]
  [∀ v, IsSepClosed (Ω v)] [∀ v, Algebra.IsSeparable (ResidueField (katoOddPlaceHensel ℚ v)) (Ω v)]
  [∀ v, IsSepClosed (Ω' v)]
  (E : WeierstrassCurve ℚ) [E.IsElliptic] (W : WeierstrassCurve ℤ)
  [(W.map (Int.castRingHom ℚ)).IsElliptic] (hW : W.map (Int.castRingHom ℚ) = E) (S : Finset ℕ)
  (h2S : 2 ∈ S) (hΔE : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E.Δ = 0)
  (hΔW : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p (W.map (Int.castRingHom ℚ)).Δ = 0)
  (hM81C : MilneEC2Prop81C E S) (hM83C : MilneEC2Prop83C W S)
  (s : Qb) {h : ℤ} (hs : s ^ 2 = ((h : ℚ) : Qb)) (hs0 : s ≠ 0) (hsq : Squarefree h)

variable (R : Type) [CommRing R] [IsDomain R] [Algebra cycIwasawaRing R]
  [Module.Flat cycIwasawaRing R] (hR : Function.Injective (algebraMap cycIwasawaRing R))
  (h2 : IsUnit (2 : R))

attribute [local instance] katoK16ConcGenAcgW katoK16ConcGenModW

include hW h2S hΔE hΔW hM81C hM83C hsq in
/-- **Active places, constrained Milne nodes.** -/
theorem katoK16ConcMilneC_det_active (v : oddClosedSupport ℚ M)
    (hq : Nat.card (ResidueField (katoOddPlaceLocalRing ℚ v)) ∉ S)
    (hd : ((Nat.card (ResidueField (katoOddPlaceLocalRing ℚ v)) : ℕ) : ℤ) ∣ h) :
    LinearMap.det ((katoK16ConeDataConcGen Ω Ω' E (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0)
      R hR h2).φ v) = 1 :=
  katoK16ConcMilne_det_active E W hW S (hM81C W hW h2S hΔE) (hM83C h2S hΔW) s hs hs0 hsq R hR h2 v
    hq hd

include hW h2S hΔE hΔW hM81C hM83C hsq in
/-- **Good inactive places, constrained Milne nodes.** -/
theorem katoK16ConcMilneC_det_inactive (v : oddClosedSupport ℚ M)
    (hq : Nat.card (ResidueField (katoOddPlaceLocalRing ℚ v)) ∉ S)
    (hnd : ¬ ((Nat.card (ResidueField (katoOddPlaceLocalRing ℚ v)) : ℕ) : ℤ) ∣ h) :
    LinearMap.det ((katoK16ConeDataConcGen Ω Ω' E (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0)
      R hR h2).φ v) =
      algebraMap cycIwasawaRing R
        (katoEulerFactor (ellTraceOfFrob W (Nat.card (ResidueField (katoOddPlaceLocalRing ℚ v))))
          (concχq (quadChar s hs hs0) (katoK16GenEmb Ω Ω' v) (katoK16GenΦ Ω Ω' v))
          (Nat.card (ResidueField (katoOddPlaceLocalRing ℚ v))) (k16Place_q_odd ℚ v (Ω v) (Ω' v))) :=
  katoK16ConcMilne_det_inactive E W hW S (hM81C W hW h2S hΔE) (hM83C h2S hΔW) s hs hs0 hsq R hR h2 v
    hq hnd

end MilneC

end ZInQ.Manuscript.RC.KatoSupport
