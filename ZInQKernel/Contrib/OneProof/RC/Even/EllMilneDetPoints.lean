import ZInQKernel.Contrib.OneProof.RC.Even.EllMilneConstrainedDefs

/-!
# Milne, Proposition 8.3: the determinant clause from printed leaves at the points level

`MilneEC2Prop83C W S` asserts, for `p ∉ S` and an arithmetic Frobenius `σ` at `p`, the trace and the
determinant of `ρ(σ)` on `T₂E`. Its determinant clause combined printed facts at the level of `T_ℓ`
(reading R11). Here the clause is PROVED from three leaves, each a printed
sentence of J. S. Milne, *Elliptic Curves*, 2nd ed. (World Scientific 2020):

* `MilneEC2Prop83Tr` — Proposition 8.3, p. 221: `Tr(ρ_ℓ(F_p) | T_ℓE) = a_p`.
* `MilneEC2Red83` — the proof of 8.3, p. 221: "the reduction map `P ↦ P̄` induces an isomorphism
  `T_ℓE → T_ℓE_p`. By definition `F_p` maps to the Frobenius element in `Gal(𝔽/𝔽_p)`, and the two
  have the same action on `T_ℓE`." Stated as: there is a `ℤ₂`-linear isomorphism
  `T₂E ≃ T₂E_p` carrying `ρ(σ)` to the action of the Frobenius element of `Gal(𝔽̄_p/𝔽_p)`
  (existential form; the printed sentence supplies the reduction map).
* `MilneEC2Deg46Frob` — (46), p. 217 / II 6.4, p. 71: "`det(α | T_ℓE) = deg α`" and 9.1(a), p. 148:
  "The degree of the Frobenius map is `p`", with the Frobenius map `(x : y : z) ↦ (x^p : y^p : z^p)`
  (p. 148): `det(T₂φ | T₂E_p) = p`.

PROVED here:
* `ellRedCurve_isElliptic`: `E_p` is elliptic when `v_p(Δ) = 0`;
* the Frobenius map `φ` of `E_p` on points (`ellRedFrobFun`, `(x, y) ↦ (x^p, y^p)`), and
  **`ellRedFrobFun_eq`**: `φ` acts on `E_p(𝔽̄_p)` as the Frobenius automorphism (Milne p. 149,
  printed: "It acts on `E(𝔽)` as the Frobenius automorphism `σ ∈ Γ`");
* **`ellRedTateFrobEndo_eq_aut`** (R11): the two induce the same endomorphism of `T₂E_p`, since the
  Tate module is the module of compatible sequences of points (II 6.4, p. 71) and both act termwise;
* **`milneEC2Prop83C_of_points`**: `MilneEC2Prop83Tr → MilneEC2Red83 → MilneEC2Deg46Frob →
  MilneEC2Prop83C W S`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even

open WeierstrassCurve Polynomial

section Red

variable (W : WeierstrassCurve ℤ) (p : ℕ)

/-- The reduction `E_p` of the integral model `W` modulo `p`. -/
abbrev ellRedCurve : WeierstrassCurve (ZMod p) := W.map (Int.castRingHom (ZMod p))

/-- **`E_p` is elliptic** when `p ∤ Δ` (from `v_p(Δ) = 0` and `Δ ≠ 0`). -/
theorem ellRedCurve_isElliptic [Fact p.Prime] [(W.map (Int.castRingHom ℚ)).IsElliptic]
    (hΔ : padicValRat p (W.map (Int.castRingHom ℚ)).Δ = 0) : (ellRedCurve W p).IsElliptic := by
  have hne : (W.map (Int.castRingHom ℚ)).Δ ≠ 0 :=
    ((W.map (Int.castRingHom ℚ)).isElliptic_iff.mp inferInstance).ne_zero
  rw [map_Δ, eq_intCast] at hne hΔ
  rw [padicValRat.of_int, Nat.cast_eq_zero] at hΔ
  have hW : W.Δ ≠ 0 := by exact_mod_cast hne
  have hnd : ¬ (p : ℤ) ∣ W.Δ := by
    intro hd
    rcases (padicValInt_dvd_iff 1 W.Δ).mp (by rwa [pow_one]) with h0 | h1
    · exact hW h0
    · omega
  rw [isElliptic_iff, map_Δ, eq_intCast]
  exact (isUnit_iff_ne_zero).mpr fun h => hnd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)

variable [Fact p.Prime]

/-- `𝔽̄_p`. -/
abbrev ellRedFbar : Type := AlgebraicClosure (ZMod p)

/-- Decidable equality on `𝔽̄_p` (classical). -/
abbrev ellRedFbarDecEq : DecidableEq (ellRedFbar p) := Classical.decEq _

attribute [local instance] ellRedFbarDecEq

/-- `E_p(𝔽̄_p)`. -/
abbrev ellRedPoints : Type :=
  (Affine.baseChange (ellRedCurve W p) (ellRedFbar p)).Point

/-- **`T₂E_p`**: the `2`-adic Tate module of `E_p`, the compatible sequences of points of
`2`-power order of `E_p(𝔽̄_p)` (Milne II 6.4, p. 71). -/
abbrev ellRedTate : Type := TauCeti.TateModule 2 (ellRedPoints W p)

/-- The Frobenius element `x ↦ x^p` of `Gal(𝔽̄_p/𝔽_p)`. -/
abbrev ellRedFrobAut : ellRedFbar p ≃ₐ[ZMod p] ellRedFbar p :=
  FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) (ellRedFbar p)

theorem ellRedFrobAut_apply (x : ellRedFbar p) : ellRedFrobAut p x = x ^ p := by
  rw [FiniteField.frobeniusAlgEquivOfAlgebraic_apply, ZMod.card]

/-- The action of the Frobenius element on `E_p(𝔽̄_p)`. -/
def ellRedFrobAutPt : ellRedPoints W p →+ ellRedPoints W p :=
  Affine.Point.map (ellRedFrobAut p).toAlgHom

/-- The action of the Frobenius element on `T₂E_p`. -/
def ellRedTateFrobAut : ellRedTate W p →ₗ[ℤ_[2]] ellRedTate W p :=
  TauCeti.TateModule.mapLinearMap (ellRedFrobAutPt W p)

theorem ellRedNonsingular_pow {x y : ellRedFbar p}
    (h : (Affine.baseChange (ellRedCurve W p) (ellRedFbar p)).Nonsingular x y) :
    (Affine.baseChange (ellRedCurve W p) (ellRedFbar p)).Nonsingular (x ^ p) (y ^ p) := by
  rw [← ellRedFrobAut_apply, ← ellRedFrobAut_apply]
  exact (Affine.baseChange_nonsingular (ellRedCurve W p) (f := (ellRedFrobAut p).toAlgHom)
    (ellRedFrobAut p).injective x y).mpr h

/-- **The Frobenius map of `E_p` on points**, `(x : y : z) ↦ (x^p : y^p : z^p)` (Milne p. 148). -/
def ellRedFrobFun : ellRedPoints W p → ellRedPoints W p
  | 0 => 0
  | @Affine.Point.some _ _ _ x y h => Affine.Point.some (x ^ p) (y ^ p) (ellRedNonsingular_pow W p h)

/-- **The Frobenius map acts on `E_p(𝔽̄_p)` as the Frobenius automorphism** (Milne p. 149). -/
theorem ellRedFrobFun_eq (P : ellRedPoints W p) : ellRedFrobFun W p P = ellRedFrobAutPt W p P := by
  cases P with
  | zero => exact (Affine.Point.map_zero _).symm
  | some h =>
    rw [ellRedFrobFun, ellRedFrobAutPt, Affine.Point.map_some]
    congr 1 <;> exact (ellRedFrobAut_apply p _).symm

/-- The Frobenius map of `E_p` as an endomorphism of the group `E_p(𝔽̄_p)`. -/
def ellRedFrobEndoPt : ellRedPoints W p →+ ellRedPoints W p where
  toFun := ellRedFrobFun W p
  map_zero' := by rw [ellRedFrobFun_eq, map_zero]
  map_add' P Q := by rw [ellRedFrobFun_eq, ellRedFrobFun_eq, ellRedFrobFun_eq, map_add]

/-- **`T₂φ`**: the endomorphism of `T₂E_p` induced by the Frobenius map (termwise). -/
def ellRedTateFrobEndo : ellRedTate W p →ₗ[ℤ_[2]] ellRedTate W p :=
  TauCeti.TateModule.mapLinearMap (ellRedFrobEndoPt W p)

/-- **R11**: the Frobenius map and the Frobenius element induce the same endomorphism of `T₂E_p`. -/
theorem ellRedTateFrobEndo_eq_aut : ellRedTateFrobEndo W p = ellRedTateFrobAut W p := by
  have h : ellRedFrobEndoPt W p = ellRedFrobAutPt W p := AddMonoidHom.ext (ellRedFrobFun_eq W p)
  rw [ellRedTateFrobEndo, ellRedTateFrobAut, h]

end Red

section Leaves

attribute [local instance] ellRedFbarDecEq

variable (W : WeierstrassCurve ℤ) [(W.map (Int.castRingHom ℚ)).IsElliptic] (S : Finset ℕ)

/-- **Milne, *Elliptic Curves*, 2nd ed., Proposition 8.3, p. 221** (PRINTED): "Let `E, ℓ, S` be as in
the previous proposition. For all `p ∉ S`, `Tr(ρ_ℓ(F_p) | T_ℓE) = a_p := p + 1 − N_p(E)`." At
`ℓ = 2`, for an integral model with `v_p(Δ) = 0` outside `S ∋ 2`. -/
def MilneEC2Prop83Tr : Prop :=
  2 ∈ S → (∀ p : ℕ, p.Prime → p ∉ S → padicValRat p (W.map (Int.castRingHom ℚ)).Δ = 0) →
    ∀ p : ℕ, p.Prime → p ∉ S → ∀ σ : Gal(AlgebraicClosure ℚ/ℚ),
      IsGalArithFrobAt (AlgebraicClosure ℚ) σ p →
        LinearMap.trace ℤ_[2] _
            (ellTateRep (W.map (Int.castRingHom ℚ)) (AlgebraicClosure ℚ) σ).toLinearMap =
          ((ellTraceOfFrob W p : ℤ) : ℤ_[2])

/-- **Milne, *Elliptic Curves*, 2nd ed., proof of Proposition 8.3, p. 221** (PRINTED): "Because
`p ∉ S`, `E` has good reduction to an elliptic curve `E_p` over `𝔽_p`, and the reduction map
`P ↦ P̄` induces an isomorphism `T_ℓE → T_ℓE_p`. By definition `F_p` maps to the Frobenius element in
`Gal(𝔽/𝔽_p)`, and the two have the same action on `T_ℓE`." At `ℓ = 2`, existential form: a
`ℤ₂`-linear isomorphism `T₂E ≃ T₂E_p` carrying `ρ(σ)` to the Frobenius element's action. -/
def MilneEC2Red83 : Prop :=
  2 ∈ S → (∀ p : ℕ, p.Prime → p ∉ S → padicValRat p (W.map (Int.castRingHom ℚ)).Δ = 0) →
    ∀ (p : ℕ) [Fact p.Prime], p ∉ S → ∀ σ : Gal(AlgebraicClosure ℚ/ℚ),
      IsGalArithFrobAt (AlgebraicClosure ℚ) σ p →
        ∃ e : ellTate (W.map (Int.castRingHom ℚ)) (AlgebraicClosure ℚ) ≃ₗ[ℤ_[2]] ellRedTate W p,
          e.toLinearMap ∘ₗ (ellTateRep (W.map (Int.castRingHom ℚ)) (AlgebraicClosure ℚ) σ).toLinearMap =
            ellRedTateFrobAut W p ∘ₗ e.toLinearMap

/-- **Milne, *Elliptic Curves*, 2nd ed., (46), p. 217 (II 6.4, p. 71) and Proposition 9.1(a),
p. 148** (PRINTED): "`det(α | T_ℓE) = deg α`" (II 6.4: "Let `E` be an elliptic curve over a perfect
field `k`, and let `ℓ` be a prime not equal to the characteristic of `k`"), and "The degree of the
Frobenius map is `p`" (also p. 150: "`t = f(0) = deg(φ) = p`"). At `ℓ = 2`, `α = φ` the Frobenius map
of `E_p` (`p ∉ S ∋ 2`, good reduction): `det(T₂φ | T₂E_p) = p`. -/
def MilneEC2Deg46Frob : Prop :=
  2 ∈ S → (∀ p : ℕ, p.Prime → p ∉ S → padicValRat p (W.map (Int.castRingHom ℚ)).Δ = 0) →
    ∀ (p : ℕ) [Fact p.Prime], p ∉ S → LinearMap.det (ellRedTateFrobEndo W p) = ((p : ℕ) : ℤ_[2])

/-- **Milne 8.3 with its determinant clause, from the three printed leaves** (PROVED). -/
theorem milneEC2Prop83C_of_points (hTr : MilneEC2Prop83Tr W S) (hRed : MilneEC2Red83 W S)
    (hDeg : MilneEC2Deg46Frob W S) : MilneEC2Prop83C W S := by
  intro h2 hΔ p hp hpS σ hσ
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨hTr h2 hΔ p hp hpS σ hσ, ?_⟩
  obtain ⟨e, he⟩ := hRed h2 hΔ p hpS σ hσ
  have hconj : (ellTateRep (W.map (Int.castRingHom ℚ)) (AlgebraicClosure ℚ) σ).toLinearMap =
      e.symm.toLinearMap ∘ₗ ellRedTateFrobAut W p ∘ₗ e.symm.symm.toLinearMap := by
    rw [LinearEquiv.symm_symm, ← he]
    ext t
    simp
  rw [hconj, LinearMap.det_conj, ← ellRedTateFrobEndo_eq_aut]
  exact hDeg h2 hΔ p hpS

end Leaves

end ZInQ.Manuscript.RC.Even
