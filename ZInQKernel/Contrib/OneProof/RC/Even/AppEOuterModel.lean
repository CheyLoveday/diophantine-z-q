import ZInQKernel.Contrib.OneProof.RC.Even.AppEWedgeModel
import ZInQKernel.Contrib.OneProof.RC.Even.AppEOuterIntegral

/-!
# Theorem 5.3, Lane RC11-even: (E.5) for the even scalar of the wedge model

The 11/5 manuscript (`diophantine_zq.tex`), Appendix E, proof of Proposition `ex:app-even-scalar`
(tex 7498–7507, 7519–7531, 7539–7540, 7596–7610):

> "A minimal finite free `B`-model has zero residual differential, so the just-computed dimensions
> force exactly two generators in degree one and no others. Consequently `C⁺ ⊗ B ≃ B²[−1]`. (E.3)"
>
> "Character evaluation and derived central specialization preserve this equality and its cone
> maps."
>
> "The uniform bound comes separately from (E.3): in its free rank-two `𝒪[G]`-module the integral
> vectors `a, b` of (E.4) have integral wedge, so `2^{c_E} u^{ev} ∈ 𝒪[G]` with the fixed exponent
> already used for the original lattice. Coefficientwise intersection in the original group basis
> gives `A ∩ 𝒪 = Λ`, `2^{c_E} u^{ev} ∈ Λ[G]`. (E.5)"

`EvenOuterModel M hΛ` records, over the rational wedge model `M` of the family (the per-character
spaces `V x = H¹(C⁺_x) ⊗ K`, the classes `a x, b x` and the basis `θ x`), the integral model (E.3)
over the group ring `𝒪₀[G]`, `𝒪₀ = Λ_{(2)}`, and its character-by-character base change (LABELLED
INPUTS):
* `H` — `H¹(C⁺ ⊗ 𝒪₀[G])`, free of rank two with basis `e` (`θ_B = e₀ ∧ e₁` the original inverse
  determinant basis);
* `aB`, `bB` — the integral real class and the integral positive lift of `2^{c_E+1} F_E Z_F`;
* `φ x` — character evaluation at `x` followed by `𝒪₀ → K`, a semilinear map `H → V x` carrying
  `aB ↦ a x`, `bB ↦ b x` and `θ_B ↦ θ x`.

The outer ring of the text is the completion `𝒪` of `𝒪₀`; the model here is over `𝒪₀ = 𝒪 ∩ Frac Λ`.
The classes `a, b` are defined over `Λ[G]`, and `𝒪[G]` is faithfully flat over the local ring
`𝒪₀[G]`, so the minimal-model argument for (E.3) applies verbatim over `𝒪₀[G]`.

PROVED from these inputs:
* `EvenOuterModel.charEval_sB` — the integral wedge coordinate `s_B ∈ 𝒪₀[G]` has character values
  `2^{c_E} · scalar x`;
* `EvenOuterModel.outer` — **the receivers' field `outer` for `M.u`**, given that every constituent
  lies in `A` and represents its scalar (the membership `u_x ∈ A`, tex 7591–7592);
* `EvenOuterModel.outer_of_rep` — the same from `u_x ∈ A` and the existence of a power-series
  representative of each scalar.
-/

namespace ZInQ.Manuscript.RC.Even.Outer

open PowerSeries ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Even.AppE

attribute [local instance] Nat.fact_prime_two

/-- The group ring `𝒪₀[G]` of `G = 𝔽₂^{nb}` over `𝒪₀ = Λ_{(2)}`. -/
abbrev LamTwoGroupRing (nb : ℕ) : Type := AddMonoidAlgebra LamTwo (Fin nb → ZMod 2)

/-- Character evaluation at `x` followed by `𝒪₀ → Frac A`. -/
noncomputable def baseChangeHom (A : Subring (PowerSeries ℚ_[2]))
    (hΛ : ∀ l : PowerSeries ℤ_[2], coeLam l ∈ A) {nb : ℕ} (x : Fin nb → ZMod 2) :
    LamTwoGroupRing nb →+* FractionRing A :=
  (lamTwoMap A hΛ).comp (charEvalB LamTwo x).toRingHom

/-- **The integral model (E.3) over `𝒪₀[G]` and its base change to the constituents**
(LABELLED INPUTS; tex 7498–7507, 7519–7531, 7539–7540, 7596–7599). -/
structure EvenOuterModel {A : Subring (PowerSeries ℚ_[2])} {nb cE : ℕ}
    (M : EvenWedgeModel A nb cE) (hΛ : ∀ l : PowerSeries ℤ_[2], coeLam l ∈ A) where
  /-- `H¹(C⁺ ⊗ 𝒪₀[G])` -/
  H : Type
  [acgH : AddCommGroup H]
  [modH : Module (LamTwoGroupRing nb) H]
  /-- a basis of the free rank-two model, with `θ_B = e₀ ∧ e₁` -/
  e : Module.Basis (Fin 2) (LamTwoGroupRing nb) H
  /-- the integral real class `a` -/
  aB : H
  /-- the integral positive lift `b` of `2^{c_E+1} F_E Z_F` -/
  bB : H
  /-- character evaluation at `x`, then `𝒪₀ → Frac A`, on the model -/
  φ : ∀ x, H →ₛₗ[baseChangeHom A hΛ x] M.V x
  φ_a : ∀ x, φ x aB = M.a x
  φ_b : ∀ x, φ x bB = M.b x
  φ_θ : ∀ x, M.θ x = exteriorPower.ιMulti (FractionRing A) 2 ![φ x (e 0), φ x (e 1)]

attribute [instance] EvenOuterModel.acgH EvenOuterModel.modH

variable {A : Subring (PowerSeries ℚ_[2])} {nb cE : ℕ} {M : EvenWedgeModel A nb cE}
  {hΛ : ∀ l : PowerSeries ℤ_[2], coeLam l ∈ A}

/-- The integral wedge coordinate `s_B = a_{B,0} b_{B,1} − a_{B,1} b_{B,0} ∈ 𝒪₀[G]`, i.e.
`a_B ∧ b_B = s_B θ_B`. -/
noncomputable def EvenOuterModel.sB (O : EvenOuterModel M hΛ) : LamTwoGroupRing nb :=
  O.e.repr O.aB 0 * O.e.repr O.bB 1 - O.e.repr O.aB 1 * O.e.repr O.bB 0

theorem baseChangeHom_apply (x : Fin nb → ZMod 2) (s : LamTwoGroupRing nb) :
    baseChangeHom A hΛ x s = lamTwoMap A hΛ (charEvalB LamTwo x s) := rfl

/-- The base-changed wedge coordinate (PROVED): `σ_x(s_B) = 2^{c_E} scalar x`, by uniqueness of the
(E.4) scalar. -/
theorem EvenOuterModel.baseChange_sB (O : EvenOuterModel M hΛ) (x : Fin nb → ZMod 2) :
    baseChangeHom A hΛ x O.sB = 2 ^ cE * M.scalar x := by
  have hw := @semilinear_wedge_eq (LamTwoGroupRing nb) _ O.H _ _ (FractionRing A) _ (M.V x) _ _
    (baseChangeHom A hΛ x) O.e (O.φ x) O.aB O.bB
  rw [O.φ_a x, O.φ_b x, ← O.φ_θ x] at hw
  have hs : ((2 : FractionRing A) ^ cE)⁻¹ •
      exteriorPower.ιMulti (FractionRing A) 2 ![M.a x, M.b x] =
      (((2 : FractionRing A) ^ cE)⁻¹ * baseChangeHom A hΛ x O.sB) • M.θ x := by
    rw [hw, smul_smul]
    rfl
  have hu := M.scalar_unique x hs
  have h2c : (2 : FractionRing A) ^ cE ≠ 0 := pow_ne_zero _ (two_ne_zero_frac A)
  calc baseChangeHom A hΛ x O.sB
      = (2 : FractionRing A) ^ cE * (((2 : FractionRing A) ^ cE)⁻¹ * baseChangeHom A hΛ x O.sB) := by
        rw [← mul_assoc, mul_inv_cancel₀ h2c, one_mul]
    _ = 2 ^ cE * M.scalar x := by rw [hu]

/-- **The character values of the integral wedge** (PROVED): `κ(χ_x(s_B)) = 2^{c_E} scalar x`. -/
theorem EvenOuterModel.charEval_sB (O : EvenOuterModel M hΛ) (x : Fin nb → ZMod 2) :
    lamTwoMap A hΛ (charEvalB LamTwo x O.sB) = 2 ^ cE * M.scalar x :=
  O.baseChange_sB x

/-- **(E.5): the receivers' field `outer` for the even scalar `M.u`** (tex 7596–7610; PROVED from
the labelled model). Inputs besides the model: every constituent `u_x` has bounded denominators and
lies in `A` with image `scalar x` in `Frac A` (the membership `u_x ∈ A` of tex 7591–7592, from (E.4a)
at every height-one prime and the Krull intersection). -/
theorem EvenOuterModel.outer (O : EvenOuterModel M hΛ) (hhalf : ∀ x, InLamHalf (M.ux x))
    (hmem : ∀ x, ∃ hx : M.ux x ∈ A, algebraMap A (FractionRing A) ⟨M.ux x, hx⟩ = M.scalar x) :
    ∀ g, ∃ f : ℤ → ℤ_[2], ∀ n : ℕ,
      ((f n : ℤ_[2]) : ℚ_[2]) = PowerSeries.coeff n ((2 : ℚ_[2]) ^ cE • M.u g) :=
  fun g => outer_of_wedge A hΛ M.ux hhalf M.scalar hmem (lamTwoMap A hΛ) (lamTwo_frac A hΛ)
    O.sB O.charEval_sB g

/-- **(E.5), representative form** (PROVED): as `EvenOuterModel.outer`, with the image condition
supplied by a power-series representative of each scalar (`scalar_eq_of_mem`). -/
theorem EvenOuterModel.outer_of_rep (O : EvenOuterModel M hΛ) (hhalf : ∀ x, InLamHalf (M.ux x))
    (hA : ∀ x, M.ux x ∈ A) (hrep : ∀ x, ∃ v, IsPowerSeriesRep A (M.scalar x) v) :
    ∀ g, ∃ f : ℤ → ℤ_[2], ∀ n : ℕ,
      ((f n : ℤ_[2]) : ℚ_[2]) = PowerSeries.coeff n ((2 : ℚ_[2]) ^ cE • M.u g) :=
  O.outer hhalf fun x => ⟨hA x, M.scalar_eq_of_mem x (hrep x) (hA x)⟩

end ZInQ.Manuscript.RC.Even.Outer
