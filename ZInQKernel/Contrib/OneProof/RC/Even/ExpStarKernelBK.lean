import ZInQKernel.Contrib.OneProof.RC.Even.AppEExpStarKernel

/-! # The kernel of the dual exponential from Bloch–Kato 3.8, 3.10 and Berger's definition

For `V = V₂(E)` over `K = ℚ₂` (`E` an elliptic curve over `ℚ`, not assumed to have good reduction),
`BergerKernelRemark` (`ker exp* = H¹_g(K, V)`) is derived here from printed statements whose scope
covers de Rham representations, instead of from the remark on p. 116 of Berger's survey (whose
chapter carries a crystalline standing assumption). The duality bookkeeping is PROVED:

  `ker exp*_{V*(1)} = (Im exp_{V*(1)})^⊥ = H¹_e(K, V*(1))^⊥ = H¹_g(K, V)`.

## Printed statements used (verbatim)
* **Berger** (*Bloch and Kato's exponential map: three explicit formulas*, Doc. Math. Extra Vol.
  Kato (2003)), p. 101, the definition of the dual exponential, for `K` finite over `ℚ_p` and `V` de
  Rham: "The cup product ∪ : H¹(K, V) × H¹(K, V*(1)) → H²(K, ℚ_p(1)) ≃ ℚ_p defines a perfect
  pairing, which we can use (by dualizing twice) to define Bloch and Kato's dual exponential map
  exp*_{K,V*(1)} : H¹(K, V) → Fil⁰ D_dR(V)." (`BergerDef101`)
* **Bloch–Kato** (*L-functions and Tamagawa numbers of motives*, Grothendieck Festschrift I, 1990),
  Definition 3.10, p. 359: "Let V be a de Rham representation of Gal(K̄/K). We define the
  exponential map DR(V)/DR(V)⁰ → H¹_e(K, V) to be the connecting homomorphism in (3.8.4). It is
  surjective with kernel Crys(V)^{f=1}/H⁰(K, V)." Applied to `V*(1)` (`BlochKatoDef310`).
* **Bloch–Kato**, Proposition 3.8, p. 354: "If ℓ = p, we assume V (resp. T ⊗ ℚ) is a de Rham
  representation. … H¹_e(K, V) and H¹_g(K, V*(1)) … are the exact annihilators of each other. The
  same statement holds with e replaced by g and g by e". Only the half "H¹_g(K, V) is the
  annihilator of H¹_e(K, V*(1))" is used (`BlochKatoProp38`).
* **Bloch–Kato**, Example 3.11, p. 361: "Let A be an abelian variety over K. … Then V_p is a de Rham
  representation [Fo] … (3.11.2) H¹_e(K, T) = H¹_f(K, T) = H¹_g(K, T)". This gives the de Rham
  hypotheses of 3.8 and 3.10 for `V = V₂(E)`.
* **Bloch–Kato**, p. 356 (in the proof of Prop. 3.8), for `K` finite over `ℚ_p`: "Fontaine has
  shown in [Fo] that V de Rham implies V*(1) de Rham". This gives the de Rham hypothesis of 3.10
  for `V*(1)`. (Also printed: Kato, Astérisque 295, §9.2, p. 187, for `K` complete discretely
  valued of characteristic 0 with perfect residue field: "De Rham representations are stable under
  taking direct sum, tensor products, duals, and under taking subquotients.")
  (3.11.2) and (3.11.1) themselves enter unchanged as `BlochKatoEx3112`, `BlochKatoEx3111`.

## Modelling
`D : BlochKatoLocalData HT` carries `HV = H¹(K, V)`, `expStarV` and `H¹_e, H¹_f, H¹_g`. The
companion `DualData D` adds `HV' = H¹(K, V*(1))` with its subspace `H¹_e(K, V*(1))`, the cup
pairing `HV' × HV → ℚ₂`, the tangent space `t' = D_dR(V*(1))/Fil⁰` with `exp' = exp_{V*(1)}`, and
the identification `ι : (t')^∨ → ℚ₂` (`(t')^∨ ≅ Fil⁰ D_dR(V)`, one-dimensional, in the fixed basis
of `expStarV`). "Dualizing" `exp'` along the pairing is `expStarAdj y := (t ↦ ⟨exp' t, y⟩)`.
`pair` is Bloch–Kato's local pairing (cup product followed by the invariant `H²(K, ℚ₂(1)) ≅ ℚ₂`).
Perfectness of the pairing is not needed for the kernel identity (the kernel of an adjoint is the
annihilator of the image for any pairing); Tate duality (NSW (7.2.6)) enters only implicitly,
inside the statement "exact annihilators under the local pairing" of 3.8.
-/

universe u v w₁ w₂

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open Submodule

namespace BlochKatoLocalData

variable {HT : Type u} [AddCommGroup HT] [Module ℤ_[2] HT] (D : BlochKatoLocalData.{u, v} HT)

/-- **The dual side of Bloch–Kato's local data**: `H¹(K, V*(1))` with `H¹_e(K, V*(1))`, the cup
pairing with `H¹(K, V)`, the exponential `exp' : D_dR(V*(1))/Fil⁰ → H¹(K, V*(1))`, and the
identification `ι` of `(D_dR(V*(1))/Fil⁰)^∨ ≅ Fil⁰ D_dR(V)` with `ℚ₂`. -/
structure DualData where
  HV' : Type w₁
  [acg' : AddCommGroup HV']
  [mod' : Module ℚ_[2] HV']
  He' : Submodule ℚ_[2] HV'
  pair : HV' →ₗ[ℚ_[2]] D.HV →ₗ[ℚ_[2]] ℚ_[2]
  tV' : Type w₂
  [acgt : AddCommGroup tV']
  [modt : Module ℚ_[2] tV']
  exp' : tV' →ₗ[ℚ_[2]] HV'
  ι : Module.Dual ℚ_[2] tV' →ₗ[ℚ_[2]] ℚ_[2]

attribute [instance] DualData.acg' DualData.mod' DualData.acgt DualData.modt

namespace DualData

variable {D} (B : DualData.{u, v, w₁, w₂} D)

/-- `exp*` before the identification `ι`: the dual of `exp'` along the cup pairing,
`y ↦ (t ↦ ⟨exp' t, y⟩)`. -/
def expStarAdj : D.HV →ₗ[ℚ_[2]] Module.Dual ℚ_[2] B.tV' := (B.pair ∘ₗ B.exp').flip

theorem expStarAdj_apply (y : D.HV) (t : B.tV') : B.expStarAdj y t = B.pair (B.exp' t) y := rfl

/-- **Berger, p. 101** (the definition of the dual exponential; module docstring): `expStarV` is the
dual of `exp_{V*(1)}` along the cup pairing, read in the fixed basis (`ι` injective). -/
def BergerDef101 : Prop := Function.Injective B.ι ∧ ∀ y, D.expStarV y = B.ι (B.expStarAdj y)

/-- **Bloch–Kato, Definition 3.10, p. 359**, for `V*(1)` (module docstring): `exp_{V*(1)}` maps
onto `H¹_e(K, V*(1))`. -/
def BlochKatoDef310 : Prop := LinearMap.range B.exp' = B.He'

/-- **Bloch–Kato, Proposition 3.8, p. 354** (the half used; module docstring): `H¹_g(K, V)` is the
exact annihilator of `H¹_e(K, V*(1))` under the cup pairing. -/
def BlochKatoProp38 : Prop := ∀ y : D.HV, y ∈ D.Hg ↔ ∀ x' ∈ B.He', B.pair x' y = 0

/-- **The kernel of an adjoint is the annihilator of the image** (PROVED): `expStarAdj y = 0` iff
`y` pairs to zero with every element of `Im exp'`. -/
theorem expStarAdj_eq_zero_iff (y : D.HV) :
    B.expStarAdj y = 0 ↔ ∀ x' ∈ LinearMap.range B.exp', B.pair x' y = 0 := by
  constructor
  · rintro h x' ⟨t, rfl⟩
    rw [← expStarAdj_apply, h, LinearMap.zero_apply]
  · intro h
    ext t
    rw [expStarAdj_apply, LinearMap.zero_apply]
    exact h _ ⟨t, rfl⟩

/-- **`ker exp* = H¹_g(K, V)`** (`BergerKernelRemark`), PROVED from Berger's definition (p. 101),
Bloch–Kato Def. 3.10 and Prop. 3.8:
`ker exp* = ker expStarAdj = (Im exp')^⊥ = H¹_e(K, V*(1))^⊥ = H¹_g(K, V)`. -/
theorem bergerKernelRemark_of_BK (h101 : B.BergerDef101) (h310 : B.BlochKatoDef310)
    (h38 : B.BlochKatoProp38) : D.BergerKernelRemark := by
  ext y
  rw [LinearMap.mem_ker, h101.2, h38, ← h310, ← expStarAdj_eq_zero_iff]
  constructor
  · intro h
    exact h101.1 (h.trans (map_zero B.ι).symm)
  · intro h
    rw [h, map_zero]

/-- **`exp*` kills the Kummer image** (`DexpKillsKummer`), from Bloch–Kato 3.8, 3.10, 3.11 and
Berger's definition (no use of the p. 116 remark). -/
theorem dexpKillsKummer_of_BK (K : Submodule ℤ_[2] HT) (dexp : HT →ₗ[ℤ_[2]] ℚ_[2])
    (hdexp : ∀ x, dexp x = D.expStarV (D.rat x)) (h101 : B.BergerDef101)
    (h310 : B.BlochKatoDef310) (h38 : B.BlochKatoProp38) (hBK2 : D.BlochKatoEx3112)
    (hBK1 : D.BlochKatoEx3111 K) : DexpKillsKummer dexp K :=
  BlochKatoLocalData.dexpKillsKummer_of_printed D K dexp hdexp (B.bergerKernelRemark_of_BK h101 h310 h38) hBK2 hBK1

/-- **The kernel of `exp*` lies in the Kummer image** (`DexpKerLeKummer`), from Bloch–Kato 3.8,
3.10, 3.11 and Berger's definition (no use of the p. 116 remark). -/
theorem dexpKerLeKummer_of_BK (K : Submodule ℤ_[2] HT) [Module.IsTorsionFree ℤ_[2] (HT ⧸ K)]
    (dexp : HT →ₗ[ℤ_[2]] ℚ_[2]) (hdexp : ∀ x, dexp x = D.expStarV (D.rat x))
    (h101 : B.BergerDef101) (h310 : B.BlochKatoDef310) (h38 : B.BlochKatoProp38)
    (hBK2 : D.BlochKatoEx3112) (hBK1 : D.BlochKatoEx3111 K) : DexpKerLeKummer dexp K :=
  BlochKatoLocalData.dexpKerLeKummer_of_printed D K dexp hdexp (B.bergerKernelRemark_of_BK h101 h310 h38) hBK2 hBK1

end DualData

end BlochKatoLocalData

end ZInQ.Manuscript.RC.Even.ExpStar
