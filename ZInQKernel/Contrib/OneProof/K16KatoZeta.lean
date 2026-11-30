import ZInQKernel.Contrib.OneProof.K16KatoShapiro
import ZInQKernel.Contrib.OneProof.K16KatoModular
import ZInQKernel.Contrib.OneProof.KatoEtaleConeKatoNatural
import ZInQKernel.Contrib.OneProof.K16BadPlaceFrobTLevel
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-! # The shared Kato zeta-element node `KatoZetaSystem W M`

`KatoZetaSystem W M` (for `W : KatoNewformRep E'`) holds DATA only: Kato's lattice `L` of
`W.V = V_{ℚ₂}(f)`, the smoothing integers, the fixed `ξ`-combination, the comparison exponent `cE`
with `T₂E'`, the Shapiro-form towers of zeta classes `z D`, and the further objects of the other
consumers. Every printed or transcribed property is a separate `Prop` on `Z`, owned by its
consumer; here `KatoProp812 Z` (Prop. 8.12 / (13.1.1), Shapiro transcription).

* `fullFrobUnit q`: `[q] ∈ fullIwasawaRingˣ` (`q mod 2^{n+2}` at level `n`);
  `fullProj_fullFrobUnit`: its image in `cycIwasawaRing` is `cycFrobUnit q`.
* `katoZSHgen T ρ hc M D = 𝐇¹(T ⊗ ℤ₂[(ℤ/D)ˣ])` (Shapiro form of `lim_n H¹(ℤ[ζ_{D2ⁿ}, 1/2], T)`).
* `katoFrobOp T ρ hc M D ℓ`: Kato's natural action of the arithmetic Frobenius `σ_ℓ` of
  `ℚ(ζ_{D2^∞})`: the natural action of `[ℓ] ∈ fullIwasawaRing` on the `2`-power tower composed with
  multiplication by `[ℓ mod D]` on the coefficient; `katoEulerOp … a ℓ = P_ℓ(ℓ⁻¹σ_ℓ⁻¹)` with
  `P_ℓ(t) = 1 − a t + ℓ t²`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

open scoped TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.K16CoeffSheaf
  ZInQ.Contrib.K16LocalCone ZInQ.Contrib.K16KatoModular

section FullFrob

/-- `q mod 2^{n+2}` as a unit, `q` odd. -/
def fullUnitOf (q : ℕ) (hq : Odd q) (n : ℕ) : FullGroup n :=
  ZMod.unitOfCoprime q (Nat.Coprime.pow_right (n + 2) (Nat.coprime_two_right.mpr hq))

theorem coe_fullUnitOf (q : ℕ) (hq : Odd q) (n : ℕ) :
    ((fullUnitOf q hq n : FullGroup n) : ZMod (2 ^ (n + 2))) = q :=
  rfl

theorem fullGroupReduction_fullUnitOf (q : ℕ) (hq : Odd q) (n : ℕ) :
    fullGroupReduction n (fullUnitOf q hq (n + 1)) = fullUnitOf q hq n := by
  apply Units.ext
  rw [coe_fullGroupReduction, coe_fullUnitOf, coe_fullUnitOf, map_natCast]

/-- The element `([q])_n` of `fullIwasawaRing`. -/
def fullFrobElt (q : ℕ) (hq : Odd q) (inv : Bool) : fullIwasawaRing :=
  ⟨fun n => MonoidAlgebra.single (if inv then (fullUnitOf q hq n)⁻¹ else fullUnitOf q hq n) 1,
    fun n => by
      change fullTransition n (MonoidAlgebra.single _ 1) = MonoidAlgebra.single _ 1
      rw [fullTransition_single, map_one]
      cases inv
      · simp only [Bool.false_eq_true, ↓reduceIte, fullGroupReduction_fullUnitOf]
      · simp only [↓reduceIte, map_inv, fullGroupReduction_fullUnitOf]⟩

/-- **`σ_q = ([q mod 2^{n+2}])_n`**, a unit of `fullIwasawaRing`. -/
def fullFrobUnit (q : ℕ) (hq : Odd q) : fullIwasawaRingˣ where
  val := fullFrobElt q hq false
  inv := fullFrobElt q hq true
  val_inv := Subtype.ext (funext fun n => by
    change MonoidAlgebra.single (fullUnitOf q hq n) (1 : ZMod (2 ^ n)) *
      MonoidAlgebra.single (fullUnitOf q hq n)⁻¹ 1 = 1
    rw [MonoidAlgebra.single_mul_single, mul_inv_cancel, mul_one]
    rfl)
  inv_val := Subtype.ext (funext fun n => by
    change MonoidAlgebra.single (fullUnitOf q hq n)⁻¹ (1 : ZMod (2 ^ n)) *
      MonoidAlgebra.single (fullUnitOf q hq n) 1 = 1
    rw [MonoidAlgebra.single_mul_single, inv_mul_cancel, mul_one]
    rfl)

theorem cycProjHom_fullUnitOf (q : ℕ) (hq : Odd q) (n : ℕ) :
    cycProjHom n (fullUnitOf q hq n) = cycFrob (q : ℤ) (by exact_mod_cast hq.natCast) n :=
  deckGamma_eq_cycFrob n (MonoidHom.id (FullGroup n)) (fullUnitOf q hq n) q
    (by exact_mod_cast hq.natCast) (coe_fullUnitOf q hq n)

/-- **The image of `σ_q` in `cycIwasawaRing` is `cycFrobUnit q`.** -/
theorem fullProj_fullFrobUnit (q : ℕ) (hq : Odd q) :
    fullProj (fullFrobUnit q hq : fullIwasawaRing) =
      (cycFrobUnit (q : ℤ) (by exact_mod_cast hq.natCast) : cycIwasawaRing) := by
  apply Subtype.ext
  funext n
  change fullProjLevel n (MonoidAlgebra.single (fullUnitOf q hq n) 1) =
    MonoidAlgebra.single (cycFrob (q : ℤ) _ n) 1
  rw [fullProjLevel_single, cycProjHom_fullUnitOf]

theorem fullProj_fullFrobUnit_inv (q : ℕ) (hq : Odd q) :
    fullProj (((fullFrobUnit q hq)⁻¹ : fullIwasawaRingˣ) : fullIwasawaRing) =
      (((cycFrobUnit (q : ℤ) (by exact_mod_cast hq.natCast))⁻¹ : cycIwasawaRingˣ) :
        cycIwasawaRing) := by
  have h := congrArg Units.val (map_inv (Units.map fullProj.toMonoidHom) (fullFrobUnit q hq))
  have h2 : Units.map fullProj.toMonoidHom (fullFrobUnit q hq) =
      cycFrobUnit (q : ℤ) (by exact_mod_cast hq.natCast) :=
    Units.ext (fullProj_fullFrobUnit q hq)
  rw [h2] at h
  exact h

end FullFrob


section Ops

variable (T : Type) [AddCommGroup T] [Module ℤ_[2] T]
  (ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T)) (hc : KatoContinuous T ρ)
  (M : ℕ) [NeZero M]

/-- **`𝐇¹(T ⊗ ℤ₂[(ℤ/D)ˣ])`**, the Shapiro form of `lim_n H¹(ℤ[ζ_{D2ⁿ}, 1/2], T)` (natural action). -/
abbrev katoZSHgen (D : ℕ+) : Type :=
  katoNATH M (katoShapT T D) (katoShapRho T ρ D) (katoShapCont D hc) 1

/-- `𝐇¹` of the coefficient multiplication by `[g]`. -/
def katoShapMulH (D : ℕ+) (g : (ZMod D)ˣ) :
    Module.End fullIwasawaRing (katoZSHgen T ρ hc M D) :=
  katoNATHMap M (katoShapCont D hc) (katoShapCont D hc) (katoShapMul_equivariant T ρ D g) 1

/-- `𝐇¹` of the coefficient projection `T_{D'} → T_D`, `D ∣ D'` (Shapiro's corestriction). -/
def katoShapProjH {D D' : ℕ+} (h : (D : ℕ) ∣ D') :
    katoZSHgen T ρ hc M D' →ₗ[fullIwasawaRing] katoZSHgen T ρ hc M D :=
  katoNATHMap M (katoShapCont D' hc) (katoShapCont D hc) (katoShapProj_equivariant T ρ h) 1

/-- `ℓ mod D` as a unit (`1` if `ℓ` is not prime to `D`). -/
def katoUnitMod (D ℓ : ℕ) : (ZMod D)ˣ :=
  if h : Nat.Coprime ℓ D then ZMod.unitOfCoprime ℓ h else 1

/-- **Kato's natural action of the arithmetic Frobenius `σ_ℓ⁻¹`** on `𝐇¹(T_D)`: the natural action
of `[ℓ]⁻¹` on the `2`-power tower composed with multiplication by `[ℓ mod D]⁻¹` on the coefficient
(`ℓ` odd, prime to `D`; `0` otherwise). -/
def katoFrobInvOp (D : ℕ+) (ℓ : ℕ) : Module.End fullIwasawaRing (katoZSHgen T ρ hc M D) :=
  if hℓ : Odd ℓ then
    (((fullFrobUnit ℓ hℓ)⁻¹ : fullIwasawaRingˣ) : fullIwasawaRing) •
      katoShapMulH T ρ hc M D (katoUnitMod D ℓ)⁻¹
  else 0

/-- **The Euler factor `P_ℓ(ℓ⁻¹σ_ℓ⁻¹)`** on `𝐇¹(T_D)`, `P_ℓ(t) = 1 − a t + ℓ t²`:
`1 − (a ℓ⁻¹) σ_ℓ⁻¹ + ℓ⁻¹ σ_ℓ⁻²`. -/
def katoEulerOp (D : ℕ+) (a : ℤ) (ℓ : ℕ) : Module.End fullIwasawaRing (katoZSHgen T ρ hc M D) :=
  if hℓ : Odd ℓ then
    1 - algebraMap ℤ_[2] fullIwasawaRing (((a : ℤ) : ℤ_[2]) * qinvZ2 ℓ hℓ) •
        katoFrobInvOp T ρ hc M D ℓ +
      algebraMap ℤ_[2] fullIwasawaRing (qinvZ2 ℓ hℓ) • katoFrobInvOp T ρ hc M D ℓ ^ 2
  else 1

/-- The product of the Euler factors over a finite set of primes, with the coefficients `a`. -/
def katoEulerProd (D : ℕ+) (a : ℕ → ℤ) (S : Finset ℕ) :
    Module.End fullIwasawaRing (katoZSHgen T ρ hc M D) :=
  (S.toList.map fun ℓ => katoEulerOp T ρ hc M D (a ℓ) ℓ).prod

end Ops

section System

variable {E' : WeierstrassCurve ℚ}

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

/-- The lattice `L(1)`: `L` with the action `σ ↦ κ(σ) ρ_L(σ)` (Kato's `V_{O_λ}(f)(k − r)` at
`k = 2`, `r = 1`). -/
def katoL1Rep (W : KatoNewformRep E') (L : KatoLattice W) :
    (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (L.L →ₗ[ℤ_[2]] L.L) where
  toFun σ := ((katoKappa σ : ℤ_[2]ˣ) : ℤ_[2]) • L.rep σ
  map_one' := by rw [map_one, map_one, Units.val_one, one_smul]
  map_mul' σ τ := by
    rw [map_mul, map_mul, Units.val_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, mul_comm]

/-- The lattice `T₂E' ⊂ V` (via `e`). -/
def katoTateLat (W : KatoNewformRep E') : Submodule ℤ_[2] W.V :=
  LinearMap.range ((W.e.toLinearMap.restrictScalars ℤ_[2]) ∘ₗ
    (TensorProduct.mk ℤ_[2] ℚ_[2] (ellTate E' katoGTOmega) 1))

/-- **The shared Kato zeta-element node** (Kato, Astérisque 295, §8.9–8.12, §13.9; `k = 2`,
`r = r′ = 1`, `p = 2`, `F = ℚ`). Every field is DATA; all content is in the consumers' predicates on
`Z : KatoZetaSystem W M` (`KatoProp812` here; the others in their own files). -/
structure KatoZetaSystem (W : KatoNewformRep E') (M : ℕ) [NeZero M] where
  /-- Kato's lattice `V_{O_λ}(f)` of `W.V` (tex (K4) `L_f`). -/
  L : KatoLattice W
  /-- Continuity of `L(1)`. -/
  hcL : KatoContinuous L.L (katoL1Rep W L)
  /-- The smoothing integers `c`, `d_s` (tex (K5)). -/
  c : ℕ
  ds : ℕ
  /-- The fixed `SL₂(ℤ)`-combination `ξ` (tex 6923–6929). -/
  ξ : Matrix.SpecialLinearGroup (Fin 2) ℤ →₀ ℤ
  /-- The comparison exponent: `2^{cE} L(1) ⊆ T₂E'` (tex 6920–6921). -/
  cE : ℕ
  idx : ∀ v ∈ L.L, (2 : ℤ_[2]) ^ cE • v ∈ katoTateLat W
  /-- The Shapiro-form `2^∞`-towers `(_{c,d_s}z_{D2ⁿ}(f,1,1,ξ,prime(2DN)))_n` in `𝐇¹(L(1) ⊗ ℤ₂[(ℤ/D)ˣ])`. -/
  z : ∀ D : ℕ+, katoZSHgen L.L (katoL1Rep W L) hcL M D
  /-- `S(f)` with its de Rham generator `f₀` (Kato 6.3, 9.4; tex 7137). -/
  Sf : Type
  [Sf_acg : AddCommGroup Sf]
  [Sf_mod : Module ℚ Sf]
  Sf_rank : Module.finrank ℚ Sf = 1
  f₀ : Sf
  f₀_ne : f₀ ≠ 0
  /-- Betti `V_ℚ(f)` with complex conjugation `ιB` (Kato 6.3, p. 162). -/
  VB : Type
  [VB_acg : AddCommGroup VB]
  [VB_mod : Module ℚ VB]
  VB_rank : Module.finrank ℚ VB = 2
  ιB : VB →ₗ[ℚ] VB
  ιB_invol : ∀ v, ιB (ιB v) = v
  /-- `per_f : S(f) → ℂ ⊗ V_ℚ(f)`. -/
  perf : Sf →ₗ[ℚ] TensorProduct ℚ ℂ VB
  /-- `δ(f, 1, ξ) ∈ V_ℚ(f)` (Kato 6.4, p. 162). -/
  δ : Matrix.SpecialLinearGroup (Fin 2) ℤ → VB
  /-- `L_S(f, χ, 1)`. -/
  LS : Finset ℕ → (m : ℕ) → DirichletCharacter ℂ m → ℂ
  /-- De Rham zeta elements `_{c,d}z_m(f,1,1,ξ,S) ∈ S(f) ⊗ ℚ(ζ_m)` (Kato 5.2). -/
  zdR : (m : ℕ) → ℤ → ℤ → Matrix.SpecialLinearGroup (Fin 2) ℤ → Finset ℕ →
    TensorProduct ℚ Sf (CyclotomicField m ℚ)
  /-- `H¹(ℚ(ζ_m) ⊗ ℚ₂, V(f)(1))`. -/
  H1loc : ℕ → Type
  [H1loc_acg : ∀ m, AddCommGroup (H1loc m)]
  [H1loc_mod : ∀ m, Module ℚ_[2] (H1loc m)]
  /-- The localization at `2` of `_{c,d}z_m^{(2)}(f,1,1,ξ,S)`. -/
  zloc : (m : ℕ) → ℤ → ℤ → Matrix.SpecialLinearGroup (Fin 2) ℤ → Finset ℕ → H1loc m
  /-- `exp*_f` (Kato 9.4, p. 188). -/
  expStarF : (m : ℕ) → H1loc m →ₗ[ℚ_[2]] TensorProduct ℚ ℚ_[2] (TensorProduct ℚ Sf (CyclotomicField m ℚ))
  /-- The rational basis `e_B^±` of `V_ℚ(f)^±` and the periods `Ω^±` (tex 7128–7142). -/
  eB : Bool → VB
  Ωper : Bool → ℂ
  /-- The finite-order characters `χ′` of `G_∞` and the field `F̄_λ`. -/
  chiIdx : Type
  Fbar : Type
  [Fbar_field : Field Fbar]
  [Fbar_alg : Algebra ℚ_[2] Fbar]
  /-- The evaluation `ev_χ′ : Λ → F̄_λ`. -/
  ev : chiIdx → KatoLam →+* Fbar
  /-- Kato's specialization (13.7.1) on the untwisted level-`D` module. -/
  sp : ∀ D : ℕ+, chiIdx → katoZSHgen L.L (katoL1Rep W L) hcL M D →+ Fbar
  /-- Kato's specialization (13.7.1) on `𝐇¹(T(χ))` (twisted, through the χχ′-sum). -/
  spTw : ∀ (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))), chiIdx →
      katoNAH M E' χ hχ 1 →+ Fbar

attribute [instance] KatoZetaSystem.Sf_acg KatoZetaSystem.Sf_mod KatoZetaSystem.VB_acg
  KatoZetaSystem.VB_mod KatoZetaSystem.H1loc_acg KatoZetaSystem.H1loc_mod
  KatoZetaSystem.Fbar_field KatoZetaSystem.Fbar_alg

variable {W : KatoNewformRep E'} {M : ℕ} [NeZero M]

/-- The primes newly introduced from `D` to `D'`: `prime(D') \ prime(2DN)`. -/
def katoNewPrimes (W : KatoNewformRep E') (D D' : ℕ) : Finset ℕ :=
  D'.primeFactors \ (2 * D * W.N).primeFactors

/-- **Kato, Prop. 8.12 / (13.1.1), Shapiro transcription** (the norm relation of the zeta classes).

Kato, Astérisque 295, Prop. 8.12, p. 186 (verbatim): "Let the notation be as in (8.1.3). Let
m′ ⩾ 1, m | m′, let S′ be a finite set of prime numbers such that S ∪ prime(m′) ⊂ S′ and
prime(cd) ∩ S′ = ∅. Then the norm map H¹(ℤ[ζ_{m′}, 1/p], V_{O_λ}(f)) → H¹(ℤ[ζ_m, 1/p], V_{O_λ}(f))
sends _{c,d}z_{m′}^{(p)}(f, r, r′, ξ, S′) to (∏_{ℓ∈S′−S} (1 − ā_ℓσ_ℓ^{−1}·ℓ^{−r} +
ε̄(ℓ)σ_ℓ^{−2}·ℓ^{k−1−2r})) · _{c,d}z_m^{(p)}(f, r, r′, ξ, S). This follows from 8.10."

(13.1.1), p. 225 (verbatim): "For m, m′ ∈ Ξ such that m | m′, the norm map
H¹(ℤ[ζ_{m′}, 1/p], T) → H¹(ℤ[ζ_m, 1/p], T) sends z_{m′} to (∏_ℓ P_ℓ(ℓ^{−1}σ_ℓ^{−1})) · z_m, where ℓ
ranges over all prime numbers which divide m′ but do not divide m, σ_ℓ is the arithmetic Frobenius
of ℓ in Gal(ℚ(ζ_m)/ℚ), and we regard P_ℓ(ℓ^{−1}σ_ℓ^{−1}) as an element of the group ring
O_L[Gal(ℚ(ζ_m)/ℚ)] which acts naturally on H¹(ℤ[ζ_m, 1/p], T)."

Example 13.3, p. 225 (verbatim): "det_{O_L}(1 − Fr_ℓ^{−1}·t; V_{F_λ}(f)) = 1 − a_ℓt + ε(ℓ)ℓ^{k−1}t²
… Hence P_ℓ(t) = det_{O_L}(1 − Fr_ℓ·t; T) = 1 − ā_ℓℓ^{1−r}t + ε̄(ℓ)ℓ^{k+1−2r}t²,
P_ℓ(ℓ^{−1}σ_ℓ^{−1}) = 1 − ā_ℓℓ^{−r}σ_ℓ^{−1} + ε̄(ℓ)ℓ^{k−1−2r}σ_ℓ^{−2}." At `k = 2`, `r = 1`, `ε = 1`,
`F = ℚ` (`ā_ℓ = a_ℓ`): `P_ℓ(t) = 1 − a_ℓ t + ℓ t²` and `P_ℓ(ℓ⁻¹σ_ℓ⁻¹) = 1 − a_ℓℓ⁻¹σ_ℓ⁻¹ + ℓ⁻¹σ_ℓ⁻²`,
which is `katoEulerOp … (a ℓ) ℓ` and reproduces (K9) / 8.12's factor.

Transcription (ours): `m = D·2ⁿ` with `S = prime(2DN)`, `S′ = prime(2D′N)`; the norm map is the
coefficient projection `T_{D′} → T_D` on the Shapiro form (`katoShapProjH`), the natural action of
`σ_ℓ` is `katoFrobInvOp` (the natural action of `[ℓ]` on the `2`-power tower, multiplication by
`[ℓ mod D]` on the coefficient, Kato p. 228's convention `σ ⊗ σ_n⁻¹`), and the inverse limit over
`n` is built into `𝐇¹`. -/
def KatoProp812 (Z : KatoZetaSystem W M) : Prop :=
  ∀ (D D' : ℕ+) (h : (D : ℕ) ∣ D'), Odd (D' : ℕ) → Squarefree (D' : ℕ) →
    Nat.Coprime D' (Z.c * Z.ds) →
      katoShapProjH Z.L.L (katoL1Rep W Z.L) Z.hcL M h (Z.z D') =
        katoEulerProd Z.L.L (katoL1Rep W Z.L) Z.hcL M D W.a (katoNewPrimes W D D') (Z.z D)

end System

end ZInQ.Manuscript.RC.KatoSupport
