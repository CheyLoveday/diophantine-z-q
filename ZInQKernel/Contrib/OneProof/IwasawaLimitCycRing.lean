module

public import ZInQKernel.Contrib.OneProof.IwasawaLimitLambda
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Data.ZMod.Basic

/-!
# Lane L3: the pinned cyclotomic Iwasawa ring

`cycIwasawaRing = lim_n ℤ/2ⁿ[Γ_n]` with `Γ_n = Multiplicative (ZMod (2ⁿ))`, as `seqRingLim` of the
system
* `cycLevel n = MonoidAlgebra (ZMod (2 ^ n)) (Multiplicative (ZMod (2 ^ n)))`;
* `cycTransition n : cycLevel (n + 1) →+* cycLevel n`, induced by the reduction
  `ZMod (2 ^ (n + 1)) → ZMod (2 ^ n)` on the coefficients (`MonoidAlgebra.mapRingHom`) and on the
  group (`MonoidAlgebra.mapDomainRingHom`).

The generator of `Γ_n` is `cycGenerator n = Multiplicative.ofAdd 1`, and the transitions send
`[cycGenerator (n + 1)]` to `[cycGenerator n]` (`cycTransition_of_generator`).
-/

@[expose] public noncomputable section

namespace ZInQ.Manuscript.RC.IwasawaLimit

/-- `Γ_n = ℤ/2ⁿ`, written multiplicatively. -/
abbrev CycGroup (n : ℕ) : Type := Multiplicative (ZMod (2 ^ n))

/-- The level `n` ring `ℤ/2ⁿ[Γ_n]`. -/
abbrev cycLevel (n : ℕ) : Type := MonoidAlgebra (ZMod (2 ^ n)) (CycGroup n)

theorem cyc_dvd (n : ℕ) : 2 ^ n ∣ 2 ^ (n + 1) := pow_dvd_pow 2 (Nat.le_succ n)

/-- The reduction `ZMod (2 ^ (n + 1)) →+* ZMod (2 ^ n)`. -/
def cycCoeffReduction (n : ℕ) : ZMod (2 ^ (n + 1)) →+* ZMod (2 ^ n) :=
  ZMod.castHom (cyc_dvd n) (ZMod (2 ^ n))

/-- The reduction `Γ_{n+1} →* Γ_n`. -/
def cycGroupReduction (n : ℕ) : CycGroup (n + 1) →* CycGroup n :=
  AddMonoidHom.toMultiplicative (cycCoeffReduction n).toAddMonoidHom

/-- The transition `ℤ/2ⁿ⁺¹[Γ_{n+1}] →+* ℤ/2ⁿ[Γ_n]`: reduce the coefficients, then the group. -/
def cycTransition (n : ℕ) : cycLevel (n + 1) →+* cycLevel n :=
  (MonoidAlgebra.mapDomainRingHom (ZMod (2 ^ n)) (cycGroupReduction n)).comp
    (MonoidAlgebra.mapRingHom (CycGroup (n + 1)) (cycCoeffReduction n))

/-- **The pinned Iwasawa ring** `lim_n ℤ/2ⁿ[ℤ/2ⁿ]`. -/
abbrev cycIwasawaRing : Type := seqRingLim cycTransition

/-- The generator `1 ∈ ZMod (2ⁿ)`, written multiplicatively. -/
def cycGenerator (n : ℕ) : CycGroup n := Multiplicative.ofAdd 1

theorem cycGroupReduction_generator (n : ℕ) :
    cycGroupReduction n (cycGenerator (n + 1)) = cycGenerator n := by
  simp only [cycGroupReduction, cycGenerator, AddMonoidHom.toMultiplicative_apply_apply,
    toAdd_ofAdd, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, map_one]

theorem cycTransition_of_generator (n : ℕ) :
    cycTransition n (MonoidAlgebra.of (ZMod (2 ^ (n + 1))) (CycGroup (n + 1)) (cycGenerator (n + 1))) =
      MonoidAlgebra.of (ZMod (2 ^ n)) (CycGroup n) (cycGenerator n) := by
  simp only [cycTransition, RingHom.coe_comp, Function.comp_apply, MonoidAlgebra.of_apply,
    MonoidAlgebra.mapRingHom_single, map_one, MonoidAlgebra.mapDomainRingHom_apply,
    MonoidAlgebra.mapDomain_single, cycGroupReduction_generator]

/-- The compatible family `([γ_n])_n ∈ cycIwasawaRing`, the image of `1 + T`. -/
def cycGamma : cycIwasawaRing :=
  ⟨fun n => MonoidAlgebra.of (ZMod (2 ^ n)) (CycGroup n) (cycGenerator n),
    fun n => cycTransition_of_generator n⟩

end ZInQ.Manuscript.RC.IwasawaLimit
