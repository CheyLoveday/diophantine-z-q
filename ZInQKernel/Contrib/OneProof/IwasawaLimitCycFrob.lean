import ZInQKernel.Contrib.OneProof.IwasawaLimitCycKappa
import ZInQKernel.Contrib.OneProof.RC.Even.CycFrobenius

/-!
# Lane L3, edition 5: the Frobenius unit `σ_q` and `D_q ≠ 0`

* `cycGroupUnit g hg`: a compatible family `g n ∈ Γ_n` (`IsCycCompat`) gives a unit of
  `Λ = cycIwasawaRing` with level images `g n` (`cycGroupUnit_proj`).
* `cycFrobUnit q hq`: the unit `σ_q = ([cycFrob q hq n])_n` (the integration lane's `cycFrob`,
  compatible by `cycFrob_transition`).
* `cycFrob_D_ne_zero`: for odd `q` with `q² ≠ 1` and any `a c ∈ ℤ₂`,
  `1 - a σ_q⁻¹ + c σ_q⁻² ≠ 0` in `Λ` (from `exists_cycFrob_order`); `cycPrime_D_ne_zero` for an odd
  prime `q`.
* `cycFrob_hφ`: the `hφ` input for the rank-2 cone `1 - σ_q⁻¹ • Fr` on `Λ ⊗ W`.
* `κ` for `σ_q` is `cycKappa b` with `cycKappa_cone b Fr (cycFrobUnit q hq)`.
-/

noncomputable section

open Polynomial

namespace ZInQ.Manuscript.RC.IwasawaLimit

open ZInQ.Manuscript.RC.Even (cycFrob cycFrob_transition exists_cycFrob_order)

theorem cycTransition_single (n : ℕ) (g : CycGroup (n + 1)) (c : ZMod (2 ^ (n + 1))) :
    cycTransition n (MonoidAlgebra.single g c) =
      MonoidAlgebra.single (cycGroupReduction n g) (cycCoeffReduction n c) := by
  simp only [cycTransition, RingHom.coe_comp, Function.comp_apply,
    MonoidAlgebra.mapRingHom_single, MonoidAlgebra.mapDomainRingHom_apply,
    MonoidAlgebra.mapDomain_single]

/-- A family `g n ∈ Γ_n` compatible with the reductions. -/
def IsCycCompat (g : ∀ n, CycGroup n) : Prop :=
  ∀ n, cycGroupReduction n (g (n + 1)) = g n

/-- The element `([g n])_n` of `Λ`. -/
def cycGroupElt (g : ∀ n, CycGroup n) (hg : IsCycCompat g) : cycIwasawaRing :=
  ⟨fun n => MonoidAlgebra.single (g n) 1, fun n => by
    change cycTransition n (MonoidAlgebra.single (g (n + 1)) 1) = MonoidAlgebra.single (g n) 1
    rw [cycTransition_single, map_one, hg]⟩

theorem isCycCompat_inv (g : ∀ n, CycGroup n) (hg : IsCycCompat g) :
    IsCycCompat fun n => (g n)⁻¹ := fun n => by
  rw [map_inv, hg]

/-- **A compatible family is a unit of `Λ`.** -/
def cycGroupUnit (g : ∀ n, CycGroup n) (hg : IsCycCompat g) : cycIwasawaRingˣ where
  val := cycGroupElt g hg
  inv := cycGroupElt (fun n => (g n)⁻¹) (isCycCompat_inv g hg)
  val_inv := Subtype.ext (funext fun n => by
    change MonoidAlgebra.single (g n) (1 : ZMod (2 ^ n)) * MonoidAlgebra.single (g n)⁻¹ 1 = 1
    rw [MonoidAlgebra.single_mul_single, mul_inv_cancel, mul_one]
    rfl)
  inv_val := Subtype.ext (funext fun n => by
    change MonoidAlgebra.single (g n)⁻¹ (1 : ZMod (2 ^ n)) * MonoidAlgebra.single (g n) 1 = 1
    rw [MonoidAlgebra.single_mul_single, inv_mul_cancel, mul_one]
    rfl)

theorem cycGroupUnit_proj (g : ∀ n, CycGroup n) (hg : IsCycCompat g) (n : ℕ) :
    seqRingLimProj cycTransition n (cycGroupUnit g hg : cycIwasawaRing) =
      MonoidAlgebra.of (ZMod (2 ^ n)) (CycGroup n) (g n) :=
  rfl

theorem cycFrob_compat (q : ℤ) (hq : Odd q) : IsCycCompat (cycFrob q hq) := fun n =>
  congrArg Multiplicative.ofAdd (cycFrob_transition q hq n)

/-- **`σ_q`**, the Frobenius unit `([cycFrob q hq n])_n` of `Λ`. -/
def cycFrobUnit (q : ℤ) (hq : Odd q) : cycIwasawaRingˣ :=
  cycGroupUnit (cycFrob q hq) (cycFrob_compat q hq)

theorem one_le_of_ne_one {n : ℕ} {g : CycGroup n} (h : g ≠ 1) : 1 ≤ n := by
  rcases n with _ | n
  · exact absurd (Subsingleton.elim (α := ZMod 1) _ _) h
  · omega

/-- **`D_q ≠ 0`** for odd `q` with `q² ≠ 1`. -/
theorem cycFrob_D_ne_zero (q : ℤ) (hq : Odd q) (hq1 : q ^ 2 ≠ 1) (a c : ℤ_[2]) :
    (1 - algebraMap ℤ_[2] cycIwasawaRing a *
        (((cycFrobUnit q hq)⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) +
      algebraMap ℤ_[2] cycIwasawaRing c *
        (((cycFrobUnit q hq)⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) ^ 2 : cycIwasawaRing) ≠ 0 := by
  obtain ⟨n, h1, h2⟩ := exists_cycFrob_order q hq hq1
  exact cyc_D_ne_zero (cycFrobUnit q hq) (cycFrob q hq) (fun _ => rfl) a c n
    (one_le_of_ne_one h1) h2

theorem prime_sq_ne_one {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : (p : ℤ) ^ 2 ≠ 1 := by
  have h3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have h3' : (3 : ℤ) ≤ p := by exact_mod_cast h3
  nlinarith

/-- **`D_q ≠ 0`** for an odd prime `q`. -/
theorem cycPrime_D_ne_zero {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hq : Odd (p : ℤ))
    (a c : ℤ_[2]) :
    (1 - algebraMap ℤ_[2] cycIwasawaRing a *
        (((cycFrobUnit p hq)⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) +
      algebraMap ℤ_[2] cycIwasawaRing c *
        (((cycFrobUnit p hq)⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) ^ 2 : cycIwasawaRing) ≠ 0 :=
  cycFrob_D_ne_zero p hq (prime_sq_ne_one hp h2) a c

variable {W : Type} [AddCommGroup W] [Module ℤ_[2] W] [Module.Free ℤ_[2] W]
  [Module.Finite ℤ_[2] W]

/-- **`hφ` at `σ_q`** for the rank-2 cone, `q` odd with `q² ≠ 1`. -/
theorem cycFrob_hφ (b : Module.Basis (Fin 2) ℤ_[2] W) (Fr : W →ₗ[ℤ_[2]] W) (a c : ℤ_[2])
    (hchar : Fr.charpoly = X ^ 2 - C a * X + C c) (q : ℤ) (hq : Odd q) (hq1 : q ^ 2 ≠ 1)
    (R : Type) [CommRing R] [IsDomain R] [Algebra cycIwasawaRing R]
    (hR : Function.Injective (algebraMap cycIwasawaRing R)) :
    Function.Injective ((cycCone Fr (cycFrobUnit q hq)).baseChange R) := by
  obtain ⟨n, h1, h2⟩ := exists_cycFrob_order q hq hq1
  exact cycCone_hφ Fr b (cycFrobUnit q hq) (cycFrob q hq) (fun _ => rfl) a c hchar n
    (one_le_of_ne_one h1) h2 R hR

end ZInQ.Manuscript.RC.IwasawaLimit
