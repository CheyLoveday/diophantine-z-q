import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.PowerSeries.Inverse
import ZInQKernel.Contrib.OneProof.RC.Even.Membership
import ZInQKernel.Contrib.OneProof.RC.Even.AppEDetLength
import ZInQKernel.Contrib.OneProof.RC.Even.AppEMinimalModel

/-!
# Theorem 5.3, Lane RC11-even, App E lane (c): the even scalar `u^{ev}` of (E.4) and (E.4a)

The 11/5 manuscript (`diophantine_zq.tex`), Appendix E, proof of Proposition
`ex:app-even-scalar` (tex 7506–7589). Elliot defines the single scalar `u^{ev}` by

> "For a basis `θ` of the original inverse determinant line, define `u^{ev} θ = 2^{−c_E} a ∧ b`."
> (E.4), tex 7522–7525

where `a` is the connecting class of the fixed real invariant generator and `b` is the integral
positive lift of `2^{c_E+1} F_E Z_F`. Rationally `|G|` is invertible, so the scalar is determined
by its character components. This file gives one Lean definition of `u` for all App E lanes and
proves (E.4a) in the valuation form of the receivers.

**Definitions.** All of them are generic over a subring `A ⊆ ℚ₂[[t]]`; the receivers
instantiate `A = lamHalf`.
* `EvenWedgeModel A nb cE`: the rational (E.4) data, one per character `x` of `G = 𝔽₂^{nb}`.
  It records the `K = Frac A`-space `V x` of dimension two (`H¹(C⁺_x) ⊗ K`), the image `θ x ≠ 0` of
  the inverse determinant basis in `⋀²V x`, and the vectors `a x`, `b x`. These are LABELLED
  INPUTS: their identification with the Galois cohomology of `C⁺` is supplied by the cone lanes.
* `EvenWedgeModel.scalar`: the unique `s ∈ K` with `2^{−c_E} (a ∧ b) = s θ`. This is (E.4)
  (`scalar_spec`, `scalar_unique`, PROVED).
* `toPowerSeries`, `EvenWedgeModel.ux`: the power series representing `scalar x`, junk `0` if
  there is none (`toPowerSeries_eq_of_rep`, `isPowerSeriesRep_unique`, PROVED).
* `EvenWedgeModel.u`: the group-basis coefficients `u_g = 2^{−nb} Σ_x x(g) u_x`, with
  `charEval_u : charEval u x = ux x` (PROVED).

**The hfrac and integrality interface (PROVED).**
* `ux_hfrac`: if `scalar x` has a power-series representative, then `den · ux = num` for every
  fraction `num/den` of `scalar x`.
* `exists_rep_of_constantCoeff_ne_zero`: a fraction with nonvanishing constant term in the
  denominator has a power-series representative.
* `scalar_eq_of_mem`: `ux ∈ A` gives back `scalar x` in `K`.

**(E.4a) (PROVED from labelled inputs).**
* `EvenLocalModel M x R Mj y F`: the localized (E.4) data at one height-one prime, all LABELLED
  INPUTS. It contains:
  * the two-term finite free model `[R² ⊕ R^κ →(0, Δ) R^κ]` of `C⁺_x ⊗ R` in adapted form, with
    `H² ≅ coker Δ = H²(C_{S,x} ⊗ R)`;
  * the basis `(a, ẽ)` of `H¹(C⁺_x ⊗ R)`, with `a ↦ 0` and `ẽ ↦ ê` a generator of `Mj` under the
    cone map;
  * the coordinates of `b`, whose image in `Mj` is `2^{c_E+1} F y`;
  * the rational identification `θ x = w det Δ · a ∧ ẽ` of the original inverse determinant basis
    with the lattice generator.
* `EvenLocalModel.det_identity`: `scalar x · det Δ · w' = 2 F e(y)` for a unit `w'`.
* `EvenLocalModel.hval_R`, `EvenLocalModel.hval`: `v(num) + ℓ_R H² = v(2 · F · e y · den)` for
  every trivialization `e` of `Mj` and every `num/den = scalar x`. This is the receivers' `hval`
  (`E4aRestInputs.hval`).
* `EvenLocalModel.hval_of_hfrac`: the same from `den · ux = num`.
-/

universe u

namespace ZInQ.Manuscript.RC.Even.AppE

open Module

section PowerSeriesRep

variable (A : Subring (PowerSeries ℚ_[2]))

/-- `2 ≠ 0` in the fraction field of a subring of `ℚ₂[[t]]` (PROVED). -/
theorem two_ne_zero_fractionRing : (2 : FractionRing A) ≠ 0 := by
  have h2 : (2 : A) ≠ 0 := by
    intro h
    have h' : ((2 : A) : PowerSeries ℚ_[2]) = 0 := by rw [h]; rfl
    have h'' : (2 : PowerSeries ℚ_[2]) = 0 := h'
    have h3 := congrArg (PowerSeries.constantCoeff (R := ℚ_[2])) h''
    rw [map_ofNat, map_zero] at h3
    exact two_ne_zero h3
  intro h
  apply h2
  apply IsFractionRing.injective A (FractionRing A)
  rw [map_ofNat, map_zero]
  exact h

/-- **A power-series representative** of `s ∈ Frac A`: a power series `v` with `d v = n` for some
fraction `s = n/d`, `n, d ∈ A`, `d ≠ 0`. -/
def IsPowerSeriesRep (s : FractionRing A) (v : PowerSeries ℚ_[2]) : Prop :=
  ∃ n d : A, d ≠ 0 ∧ (d : PowerSeries ℚ_[2]) * v = n ∧
    s * algebraMap A (FractionRing A) d = algebraMap A (FractionRing A) n

variable {A}

/-- A nonzero element of `A` is nonzero as a power series (PROVED). -/
theorem coe_ne_zero_of_ne_zero {d : A} (hd : d ≠ 0) : (d : PowerSeries ℚ_[2]) ≠ 0 :=
  fun h => hd (Subtype.ext h)

/-- **Fractions of a representative** (PROVED): if `v` represents `s`, then `den · v = num` for
every `num/den = s`. -/
theorem IsPowerSeriesRep.mul_eq {s : FractionRing A} {v : PowerSeries ℚ_[2]}
    (hv : IsPowerSeriesRep A s v) {num den : A}
    (hs : s * algebraMap A (FractionRing A) den = algebraMap A (FractionRing A) num) :
    (den : PowerSeries ℚ_[2]) * v = num := by
  obtain ⟨n, d, hd, hdv, hsd⟩ := hv
  have hK : algebraMap A (FractionRing A) (num * d) = algebraMap A (FractionRing A) (den * n) := by
    rw [map_mul, map_mul, ← hs, ← hsd]
    ring
  have hA : num * d = den * n := IsFractionRing.injective A (FractionRing A) hK
  have hP : (num : PowerSeries ℚ_[2]) * d = den * n := by exact_mod_cast congrArg Subtype.val hA
  have hd' := coe_ne_zero_of_ne_zero hd
  apply mul_left_cancel₀ hd'
  calc (d : PowerSeries ℚ_[2]) * (den * v) = den * (d * v) := by ring
    _ = den * n := by rw [hdv]
    _ = d * num := by rw [← hP]; ring

/-- **The representative is unique** (PROVED). -/
theorem isPowerSeriesRep_unique {s : FractionRing A} {v v' : PowerSeries ℚ_[2]}
    (hv : IsPowerSeriesRep A s v) (hv' : IsPowerSeriesRep A s v') : v = v' := by
  obtain ⟨n, d, hd, hdv, hsd⟩ := hv'
  have h := hv.mul_eq hsd
  rw [← hdv] at h
  exact mul_left_cancel₀ (coe_ne_zero_of_ne_zero hd) h

variable (A)

open Classical in
/-- **The power series of `s ∈ Frac A`**: its representative if one exists, `0` otherwise. -/
noncomputable def toPowerSeries (s : FractionRing A) : PowerSeries ℚ_[2] :=
  if h : ∃ v, IsPowerSeriesRep A s v then Classical.choose h else 0

variable {A}

/-- The power series of a representable `s` represents it (PROVED). -/
theorem toPowerSeries_spec {s : FractionRing A} (h : ∃ v, IsPowerSeriesRep A s v) :
    IsPowerSeriesRep A s (toPowerSeries A s) := by
  unfold toPowerSeries
  split_ifs
  exact Classical.choose_spec h

/-- **`toPowerSeries` is the representative** (PROVED). -/
theorem toPowerSeries_eq_of_rep {s : FractionRing A} {v : PowerSeries ℚ_[2]}
    (hv : IsPowerSeriesRep A s v) : toPowerSeries A s = v :=
  isPowerSeriesRep_unique (toPowerSeries_spec ⟨v, hv⟩) hv

/-- **A fraction with nonzero central denominator is a power series** (PROVED): if
`s · d = n` with `d(0) ≠ 0`, then `n · d⁻¹ ∈ ℚ₂[[t]]` represents `s`. This is how integrality at
`(t)` enters. -/
theorem exists_rep_of_constantCoeff_ne_zero {s : FractionRing A} {n d : A}
    (hd0 : PowerSeries.constantCoeff (d : PowerSeries ℚ_[2]) ≠ 0)
    (hs : s * algebraMap A (FractionRing A) d = algebraMap A (FractionRing A) n) :
    ∃ v, IsPowerSeriesRep A s v := by
  have hd : d ≠ 0 := by
    rintro rfl
    exact hd0 (by simp)
  refine ⟨(n : PowerSeries ℚ_[2]) * (d : PowerSeries ℚ_[2])⁻¹, n, d, hd, ?_, hs⟩
  rw [mul_comm (n : PowerSeries ℚ_[2]), ← mul_assoc, PowerSeries.mul_inv_cancel _ hd0, one_mul]

/-- **Back from `A` to `Frac A`** (PROVED): if `s` is representable and its power series lies
in `A`, the power series is `s`. -/
theorem algebraMap_toPowerSeries {s : FractionRing A} (h : ∃ v, IsPowerSeriesRep A s v)
    (hx : toPowerSeries A s ∈ A) :
    algebraMap A (FractionRing A) ⟨toPowerSeries A s, hx⟩ = s := by
  obtain ⟨n, d, hd, hdv, hsd⟩ := toPowerSeries_spec h
  have hA : d * ⟨toPowerSeries A s, hx⟩ = n :=
    Subtype.ext (show (d : PowerSeries ℚ_[2]) * toPowerSeries A s = n from hdv)
  have hdK : algebraMap A (FractionRing A) d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).mpr hd
  apply mul_left_cancel₀ hdK
  rw [← map_mul, hA, ← hsd, mul_comm]

end PowerSeriesRep

section Characters

/-- The sign character is symmetric (PROVED). -/
theorem chi_comm {b : ℕ} (x g : Fin b → ZMod 2) : chi x g = chi g x := by
  unfold chi
  rw [dotProduct_comm]

/-- **Orthogonality in the address** (PROVED): `Σ_g x(g) y(g) = 2^b [x = y]`. -/
theorem sum_chi_mul_chi {b : ℕ} (x y : Fin b → ZMod 2) :
    ∑ g, ((chi x g : ℤ) : ℚ_[2]) * ((chi y g : ℤ) : ℚ_[2]) =
      if y = x then (2 : ℚ_[2]) ^ b else 0 := by
  have H : ∑ g, chi x g * chi y g = if y = x then (2 : ℤ) ^ b else 0 := by
    have h1 : ∀ g, chi x g * chi y g = chi g (x - y) := fun g => by
      rw [chi_comm x g, chi_comm y g, chi_sub]
    rw [Finset.sum_congr rfl fun g _ => h1 g, sum_chi]
    by_cases hxy : x = y
    · subst hxy
      simp
    · simp [sub_eq_zero, hxy, Ne.symm hxy]
  have H' := congrArg (fun z : ℤ => (z : ℚ_[2])) H
  simp only [Int.cast_sum, Int.cast_mul] at H'
  rw [H']
  split_ifs <;> simp

/-- **Character evaluation inverts Fourier inversion** (PROVED): for
`u_g = 2^{−b} Σ_y y(g) v_y`, `charEval u x = v_x`. -/
theorem charEval_fourier {b : ℕ} (v : (Fin b → ZMod 2) → PowerSeries ℚ_[2])
    (x : Fin b → ZMod 2) :
    charEval (fun g => ((2 : ℚ_[2])⁻¹) ^ b • ∑ y, ((chi y g : ℤ) : ℚ_[2]) • v y) x = v x := by
  unfold charEval
  have key : ∀ g, ((chi x g : ℤ) : ℚ_[2]) • (((2 : ℚ_[2])⁻¹) ^ b •
      ∑ y, ((chi y g : ℤ) : ℚ_[2]) • v y) = ((2 : ℚ_[2])⁻¹) ^ b •
      ∑ y, (((chi x g : ℤ) : ℚ_[2]) * ((chi y g : ℤ) : ℚ_[2])) • v y := by
    intro g
    rw [smul_comm, Finset.smul_sum]
    congr 1
    exact Finset.sum_congr rfl fun y _ => smul_smul _ _ _
  rw [Finset.sum_congr rfl fun g _ => key g, ← Finset.smul_sum, Finset.sum_comm]
  have key2 : ∀ y, ∑ g, (((chi x g : ℤ) : ℚ_[2]) * ((chi y g : ℤ) : ℚ_[2])) • v y =
      (if y = x then (2 : ℚ_[2]) ^ b else 0) • v y := by
    intro y
    rw [← Finset.sum_smul, sum_chi_mul_chi]
  rw [Finset.sum_congr rfl fun y _ => key2 y]
  simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, smul_smul]
  rw [← mul_pow, inv_mul_cancel₀ (two_ne_zero : (2 : ℚ_[2]) ≠ 0), one_pow, one_smul]

end Characters

section WedgeModel

/-- **The rational (E.4) data of one family** (LABELLED INPUTS; tex 7506–7545). For each
character `x` of `G = 𝔽₂^{nb}`:
* `V x`: `H¹(C⁺_x) ⊗ K`, of dimension two over `K = Frac A`;
* `θ x ≠ 0`: the image of the original inverse determinant basis in `⋀²V x`;
* `a x`: the connecting class of the fixed real invariant generator;
* `b x`: the integral positive lift of `2^{c_E+1} F_E Z_F`.

The clearing exponent `cE` is a parameter, fixed before the family. -/
structure EvenWedgeModel (A : Subring (PowerSeries ℚ_[2])) (nb cE : ℕ) where
  /-- `H¹(C⁺_x) ⊗ Frac A` -/
  V : (Fin nb → ZMod 2) → Type
  [acg : ∀ x, AddCommGroup (V x)]
  [mod : ∀ x, Module (FractionRing A) (V x)]
  rank : ∀ x, Module.finrank (FractionRing A) (V x) = 2
  /-- the image of the original inverse determinant basis -/
  θ : ∀ x, ⋀[FractionRing A]^2 (V x)
  θ_ne : ∀ x, θ x ≠ 0
  /-- the connecting class of the real invariant generator -/
  a : ∀ x, V x
  /-- the positive lift of `2^{c_E+1} F_E Z_F` -/
  b : ∀ x, V x

attribute [instance] EvenWedgeModel.acg EvenWedgeModel.mod

variable {A : Subring (PowerSeries ℚ_[2])} {nb cE : ℕ}

/-- In a two-dimensional space over a field, every nonzero `θ ∈ ⋀²V` generates `⋀²V`
(PROVED). -/
theorem span_eq_top_of_ne_zero {K : Type u} [Field K] {V : Type u} [AddCommGroup V] [Module K V]
    (hV : Module.finrank K V = 2) {θ : ⋀[K]^2 V} (hθ : θ ≠ 0) : Submodule.span K {θ} = ⊤ := by
  have : Module.Finite K V := Module.finite_of_finrank_eq_succ hV
  let e := Module.finBasisOfFinrankEq K V hV
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    ((span_wedge_basis_eq_top e).symm ▸ Submodule.mem_top :
      θ ∈ Submodule.span K {exteriorPower.ιMulti K 2 ![e 0, e 1]})
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hθ (by rw [← hc, zero_smul])
  rw [eq_top_iff, ← span_wedge_basis_eq_top e, Submodule.span_le, Set.singleton_subset_iff]
  have : exteriorPower.ιMulti K 2 ![e 0, e 1] = c⁻¹ • θ := by
    rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  rw [SetLike.mem_coe, this]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self θ)

/-- `θ x` generates `⋀²V x` (PROVED). -/
theorem EvenWedgeModel.span_θ (M : EvenWedgeModel A nb cE) (x : Fin nb → ZMod 2) :
    Submodule.span (FractionRing A) {M.θ x} = ⊤ :=
  span_eq_top_of_ne_zero (M.rank x) (M.θ_ne x)

/-- The wedge `2^{−c_E} a ∧ b` is a multiple of `θ` (PROVED). -/
theorem EvenWedgeModel.exists_scalar (M : EvenWedgeModel A nb cE) (x : Fin nb → ZMod 2) :
    ∃ s : FractionRing A, ((2 : FractionRing A) ^ cE)⁻¹ •
      exteriorPower.ιMulti (FractionRing A) 2 ![M.a x, M.b x] = s • M.θ x :=
  (Submodule.mem_span_singleton.mp ((M.span_θ x).symm ▸ Submodule.mem_top)).imp
    fun _ h => h.symm

/-- **(E.4): the scalar `u_x^{ev} ∈ Frac A`**, the unique `s` with
`2^{−c_E} (a ∧ b) = s θ` (tex 7522–7525). -/
noncomputable def EvenWedgeModel.scalar (M : EvenWedgeModel A nb cE) (x : Fin nb → ZMod 2) :
    FractionRing A :=
  Classical.choose (M.exists_scalar x)

/-- **(E.4) holds for `scalar`** (PROVED). -/
theorem EvenWedgeModel.scalar_spec (M : EvenWedgeModel A nb cE) (x : Fin nb → ZMod 2) :
    ((2 : FractionRing A) ^ cE)⁻¹ • exteriorPower.ιMulti (FractionRing A) 2 ![M.a x, M.b x] =
      M.scalar x • M.θ x :=
  Classical.choose_spec (M.exists_scalar x)

/-- **The (E.4) scalar is unique** (PROVED). -/
theorem EvenWedgeModel.scalar_unique (M : EvenWedgeModel A nb cE) (x : Fin nb → ZMod 2)
    {s : FractionRing A}
    (hs : ((2 : FractionRing A) ^ cE)⁻¹ • exteriorPower.ιMulti (FractionRing A) 2 ![M.a x, M.b x] =
      s • M.θ x) : s = M.scalar x := by
  have : Module.Finite (FractionRing A) (M.V x) := Module.finite_of_finrank_eq_succ (M.rank x)
  exact smul_generator_injective (Module.finBasisOfFinrankEq _ _ (M.rank x)) (M.span_θ x)
    (hs.symm.trans (M.scalar_spec x))

/-- **The constituent `u_x`** as a power series: the representative of `scalar x`. -/
noncomputable def EvenWedgeModel.ux (M : EvenWedgeModel A nb cE) (x : Fin nb → ZMod 2) :
    PowerSeries ℚ_[2] :=
  toPowerSeries A (M.scalar x)

/-- **The even scalar `u^{ev}`** by its group-basis coefficients,
`u_g = 2^{−nb} Σ_x x(g) u_x` (Fourier inversion; tex 7591–7595). -/
noncomputable def EvenWedgeModel.u (M : EvenWedgeModel A nb cE) (g : Fin nb → ZMod 2) :
    PowerSeries ℚ_[2] :=
  ((2 : ℚ_[2])⁻¹) ^ nb • ∑ x, ((chi x g : ℤ) : ℚ_[2]) • M.ux x

/-- **`charEval u x = u_x`** (PROVED). -/
theorem EvenWedgeModel.charEval_u (M : EvenWedgeModel A nb cE) (x : Fin nb → ZMod 2) :
    charEval M.u x = M.ux x :=
  charEval_fourier M.ux x

/-- **hfrac** (PROVED): if `scalar x` has a power-series representative, then `den · u_x = num` for
every fraction `num/den` of `scalar x`. -/
theorem EvenWedgeModel.ux_hfrac (M : EvenWedgeModel A nb cE) (x : Fin nb → ZMod 2)
    (hrep : ∃ v, IsPowerSeriesRep A (M.scalar x) v) {num den : A}
    (hs : M.scalar x * algebraMap A (FractionRing A) den = algebraMap A (FractionRing A) num) :
    (den : PowerSeries ℚ_[2]) * M.ux x = num :=
  (toPowerSeries_spec hrep).mul_eq hs

/-- **The fraction of `u_x`** (PROVED): if `u_x` represents `scalar x` and `den · u_x = num`, then
`scalar x · den = num` in `Frac A`. -/
theorem EvenWedgeModel.scalar_mul_eq_of_hfrac (M : EvenWedgeModel A nb cE) (x : Fin nb → ZMod 2)
    (hrep : ∃ v, IsPowerSeriesRep A (M.scalar x) v) {num den : A}
    (hfrac : (den : PowerSeries ℚ_[2]) * M.ux x = num) :
    M.scalar x * algebraMap A (FractionRing A) den = algebraMap A (FractionRing A) num := by
  obtain ⟨n, d, hd, hdv, hsd⟩ := toPowerSeries_spec hrep
  change (den : PowerSeries ℚ_[2]) * toPowerSeries A (M.scalar x) = num at hfrac
  have hP : ((num * d : A) : PowerSeries ℚ_[2]) = ((den * n : A) : PowerSeries ℚ_[2]) := by
    push_cast
    rw [← hfrac, ← hdv]
    ring
  have hA : num * d = den * n := Subtype.ext hP
  have hdK : algebraMap A (FractionRing A) d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).mpr hd
  apply mul_left_cancel₀ hdK
  calc algebraMap A (FractionRing A) d * (M.scalar x * algebraMap A (FractionRing A) den)
      = (M.scalar x * algebraMap A (FractionRing A) d) * algebraMap A (FractionRing A) den := by
        ring
    _ = algebraMap A (FractionRing A) (den * n) := by rw [hsd, map_mul]; ring
    _ = algebraMap A (FractionRing A) (num * d) := by rw [hA]
    _ = algebraMap A (FractionRing A) d * algebraMap A (FractionRing A) num := by
        rw [map_mul]; ring

/-- **`u_x ∈ A` gives back the scalar** (PROVED). -/
theorem EvenWedgeModel.scalar_eq_of_mem (M : EvenWedgeModel A nb cE) (x : Fin nb → ZMod 2)
    (hrep : ∃ v, IsPowerSeriesRep A (M.scalar x) v) (hx : M.ux x ∈ A) :
    algebraMap A (FractionRing A) ⟨M.ux x, hx⟩ = M.scalar x :=
  algebraMap_toPowerSeries hrep hx

end WedgeModel

section LocalModel

variable {A : Subring (PowerSeries ℚ_[2])} {nb cE : ℕ}

/-- **The localized (E.4) data at one height-one prime** (LABELLED INPUTS; tex 7545–7589). Over
the DVR `R = A_𝔭`, with `Mj = H¹(C_{S,x} ⊗ R)`, `y ∈ Mj` the class of (E.1) and `F ∈ R` the
factor with `F_E (Z_F)_x = F y`:
* `κ`, `Δ`, `hΔ`, `eH2`: the two-term finite free model `[R² ⊕ R^κ →(0, Δ) R^κ]` of `C⁺_x ⊗ R`
  in adapted form (`det Δ ≠ 0`), with `H²(C⁺_x ⊗ R) = H²(C_{S,x} ⊗ R) ≅ coker Δ`;
* `eTil`, `ehat`, `hgen`: the basis `(a, ẽ)` of `H¹(C⁺_x ⊗ R)`, with `ẽ ∈ V x` its image and
  `ẽ ↦ ê`, `a ↦ 0` under the cone map to `Mj`; `ê` generates `Mj` (tex 7563–7568);
* `μ`, `β`, `hb`, `hπb`: the coordinates of the positive lift `b = μ a + β ẽ`, whose image
  `β ê` in `Mj` is `2^{c_E+1} F y` (tex 7520–7521);
* `w`, `hθ`: the rational identification of the original inverse determinant basis with the
  lattice generator, `θ x = w det Δ · a ∧ ẽ`, `w ∈ R^×` (tex 7573–7578). -/
structure EvenLocalModel (M : EvenWedgeModel A nb cE) (x : Fin nb → ZMod 2) (R : Type)
    [CommRing R] [IsDomain R] [Algebra R (FractionRing A)] (Mj : Type) [AddCommGroup Mj]
    [Module R Mj] (y : Mj) (F : R) (H2 : Type) [AddCommGroup H2] [Module R H2] where
  κ : Type
  [finκ : Fintype κ]
  [decκ : DecidableEq κ]
  Δ : Matrix κ κ R
  hΔ : Δ.det ≠ 0
  eH2 : H2 ≃ₗ[R] ((κ → R) ⧸ LinearMap.range Δ.mulVecLin)
  eTil : M.V x
  ehat : Mj
  hgen : Submodule.span R {ehat} = ⊤
  μ : R
  β : R
  hb : M.b x = algebraMap R (FractionRing A) μ • M.a x + algebraMap R (FractionRing A) β • eTil
  hπb : β • ehat = ((2 : R) ^ (cE + 1) * F) • y
  w : Rˣ
  hθ : M.θ x = algebraMap R (FractionRing A) (w * Δ.det) •
    exteriorPower.ιMulti (FractionRing A) 2 ![M.a x, eTil]

attribute [local instance] EvenLocalModel.finκ EvenLocalModel.decκ

variable {M : EvenWedgeModel A nb cE} {x : Fin nb → ZMod 2} {R : Type} [CommRing R] [IsDomain R]
  [Algebra R (FractionRing A)] {Mj : Type} [AddCommGroup Mj] [Module R Mj] {y : Mj} {F : R}
  {H2 : Type} [AddCommGroup H2] [Module R H2]

/-- `a ∧ (μ a + β ẽ) = β · a ∧ ẽ` (PROVED). -/
theorem wedge_smul_add_smul {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]
    (a e : V) (μ β : K) :
    exteriorPower.ιMulti K 2 ![a, μ • a + β • e] = β • exteriorPower.ιMulti K 2 ![a, e] := by
  have h1 : ![a, μ • a + β • e] = Function.update ![a, e] 1 (μ • a + β • e) := by
    funext i
    fin_cases i <;> rfl
  have h2 : ![a, a] = Function.update ![a, e] 1 a := by
    funext i
    fin_cases i <;> rfl
  have h3 : ![a, e] = Function.update ![a, e] 1 e := by
    funext i
    fin_cases i <;> rfl
  rw [h1, AlternatingMap.map_update_add, AlternatingMap.map_update_smul,
    AlternatingMap.map_update_smul, ← h2, ← h3,
    (exteriorPower.ιMulti K 2).map_eq_zero_of_eq ![a, a] (i := 0) (j := 1) rfl (by decide),
    smul_zero, zero_add]

/-- **The determinant identity of (E.4a)** (PROVED from the labelled inputs): with
`w' = w · e(ê)`, `scalar x · det Δ · w' = 2 F e(y)` in `K`, for every trivialization `e` of
`Mj` (tex 7569–7583). -/
theorem EvenLocalModel.det_identity [IsFractionRing R (FractionRing A)]
    (L : EvenLocalModel M x R Mj y F H2) (e : Mj ≃ₗ[R] R) :
    ∃ w' : Rˣ, M.scalar x * algebraMap R (FractionRing A) (L.Δ.det * w') =
      algebraMap R (FractionRing A) (2 * (F * e y)) := by
  -- `e(ê)` is a unit
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    ((L.hgen).symm ▸ Submodule.mem_top : e.symm 1 ∈ Submodule.span R {L.ehat})
  have hunit : c * e L.ehat = 1 := by
    have := congrArg e hc
    rwa [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul] at this
  let u : Rˣ := ⟨e L.ehat, c, by rw [mul_comm]; exact hunit, hunit⟩
  refine ⟨L.w * u, ?_⟩
  -- the image of the lift: `β e(ê) = 2^{c_E+1} F e(y)`
  have hβ : L.β * e L.ehat = (2 : R) ^ (cE + 1) * F * e y := by
    have := congrArg e L.hπb
    rwa [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at this
  -- (E.4) in the basis `(a, ẽ)`
  set K := FractionRing A
  have hω : exteriorPower.ιMulti K 2 ![M.a x, L.eTil] ≠ 0 := by
    intro h0
    apply M.θ_ne x
    rw [L.hθ, h0, smul_zero]
  have hspec := M.scalar_spec x
  rw [L.hb, wedge_smul_add_smul, smul_smul, L.hθ, smul_smul] at hspec
  have hcoef : ((2 : K) ^ cE)⁻¹ * algebraMap R K L.β =
      M.scalar x * algebraMap R K (L.w * L.Δ.det) := by
    by_contra hne
    apply hω
    have h := sub_eq_zero.mpr hspec
    rw [← sub_smul] at h
    exact (smul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)
  have h2K : (2 : K) ≠ 0 := two_ne_zero_fractionRing A
  have h2pow : (2 : K) ^ cE ≠ 0 := pow_ne_zero _ h2K
  have hβK : algebraMap R K L.β * algebraMap R K (e L.ehat) =
      (2 : K) ^ (cE + 1) * algebraMap R K F * algebraMap R K (e y) := by
    rw [← map_mul, hβ, map_mul, map_mul, map_pow, map_ofNat]
  have hβ' : algebraMap R K L.β = (2 : K) ^ cE * (M.scalar x * algebraMap R K (L.w * L.Δ.det)) := by
    rw [← hcoef, ← mul_assoc, mul_inv_cancel₀ h2pow, one_mul]
  rw [hβ'] at hβK
  have hu : ((L.w * u : Rˣ) : R) = L.w * e L.ehat := rfl
  apply mul_left_cancel₀ h2pow
  rw [hu]
  simp only [map_mul, map_ofNat] at hβK ⊢
  linear_combination hβK

/-- **(E.4a) in valuation form** (PROVED from the labelled inputs; tex 7545–7589):
`v(num) + ℓ_R H² = v(2 · F · e y · den)` for every trivialization `e` of `Mj` and every fraction
`num/den` of `scalar x` with entries in `R`. -/
theorem EvenLocalModel.hval_R [IsDiscreteValuationRing R] [IsFractionRing R (FractionRing A)]
    (L : EvenLocalModel M x R Mj y F H2) {num den : R}
    (hs : M.scalar x * algebraMap R (FractionRing A) den = algebraMap R (FractionRing A) num)
    (e : Mj ≃ₗ[R] R) :
    IsDiscreteValuationRing.addVal R num + Module.length R H2 =
      IsDiscreteValuationRing.addVal R (2 * (F * e y) * den) := by
  obtain ⟨w', hw'⟩ := L.det_identity e
  have hK : algebraMap R (FractionRing A) (num * L.Δ.det) =
      algebraMap R (FractionRing A) (2 * (F * e y) * w'⁻¹ * den) := by
    have h1 : algebraMap R (FractionRing A) (w' : R) * algebraMap R (FractionRing A)
        ((w'⁻¹ : Rˣ) : R) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    simp only [map_mul] at hw' ⊢
    linear_combination (-(algebraMap R (FractionRing A) L.Δ.det)) * hs +
      (algebraMap R (FractionRing A) ((w'⁻¹ : Rˣ) : R) * algebraMap R (FractionRing A) den) * hw' +
      (-(M.scalar x * algebraMap R (FractionRing A) den *
        algebraMap R (FractionRing A) L.Δ.det)) * h1
  have hR : num * L.Δ.det = 2 * (F * e y) * w'⁻¹ * den :=
    IsFractionRing.injective R (FractionRing A) hK
  exact addVal_add_length_eq L.Δ L.hΔ L.eH2 w'⁻¹ hR

/-- **(E.4a) in the receivers' form** (PROVED from the labelled inputs; tex 7545–7589): for
`num, den ∈ A` with `scalar x = num/den` in `Frac A`, and `R` an `A`-algebra between `A` and
`Frac A` (for example `R = A_𝔭`),
`v(num) + ℓ_R H² = v(2 · F · e y · den)` for every trivialization `e` of `Mj`. With `A = lamHalf`,
`R = Localization.AtPrime 𝔭`, `Mj = C.Mj`, `H² = C.H2full` and `F = aⁿ ∏ det φ_q ∏ E_q` this is
the field `hval` of `E4aRestInputs`. -/
theorem EvenLocalModel.hval [IsDiscreteValuationRing R] [IsFractionRing R (FractionRing A)]
    [Algebra A R] [IsScalarTower A R (FractionRing A)] (L : EvenLocalModel M x R Mj y F H2)
    {num den : A}
    (hs : M.scalar x * algebraMap A (FractionRing A) den = algebraMap A (FractionRing A) num)
    (e : Mj ≃ₗ[R] R) :
    IsDiscreteValuationRing.addVal R (algebraMap A R num) + Module.length R H2 =
      IsDiscreteValuationRing.addVal R (2 * (F * e y) * algebraMap A R den) := by
  refine L.hval_R ?_ e
  rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  exact hs

/-- **(E.4a) from hfrac** (PROVED from the labelled inputs): the receivers' `hval` for every
`num, den ∈ A` with `den · u_x = num`, once `scalar x` has a power-series representative. -/
theorem EvenLocalModel.hval_of_hfrac [IsDiscreteValuationRing R]
    [IsFractionRing R (FractionRing A)] [Algebra A R] [IsScalarTower A R (FractionRing A)]
    (L : EvenLocalModel M x R Mj y F H2) (hrep : ∃ v, IsPowerSeriesRep A (M.scalar x) v)
    {num den : A} (hfrac : (den : PowerSeries ℚ_[2]) * M.ux x = num) (e : Mj ≃ₗ[R] R) :
    IsDiscreteValuationRing.addVal R (algebraMap A R num) + Module.length R H2 =
      IsDiscreteValuationRing.addVal R (2 * (F * e y) * algebraMap A R den) :=
  L.hval (M.scalar_mul_eq_of_hfrac x hrep hfrac) e

end LocalModel

end ZInQ.Manuscript.RC.Even.AppE
