import ZInQKernel.Contrib.OneProof.RC.Even.AppEResH0
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.ClassGroup.Basic

/-!
# E7, the cited class-field-theory inputs, stated verbatim against the printed text

The residual count uses exactly four cited inputs. Each is a `Prop` on the concrete objects of this
development, taken as a hypothesis by the final theorems; nothing here is assumed globally.

* `NSW834 S`: **NSW (8.3.4)** at `k = ℚ`, `n = 2`: squaring is onto on `𝒪_S^×` (the print needs
  `2 ∈ S`; see the docstring of `NSW834`).
* `NSW8311ii h2 n`: **NSW (8.3.11)(ii)** at `k = K_n`: `H¹(H_n, 𝒪_S^×) ≅ Cl_S(K_n)`.
* `NSW8311iii h2 n`: **NSW (8.3.11)(iii)** at `k = K_n`, `p = 2`: the `2`-primary part of
  `H²(H_n, 𝒪_S^×)` is the kernel of `Σ : ⊕_{S_n} ℚ₂/ℤ₂ ⊕ ⊕_{real} ½ℤ/ℤ → ℚ₂/ℤ₂`.
* `WeberE7 h2`: **Weber / Iwasawa**, as attributed in Morisawa–Okazaki, J. Théor. Nombres
  Bordeaux 28 (2016), p. 812: the class number of `K_n = ℚ(ζ_{2^{n+2}})⁺` is odd.

NSW (8.3.11)(i) is not cited: it is proved (`H0Equiv`).

**Edition flag.** NSW = J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*,
2nd ed. The quotations are from the authors' corrected electronic edition 2.3; the label is
"PRINTED (NSW e-edition 2.3, authors' corrected text)".

**Readings**:
1. `K_S` (`ZInQ.Contrib.GaloisPT.KS S`) is NSW's `ℚ_S`, the maximal extension of `ℚ` unramified
   outside `S ∪ {∞}`. For the finite subextension `K_n` it is also NSW's `(K_n)_{S_n}`, with
   `G_{S_n}(K_n) = H_n`, and NSW's `𝒪_S` is `OS S`, the integral closure of `ℤ[1/N_S]` in `K_S`.
2. NSW's `Cl_S(k)` is the class group of the ring `O_{k,S}` of `S`-integers (`ClS`).

The cohomology groups are the continuous-cochain groups of NSW Ch. I, §2 in the explicit model
`TauCeti.ContCohomology.H1`, `H2` (inhomogeneous continuous cochains, discrete coefficients);
`𝒪_S^×` is a discrete `G_S`-module (`continuousSMul_MS`).

The identification `𝔹_n = K_n` in the Weber input is proved (`KE7_unique`): a totally real
subfield of `ℚ(ζ_{2^{n+2}})` of degree `2^n` is `K_n`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.E7

open ZInQ.Contrib.GaloisPT IntermediateField NumberField IsDedekindDomain

attribute [local instance] numberField_KE7 algZS msAction msTop discreteTopology_MS

/-! ### `𝒪_S^×` is a discrete `G_S`-module -/

/-- The action of `G_S` on the discrete `𝒪_S^×` is continuous: the stabilizer of `u` contains the
open fixing subgroup of the finite extension `ℚ(u)`. -/
theorem continuousSMul_MS (S : Finset ℕ) : ContinuousSMul (GS S) (MS S) := by
  rw [continuousSMul_iff_stabilizer_isOpen]
  intro x
  have hfd : FiniteDimensional ℚ ℚ⟮(((x.toMul : (OS S)ˣ) : OS S) : KS S)⟯ :=
    adjoin.finiteDimensional (isIntegral_KS_elt _)
  refine Subgroup.isOpen_mono (H₁ := ℚ⟮(((x.toMul : (OS S)ˣ) : OS S) : KS S)⟯.fixingSubgroup)
    ?_ (fixingSubgroup_isOpen _)
  intro σ hσ
  rw [MulAction.mem_stabilizer_iff]
  apply Additive.toMul.injective
  apply Units.ext
  apply Subtype.ext
  exact (mem_fixingSubgroup_iff _ σ).1 hσ _ (mem_adjoin_simple_self ℚ _)

/-! ### The cited inputs -/

/-- **NSW (8.3.4), at `k = ℚ`, `n = 2`** (cited). The `𝒪_S`-units of `ℚ_S` are `2`-divisible.

PRINTED (NSW e-edition 2.3, authors' corrected text), NSW p. 453:
"For the group of units of 𝒪_S, we have the exact Kummer sequence: (8.3.4) Proposition. If
n ∈ ℕ(S), then μ_n ⊆ k_S and the group of units 𝒪_S^× of 𝒪_S is n-divisible, i.e. the map
𝒪_S^× —n→ 𝒪_S^×, ε ↦ εⁿ, is surjective. In other words, we have an exact sequence of
G_S-modules 0 → μ_n → 𝒪_S^× —n→ 𝒪_S^× → 0."

Here `k = ℚ`, `n = 2`, `k_S = K_S` and `𝒪_S = OS S` (reading 1). The print needs `2 ∈ ℕ(S)`,
that is `2 ∈ S`; this predicate does not carry that hypothesis, and for `S` without `2` it is false
(at `S = ∅`, `-1` is not a square in `ℤˣ`). The assembled headline's hypothesis `hL1` assumes it at
`S = k16S (ellFamilyM ℓ fam)` with `ℓ ≠ 0`, a set that contains `2` (`AppE.two_mem_ellS`); the
guarded form, with the hypothesis `2 ∈ S`, is `NSW834G`. The inclusion `μ₂ = {±1} ⊆ 𝒪_S^×` and
the exactness at the left and in the middle are proved (`kummerSES`); only the surjectivity is
cited. -/
abbrev NSW834 (S : Finset ℕ) : Prop := ∀ u : (OS S)ˣ, ∃ v : (OS S)ˣ, v ^ 2 = u

section Cited

variable {S : Finset ℕ} (h2 : 2 ∈ S) (n : ℕ)

attribute [local instance] continuousSMul_MS

/-- **`Cl_S(K_n)`**: the class group of the ring `O_{K_n,S_n}` of `S_n`-integers of `K_n`
(reading 2; `Set.integer` is Mathlib's ring of `S_n`-integers). -/
abbrev ClS : Type := ClassGroup ((SnE7 h2 n).integer (KE7 h2 n))

/-- **NSW (8.3.11)(ii), at `k = K_n`** (cited).

PRINTED (NSW e-edition 2.3, authors' corrected text; printed-page check pending), NSW p. 458:
"(ii) H¹(G_S, O_S^×) ≅ Cl_S(k)."

Here `k = K_n`, `G_S = G_{S_n}(K_n) = H_n` and `O_S = 𝒪_S` (reading 1), and `Cl_S(k) = ClS`
(reading 2). -/
def NSW8311ii : Prop :=
  Nonempty (TauCeti.ContCohomology.H1 (HE7 h2 n) (MS S) ≃+ Additive (ClS h2 n))

end Cited

/-- **`ℚ₂/ℤ₂`**. -/
abbrev Q2Z2 : Type := ℚ_[2] ⧸ (PadicInt.subring 2).toAddSubgroup

/-- **`½ℤ/ℤ ⊆ ℚ₂/ℤ₂`**, the subgroup generated by the class of `1/2`. -/
def halfZ : AddSubgroup Q2Z2 := AddSubgroup.zmultiples (QuotientAddGroup.mk ((2 : ℚ_[2])⁻¹))

/-- **The `2`-primary component** `A(2) = {x | 2^k x = 0 for some k}`. -/
def twoPrimary (A : Type*) [AddCommGroup A] : AddSubgroup A where
  carrier := {x | ∃ k : ℕ, 2 ^ k • x = 0}
  zero_mem' := ⟨0, smul_zero _⟩
  add_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a + b, ?_⟩
    have hx : 2 ^ (a + b) • x = 0 := by rw [pow_add, mul_comm, mul_smul, ha, smul_zero]
    have hy : 2 ^ (a + b) • y = 0 := by rw [pow_add, mul_smul, hb, smul_zero]
    rw [smul_add, hx, hy, add_zero]
  neg_mem' := by
    rintro x ⟨a, ha⟩
    exact ⟨a, by rw [smul_neg, ha, neg_zero]⟩

section Cited3

variable {S : Finset ℕ} (h2 : 2 ∈ S) (n : ℕ)

attribute [local instance] continuousSMul_MS

/-- The real places of `K_n` (NSW's `S_ℝ`; all infinite places, `K_n` being totally real). -/
abbrev RealPlE7 : Type := {w : InfinitePlace (KE7 h2 n) // w.IsReal}

/-- **`Σ : ⊕_{𝔭 ∈ S_n} ℚ₂/ℤ₂ ⊕ ⊕_{𝔭 real} ½ℤ/ℤ → ℚ₂/ℤ₂`**, the sum map. -/
def sigmaE7 : ((SnE7 h2 n →₀ Q2Z2) × (RealPlE7 h2 n →₀ halfZ)) →+ Q2Z2 :=
  (Finsupp.liftAddHom fun _ => AddMonoidHom.id Q2Z2).comp (AddMonoidHom.fst _ _) +
    (Finsupp.liftAddHom fun _ => halfZ.subtype).comp (AddMonoidHom.snd _ _)

/-- **NSW (8.3.11)(iii), at `k = K_n`, `p = 2`** (cited).

PRINTED (NSW e-edition 2.3, authors' corrected text; printed-page check pending), NSW p. 458:
"(iii) For every prime number p ∈ ℕ(S): H²(G_S, O_S^×)(p) = ker(⊕_{𝔭∈S} H²(k_𝔭, μ_{p^∞}) →
H²(G_S, C_S)(p)) ≅ ker(⊕_{𝔭∈S∖S_∞} ℚ_p/ℤ_p —Σ→ ℚ_p/ℤ_p) or ≅ ker(⊕_{𝔭∈S∖S_∞} ℚ₂/ℤ₂ ⊕
⊕_{𝔭∈S_ℝ} ½ℤ/ℤ —Σ→ ℚ₂/ℤ₂) according to whether p ≠ 2 or p = 2"

Here `k = K_n`, `p = 2 ∈ ℕ(S)`, `S ∖ S_∞ = S_n`, `S_ℝ` the real places of `K_n`, `G_S = H_n`,
`O_S = 𝒪_S` (reading 1); only the abstract isomorphism (the "≅" part) is used. -/
def NSW8311iii : Prop :=
  Nonempty (twoPrimary (TauCeti.ContCohomology.H2 (HE7 h2 n) (MS S)) ≃+ (sigmaE7 h2 n).ker)

/-- **Weber / Iwasawa: the class number of `K_n = ℚ(ζ_{2^{n+2}})⁺` is odd** (cited).

Morisawa–Okazaki, J. Théor. Nombres Bordeaux 28 (2016), 811–828 (refereed; attribution).
p. 811: "Let p be a prime number … We put q = 4 if p = 2 or q = p if p ≥ 3. We denote by 𝔹_n the
unique real subfield of ℚ(μ_{qpⁿ}) which is the cyclic extension of the rational number field ℚ
with degree pⁿ. … We denote by h_n the class number of 𝔹_n."
p. 812: "In the case ℓ = p, H. Weber [28] and K. Iwasawa [17] showed that h_n is indivisible by p
for every non-negative integer n."

Here `p = 2`, `q = 4`, and `𝔹_n = K_n` (proved: `KE7_unique`, a totally real subfield of
`ℚ(ζ_{2^{n+2}})` of degree `2^n` is `K_n`). -/
def WeberE7 : Prop := ∀ m : ℕ, ¬ 2 ∣ NumberField.classNumber (KE7 h2 m)

/-- **`𝔹_n = K_n`**: a totally real subfield `E` of `ℚ(ζ_{2^{n+2}})` with `[E : ℚ] = 2^n` is
`K_n`. -/
theorem KE7_unique (E : IntermediateField ℚ (KS S)) (hE : E ≤ LE7 h2 (n + 2))
    [IsTotallyReal E] (hdeg : Module.finrank ℚ E = 2 ^ n) : E = KE7 h2 n := by
  have := finiteDimensional_KE7 h2 n
  have hle : E ≤ KE7 h2 n := by
    intro x hx
    refine (mem_KE7 h2).2 ⟨hE hx, ?_⟩
    rw [conjE7_eq_self_iff]
    have hreal := IsTotallyReal.complexEmbedding_isReal
      ((iotaE7 S).toRingHom.comp E.val.toRingHom)
    have h := RingHom.congr_fun hreal ⟨x, hx⟩
    simpa using h
  exact eq_of_le_of_finrank_eq hle (by rw [hdeg, finrank_KE7])

end Cited3

end ZInQ.Manuscript.RC.Even.E7
