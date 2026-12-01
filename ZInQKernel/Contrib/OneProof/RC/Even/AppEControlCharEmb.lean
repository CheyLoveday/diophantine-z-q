import ZInQKernel.Contrib.OneProof.RC.Even.KatoSignLinkProof
import ZInQKernel.Contrib.OneProof.K16KatoShapiro

/-!
# App E control step, character bookkeeping (E1): `χ = ψ ∘ κ_D` for the quadratic character of `√h`

Fix `D ≠ 0` and a nonzero `s ∈ ℚ(ζ_D)` with `s² = q ∈ ℚ` (in App E, `q = h` and `D ∣ 4|h|`). This file builds
the data that Kato's twisted coefficient map `katoPhiH Z χ hχ D ψ hψ` takes, all of it PROVED:

* `ctrlCharEmb D : ℚ(ζ_D) →ₐ[ℚ] Ω`, the embedding into `Ω = katoGTOmega = \bar ℚ` with
  `ζ_D ↦ katoZetaRoot D` (`ctrlCharEmb_zeta`), the root of unity of the cyclotomic character `κ_D = katoCycD D`;
* `ctrlCharEmb_galois`: for `σ ∈ Gal(Ω/ℚ)`, `σ ∘ ι = ι ∘ σ_{κ_D(σ)}`, where `κ_D = katoCycD D` is the mod-`D`
  cyclotomic character and `σ_b = cycSigma D b` is `ζ_D ↦ ζ_D^b`;
* `ctrlCharChi D s hs q hs2 := quadChar (ι s)`, the quadratic character of `ℚ(√q)` on `Gal(Ω/ℚ)`, and
  `ctrlCharChi_isOpen_ker` (its kernel is open);
* `ctrlCharPsi D s hs q hs2 : (ℤ/D)ˣ →* ℤˣ`, the `ℤˣ`-valued version of `cycQuadChar D s hs q hs2`, with
  `ctrlCharPsi_cast : (ψ b : ℚ) = cycQuadChar D s hs q hs2 b`;
* `ctrlCharChi_eq_psi`: `χ σ = ψ (κ_D σ)` for every `σ` (the hypothesis `hψ` of `katoPhiH`).

No hypothesis is introduced.
-/

universe u

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open ZInQ.Manuscript.RC.KatoSupport Polynomial

/-! ## The embedding and the Galois action on it -/

/-- `katoZetaRoot D` is a root of the minimal polynomial of `ζ_D` over `ℚ` (PROVED: both are primitive
`D`-th roots of unity and the minimal polynomial is the cyclotomic polynomial). -/
theorem ctrlCharEmb_root (D : ℕ) [NeZero D] :
    Polynomial.aeval (katoZetaRoot D) (minpoly ℚ (cycZeta D)) = 0 := by
  have _inst : NeZero ((D : ℕ) : ℚ) := ⟨by exact_mod_cast NeZero.ne D⟩
  have _inst2 : IsCyclotomicExtension {D} ℚ (CyclotomicField D ℚ) :=
    CyclotomicField.isCyclotomicExtension D ℚ
  have _inst3 : NeZero ((D : ℕ) : katoGTOmega) := ⟨by exact_mod_cast NeZero.ne D⟩
  have hζ : IsPrimitiveRoot (cycZeta D) D :=
    IsCyclotomicExtension.zeta_spec D ℚ (CyclotomicField D ℚ)
  rw [← Polynomial.cyclotomic_eq_minpoly_rat hζ (Nat.pos_of_ne_zero (NeZero.ne D)),
    Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
  exact Polynomial.isRoot_cyclotomic_iff.mpr (katoZetaRoot_spec D)

/-- **The embedding `ℚ(ζ_D) → Ω` with `ζ_D ↦ katoZetaRoot D`**, the root of unity of the cyclotomic
character `κ_D = katoCycD D`. -/
def ctrlCharEmb (D : ℕ) [NeZero D] : CyclotomicField D ℚ →ₐ[ℚ] katoGTOmega := by
  have _inst : NeZero ((D : ℕ) : ℚ) := ⟨by exact_mod_cast NeZero.ne D⟩
  have _inst2 : IsCyclotomicExtension {D} ℚ (CyclotomicField D ℚ) :=
    CyclotomicField.isCyclotomicExtension D ℚ
  have hζ : IsPrimitiveRoot (cycZeta D) D :=
    IsCyclotomicExtension.zeta_spec D ℚ (CyclotomicField D ℚ)
  exact (hζ.powerBasis ℚ).lift (katoZetaRoot D)
    (by rw [IsPrimitiveRoot.powerBasis_gen ℚ hζ]; exact ctrlCharEmb_root D)

/-- **`ι(ζ_D) = katoZetaRoot D`** (PROVED). -/
theorem ctrlCharEmb_zeta (D : ℕ) [NeZero D] : ctrlCharEmb D (cycZeta D) = katoZetaRoot D := by
  have _inst : NeZero ((D : ℕ) : ℚ) := ⟨by exact_mod_cast NeZero.ne D⟩
  have _inst2 : IsCyclotomicExtension {D} ℚ (CyclotomicField D ℚ) :=
    CyclotomicField.isCyclotomicExtension D ℚ
  have hζ : IsPrimitiveRoot (cycZeta D) D :=
    IsCyclotomicExtension.zeta_spec D ℚ (CyclotomicField D ℚ)
  have h := (hζ.powerBasis ℚ).lift_gen (katoZetaRoot D)
    (by rw [IsPrimitiveRoot.powerBasis_gen ℚ hζ]; exact ctrlCharEmb_root D)
  rw [← IsPrimitiveRoot.powerBasis_gen ℚ hζ]
  exact h

/-! `ctrlCharEmb` is irreducible from here on: it is used only through `ctrlCharEmb_zeta`, `ctrlCharEmb_galois`
and its algebra-map structure, so definitional checks downstream need not unfold the power-basis lift (the earlier
choice-built value did not unfold either). -/
attribute [irreducible] ctrlCharEmb

/-- **`σ ∘ ι = ι ∘ σ_{κ_D(σ)}`** (PROVED): on `ι(ℚ(ζ_D))`, `σ ∈ Gal(Ω/ℚ)` acts as the cyclotomic
automorphism `ζ_D ↦ ζ_D^{κ_D(σ)}`. Both sides are `ℚ`-algebra maps out of `ℚ(ζ_D) = ℚ[ζ_D]`, and they agree on
`ζ_D` by `katoCycD_spec` and `cycSigma_zeta`. -/
theorem ctrlCharEmb_galois (D : ℕ) [NeZero D] (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega)
    (x : CyclotomicField D ℚ) :
    σ (ctrlCharEmb D x) = ctrlCharEmb D (cycSigma D (katoCycD D σ) x) := by
  have _inst : NeZero ((D : ℕ) : ℚ) := ⟨by exact_mod_cast NeZero.ne D⟩
  have _inst2 : IsCyclotomicExtension {D} ℚ (CyclotomicField D ℚ) :=
    CyclotomicField.isCyclotomicExtension D ℚ
  have hζ : IsPrimitiveRoot (cycZeta D) D :=
    IsCyclotomicExtension.zeta_spec D ℚ (CyclotomicField D ℚ)
  have hext : (σ : katoGTOmega →ₐ[ℚ] katoGTOmega).comp (ctrlCharEmb D) =
      (ctrlCharEmb D).comp
        ((cycSigma D (katoCycD D σ) : CyclotomicField D ℚ ≃ₐ[ℚ] CyclotomicField D ℚ) :
          CyclotomicField D ℚ →ₐ[ℚ] CyclotomicField D ℚ) := by
    apply AlgHom.ext_of_adjoin_eq_top (IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ)
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    have hpow : (ctrlCharEmb D (cycZeta D)) ^ D = 1 := by
      rw [← map_pow, hζ.pow_eq_one, map_one]
    show σ (ctrlCharEmb D (cycZeta D)) = ctrlCharEmb D (cycSigma D (katoCycD D σ) (cycZeta D))
    rw [katoCycD_spec D σ hpow, cycSigma_zeta, map_pow]
  exact AlgHom.congr_fun hext x

/-- `ι(s)² = q` (PROVED). -/
theorem ctrlCharEmb_sq {D : ℕ} [NeZero D] {s : CyclotomicField D ℚ} {q : ℚ}
    (hs2 : s ^ 2 = algebraMap ℚ (CyclotomicField D ℚ) q) :
    (ctrlCharEmb D s) ^ 2 = (q : katoGTOmega) := by
  rw [← map_pow, hs2, AlgHom.commutes]
  exact eq_ratCast _ q

/-- `ι(s) ≠ 0` (PROVED). -/
theorem ctrlCharEmb_ne_zero {D : ℕ} [NeZero D] {s : CyclotomicField D ℚ} (hs : s ≠ 0) :
    ctrlCharEmb D s ≠ 0 :=
  (map_ne_zero (ctrlCharEmb D)).mpr hs

/-! ## The Galois character `χ` -/

/-- **`χ := quadChar (ι s)`**, the quadratic character of `ℚ(√q)` on `Gal(Ω/ℚ)`. -/
def ctrlCharChi (D : ℕ) [NeZero D] (s : CyclotomicField D ℚ) (hs : s ≠ 0) (q : ℚ)
    (hs2 : s ^ 2 = algebraMap ℚ (CyclotomicField D ℚ) q) : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ :=
  quadChar (ctrlCharEmb D s) (ctrlCharEmb_sq hs2) (ctrlCharEmb_ne_zero hs)

/-- **The kernel of `χ` is open** (PROVED, `isOpen_ker_quadChar`). -/
theorem ctrlCharChi_isOpen_ker (D : ℕ) [NeZero D] (s : CyclotomicField D ℚ) (hs : s ≠ 0) (q : ℚ)
    (hs2 : s ^ 2 = algebraMap ℚ (CyclotomicField D ℚ) q) :
    IsOpen ((ctrlCharChi D s hs q hs2).ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :=
  isOpen_ker_quadChar _ _ _

/-- `σ (ι s) = χ(σ) · ι s` (PROVED, `quadChar_smul`). -/
theorem ctrlCharChi_smul (D : ℕ) [NeZero D] (s : CyclotomicField D ℚ) (hs : s ≠ 0) (q : ℚ)
    (hs2 : s ^ 2 = algebraMap ℚ (CyclotomicField D ℚ) q) (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) :
    σ (ctrlCharEmb D s) = ((ctrlCharChi D s hs q hs2 σ : ℤˣ) : ℤ) • ctrlCharEmb D s :=
  quadChar_smul _ _ _ σ

/-! ## The Dirichlet character `ψ` -/

/-- The sign in `ℤˣ` of a rational unit (`1` if it is `1`, else `-1`). -/
def ctrlCharSign (u : ℚˣ) : ℤˣ := if (u : ℚ) = 1 then 1 else -1

/-- For `u = ±1`, `ctrlCharSign u` read in `ℚ` is `u` (PROVED). -/
theorem ctrlCharSign_cast {u : ℚˣ} (hu : (u : ℚ) = 1 ∨ (u : ℚ) = -1) :
    (((ctrlCharSign u : ℤˣ) : ℤ) : ℚ) = (u : ℚ) := by
  unfold ctrlCharSign
  rcases hu with h1 | h1
  · rw [h1]
    simp
  · rw [h1]
    norm_num

/-- The values of `cycQuadChar` are `±1` (PROVED; the same argument as lane (d)'s `cycQuadChar_val`,
restated here so that this file does not import the constituent module). -/
theorem ctrlChar_cycQuadChar_val {D : ℕ} [NeZero D] {s : CyclotomicField D ℚ} (hs : s ≠ 0) {q : ℚ}
    (hs2 : s ^ 2 = algebraMap ℚ (CyclotomicField D ℚ) q) (b : (ZMod D)ˣ) :
    ((cycQuadChar D s hs q hs2 b : ℚˣ) : ℚ) = 1 ∨ ((cycQuadChar D s hs q hs2 b : ℚˣ) : ℚ) = -1 := by
  classical
  unfold cycQuadChar
  simp only [MonoidHom.coe_mk, OneHom.coe_mk]
  split_ifs
  · left; rfl
  · right; rfl

/-- If `σ_b s = s`, then `cycQuadChar(b) = 1` (PROVED). -/
theorem ctrlChar_cycQuadChar_of_eq {D : ℕ} [NeZero D] {s : CyclotomicField D ℚ} (hs : s ≠ 0) {q : ℚ}
    (hs2 : s ^ 2 = algebraMap ℚ (CyclotomicField D ℚ) q) {b : (ZMod D)ˣ} (hb : cycSigma D b s = s) :
    ((cycQuadChar D s hs q hs2 b : ℚˣ) : ℚ) = 1 := by
  classical
  unfold cycQuadChar
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, hb, ↓reduceIte, Units.val_one]

/-- If `σ_b s = -s`, then `cycQuadChar(b) = -1` (PROVED). -/
theorem ctrlChar_cycQuadChar_of_eq_neg {D : ℕ} [NeZero D] {s : CyclotomicField D ℚ} (hs : s ≠ 0)
    {q : ℚ} (hs2 : s ^ 2 = algebraMap ℚ (CyclotomicField D ℚ) q) {b : (ZMod D)ˣ}
    (hb : cycSigma D b s = -s) : ((cycQuadChar D s hs q hs2 b : ℚˣ) : ℚ) = -1 := by
  classical
  have hneg : -s ≠ s := by
    intro h
    apply hs
    have h2 : (2 : CyclotomicField D ℚ) * s = 0 := by linear_combination -h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 two_ne_zero
    · exact h3
  unfold cycQuadChar
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, hb, hneg, ↓reduceIte, Units.val_neg, Units.val_one]

/-- **`ψ : (ℤ/D)ˣ →* ℤˣ`, the `ℤˣ`-valued version of `cycQuadChar D s hs q hs2`.** -/
def ctrlCharPsi (D : ℕ) [NeZero D] (s : CyclotomicField D ℚ) (hs : s ≠ 0) (q : ℚ)
    (hs2 : s ^ 2 = algebraMap ℚ (CyclotomicField D ℚ) q) : (ZMod D)ˣ →* ℤˣ where
  toFun b := ctrlCharSign (cycQuadChar D s hs q hs2 b)
  map_one' := by simp [ctrlCharSign]
  map_mul' b b' := by
    apply Units.ext
    apply Int.cast_injective (α := ℚ)
    rw [Units.val_mul, Int.cast_mul, ctrlCharSign_cast (ctrlChar_cycQuadChar_val hs hs2 _),
      ctrlCharSign_cast (ctrlChar_cycQuadChar_val hs hs2 _), ctrlCharSign_cast (ctrlChar_cycQuadChar_val hs hs2 _),
      map_mul, Units.val_mul]

/-- **`ψ(b)` read in `ℚ` is `cycQuadChar D s hs q hs2 b`** (PROVED). -/
theorem ctrlCharPsi_cast (D : ℕ) [NeZero D] (s : CyclotomicField D ℚ) (hs : s ≠ 0) (q : ℚ)
    (hs2 : s ^ 2 = algebraMap ℚ (CyclotomicField D ℚ) q) (b : (ZMod D)ˣ) :
    (((ctrlCharPsi D s hs q hs2 b : ℤˣ) : ℤ) : ℚ) = ((cycQuadChar D s hs q hs2 b : ℚˣ) : ℚ) :=
  ctrlCharSign_cast (ctrlChar_cycQuadChar_val hs hs2 b)

/-! ## `χ = ψ ∘ κ_D` -/

/-- **`χ(σ) = ψ(κ_D(σ))` for every `σ ∈ Gal(Ω/ℚ)`** (PROVED): `σ(ι s) = ι(σ_{κ_D(σ)} s) =
cycQuadChar(κ_D(σ)) · ι s` by `ctrlCharEmb_galois` and `cycSigma_eq_cycQuadChar_smul`, while
`σ(ι s) = χ(σ) · ι s`; cancel `ι s ≠ 0`. This is the hypothesis `hψ` of `katoPhiH`. -/
theorem ctrlCharChi_eq_psi (D : ℕ) [NeZero D] (s : CyclotomicField D ℚ) (hs : s ≠ 0) (q : ℚ)
    (hs2 : s ^ 2 = algebraMap ℚ (CyclotomicField D ℚ) q) (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) :
    ctrlCharChi D s hs q hs2 σ = ctrlCharPsi D s hs q hs2 (katoCycD D σ) := by
  have h1 := ctrlCharChi_smul D s hs q hs2 σ
  rw [ctrlCharEmb_galois, zsmul_eq_mul] at h1
  have hcast := ctrlCharPsi_cast D s hs q hs2 (katoCycD D σ)
  have hne := ctrlCharEmb_ne_zero (D := D) hs
  apply Units.ext
  apply Int.cast_injective (α := katoGTOmega)
  rcases cycSigma_sqrt_eq_or (katoCycD D σ) hs2 with hb | hb
  · rw [hb] at h1
    rw [ctrlChar_cycQuadChar_of_eq hs hs2 hb] at hcast
    have hψ : ((ctrlCharPsi D s hs q hs2 (katoCycD D σ) : ℤˣ) : ℤ) = 1 := by exact_mod_cast hcast
    rw [hψ, Int.cast_one]
    apply mul_right_cancel₀ hne
    rw [one_mul]
    exact h1.symm
  · rw [hb, map_neg] at h1
    rw [ctrlChar_cycQuadChar_of_eq_neg hs hs2 hb] at hcast
    have hψ : ((ctrlCharPsi D s hs q hs2 (katoCycD D σ) : ℤˣ) : ℤ) = -1 := by exact_mod_cast hcast
    rw [hψ, Int.cast_neg, Int.cast_one]
    apply mul_right_cancel₀ hne
    rw [← h1, neg_one_mul]

end ZInQ.Manuscript.RC.Even.ExpStar
