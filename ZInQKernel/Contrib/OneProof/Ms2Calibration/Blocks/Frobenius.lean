import ZInQKernel.Contrib.OneProof.MsCalibration.Leaf
import ZInQKernel.Contrib.OneProof.Ms2Calibration.Blocks.CentralSplit

/-!
# The integral Frobenius `FrZ` of the local-block model, from the Tate-module Frobenius

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-central-calibration` (tex 3987–4141), the
moving prime (tex 4066–4075: `N_i = r_i + 1 − χ_h(r_i) a_{r_i}`), and the singular quotient
`[Φ − q]` of (4.4) at augmentation (tex 3483–3485).

The leaf `CalibrationModelMs` ties the block Frobenius to the Galois action by
`hFrGal : ∃ P, FrZ = P · localTateMatrix E w_mov frob · P⁻¹`. Here the integral Frobenius is
**chosen to be the Tate-module Frobenius itself**: `FrZ := localTateMatrix E w_mov frob`, so the tie
holds with `P = 1` (`hFrGal_genuine`).

* `FrobeniusTateCharPolyPrint` (PRINT, UNREAD): J. H. Silverman, *The Arithmetic of Elliptic
  Curves*, 2nd ed., GTM 106, Springer 2009, Theorem V.2.3.1 (for `Ẽ/𝔽_q` the `q`-th power
  Frobenius `φ` acts on `T_ℓ(Ẽ)` with `det φ = q`, `tr φ = 1 + q − #Ẽ(𝔽_q)`) together with
  Proposition VII.3.1(b) (for good reduction, reduction is injective on prime-to-`p` torsion, so
  `T_ℓ(E) ≅ T_ℓ(Ẽ)` compatibly with the arithmetic Frobenius). Stated for an integral Weierstrass
  model `E_ℤ` with `r ∤ Δ(E_ℤ)`, at a place `v` of residue cardinality `r` and an arithmetic
  Frobenius lift `φ`.
* `discriminant_E0Z` (PROVED): `Δ(E0Z ℓ 1) = 2304 ℓ⁶ = 2⁸ 3² ℓ⁶`; `not_dvd_discriminant`
  (PROVED): a prime `r ∤ 6 h ℓ` does not divide it; `E0Z_map` (PROVED): the generic fibre of
  `E0Z ℓ 1` is `E_ℓ`.
* **`trace_det_localTate`** (PROVED from the print): for `MovingPrimeData ℓ h r a χ`, a place
  `w ∋ r` of residue cardinality `r` and a Frobenius lift `φ` at `w`,
  `tr localTateMatrix(φ) = a_r` and `det localTateMatrix(φ) = r`.
* **`genuineCentralBlockSplit`** (PROVED from the print and the central quotient length): the
  block fields `Fr … hFrZ` of `GenuineLocalBlockModel` with `FrZ = localTateMatrix E w φ`;
  `hFrGal_genuine` (PROVED): the leaf's tie `hFrGal` with `P = 1`.
* `SecondPlaceFrobeniusConj` (GAP: printed leaves + glue, isolated): the Tate-module Frobenius
  matrices at the two places above the split moving prime are `GL₂(ℤ₂)`-conjugate. Printed
  inputs: uniqueness of Frobenius up to conjugation and inertia (J. Neukirch, *Algebraic Number
  Theory*, Springer 1999, Proposition I.9.6), triviality of inertia on `T_2(E)` at good reduction
  (Silverman, Theorem VII.7.1, Néron–Ogg–Shafarevich); glue: the repository's `decompMap` and
  `tateGalToQ` realize these as conjugate elements of `Gal(ℚ̄/ℚ)` modulo the kernel of the Tate
  representation. `hFrGal'_of_conj` (PROVED): it gives the leaf's second tie `hFrGal'`.

Kinds: one PRINT leaf (UNREAD), one isolated GAP, definitions and PROVED theorems.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Calibration.Blocks

open NumberField IsDedekindDomain Matrix ZInQ.Manuscript.RC
open ZInQ.Manuscript.RC.SelmerComplex (Places Gloc urRes)
open ZInQ.Contrib.CloudB3RC53.UnramifiedComplex (frobElt eUr)
open ZInQ.Contrib.RC53Assist.Calibration (localTateMatrix MovingPrimeData)
open ZInQ.Contrib.CloudB3RC53.Calibration (E0Z)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)

/-- **PRINT (UNREAD)**: Silverman, AEC (2nd ed.), Theorem V.2.3.1 with Proposition VII.3.1(b).
For an elliptic curve `E/ℚ` with an integral Weierstrass model `E_ℤ` and a prime `r ∤ Δ(E_ℤ)`,
at a place `v` of a number field `K` above `r` with residue field of cardinality `r`, an
arithmetic Frobenius lift `φ` acts on the `2`-adic Tate module with trace
`r + 1 − #Ẽ(𝔽_r)` and determinant `r`. Definition (Prop). -/
def FrobeniusTateCharPolyPrint : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (Ez : WeierstrassCurve ℤ),
    Ez.map (Int.castRingHom ℚ) = E →
    ∀ (r : ℕ), r.Prime → r ≠ 2 → ¬ (r : ℤ) ∣ Ez.Δ →
    ∀ (K : Type) [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K))) (v : Places K S)
      (φ : Gloc K v.1),
      ((r : ℕ) : 𝓞 K) ∈ v.1.asIdeal → Nat.card (𝓞 K ⧸ v.1.asIdeal) = r →
      urRes K v.1 φ = frobElt (eUr K v.1) →
      (localTateMatrix E v φ).trace =
          (((r : ℤ) + 1 - (Nat.card ((Ez.map (Int.castRingHom (ZMod r))).toAffine.Point) : ℤ) : ℤ) :
            ℤ_[2]) ∧
        (localTateMatrix E v φ).det = (r : ℤ_[2])

/-- `Δ(E0Z ℓ 1) = 2304 ℓ⁶`. PROVED. -/
theorem discriminant_E0Z (ℓ : ℕ) : (E0Z ℓ 1).Δ = 2304 * (ℓ : ℤ) ^ 6 := by
  simp [E0Z, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  ring

/-- The generic fibre of `E0Z ℓ 1` is `E_ℓ`. PROVED. -/
theorem E0Z_map (ℓ : ℕ) : (E0Z ℓ 1).map (Int.castRingHom ℚ) = Ecurve ℓ := by
  ext <;> simp [E0Z, ZInQ.Manuscript.curve, WeierstrassCurve.map]

/-- A prime `r ∤ 6 h ℓ` does not divide `Δ(E0Z ℓ 1)`. PROVED. -/
theorem not_dvd_discriminant {ℓ r : ℕ} {hZ : ℤ} (hr : r.Prime) (hg : ¬ (r : ℤ) ∣ 6 * hZ * ℓ) :
    ¬ (r : ℤ) ∣ (E0Z ℓ 1).Δ := by
  rw [discriminant_E0Z]
  intro h
  have hp : Prime (r : ℤ) := Nat.prime_iff_prime_int.mp hr
  have h2304 : (2304 : ℤ) = 2 ^ 8 * 3 ^ 2 := by norm_num
  rw [h2304] at h
  rcases hp.dvd_or_dvd h with h | h
  · rcases hp.dvd_or_dvd h with h | h
    · have h2 := hp.dvd_of_dvd_pow h
      exact hg (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (h2.trans (by norm_num)) _) _)
    · have h3 := hp.dvd_of_dvd_pow h
      exact hg (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (h3.trans (by norm_num)) _) _)
  · exact hg (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow h) _)

/-- The moving prime is odd. PROVED. -/
theorem moving_odd {ℓ : ℕ} {hZ : ℤ} {r : ℕ} {a χ : ℤ} (M : MovingPrimeData ℓ hZ r a χ) :
    Odd r := by
  rcases M.hprime.eq_two_or_odd' with h | h
  · exfalso
    apply M.hgood
    rw [h]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by norm_num) _) _
  · exact h

/-- **The Tate-module Frobenius at a place above the moving prime has trace `a_r` and
determinant `r`** (tex 4066–4072), from the print. PROVED. -/
theorem trace_det_localTate (hP : FrobeniusTateCharPolyPrint) {ℓ : ℕ} [(Ecurve ℓ).IsElliptic]
    {hZ : ℤ} {r : ℕ} {a χ : ℤ} (M : MovingPrimeData ℓ hZ r a χ)
    {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))} (w : Places K S)
    (φ : Gloc K w.1) (hw : ((r : ℕ) : 𝓞 K) ∈ w.1.asIdeal)
    (hres : Nat.card (𝓞 K ⧸ w.1.asIdeal) = r) (hφ : urRes K w.1 φ = frobElt (eUr K w.1)) :
    (localTateMatrix (Ecurve ℓ) w φ).trace = (a : ℤ_[2]) ∧
      (localTateMatrix (Ecurve ℓ) w φ).det = (r : ℤ_[2]) := by
  have hr2 : r ≠ 2 := by
    have := moving_odd M
    rintro rfl
    exact absurd this (by decide)
  obtain ⟨htr, hdet⟩ := hP (Ecurve ℓ) (E0Z ℓ 1) (E0Z_map ℓ) r M.hprime hr2
    (not_dvd_discriminant M.hprime M.hgood) K S w φ hw hres hφ
  refine ⟨?_, hdet⟩
  rw [htr, M.htrace]

/-- **The genuine block fields** (tex 3483–3485, 4066–4080): with `FrZ` the Tate-module Frobenius
at a place above the moving prime, the block fields `Fr … hFrZ` of `GenuineLocalBlockModel` exist
as soon as the leaf's quotient block has the central quotient length `2 v₂ N + 4ω`. PROVED (from
the print). -/
def genuineCentralBlockSplit (hP : FrobeniusTateCharPolyPrint) {ℓ : ℕ} [(Ecurve ℓ).IsElliptic]
    {hZ : ℤ} {r : ℕ} {a χ : ℤ} (M : MovingPrimeData ℓ hZ r a χ)
    {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))} (w : Places K S)
    (φ : Gloc K w.1) (hw : ((r : ℕ) : 𝓞 K) ∈ w.1.asIdeal)
    (hres : Nat.card (𝓞 K ⧸ w.1.asIdeal) = r) (hφ : urRes K w.1 φ = frobElt (eUr K w.1))
    (hχ : χ = 1 ∨ χ = -1) (hN : (r : ℤ) + 1 - χ * a ≠ 0)
    {κ : Type} [Fintype κ] [DecidableEq κ] {DW : Matrix κ κ (PowerSeries ℚ_[2])} {ω : ℕ}
    (eW : κ ≃ (Fin 2 ⊕ Fin 2) ⊕ Fin (4 * ω))
    (hlen : v2 (central DW.det) =
      ((2 * ((padicValInt 2 ((r : ℤ) + 1 - χ * a) : ℕ) : ℤ) + 4 * (ω : ℤ) : ℤ) : WithTop ℤ)) :
    CentralBlockSplit DW r a χ ω (localTateMatrix (Ecurve ℓ) w φ) :=
  centralBlockSplit_of_length _ (trace_det_localTate hP M w φ hw hres hφ).1
    (trace_det_localTate hP M w φ hw hres hφ).2 (moving_odd M) hχ hN eW hlen

/-- **The leaf's tie `hFrGal`** for `FrZ = localTateMatrix E w φ`, with `P = 1`. PROVED. -/
theorem hFrGal_genuine {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {K : Type} [Field K] [NumberField K]
    {S : Set (HeightOneSpectrum (𝓞 K))} (w : Places K S) (φ : Gloc K w.1) :
    ∃ P : (Matrix (Fin 2) (Fin 2) ℤ_[2])ˣ,
      localTateMatrix (Ecurve ℓ) w φ = (P : Matrix (Fin 2) (Fin 2) ℤ_[2]) *
        localTateMatrix (Ecurve ℓ) w φ *
        ((P⁻¹ : (Matrix (Fin 2) (Fin 2) ℤ_[2])ˣ) : Matrix (Fin 2) (Fin 2) ℤ_[2]) :=
  ⟨1, by simp⟩

/-- **GAP (printed leaves + glue)**: the Tate-module Frobenius matrices of Frobenius lifts at two
places above the same split prime are `GL₂(ℤ₂)`-conjugate (Neukirch ANT I.9.6; Silverman AEC
VII.7.1; glue through `decompMap`, `tateGalToQ`). Definition (Prop). -/
def SecondPlaceFrobeniusConj (ℓ : ℕ) [(Ecurve ℓ).IsElliptic] : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K))) (r : ℕ), r.Prime →
    ¬ (r : ℤ) ∣ (E0Z ℓ 1).Δ →
    ∀ (w w' : Places K S) (φ : Gloc K w.1) (φ' : Gloc K w'.1),
      ((r : ℕ) : 𝓞 K) ∈ w.1.asIdeal → ((r : ℕ) : 𝓞 K) ∈ w'.1.asIdeal →
      Nat.card (𝓞 K ⧸ w.1.asIdeal) = r → Nat.card (𝓞 K ⧸ w'.1.asIdeal) = r →
      urRes K w.1 φ = frobElt (eUr K w.1) → urRes K w'.1 φ' = frobElt (eUr K w'.1) →
      ∃ P : (Matrix (Fin 2) (Fin 2) ℤ_[2])ˣ,
        localTateMatrix (Ecurve ℓ) w φ = (P : Matrix (Fin 2) (Fin 2) ℤ_[2]) *
          localTateMatrix (Ecurve ℓ) w' φ' *
          ((P⁻¹ : (Matrix (Fin 2) (Fin 2) ℤ_[2])ˣ) : Matrix (Fin 2) (Fin 2) ℤ_[2])

/-- **The leaf's second tie `hFrGal'`** for `FrZ = localTateMatrix E w φ`, from the conjugacy gap.
PROVED. -/
theorem hFrGal'_of_conj {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] (hC : SecondPlaceFrobeniusConj ℓ)
    {hZ : ℤ} {r : ℕ} {a χ : ℤ} (M : MovingPrimeData ℓ hZ r a χ)
    {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
    (w w' : Places K S) (φ : Gloc K w.1) (φ' : Gloc K w'.1)
    (hw : ((r : ℕ) : 𝓞 K) ∈ w.1.asIdeal) (hw' : ((r : ℕ) : 𝓞 K) ∈ w'.1.asIdeal)
    (hres : Nat.card (𝓞 K ⧸ w.1.asIdeal) = r) (hres' : Nat.card (𝓞 K ⧸ w'.1.asIdeal) = r)
    (hφ : urRes K w.1 φ = frobElt (eUr K w.1)) (hφ' : urRes K w'.1 φ' = frobElt (eUr K w'.1)) :
    ∃ P : (Matrix (Fin 2) (Fin 2) ℤ_[2])ˣ,
      localTateMatrix (Ecurve ℓ) w φ = (P : Matrix (Fin 2) (Fin 2) ℤ_[2]) *
        localTateMatrix (Ecurve ℓ) w' φ' *
        ((P⁻¹ : (Matrix (Fin 2) (Fin 2) ℤ_[2])ˣ) : Matrix (Fin 2) (Fin 2) ℤ_[2]) :=
  hC K S r M.hprime (not_dvd_discriminant M.hprime M.hgood) w w' φ φ' hw hw' hres hres' hφ hφ'

end ZInQ.Contrib.OneProof.Ms2Calibration.Blocks
