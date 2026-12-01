import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlCharKato
import ZInQKernel.Contrib.OneProof.K16KatoDyadic
import ZInQKernel.Contrib.OneProof.RC.Even.FamilyCharConductor

/-!
# App E control step, character bookkeeping (E3): odd and dyadic parts of `χ = quadChar (ι s)`

For odd squarefree `h` and the full character `χ = ctrlCharChi D s hs h hs2` of `AppEControlCharEmb`:

* (E3a) `χ = χ_odd · ψ₂ ∘ κ_8` with `χ_odd = ψ ∘ κ_d` at the odd level `d = |h|` (`ctrlCharOddLevel`), where
  `ψ = ctrlCharPsiOdd …`, `ψ₂ = ctrlCharPsi2 …` (`ψ₂ = 1` or `χ₋₄`, `ctrlCharPsi2_eq_one_or`) are choices from
  `ctrlChar_factor_exists` (from `quadChar_factors_odd`); `ctrlCharChiOdd_isOpen_ker`, `ctrlChar_hfac`,
  `ctrlCharChiOdd_apply` give the hypotheses `hχo`, `hfac`, `hψ` of `katoZDDyNat`;
* (E3b) for every odd prime `q ∤ h`: `katoPsiAt ψ q * katoPsi8At ψ₂ q = (h/q)`
  (`ctrlChar_psiOdd_mul_psi2_eq_legendreSym`; the general form `ctrlChar_psi_mul_psi8_eq_legendreSym` takes any
  factorization data). Route: `κ_N` is surjective (`ctrlChar_katoCycD_surj`), so some `σ` has `κ_N(σ) = q` at
  `N = D d 8`; then `κ_D(σ) = q`, `κ_d(σ) = q`, `κ_8(σ) = q` (`katoCycD_unitsMap`), and `χ(σ) = (h/q)` by E2 at
  level `D`, while `χ(σ) = ψ(q) ψ₂(q)` by the factorization.

All statements are PROVED; no hypothesis is introduced.
-/

universe u

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open ZInQ.Manuscript.RC.KatoSupport

/-! ## Surjectivity of `κ_N` and compatibility of levels -/

/-- **`κ_N` is surjective** (PROVED): `σ_u ∈ Gal(ℚ(ζ_N)/ℚ)` extends along `ι` to `Ω` (`AlgEquiv.liftNormal`),
and the extension has `κ_N = u` because `ι ζ_N` is a primitive `N`-th root of unity. -/
theorem ctrlChar_katoCycD_surj (N : ℕ) [NeZero N] (u : (ZMod N)ˣ) :
    ∃ σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega, katoCycD N σ = u := by
  have _inst : NeZero ((N : ℕ) : ℚ) := ⟨by exact_mod_cast NeZero.ne N⟩
  have _inst2 : IsCyclotomicExtension {N} ℚ (CyclotomicField N ℚ) :=
    CyclotomicField.isCyclotomicExtension N ℚ
  have hζ : IsPrimitiveRoot (cycZeta N) N :=
    IsCyclotomicExtension.zeta_spec N ℚ (CyclotomicField N ℚ)
  let _inst3 : Algebra (CyclotomicField N ℚ) katoGTOmega := (ctrlCharEmb N).toRingHom.toAlgebra
  have _inst4 : IsScalarTower ℚ (CyclotomicField N ℚ) katoGTOmega :=
    IsScalarTower.of_algebraMap_eq fun x => ((ctrlCharEmb N).commutes x).symm
  refine ⟨(cycSigma N u).liftNormal katoGTOmega, ?_⟩
  have hprim : IsPrimitiveRoot (ctrlCharEmb N (cycZeta N)) N :=
    hζ.map_of_injective (ctrlCharEmb N).injective
  have h1 : ((cycSigma N u).liftNormal katoGTOmega) (ctrlCharEmb N (cycZeta N)) =
      ctrlCharEmb N (cycZeta N) ^ ((u : ZMod N)).val := by
    have e := AlgEquiv.liftNormal_commutes (cycSigma N u) katoGTOmega (cycZeta N)
    rw [cycSigma_zeta, map_pow] at e
    exact e
  have h2 := katoCycD_spec N ((cycSigma N u).liftNormal katoGTOmega) hprim.pow_eq_one
  rw [h1] at h2
  have h3 := hprim.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h2
  exact Units.ext (ZMod.val_injective N h3).symm

/-- `q mod N ↦ q mod d` under `(ℤ/N)ˣ → (ℤ/d)ˣ` (PROVED). -/
theorem ctrlChar_unitsMap_unitOfCoprime {d N q : ℕ} (hdvd : d ∣ N) (hN : Nat.Coprime q N)
    (hd : Nat.Coprime q d) :
    ZMod.unitsMap hdvd (ZMod.unitOfCoprime q hN) = ZMod.unitOfCoprime q hd := by
  apply Units.ext
  show ZMod.castHom hdvd (ZMod d) ((ZMod.unitOfCoprime q hN : (ZMod N)ˣ) : ZMod N) =
    ((ZMod.unitOfCoprime q hd : (ZMod d)ˣ) : ZMod d)
  rw [ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime, map_natCast]

/-- If `κ_N(σ) = q`, then `κ_d(σ) = q` for `d ∣ N` (PROVED, `katoCycD_unitsMap`). -/
theorem ctrlChar_katoCycD_of_dvd {d N : ℕ} [NeZero d] [NeZero N] (hdvd : d ∣ N) {q : ℕ}
    (hN : Nat.Coprime q N) (hd : Nat.Coprime q d) {σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega}
    (hσ : katoCycD N σ = ZMod.unitOfCoprime q hN) : katoCycD d σ = ZMod.unitOfCoprime q hd := by
  rw [← katoCycD_unitsMap hdvd σ, hσ, ctrlChar_unitsMap_unitOfCoprime hdvd hN hd]

/-! ## (E3a) the factorization data -/

/-- **The odd level `d = |h|`** as a positive natural number. -/
def ctrlCharOddLevel (h : ℤ) (hh : h ≠ 0) : ℕ+ := ⟨h.natAbs, Int.natAbs_pos.mpr hh⟩

/-- `d = |h|` (PROVED). -/
theorem ctrlCharOddLevel_coe (h : ℤ) (hh : h ≠ 0) :
    ((ctrlCharOddLevel h hh : ℕ+) : ℕ) = h.natAbs := rfl

/-- `d` is odd for odd `h` (PROVED). -/
theorem ctrlCharOddLevel_odd {h : ℤ} (hh : h ≠ 0) (hodd : Odd h) :
    Odd ((ctrlCharOddLevel h hh : ℕ+) : ℕ) :=
  Int.natAbs_odd.mpr hodd

/-- **`χ = ψ ∘ κ_d · ψ₂ ∘ κ_8`** with `ψ₂ ∈ {1, χ₋₄}` (PROVED, from `quadChar_factors_odd` with
`κ_o = katoCycD |h|`, `κ_e = katoCycD 8`). -/
theorem ctrlChar_factor_exists (D : ℕ) [NeZero D] (s : CyclotomicField D ℚ) (hs : s ≠ 0) (h : ℤ)
    (hs2 : s ^ 2 = algebraMap ℚ (CyclotomicField D ℚ) (h : ℚ)) (hsq : Squarefree h) (hodd : Odd h) :
    ∃ (ψ : (ZMod (ctrlCharOddLevel h hsq.ne_zero))ˣ →* ℤˣ) (ψ₂ : FullGroup 1 →* ℤˣ),
      (ψ₂ = 1 ∨ ψ₂ = chi4Unit) ∧
      ∀ σ, ctrlCharChi D s hs (h : ℚ) hs2 σ =
        ψ (katoCycD (ctrlCharOddLevel h hsq.ne_zero) σ) * katoDyChar ψ₂ σ := by
  have _inst : NeZero h.natAbs := ⟨Int.natAbs_ne_zero.mpr hsq.ne_zero⟩
  obtain ⟨ψ, ψ₂, hψ₂, hH⟩ := quadChar_factors_odd (Qbar := katoGTOmega) h hsq hodd
    (katoCycD h.natAbs) (fun σ _ hζ => katoCycD_spec h.natAbs σ hζ)
    (katoCycD 8) (fun σ _ hζ => katoCycD_spec 8 σ hζ)
  exact ⟨ψ, ψ₂, hψ₂, fun σ => hH (ctrlCharEmb D s) (ctrlCharEmb_sq hs2) (ctrlCharEmb_ne_zero hs) σ⟩

/-- **`ψ : (ℤ/d)ˣ →* ℤˣ`**, the odd part (a choice from `ctrlChar_factor_exists`). -/
def ctrlCharPsiOdd (D : ℕ) [NeZero D] (s : CyclotomicField D ℚ) (hs : s ≠ 0) (h : ℤ)
    (hs2 : s ^ 2 = algebraMap ℚ (CyclotomicField D ℚ) (h : ℚ)) (hsq : Squarefree h) (hodd : Odd h) :
    (ZMod (ctrlCharOddLevel h hsq.ne_zero))ˣ →* ℤˣ :=
  Classical.choose (ctrlChar_factor_exists D s hs h hs2 hsq hodd)

/-- **`ψ₂ : (ℤ/8)ˣ →* ℤˣ`**, the dyadic part (a choice from `ctrlChar_factor_exists`). -/
def ctrlCharPsi2 (D : ℕ) [NeZero D] (s : CyclotomicField D ℚ) (hs : s ≠ 0) (h : ℤ)
    (hs2 : s ^ 2 = algebraMap ℚ (CyclotomicField D ℚ) (h : ℚ)) (hsq : Squarefree h) (hodd : Odd h) :
    FullGroup 1 →* ℤˣ :=
  Classical.choose (Classical.choose_spec (ctrlChar_factor_exists D s hs h hs2 hsq hodd))

/-- `ψ₂ = 1` or `ψ₂ = χ₋₄` (PROVED). -/
theorem ctrlCharPsi2_eq_one_or (D : ℕ) [NeZero D] (s : CyclotomicField D ℚ) (hs : s ≠ 0) (h : ℤ)
    (hs2 : s ^ 2 = algebraMap ℚ (CyclotomicField D ℚ) (h : ℚ)) (hsq : Squarefree h) (hodd : Odd h) :
    ctrlCharPsi2 D s hs h hs2 hsq hodd = 1 ∨ ctrlCharPsi2 D s hs h hs2 hsq hodd = chi4Unit :=
  (Classical.choose_spec (Classical.choose_spec (ctrlChar_factor_exists D s hs h hs2 hsq hodd))).1

/-- **`χ_odd := ψ ∘ κ_d`.** -/
def ctrlCharChiOdd (D : ℕ) [NeZero D] (s : CyclotomicField D ℚ) (hs : s ≠ 0) (h : ℤ)
    (hs2 : s ^ 2 = algebraMap ℚ (CyclotomicField D ℚ) (h : ℚ)) (hsq : Squarefree h) (hodd : Odd h) :
    (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ :=
  (ctrlCharPsiOdd D s hs h hs2 hsq hodd).comp (katoCycD (ctrlCharOddLevel h hsq.ne_zero))

/-- **`χ_odd(σ) = ψ(κ_d(σ))`** (the hypothesis `hψ` of `katoZDDyNat`; PROVED, by definition). -/
theorem ctrlCharChiOdd_apply (D : ℕ) [NeZero D] (s : CyclotomicField D ℚ) (hs : s ≠ 0) (h : ℤ)
    (hs2 : s ^ 2 = algebraMap ℚ (CyclotomicField D ℚ) (h : ℚ)) (hsq : Squarefree h) (hodd : Odd h)
    (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) :
    ctrlCharChiOdd D s hs h hs2 hsq hodd σ =
      ctrlCharPsiOdd D s hs h hs2 hsq hodd (katoCycD (ctrlCharOddLevel h hsq.ne_zero) σ) :=
  rfl

/-- **The kernel of `χ_odd` is open** (the hypothesis `hχo`; PROVED). -/
theorem ctrlCharChiOdd_isOpen_ker (D : ℕ) [NeZero D] (s : CyclotomicField D ℚ) (hs : s ≠ 0) (h : ℤ)
    (hs2 : s ^ 2 = algebraMap ℚ (CyclotomicField D ℚ) (h : ℚ)) (hsq : Squarefree h) (hodd : Odd h) :
    IsOpen ((ctrlCharChiOdd D s hs h hs2 hsq hodd).ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :=
  Subgroup.isOpen_mono (fun σ hσ => by
    rw [MonoidHom.mem_ker] at hσ ⊢
    rw [ctrlCharChiOdd_apply, hσ, map_one]) (isOpen_ker_katoCycD _)

/-- **`χ = χ_odd · ψ₂ ∘ κ_8`** (the hypothesis `hfac`; PROVED). -/
theorem ctrlChar_hfac (D : ℕ) [NeZero D] (s : CyclotomicField D ℚ) (hs : s ≠ 0) (h : ℤ)
    (hs2 : s ^ 2 = algebraMap ℚ (CyclotomicField D ℚ) (h : ℚ)) (hsq : Squarefree h) (hodd : Odd h)
    (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) :
    ctrlCharChi D s hs (h : ℚ) hs2 σ =
      ctrlCharChiOdd D s hs h hs2 hsq hodd σ * katoDyChar (ctrlCharPsi2 D s hs h hs2 hsq hodd) σ :=
  (Classical.choose_spec (Classical.choose_spec (ctrlChar_factor_exists D s hs h hs2 hsq hodd))).2 σ

/-! ## (E3b) the Legendre symbol for the product -/

/-- **`ψ(q) ψ₂(q) = (h/q)`** for any factorization `χ = χ_odd · ψ₂ ∘ κ_8`, `χ_odd = ψ ∘ κ_d`, and every odd prime
`q ∤ h` prime to `D` and `d` (PROVED). -/
theorem ctrlChar_psi_mul_psi8_eq_legendreSym {D : ℕ} [NeZero D] {s : CyclotomicField D ℚ}
    (hs : s ≠ 0) {h : ℤ} (hs2 : s ^ 2 = algebraMap ℚ (CyclotomicField D ℚ) (h : ℚ))
    (χo : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ) (ψ₂ : FullGroup 1 →* ℤˣ)
    (hfac : ∀ σ, ctrlCharChi D s hs (h : ℚ) hs2 σ = χo σ * katoDyChar ψ₂ σ)
    {d : ℕ+} (ψ : (ZMod d)ˣ →* ℤˣ) (hψ : ∀ σ, χo σ = ψ (katoCycD d σ))
    {q : ℕ} [hq : Fact q.Prime] (hq2 : q ≠ 2) (hqD : Nat.Coprime q D) (hqd : Nat.Coprime q d)
    (hqh : ¬ (q : ℤ) ∣ h) :
    katoPsiAt ψ q * katoPsi8At ψ₂ q = ((legendreSym q h : ℤ) : ℤ_[2]) := by
  have hqodd : Odd q := hq.out.eq_two_or_odd'.resolve_left hq2
  have hq2' : Nat.Coprime q 2 :=
    Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
      (Nat.two_dvd_ne_zero.mpr (Nat.odd_iff.mp hqodd)))
  have hq8 : Nat.Coprime q 8 := by simpa using Nat.Coprime.pow_right 3 hq2'
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = D * (d : ℕ) * 8 := ⟨_, rfl⟩
  have _instN : NeZero N :=
    ⟨by rw [hN]; exact Nat.mul_ne_zero (Nat.mul_ne_zero (NeZero.ne D) d.ne_zero) (by norm_num)⟩
  have hqN : Nat.Coprime q N := by
    rw [hN]
    exact Nat.Coprime.mul_right (Nat.Coprime.mul_right hqD hqd) hq8
  obtain ⟨σ, hσ⟩ := ctrlChar_katoCycD_surj N (ZMod.unitOfCoprime q hqN)
  have hD : katoCycD D σ = ZMod.unitOfCoprime q hqD :=
    ctrlChar_katoCycD_of_dvd ⟨(d : ℕ) * 8, by rw [hN]; ring⟩ hqN hqD hσ
  have hd : katoCycD (d : ℕ) σ = ZMod.unitOfCoprime q hqd :=
    ctrlChar_katoCycD_of_dvd ⟨D * 8, by rw [hN]; ring⟩ hqN hqd hσ
  have h8 : katoCycD 8 σ = ZMod.unitOfCoprime q hq8 :=
    ctrlChar_katoCycD_of_dvd ⟨D * (d : ℕ), by rw [hN]; ring⟩ hqN hq8 hσ
  have hχ : ((ctrlCharChi D s hs (h : ℚ) hs2 σ : ℤˣ) : ℤ) = legendreSym q h := by
    rw [ctrlCharChi_eq_psi, hD, ctrlCharPsi_unitOfCoprime_eq_legendreSym hs hs2 hq2 hqD hqh]
  have hPsi : katoPsiAt ψ q = (((ψ (katoCycD (d : ℕ) σ) : ℤˣ) : ℤ) : ℤ_[2]) := by
    rw [katoPsiAt, ctrlChar_katoUnitMod_eq hqd, hd]
  have hPsi8 : katoPsi8At ψ₂ q = (((katoDyChar ψ₂ σ : ℤˣ) : ℤ) : ℤ_[2]) := by
    have e : (fullUnitOf q hqodd 1 : FullGroup 1) = katoCycD 8 σ := by
      rw [h8]
      exact Units.ext ((coe_fullUnitOf q hqodd 1).trans (ZMod.coe_unitOfCoprime q hq8).symm)
    simp only [katoPsi8At, hqodd, ↓reduceDIte]
    rw [e]
    rfl
  rw [hPsi, hPsi8, ← Int.cast_mul, ← Units.val_mul, ← hψ, ← hfac, hχ]

/-- **`ψ(q) ψ₂(q) = (h/q)` for the E3a choices** (PROVED): for odd squarefree `h`, `D ∣ 4|h|`, and every odd
prime `q ∤ h`, `katoPsiAt ψ q * katoPsi8At ψ₂ q = (h/q)` in `ℤ₂`. -/
theorem ctrlChar_psiOdd_mul_psi2_eq_legendreSym {D : ℕ} [NeZero D] {s : CyclotomicField D ℚ}
    (hs : s ≠ 0) {h : ℤ} (hs2 : s ^ 2 = algebraMap ℚ (CyclotomicField D ℚ) (h : ℚ))
    (hDdvd : D ∣ 4 * h.natAbs) (hsq : Squarefree h) (hodd : Odd h)
    {q : ℕ} [hq : Fact q.Prime] (hq2 : q ≠ 2) (hqh : ¬ (q : ℤ) ∣ h) :
    katoPsiAt (ctrlCharPsiOdd D s hs h hs2 hsq hodd) q *
        katoPsi8At (ctrlCharPsi2 D s hs h hs2 hsq hodd) q =
      ((legendreSym q h : ℤ) : ℤ_[2]) :=
  ctrlChar_psi_mul_psi8_eq_legendreSym hs hs2 (ctrlCharChiOdd D s hs h hs2 hsq hodd)
    (ctrlCharPsi2 D s hs h hs2 hsq hodd) (ctrlChar_hfac D s hs h hs2 hsq hodd)
    (ctrlCharPsiOdd D s hs h hs2 hsq hodd) (ctrlCharChiOdd_apply D s hs h hs2 hsq hodd)
    hq2 (ctrlChar_coprime_of_dvd hDdvd hq.out hq2 hqh) (ctrlChar_coprime_natAbs hq.out hqh) hqh

end ZInQ.Manuscript.RC.Even.ExpStar
