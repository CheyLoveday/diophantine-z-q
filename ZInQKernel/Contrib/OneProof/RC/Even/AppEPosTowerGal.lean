import ZInQKernel.Contrib.OneProof.RC.Even.AppEResFields
import ZInQKernel.Contrib.OneProof.RC.Even.KatoFullIwasawa
import ZInQKernel.Contrib.OneProof.RC.Even.FamilyCharConductorFam
import ZInQKernel.Contrib.OneProof.K16KatoTwistAlg
import ZInQKernel.Contrib.OneProof.EtaleGaloisCanonicalMapCor
import ZInQKernel.Contrib.OneProof.IwasawaLimitCycRing
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosE8Trunc

/-!
# Appendix E: the Galois data `κ_k`, `ψ`, `χ₀` of the coefficient tower (tex 6836–6864, (K1))

For `2 ∈ S` and `G_S = Gal(K_S/ℚ)`:

* `ellKappa h2 k : G_S →* Γ_{k+1}`, `κ_k σ = cycProjHom (k+1) a(σ)` where `σ ζ = ζ^{a(σ)}` for
  `ζ = E7.zetaE7 h2 (k+3)`: continuous, compatible, trivial at `c = E7.conjE7 S`, with kernel
  `E7.HE7 h2 (k+1)`; it is Kato's cyclotomic character (`ellKappa_katoKappa`, `ellKappa_deltaCChi`,
  `ellKappa_eq_k16ResCyc`), and mod `2^n` (`n ≤ k+1`) it is onto with kernel `E7.HE7 h2 n`.
* If the `χ_x = familyChar Qbar fam x` factor through `G_S` (`hfac`; proved for
  `S = k16S (ellFamilyM ℓ fam)`, `ℓ ≠ 0`): continuous `ellChi0`, `ellPsi` with `χ₀ ∘ res = χ_0`,
  `χ_x = χ₀ · (-1)^{x ⬝ᵥ ψ}` (`familyChar_eq`), `ψ(c) = 1` and `χ₀(c) = sign h(0)`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open ZInQ.Contrib.GaloisPT ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.K16KatoModular
  ZInQ.Contrib.KatoDeltaComponent ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.MilneII29Printed

attribute [local instance] Nat.fact_prime_two

section Generic

variable {L : Type*} [Field L] {n : ℕ} [NeZero n] {μ : L}

theorem units_eq_of_zeta_pow (hμ : IsPrimitiveRoot μ n) {u v : (ZMod n)ˣ}
    (h : μ ^ (u : ZMod n).val = μ ^ (v : ZMod n).val) : u = v :=
  Units.ext (ZMod.val_injective n (hμ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h))

omit [NeZero n] in
theorem zeta_pow_val_one (hμ : IsPrimitiveRoot μ n) : μ ^ (1 : ZMod n).val = μ := by
  rw [ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod 1 hμ.pow_eq_one, pow_one]

theorem zeta_pow_val_neg_one (hμ : IsPrimitiveRoot μ n) : μ ^ (-1 : ZMod n).val = μ⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← pow_succ, hμ.pow_eq_one_iff_dvd, ← Nat.modEq_zero_iff_dvd, ← ZMod.natCast_eq_natCast_iff,
    Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one, Nat.cast_zero, neg_add_cancel]

variable (R : Type*) [CommRing R] [Algebra R L]

theorem autToPow_eq_iff (hμ : IsPrimitiveRoot μ n) (σ : L ≃ₐ[R] L) (u : (ZMod n)ˣ) :
    hμ.autToPow R σ = u ↔ σ μ = μ ^ (u : ZMod n).val :=
  ⟨fun h => by rw [← hμ.autToPow_spec R σ, h],
    fun h => units_eq_of_zeta_pow hμ (by rw [hμ.autToPow_spec R σ, h])⟩

theorem autToPow_spec' (hμ : IsPrimitiveRoot μ n) (σ : L ≃ₐ[R] L) {ζ : L} (hζ : ζ ^ n = 1) :
    σ ζ = ζ ^ (hμ.autToPow R σ : ZMod n).val := by
  obtain ⟨i, -, rfl⟩ := hμ.eq_pow_of_pow_eq_one hζ
  rw [map_pow, ← hμ.autToPow_spec R σ, ← pow_mul, ← pow_mul, mul_comm]

end Generic

/-! ### `κ_k` -/

section Kappa

variable {S : Finset ℕ} (h2 : 2 ∈ S)

/-- `a_m(σ) ∈ (ℤ/2^m)ˣ` with `σ ζ = ζ^{a_m(σ)}`, `ζ = E7.zetaE7 h2 m`. -/
def ellCycAt (m : ℕ) : GS S →* (ZMod (2 ^ m))ˣ :=
  (E7.zetaE7_isPrimitiveRoot h2 m).autToPow ℚ

theorem ellCycAt_eq_iff (m : ℕ) (σ : GS S) (u : (ZMod (2 ^ m))ˣ) :
    ellCycAt h2 m σ = u ↔ σ (E7.zetaE7 h2 m) = E7.zetaE7 h2 m ^ (u : ZMod (2 ^ m)).val :=
  autToPow_eq_iff ℚ (E7.zetaE7_isPrimitiveRoot h2 m) σ u

theorem ellCycAt_resKS (m : ℕ) (g : Gal(Qbar/ℚ)) :
    ellCycAt h2 m (resKS S g) = Units.map (PadicInt.toZModPow m).toMonoidHom (katoKappa g) := by
  rw [ellCycAt_eq_iff, Units.coe_map]
  apply Subtype.ext
  rw [coe_resKS_apply, SubmonoidClass.coe_pow]
  exact cyclotomicCharacter.spec 2 (MulSemiringAction.toRingAut Gal(Qbar/ℚ) Qbar g) _
    (by rw [← SubmonoidClass.coe_pow, (E7.zetaE7_isPrimitiveRoot h2 m).pow_eq_one,
      OneMemClass.coe_one])

theorem ellCycAt_cast {m m' : ℕ} (hm : m' ≤ m) (σ : GS S) :
    Units.map (ZMod.castHom (pow_dvd_pow 2 hm) (ZMod (2 ^ m'))).toMonoidHom (ellCycAt h2 m σ) =
      ellCycAt h2 m' σ := by
  obtain ⟨g, rfl⟩ := surjective_resKS S σ
  rw [ellCycAt_resKS, ellCycAt_resKS]
  apply Units.ext
  simp only [Units.coe_map]
  exact DFunLike.congr_fun (PadicInt.zmod_cast_comp_toZModPow m' m hm) _

/-- **`κ_k`** `= cycProjHom (k+1) ∘ a_{k+3}`, with values in `Γ_{k+1} = ℤ/2^{k+1}`. -/
def ellKappa (k : ℕ) : GS S →* IwasawaLimit.CycGroup (k + 1) :=
  (cycProjHom (k + 1)).comp (ellCycAt h2 (k + 1 + 2))

theorem ellKappa_apply (k : ℕ) (σ : GS S) :
    ellKappa h2 k σ = cycProjHom (k + 1) (ellCycAt h2 (k + 1 + 2) σ) := rfl

/-- **Bridge to Kato's `κ`** (`katoGTOmega` is `ℚ̄`, so `g' = g`). -/
theorem ellKappa_katoKappa (k : ℕ) (g : Gal(Qbar/ℚ)) :
    ellKappa h2 k (resKS S g) =
      cycProjHom (k + 1) (Units.map (PadicInt.toZModPow (k + 1 + 2)).toMonoidHom (katoKappa g)) :=
  congrArg (cycProjHom (k + 1)) (ellCycAt_resKS h2 (k + 1 + 2) g)

/-- The same through `katoGBQ` and the cyclotomic character `deltaCChi` of `Gal(K_n/ℚ)`. -/
theorem ellKappa_deltaCChi (k : ℕ) (g : Gal(Qbar/ℚ)) :
    ellKappa h2 k (resKS S g) = cycProjHom (k + 1) (deltaCChi (k + 1) (katoGBQ (k + 1) g)) := by
  rw [ellKappa_katoKappa]
  congr 1
  apply Units.ext
  rw [Units.coe_map]
  exact (ZInQ.Contrib.K16KatoTwist.katoTw_chi_kappa (k + 1) g).symm

/-- Where the two meet: `fullProjLevel = mapDomain cycProjHom` sends `[deltaCChi(q g)]` to `[κ_k]`. -/
theorem fullProjLevel_deltaCChi (k : ℕ) (g : Gal(Qbar/ℚ)) :
    fullProjLevel (k + 1) (MonoidAlgebra.of (ZMod (2 ^ (k + 1))) (FullGroup (k + 1))
      (deltaCChi (k + 1) (katoGBQ (k + 1) g))) =
      MonoidAlgebra.of (ZMod (2 ^ (k + 1))) (IwasawaLimit.CycGroup (k + 1))
        (ellKappa h2 k (resKS S g)) := by
  rw [MonoidAlgebra.of_apply, MonoidAlgebra.of_apply, fullProjLevel_single, ellKappa_deltaCChi]

theorem ellKappa_comp (k : ℕ) :
    (IwasawaLimit.cycGroupReduction (k + 1)).comp (ellKappa h2 (k + 1)) = ellKappa h2 k := by
  refine MonoidHom.ext fun σ => ?_
  rw [MonoidHom.comp_apply, ellKappa_apply, ellKappa_apply, cycGroupReduction_cycProjHom]
  exact congrArg (cycProjHom (k + 1)) (ellCycAt_cast h2 (m := k + 1 + 1 + 2) (m' := k + 1 + 2)
    (by omega) σ)

theorem fix_of_fix_zeta {m : ℕ} {σ : GS S} (hσ : σ (E7.zetaE7 h2 m) = E7.zetaE7 h2 m) {x : KS S}
    (hx : x ∈ E7.LE7 h2 m) : σ x = x := by
  have hle : E7.LE7 h2 m ≤ IntermediateField.fixedField (Subgroup.zpowers σ) := by
    rw [E7.LE7, IntermediateField.adjoin_simple_le_iff, IntermediateField.mem_fixedField_iff]
    intro τ hτ
    have hst : Subgroup.zpowers σ ≤ MulAction.stabilizer (GS S) (E7.zetaE7 h2 m) :=
      Subgroup.zpowers_le.2 (MulAction.mem_stabilizer_iff.2 hσ)
    exact MulAction.mem_stabilizer_iff.1 (hst hτ)
  exact (IntermediateField.mem_fixedField_iff _ _).1 (hle hx) σ (Subgroup.mem_zpowers σ)

/-- `σ ∈ H_n` iff `σ ζ = ζ^{±1}` for `ζ = ζ_{2^{n+2}}`. -/
theorem mem_HE7_iff (n : ℕ) (σ : GS S) :
    σ ∈ E7.HE7 h2 n ↔ σ (E7.zetaE7 h2 (n + 2)) = E7.zetaE7 h2 (n + 2) ∨
      σ (E7.zetaE7 h2 (n + 2)) = (E7.zetaE7 h2 (n + 2))⁻¹ := by
  have hz0 := E7.zetaE7_ne_zero h2 (n + 2)
  constructor
  · intro hσ
    have hw := (E7.mem_HE7 h2).1 hσ _ (E7.wE7_mem_KE7 h2 n)
    rw [E7.wE7, map_add, map_inv₀] at hw
    have hx0 : σ (E7.zetaE7 h2 (n + 2)) ≠ 0 := (map_ne_zero σ).2 hz0
    have e1 := mul_inv_cancel₀ hx0
    have e2 := mul_inv_cancel₀ hz0
    have key : (σ (E7.zetaE7 h2 (n + 2)) - E7.zetaE7 h2 (n + 2)) *
        (σ (E7.zetaE7 h2 (n + 2)) * E7.zetaE7 h2 (n + 2) - 1) = 0 := by
      linear_combination (σ (E7.zetaE7 h2 (n + 2)) * E7.zetaE7 h2 (n + 2)) * hw -
        E7.zetaE7 h2 (n + 2) * e1 + σ (E7.zetaE7 h2 (n + 2)) * e2
    rcases mul_eq_zero.1 key with h | h
    · exact Or.inl (sub_eq_zero.1 h)
    · exact Or.inr (eq_inv_of_mul_eq_one_left (sub_eq_zero.1 h))
  · rintro (h | h)
    · exact (E7.mem_HE7 h2).2 fun x hx => fix_of_fix_zeta h2 h ((E7.mem_KE7 h2).1 hx).1
    · refine (E7.mem_HE7 h2).2 fun x hx => ?_
      obtain ⟨hxL, hxc⟩ := (E7.mem_KE7 h2).1 hx
      have hτ : (E7.conjE7 S * σ) (E7.zetaE7 h2 (n + 2)) = E7.zetaE7 h2 (n + 2) := by
        rw [AlgEquiv.mul_apply, h, map_inv₀, E7.conjE7_zetaE7, inv_inv]
      have h' := fix_of_fix_zeta h2 hτ hxL
      rw [AlgEquiv.mul_apply] at h'
      rw [← E7.conjE7_conjE7 S (σ x), h', hxc]

theorem cycProjHom_eq_one_iff (n : ℕ) (u : FullGroup n) : cycProjHom n u = 1 ↔ u = 1 ∨ u = -1 := by
  refine ⟨fun h => ?_, ?_⟩
  · rcases fullGroup_cases n u with hu | hu <;> rw [h, map_one] at hu
    · exact Or.inl hu
    · exact Or.inr hu
  · rintro (rfl | rfl)
    · exact map_one _
    · exact cycProjHom_neg_one n

theorem cycProjHom_ellCycAt_eq_one_iff (n : ℕ) (σ : GS S) :
    cycProjHom n (ellCycAt h2 (n + 2) σ) = 1 ↔ σ ∈ E7.HE7 h2 n := by
  rw [cycProjHom_eq_one_iff, mem_HE7_iff, ellCycAt_eq_iff, ellCycAt_eq_iff, Units.val_one,
    Units.val_neg, Units.val_one, zeta_pow_val_one (E7.zetaE7_isPrimitiveRoot h2 (n + 2)),
    zeta_pow_val_neg_one (E7.zetaE7_isPrimitiveRoot h2 (n + 2))]

/-- **`ker κ_k = H_{k+1}`**: `κ_k` is the real cyclotomic quotient `G_S/H_{k+1} = Gal(K_{k+1}/ℚ)`. -/
theorem ellKappa_ker (k : ℕ) : (ellKappa h2 k).ker = E7.HE7 h2 (k + 1) := by
  ext σ
  rw [MonoidHom.mem_ker, ellKappa_apply, cycProjHom_ellCycAt_eq_one_iff]

theorem ellKappa_ker_eq_galResE7 (k : ℕ) :
    (ellKappa h2 k).ker = (E7.galResE7 h2 (k + 1)).ker := by
  rw [ellKappa_ker, E7.ker_galResE7]

theorem ellKappa_continuous (k : ℕ) : Continuous (ellKappa h2 k) :=
  MonoidHom.continuous_of_isOpen_ker _ (by rw [ellKappa_ker]; exact E7.HE7_isOpen h2 (k + 1))

theorem ellKappa_conj (k : ℕ) : ellKappa h2 k (E7.conjE7 S) = 1 := by
  rw [← MonoidHom.mem_ker, ellKappa_ker]
  exact E7.conjE7_mem_HE7 h2 (k + 1)

theorem cycGroupRed_cycProjHom {k n : ℕ} (h : n ≤ k + 1) (u : (ZMod (2 ^ (k + 1 + 2)))ˣ) :
    cycGroupRed h (cycProjHom (k + 1) u) = cycProjHom n (Units.map
      (ZMod.castHom (pow_dvd_pow 2 (by omega : n + 2 ≤ k + 1 + 2)) (ZMod (2 ^ (n + 2)))).toMonoidHom
        u) := by
  obtain ⟨ε, hε, hu⟩ := cycProj_spec (k + 1) u
  have h' := congrArg (ZMod.castHom (pow_dvd_pow 2 (by omega : n + 2 ≤ k + 1 + 2))
    (ZMod (2 ^ (n + 2)))) hu
  rw [map_pow, map_mul, map_intCast, map_ofNat] at h'
  rw [cycProjHom_apply, cycProjHom_apply]
  apply cycProj_unique hε
  have hv : (Multiplicative.toAdd (cycGroupRed h (cycProj (k + 1) u))).val =
      (Multiplicative.toAdd (cycProj (k + 1) u)).val % 2 ^ n := by
    show (ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ n))
      (Multiplicative.toAdd (cycProj (k + 1) u))).val = _
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  rw [hv, five_pow_mod, Units.coe_map]
  exact h'

theorem ellKappaRed_apply {k n : ℕ} (h : n ≤ k + 1) (σ : GS S) :
    (cycGroupRed h).comp (ellKappa h2 k) σ = cycProjHom n (ellCycAt h2 (n + 2) σ) := by
  rw [MonoidHom.comp_apply, ellKappa_apply, cycGroupRed_cycProjHom,
    ellCycAt_cast h2 (by omega : n + 2 ≤ k + 1 + 2)]

/-- **The kernel of `κ_k mod 2^n`** is `H_n = Gal(K_S/K_n)`. -/
theorem ellKappaRed_ker {k n : ℕ} (h : n ≤ k + 1) :
    ((cycGroupRed h).comp (ellKappa h2 k)).ker = E7.HE7 h2 n := by
  ext σ
  rw [MonoidHom.mem_ker, ellKappaRed_apply, cycProjHom_ellCycAt_eq_one_iff]

/-- **`κ_k mod 2^n` is onto** (`[G_S : H_n] = 2^n = |Γ_n|`). -/
theorem ellKappaRed_surjective {k n : ℕ} (h : n ≤ k + 1) :
    Function.Surjective ((cycGroupRed h).comp (ellKappa h2 k)) := by
  refine MonoidHom.range_eq_top.1 (Subgroup.eq_top_of_card_eq _ ?_)
  rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange
      ((cycGroupRed h).comp (ellKappa h2 k))).toEquiv, ellKappaRed_ker h2 h, E7.card_quot_HE7 h2 n,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

end Kappa

/-- For `S = k16S M`: `κ_k = cycProjHom (k+1) ∘ deltaCChi (k+1) ∘ k16ResCyc M (k+1)` on `G_S`. -/
theorem ellKappa_eq_k16ResCyc (M : ℕ) [NeZero M] (h2 : 2 ∈ k16S M) (k : ℕ) :
    ellKappa h2 k = (cycProjHom (k + 1)).comp
      ((deltaCChi (k + 1)).toMonoidHom.comp (k16ResCyc M (k + 1))) := by
  refine MonoidHom.ext fun σ => ?_
  obtain ⟨g, rfl⟩ := surjective_resKS (k16S M) σ
  have hq := DFunLike.congr_fun (k16ResCyc_comp M (k + 1)) g
  rw [MonoidHom.comp_apply] at hq
  rw [ellKappa_deltaCChi, MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hq]

/-! ### `χ₀` and `ψ` -/

section Family

variable {N : ℕ} (fam : BinaryFamily N)

theorem isUnramOutside_adjoin_zeta' (S : Finset ℕ) {n : ℕ} [NeZero n]
    (hn : ∀ p, p.Prime → p ∣ n → p ∈ S) {ζ : Qbar} (hζ : IsPrimitiveRoot ζ n) :
    IsUnramOutside S (IntermediateField.adjoin ℚ {ζ}) := by
  have hcyc : IsCyclotomicExtension {n} ℚ (IntermediateField.adjoin ℚ {ζ}) :=
    hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have hfd : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {ζ}) :=
    IsCyclotomicExtension.finiteDimensional {n} ℚ _
  have hnf : NumberField (IntermediateField.adjoin ℚ {ζ}) := ⟨⟩
  refine ⟨hfd, (IsCyclotomicExtension.isGalois {n} ℚ _).to_normal, ?_⟩
  intro p hp hpS P hP hPo
  have : Fact p.Prime := ⟨hp⟩
  exact IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd p _ P fun h => hpS (hn p hp h)

theorem rootOfUnity_mem_KS' (S : Finset ℕ) {n : ℕ} [NeZero n] (hn : ∀ p, p.Prime → p ∣ n → p ∈ S)
    {z : Qbar} (hz : z ^ n = 1) : z ∈ KS S := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Qbar n
  obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
  exact pow_mem (le_KS (isUnramOutside_adjoin_zeta' S hn hζ)
    (IntermediateField.mem_adjoin_simple_self ℚ ζ)) i

/-- **`χ_x` factors through `G_S`** when `2 ∈ S` and the prime factors of every `h(x)` lie in `S`. -/
theorem ker_resKS_le_familyChar {S : Finset ℕ} (h2 : 2 ∈ S)
    (hS : ∀ x p, p.Prime → p ∣ (fam.h x).natAbs → p ∈ S) (x : Fin fam.b → ZMod 2) :
    (resKS S).ker ≤ (familyChar Qbar fam x).ker := by
  intro σ hσ
  rw [MonoidHom.mem_ker] at hσ ⊢
  have hfix : ∀ z ∈ KS S, σ z = z := fun z hz => by
    have h := coe_resKS_apply S σ ⟨z, hz⟩
    rw [hσ, AlgEquiv.one_apply] at h
    exact h.symm
  have : NeZero (fam.h x).natAbs := ⟨Int.natAbs_ne_zero.2 (fam.sqfree x).ne_zero⟩
  obtain ⟨μ, hμ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Qbar (fam.h x).natAbs
  obtain ⟨ν, hν⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Qbar 8
  obtain ⟨ψ, ψ₂, -, hf⟩ := familyChar_factors Qbar fam x (hμ.autToPow ℚ)
    (fun τ _ hz => autToPow_spec' ℚ hμ τ hz) (hν.autToPow ℚ) (fun τ _ hz => autToPow_spec' ℚ hν τ hz)
  have h1 : hμ.autToPow ℚ σ = 1 := (autToPow_eq_iff ℚ hμ σ 1).2 (by
    rw [Units.val_one, zeta_pow_val_one hμ]
    exact hfix μ (rootOfUnity_mem_KS' S (hS x) hμ.pow_eq_one))
  have h8 : hν.autToPow ℚ σ = 1 := (autToPow_eq_iff ℚ hν σ 1).2 (by
    rw [Units.val_one, zeta_pow_val_one hν]
    exact hfix ν (rootOfUnity_two_pow_mem_KS S h2 3 (by norm_num [hν.pow_eq_one])))
  rw [hf, h1, h8, map_one, map_one, one_mul]

theorem ker_resKS_le_familyChar_k16S {ℓ : ℕ} (hℓ : ℓ ≠ 0) (x : Fin fam.b → ZMod 2) :
    (resKS (k16S (ellFamilyM ℓ fam))).ker ≤ (familyChar Qbar fam x).ker := by
  have hM : 2 * ellFamilyM ℓ fam ≠ 0 := mul_ne_zero two_ne_zero (ellFamilyM_ne_zero hℓ fam)
  refine ker_resKS_le_familyChar fam (Nat.mem_primeFactors.2 ⟨Nat.prime_two, dvd_mul_right 2 _, hM⟩)
    (fun y p hp hpy => Nat.mem_primeFactors.2 ⟨hp, ?_, hM⟩) x
  exact ((hpy.trans (natAbs_dvd_familyF fam y)).trans (dvd_mul_left (familyF fam) (3 * ℓ))).trans
    (dvd_mul_left _ 2)

/-- The character law `χ_{x+y} χ_x χ_y χ_0 = 1` (`h(x+y) h(x) h(y) h(0)` is a square). -/
theorem familyChar_law (x y : Fin fam.b → ZMod 2) (σ : Gal(Qbar/ℚ)) :
    familyChar Qbar fam (x + y) σ * familyChar Qbar fam x σ * familyChar Qbar fam y σ *
      familyChar Qbar fam 0 σ = 1 := by
  obtain ⟨t, ht⟩ := fam.hom x y
  obtain ⟨P, hP⟩ : ∃ P : Qbar, P = familySqrt Qbar fam (x + y) * familySqrt Qbar fam x *
      familySqrt Qbar fam y * familySqrt Qbar fam 0 := ⟨_, rfl⟩
  have hP0 : P ≠ 0 := by
    rw [hP]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (familySqrt_ne_zero Qbar fam _)
      (familySqrt_ne_zero Qbar fam _)) (familySqrt_ne_zero Qbar fam _)) (familySqrt_ne_zero Qbar fam _)
  have hP2 : P ^ 2 = ((t : ℤ) : Qbar) ^ 2 := by
    rw [hP, mul_pow, mul_pow, mul_pow, familySqrt_sq, familySqrt_sq, familySqrt_sq, familySqrt_sq]
    have h := congrArg (fun z : ℤ => (z : Qbar)) ht
    push_cast at h ⊢
    linear_combination h
  have hfix : σ P = P := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hP2 with h | h <;> rw [h]
    · exact map_intCast σ t
    · rw [map_neg, map_intCast]
  have hσP : σ P = ((familyChar Qbar fam (x + y) σ * familyChar Qbar fam x σ *
      familyChar Qbar fam y σ * familyChar Qbar fam 0 σ : ℤˣ) : ℤ) • P := by
    rw [hP, map_mul, map_mul, map_mul, familyChar_smul, familyChar_smul, familyChar_smul,
      familyChar_smul]
    simp only [zsmul_eq_mul, Units.val_mul, Int.cast_mul]
    ring
  have hu := hσP.symm.trans hfix
  rw [zsmul_eq_mul] at hu
  have hu1 := mul_right_cancel₀ hP0 (hu.trans (one_mul P).symm)
  exact Units.val_eq_one.1 (by exact_mod_cast hu1)

theorem familyChar_mul_zero (x y : Fin fam.b → ZMod 2) (σ : Gal(Qbar/ℚ)) :
    familyChar Qbar fam (x + y) σ * familyChar Qbar fam 0 σ =
      familyChar Qbar fam x σ * familyChar Qbar fam y σ := by
  have h : familyChar Qbar fam (x + y) σ * familyChar Qbar fam 0 σ *
      (familyChar Qbar fam x σ * familyChar Qbar fam y σ) = 1 := by
    rw [← familyChar_law fam x y σ]; ac_rfl
  rw [eq_inv_of_mul_eq_one_left h, Int.units_inv_eq_self]

theorem qbarEmb_galToQbar (σ : ℂ ≃ₐ[ℝ] ℂ) (y : Qbar) :
    qbarEmb ℂ (galToQbar ℝ ℂ σ y) = σ (qbarEmb ℂ y) := by
  change (((qbarEquiv ℂ).symm (galToQbar ℝ ℂ σ y) : algebraicClosure ℚ ℂ) : ℂ) =
    σ (((qbarEquiv ℂ).symm y : algebraicClosure ℚ ℂ) : ℂ)
  rw [galToQbar_apply, AlgEquiv.symm_apply_apply, coe_galRestrictQbar_apply]

/-- At complex conjugation, `χ_x = sign h(x)`. -/
theorem familyChar_conj (x : Fin fam.b → ZMod 2) :
    familyChar Qbar fam x (galToQbar ℝ ℂ Complex.conjAe) = if 0 < fam.h x then 1 else -1 := by
  have hc : qbarEmb ℂ (galToQbar ℝ ℂ Complex.conjAe (familySqrt Qbar fam x)) =
      (starRingEnd ℂ) (qbarEmb ℂ (familySqrt Qbar fam x)) := by
    rw [qbarEmb_galToQbar, Complex.conjAe_coe]
  have hz2 : qbarEmb ℂ (familySqrt Qbar fam x) * qbarEmb ℂ (familySqrt Qbar fam x) =
      ((fam.h x : ℚ) : ℂ) := by
    rw [← map_mul, ← sq, familySqrt_sq, map_ratCast]
  have hre := congrArg Complex.re hz2
  rw [Complex.mul_re, Complex.ratCast_re] at hre
  have hne : (fam.h x : ℝ) ≠ 0 := by exact_mod_cast (fam.sqfree x).ne_zero
  have hsm := familyChar_smul Qbar fam x (galToQbar ℝ ℂ Complex.conjAe)
  rcases Int.units_eq_one_or (familyChar Qbar fam x (galToQbar ℝ ℂ Complex.conjAe)) with h1 | h1 <;>
    rw [h1] at hsm ⊢ <;> split_ifs with hpos
  · rfl
  · exfalso
    rw [Units.val_one, one_smul] at hsm
    rw [hsm] at hc
    have him := Complex.conj_eq_iff_im.1 hc.symm
    have hle : (fam.h x : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 hpos
    rw [him] at hre
    push_cast at hre
    nlinarith [mul_self_nonneg (qbarEmb ℂ (familySqrt Qbar fam x)).re, lt_of_le_of_ne hle hne]
  · exfalso
    rw [Units.val_neg, Units.val_one, neg_smul, one_smul] at hsm
    rw [hsm, map_neg] at hc
    have hr := congrArg Complex.re hc
    rw [Complex.neg_re, Complex.conj_re] at hr
    have hr0 : (qbarEmb ℂ (familySqrt Qbar fam x)).re = 0 := by linarith
    have hpos' : (0 : ℝ) < fam.h x := by exact_mod_cast hpos
    rw [hr0] at hre
    push_cast at hre
    nlinarith [mul_self_nonneg (qbarEmb ℂ (familySqrt Qbar fam x)).im]
  · rfl

theorem familyChar_conj_zero (y : Fin fam.b → ZMod 2) :
    familyChar Qbar fam y (galToQbar ℝ ℂ Complex.conjAe) =
      familyChar Qbar fam 0 (galToQbar ℝ ℂ Complex.conjAe) := by
  rw [familyChar_conj, familyChar_conj]
  exact if_congr (fam.sign y) rfl rfl

theorem conjE7_eq (S : Finset ℕ) : E7.conjE7 S = resKS S (galToQbar ℝ ℂ Complex.conjAe) := rfl

variable {S : Finset ℕ} (hfac : ∀ x, (resKS S).ker ≤ (familyChar Qbar fam x).ker)

/-- `χ_x` on `G_S`, the factorization of `familyChar Qbar fam x` through `res : G_ℚ → G_S`. -/
def ellChi (x : Fin fam.b → ZMod 2) : GS S →* ℤˣ :=
  (QuotientGroup.lift (resKS S).ker (familyChar Qbar fam x) (hfac x)).comp
    (QuotientGroup.quotientKerEquivOfSurjective (resKS S) (surjective_resKS S)).symm.toMonoidHom

theorem ellChi_resKS (x : Fin fam.b → ZMod 2) (σ : Gal(Qbar/ℚ)) :
    ellChi fam hfac x (resKS S σ) = familyChar Qbar fam x σ := by
  have h : (QuotientGroup.quotientKerEquivOfSurjective (resKS S) (surjective_resKS S)).symm
      (resKS S σ) = (σ : Gal(Qbar/ℚ) ⧸ (resKS S).ker) := (MulEquiv.symm_apply_eq _).2 rfl
  change QuotientGroup.lift (resKS S).ker (familyChar Qbar fam x) (hfac x)
    ((QuotientGroup.quotientKerEquivOfSurjective (resKS S) (surjective_resKS S)).symm
      (resKS S σ)) = _
  rw [h]
  rfl

theorem ellChi_continuous (x : Fin fam.b → ZMod 2) : Continuous (ellChi fam hfac x) := by
  have := GS_t2Space S
  have hq : Topology.IsQuotientMap (resKS S) :=
    (continuous_resKS S).isClosedMap.isQuotientMap (continuous_resKS S) (surjective_resKS S)
  rw [hq.continuous_iff]
  have hc : ⇑(ellChi fam hfac x) ∘ ⇑(resKS S) = ⇑(familyChar Qbar fam x) :=
    funext fun σ => ellChi_resKS fam hfac x σ
  rw [hc]
  exact MonoidHom.continuous_of_isOpen_ker _ (isOpen_ker_familyChar Qbar fam x)

/-- **`χ₀`**, the family's base character on `G_S`. -/
def ellChi0 : GS S →* ℤˣ := ellChi fam hfac 0

theorem ellChi0_resKS (σ : Gal(Qbar/ℚ)) : ellChi0 fam hfac (resKS S σ) = familyChar Qbar fam 0 σ :=
  ellChi_resKS fam hfac 0 σ

theorem ellChi0_comp_resKS : (ellChi0 fam hfac).comp (resKS S) = familyChar Qbar fam 0 :=
  MonoidHom.ext (ellChi0_resKS fam hfac)

theorem ellChi0_continuous : Continuous (ellChi0 fam hfac) := ellChi_continuous fam hfac 0

theorem ellChi0_conj : ellChi0 fam hfac (E7.conjE7 S) = if 0 < fam.h 0 then 1 else -1 := by
  rw [conjE7_eq, ellChi0_resKS, familyChar_conj]

/-- `ε_x = χ_x χ₀`. -/
def ellEps (x : Fin fam.b → ZMod 2) : GS S →* ℤˣ := ellChi fam hfac x * ellChi0 fam hfac

theorem ellEps_resKS (x : Fin fam.b → ZMod 2) (σ : Gal(Qbar/ℚ)) :
    ellEps fam hfac x (resKS S σ) = familyChar Qbar fam x σ * familyChar Qbar fam 0 σ := by
  rw [ellEps, MonoidHom.mul_apply, ellChi_resKS, ellChi0_resKS]

theorem ellEps_add (x y : Fin fam.b → ZMod 2) (σ : GS S) :
    ellEps fam hfac (x + y) σ = ellEps fam hfac x σ * ellEps fam hfac y σ := by
  obtain ⟨g, rfl⟩ := surjective_resKS S σ
  rw [ellEps_resKS, ellEps_resKS, ellEps_resKS, familyChar_mul_zero, mul_mul_mul_comm,
    Int.units_mul_self, mul_one]

theorem ellEps_continuous (x : Fin fam.b → ZMod 2) : Continuous (ellEps fam hfac x) :=
  (ellChi_continuous fam hfac x).mul (ellChi0_continuous fam hfac)

/-- `ℤˣ ≅ ℤ/2`, written multiplicatively. -/
def unitSign : ℤˣ →* Multiplicative (ZMod 2) where
  toFun u := if u = 1 then 1 else Multiplicative.ofAdd 1
  map_one' := by simp
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      decide

theorem neg_one_pow_unitSign (u : ℤˣ) : (-1 : ℤˣ) ^ (Multiplicative.toAdd (unitSign u)).val = u := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide

/-- **`ψ : G_S → (ℤ/2)^b`**, `ψ(σ)_i = [ε_{e_i}(σ) = -1]`. -/
def ellPsi : GS S →* Multiplicative (Fin fam.b → ZMod 2) where
  toFun σ := Multiplicative.ofAdd fun i =>
    Multiplicative.toAdd (unitSign (ellEps fam hfac (Pi.single i 1) σ))
  map_one' := by
    simp only [map_one, toAdd_one]
    rfl
  map_mul' σ τ := by
    simp only [map_mul, toAdd_mul]
    rfl

theorem ellPsi_eq_one_of (σ : GS S) (h : ∀ i, ellEps fam hfac (Pi.single i 1) σ = 1) :
    ellPsi fam hfac σ = 1 := by
  show Multiplicative.ofAdd (fun i =>
    Multiplicative.toAdd (unitSign (ellEps fam hfac (Pi.single i 1) σ))) = 1
  simp only [h, map_one, toAdd_one]
  rfl

theorem ellPsi_continuous : Continuous (ellPsi fam hfac) := by
  refine MonoidHom.continuous_of_isOpen_ker _
    (Subgroup.isOpen_mono (H₁ := ⨅ i : Fin fam.b, (ellEps fam hfac (Pi.single i 1)).ker) ?_ ?_)
  · intro σ hσ
    rw [Subgroup.mem_iInf] at hσ
    exact ellPsi_eq_one_of fam hfac σ fun i => MonoidHom.mem_ker.1 (hσ i)
  · rw [Subgroup.coe_iInf]
    refine isOpen_iInter_of_finite fun i => ?_
    rw [MonoidHom.coe_ker]
    exact (ellEps_continuous fam hfac _).isOpen_preimage _ (isOpen_discrete _)

theorem ellPsi_conj : ellPsi fam hfac (E7.conjE7 S) = 1 :=
  ellPsi_eq_one_of fam hfac _ fun y => by
    rw [conjE7_eq, ellEps_resKS, familyChar_conj_zero fam, Int.units_mul_self]

theorem ellEps_eq_sign (x : Fin fam.b → ZMod 2) (τ : GS S) :
    ellEps fam hfac x τ = (-1) ^ (x ⬝ᵥ Multiplicative.toAdd (ellPsi fam hfac τ)).val := by
  let v : Fin fam.b → ZMod 2 := Multiplicative.toAdd (ellPsi fam hfac τ)
  let g : (Fin fam.b → ZMod 2) →+ Additive ℤˣ :=
    { toFun := fun y => Additive.ofMul (ellEps fam hfac y τ)
      map_zero' := by
        show Additive.ofMul (ellChi fam hfac 0 τ * ellChi0 fam hfac τ) = 0
        rw [ellChi0, Int.units_mul_self]
        rfl
      map_add' := fun y z => by
        show Additive.ofMul _ = Additive.ofMul _ + Additive.ofMul _
        rw [ellEps_add]
        rfl }
  let f : (Fin fam.b → ZMod 2) →+ Additive ℤˣ :=
    { toFun := fun y => Additive.ofMul ((-1) ^ (y ⬝ᵥ v).val)
      map_zero' := by simp
      map_add' := fun y z => by
        show Additive.ofMul _ = Additive.ofMul _ + Additive.ofMul _
        rw [add_dotProduct, ZMod.val_add, ← Int.units_pow_eq_pow_mod_two, pow_add]
        rfl }
  have hgf : g = f := AddMonoidHom.functions_ext _ g f fun i a => by
    rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) a with rfl | rfl
    · rw [Pi.single_zero, map_zero, map_zero]
    · show Additive.ofMul (ellEps fam hfac (Pi.single i 1) τ) =
        Additive.ofMul ((-1) ^ (Pi.single i 1 ⬝ᵥ v).val)
      rw [single_dotProduct, one_mul]
      exact congrArg Additive.ofMul (neg_one_pow_unitSign _).symm
  exact congrArg Additive.toMul (DFunLike.congr_fun hgf x)

/-- **`χ_x = χ₀ · (-1)^{x ⬝ᵥ ψ}`** on `Gal(ℚ̄/ℚ)`. -/
theorem familyChar_eq (x : Fin fam.b → ZMod 2) (σ : Gal(Qbar/ℚ)) :
    familyChar Qbar fam x σ = ellChi0 fam hfac (resKS S σ) *
      (-1) ^ (x ⬝ᵥ Multiplicative.toAdd (ellPsi fam hfac (resKS S σ))).val := by
  rw [← ellEps_eq_sign, ellEps_resKS, ellChi0_resKS, mul_left_comm, Int.units_mul_self, mul_one]

end Family

end ZInQ.Manuscript.RC.Even.AppE
