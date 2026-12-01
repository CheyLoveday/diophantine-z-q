import ZInQKernel.Contrib.OneProof.K16KatoZeta
import ZInQKernel.Contrib.OneProof.RC.Even.EllMilneLiterature

/-! # `κ_D` at an arithmetic Frobenius

`katoCycD_of_frob`: if `σ` is an arithmetic Frobenius at a prime `p ∤ D` (`IsGalArithFrobAt`), then
`κ_D(σ) = p mod D`. Proof: `σ ζ = ζ^k` and `σ ζ ≡ ζ^p (mod 𝔓)`; if `ζ^k ≠ ζ^p`, `ω = ζ^{k−p} ≠ 1`
gives `0 = Σ_{j<D} ωʲ ≡ D (mod 𝔓)`, so `1 = gcd(D, p) ∈ 𝔓`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Manuscript.RC.Even

/-- `ℓ mod D` as a unit, for `ℓ` prime to `D`. -/
theorem katoUnitMod_coe {D ℓ : ℕ} (h : Nat.Coprime ℓ D) :
    ((katoUnitMod D ℓ : (ZMod D)ˣ) : ZMod D) = ℓ := by
  unfold katoUnitMod
  split_ifs
  exact ZMod.coe_unitOfCoprime ℓ h

/-- A `D`-th root of unity is integral over `ℤ`. -/
theorem katoZetaRoot_integral (D : ℕ) [NeZero D] : IsIntegral ℤ (katoZetaRoot D) :=
  (katoZetaRoot_spec D).isIntegral (Nat.pos_of_ne_zero (NeZero.ne D))

/-- **`κ_D(σ) = p` at an arithmetic Frobenius `σ` at a prime `p ∤ D`.** -/
theorem katoCycD_of_frob (D : ℕ) [NeZero D] (p : ℕ) (hpD : Nat.Coprime p D)
    (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) (hσ : IsGalArithFrobAt katoGTOmega σ p) :
    ((katoCycD D σ : (ZMod D)ˣ) : ZMod D) = p := by
  obtain ⟨𝔓, h𝔓, hp𝔓, hfrob⟩ := hσ
  set ζ : integralClosure ℤ katoGTOmega := ⟨katoZetaRoot D, katoZetaRoot_integral D⟩ with hζdef
  have hζD : ζ ^ D = 1 := Subtype.ext (by simpa using (katoZetaRoot_spec D).pow_eq_one)
  obtain ⟨y, hy, hy𝔓⟩ := hfrob ζ
  set k := ((katoCycD D σ : (ZMod D)ˣ) : ZMod D).val with hk
  have hσζ : σ (katoZetaRoot D) = katoZetaRoot D ^ k :=
    katoCycD_spec D σ (katoZetaRoot_spec D).pow_eq_one
  have hyk : y = ζ ^ k := Subtype.ext (by simpa [hζdef] using hy.trans hσζ)
  rw [hyk] at hy𝔓
  -- `ζ^k = ζ^p` in `Qbar`.
  have hpow : katoZetaRoot D ^ k = katoZetaRoot D ^ p := by
    by_contra hne
    -- ω = ζ^{k + (D - 1) p}: ω ≠ 1, ω^D = 1
    set ω : integralClosure ℤ katoGTOmega := ζ ^ (k + (D - 1) * p) with hω
    have hζpD : ζ ^ (p * D) = 1 := by rw [pow_mul', hζD, one_pow]
    have hωD : ω ^ D = 1 := by rw [hω, ← pow_mul, mul_comm, pow_mul, hζD, one_pow]
    have hDpos : 1 ≤ D := Nat.pos_of_ne_zero (NeZero.ne D)
    have hωζ : ω * ζ ^ p = ζ ^ k := by
      rw [hω, ← pow_add]
      have : k + (D - 1) * p + p = k + p * D := by
        obtain ⟨d, rfl⟩ : ∃ d, D = d + 1 := ⟨D - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        ring
      rw [this, pow_add, hζpD, mul_one]
    have hω1 : ω ≠ 1 := by
      intro h1
      apply hne
      have := congrArg Subtype.val hωζ
      rw [h1, one_mul] at this
      simpa using this.symm
    have hsum : ∑ j ∈ Finset.range D, ω ^ j = 0 := by
      have hm := mul_neg_geom_sum ω D
      rw [hωD, sub_self] at hm
      rcases mul_eq_zero.mp hm with h | h
      · exact absurd (sub_eq_zero.mp h).symm hω1
      · exact h
    -- modulo 𝔓, ω ≡ 1
    have hωmod : ω - 1 ∈ 𝔓 := by
      have h2 : ζ ^ p * (ω - 1) ∈ 𝔓 := by
        have : ζ ^ p * (ω - 1) = ζ ^ k - ζ ^ p := by rw [mul_sub, mul_one, mul_comm, hωζ]
        rw [this]
        exact hy𝔓
      rcases h𝔓.mem_or_mem h2 with h | h
      · have hu : ζ ^ p * ζ ^ (p * (D - 1)) = 1 := by
          rw [← pow_add]
          have : p + p * (D - 1) = p * D := by
            obtain ⟨d, rfl⟩ : ∃ d, D = d + 1 := ⟨D - 1, by omega⟩
            simp only [Nat.add_sub_cancel]
            ring
          rw [this, hζpD]
        have h1 : (1 : integralClosure ℤ katoGTOmega) ∈ 𝔓 := by
          rw [← hu, mul_comm]
          exact 𝔓.mul_mem_left (ζ ^ (p * (D - 1))) h
        exact absurd ((Ideal.eq_top_iff_one _).mpr h1) h𝔓.ne_top
      · exact h
    have hDmem : ((D : ℤ) : integralClosure ℤ katoGTOmega) ∈ 𝔓 := by
      have hterm : ∀ j ∈ Finset.range D, ω ^ j - 1 ∈ 𝔓 := fun j _ => by
        obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow ω 1 j
        rw [one_pow] at hc
        rw [hc, mul_comm]
        exact 𝔓.mul_mem_left c hωmod
      have hs := 𝔓.sum_mem hterm
      have heq : ∑ j ∈ Finset.range D, (ω ^ j - 1) = -((D : ℤ) : integralClosure ℤ katoGTOmega) := by
        rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_range, zero_sub,
          nsmul_eq_mul, mul_one, Int.cast_natCast]
      have hs' : -((D : ℤ) : integralClosure ℤ katoGTOmega) ∈ 𝔓 := by
        rw [← heq]
        exact hs
      have := 𝔓.neg_mem hs'
      have h2 : ((D : ℤ) : integralClosure ℤ katoGTOmega) =
          -(-((D : ℤ) : integralClosure ℤ katoGTOmega)) := (neg_neg _).symm
      rw [h2]
      exact this
    obtain ⟨a, b, hab⟩ : ∃ a b : ℤ, a * p + b * D = 1 := by
      refine ⟨Nat.gcdA p D, Nat.gcdB p D, ?_⟩
      have := Nat.gcd_eq_gcd_ab p D
      rw [hpD] at this
      push_cast at this
      linarith
    have h1 : (1 : integralClosure ℤ katoGTOmega) ∈ 𝔓 := by
      have : ((a * p + b * D : ℤ) : integralClosure ℤ katoGTOmega) ∈ 𝔓 := by
        push_cast
        exact 𝔓.add_mem (𝔓.mul_mem_left _ (by exact_mod_cast hp𝔓))
          (𝔓.mul_mem_left _ (by exact_mod_cast hDmem))
      rwa [hab, Int.cast_one] at this
    exact h𝔓.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  -- conclude `k ≡ p (mod D)`
  have hDpos : 0 < D := Nat.pos_of_ne_zero (NeZero.ne D)
  have hpow' : katoZetaRoot D ^ k = katoZetaRoot D ^ (p % D) := by
    rw [hpow]
    conv_lhs => rw [← Nat.mod_add_div p D]
    rw [pow_add, pow_mul, (katoZetaRoot_spec D).pow_eq_one, one_pow, mul_one]
  have hinj := (katoZetaRoot_spec D).pow_inj (ZMod.val_lt _) (Nat.mod_lt _ hDpos) hpow'
  rw [← ZMod.natCast_zmod_val ((katoCycD D σ : (ZMod D)ˣ) : ZMod D), hinj, ZMod.natCast_mod]

end ZInQ.Manuscript.RC.KatoSupport
