import ZInQKernel.Contrib.OneProof.RC.Even.CycFrobenius
import ZInQKernel.Contrib.OneProof.IwasawaLimitCycFrob
import ZInQKernel.Contrib.OneProof.K16TameRelation

/-!
# K16 lane L4, edition 3: the Frobenius acts on `P_n = ℤ/2ⁿ[Γ_n](κ⁻¹)` by `[σ_{q,n}]⁻¹`

Manuscript (Deicyde/diophantine-z-q, commit fd94625), tex 6838–6843: `Λ = ℤ₂[[Γ]]`, `Γ` the real
cyclotomic Galois group, `κ : G_ℚ → Γ ⊂ Λ^×` the quotient map; "We use arithmetic Frobenius
throughout. The action on the cyclotomic group-ring coefficient is the inverse deck action."
So `g ∈ G_ℚ` acts on the coefficient `P_n = ℤ/2ⁿ[Γ_n]` by multiplication by `[κ(g)]⁻¹`, and the
local cone is `1 - Fr ⊗ σ_q⁻¹` (lane L3's `cycCone`).

`Γ_n ≅ (ℤ/2ⁿ⁺²)^× / {±1} ≅ ⟨5⟩ ≅ ℤ/2ⁿ`: an element `e ∈ Γ_n` (written `Multiplicative (ZMod 2ⁿ)`)
is the image of a cyclotomic character value `u ∈ ℤ/2ⁿ⁺²` when `5^e = ±u` (`IsCycProj`); this
determines `e` (`isCycProj_unique`). The integration lane's `cycFrob q hq n` (file
`CycFrobenius`, imported unchanged) satisfies `5^{cycFrob} = cycSign q · q`, so it is the
image of `q` (`cycFrob_isCycProj`); the sign `cycSign q` disappears in `Γ_n`.

* `autToPow_eq_of_pow`: an automorphism with `σ ζ = ζ^q` on a primitive `N`-th root of unity
  has Mathlib cyclotomic character `IsPrimitiveRoot.autToPow σ = q`.
* `proj_eq_cycFrob`: hence its image in `Γ_n` is `cycFrob q hq n`.
* `frobLift_proj_eq_cycFrob`: for the Frobenius lift `Φ` of `K16TameRelation` (`hres`), which
  acts on `μ_{2^∞}` by `ζ ↦ ζ^q` (`frobLift_zeta`), the image in `Γ_n` is `cycFrob q hq n`.
* `frob_acts_on_Pn`: if the Galois action on `P_n` is the inverse deck action through `γ`
  (`IsInverseDeckAction`: `g • x = [γ g]⁻¹ x`, with `γ g` the image of the cyclotomic character,
  a named hypothesis: this `G`-structure belongs to the coefficient module of the integration
  lane), then the Frobenius acts on `P_n` by multiplication by `[cycFrob q hq n]⁻¹`, which is the
  level-`n` image of `σ_q⁻¹ = (cycFrobUnit q hq)⁻¹` (`proj_cycFrobUnit_inv`), the scalar of the
  level cone `cycConeN b Fr (cycFrobUnit q hq) n` of lane L3 (`frob_acts_on_Pn_cycFrobUnit`).
-/

universe u v w

noncomputable section

namespace ZInQ.Contrib.K16LocalCone

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.TwoAdicInertia

/-- `e ∈ Γ_n` is the image of `u ∈ ℤ/2ⁿ⁺²` under `(ℤ/2ⁿ⁺²)^× → (ℤ/2ⁿ⁺²)^×/{±1} ≅ ⟨5⟩ ≅ Γ_n`. -/
def IsCycProj (n : ℕ) (u : ZMod (2 ^ (n + 2))) (e : CycGroup n) : Prop :=
  ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
    (5 : ZMod (2 ^ (n + 2))) ^ (Multiplicative.toAdd e).val = (ε : ZMod (2 ^ (n + 2))) * u

theorem cycSign_cases (q : ℤ) : cycSign q = 1 ∨ cycSign q = -1 := by
  unfold cycSign
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- `cycFrob q hq n` is the image of `q` in `Γ_n`. -/
theorem cycFrob_isCycProj (q : ℤ) (hq : Odd q) (n : ℕ) :
    IsCycProj n (q : ZMod (2 ^ (n + 2))) (cycFrob q hq n) :=
  ⟨cycSign q, cycSign_cases q, by rw [cycFrob_spec]; push_cast; ring⟩

theorem five_isUnit (n : ℕ) : IsUnit (5 : ZMod (2 ^ (n + 2))) := by
  have hc : Nat.Coprime 5 (2 ^ (n + 2)) := Nat.Coprime.pow_right _ (by norm_num)
  have h := (ZMod.unitOfCoprime 5 hc).isUnit
  rwa [ZMod.coe_unitOfCoprime, Nat.cast_ofNat] at h

theorem five_pow_eq_five_pow {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (h : (5 : ZMod (2 ^ (n + 2))) ^ a = 5 ^ b) : a = b := by
  have key : ∀ {a b : ℕ}, b < 2 ^ n → a ≤ b → (5 : ZMod (2 ^ (n + 2))) ^ a = 5 ^ b → a = b := by
    intro a b hb hab h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    have h1 : (5 : ZMod (2 ^ (n + 2))) ^ d = 1 := by
      have hu : IsUnit ((5 : ZMod (2 ^ (n + 2))) ^ a) := (five_isUnit n).pow a
      have h' : (5 : ZMod (2 ^ (n + 2))) ^ a * 5 ^ d = 5 ^ a * 1 := by
        rw [← pow_add, mul_one]
        exact h.symm
      exact hu.mul_left_cancel h'
    have h2 : ((5 ^ d - 1 : ℤ) : ZMod (2 ^ (n + 2))) = 0 := by
      push_cast
      rw [h1, sub_self]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
    have h3 := two_pow_dvd_of_five_pow (n := n) (c := d) (by exact_mod_cast h2)
    have hd : d < 2 ^ n := by omega
    have : d = 0 := Nat.eq_zero_of_dvd_of_lt h3 hd
    omega
  rcases le_total a b with hab | hab
  · exact key hb hab h
  · exact (key ha hab h.symm).symm

theorem one_ne_neg_one_zmod4 : (1 : ZMod 4) ≠ -1 := by decide

/-- The image in `Γ_n` is unique. -/
theorem isCycProj_unique {n : ℕ} {u : ZMod (2 ^ (n + 2))} {e e' : CycGroup n}
    (he : IsCycProj n u e) (he' : IsCycProj n u e') : e = e' := by
  obtain ⟨ε, hε, h⟩ := he
  obtain ⟨ε', hε', h'⟩ := he'
  have hsq : ∀ {x : ℤ}, (x = 1 ∨ x = -1) → (x : ZMod (2 ^ (n + 2))) * x = 1 := by
    rintro x (rfl | rfl) <;> push_cast <;> ring
  -- `ε' 5^a = ε 5^b`
  have hcross : (ε' : ZMod (2 ^ (n + 2))) * 5 ^ (Multiplicative.toAdd e).val =
      (ε : ZMod (2 ^ (n + 2))) * 5 ^ (Multiplicative.toAdd e').val := by
    rw [h, h']
    ring
  have hεε : ε = ε' := by
    by_contra hne
    have hneg : ε' = -ε := by
      rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> simp_all
    rw [hneg] at hcross
    have h4 : (4 : ℕ) ∣ 2 ^ (n + 2) := ⟨2 ^ n, by ring⟩
    have hc := congrArg (ZMod.castHom h4 (ZMod 4)) hcross
    simp only [map_mul, map_pow, map_intCast, map_ofNat] at hc
    have h5 : (5 : ZMod 4) = 1 := by decide
    rw [h5, one_pow, one_pow, mul_one, mul_one, Int.cast_neg] at hc
    rcases hε with rfl | rfl
    · exact one_ne_neg_one_zmod4 (by simpa using hc.symm)
    · exact one_ne_neg_one_zmod4 (by simpa using hc)
  subst hεε
  have hpow : (5 : ZMod (2 ^ (n + 2))) ^ (Multiplicative.toAdd e).val =
      5 ^ (Multiplicative.toAdd e').val := by
    have hu := hsq hε
    calc (5 : ZMod (2 ^ (n + 2))) ^ (Multiplicative.toAdd e).val
        = ((ε : ZMod (2 ^ (n + 2))) * ε) * 5 ^ (Multiplicative.toAdd e).val := by rw [hu, one_mul]
      _ = (ε : ZMod (2 ^ (n + 2))) * (ε * 5 ^ (Multiplicative.toAdd e').val) := by
        rw [mul_assoc, hcross]
      _ = 5 ^ (Multiplicative.toAdd e').val := by rw [← mul_assoc, hu, one_mul]
  have hval := five_pow_eq_five_pow (ZMod.val_lt _) (ZMod.val_lt _) hpow
  apply Multiplicative.toAdd.injective
  exact ZMod.val_injective _ hval

/-- Mathlib's cyclotomic character of an automorphism acting on `μ_N` by `ζ ↦ ζ^q`. -/
theorem autToPow_eq_of_pow {Ω : Type u} [Field Ω] {R : Type v} [CommRing R] [Algebra R Ω]
    {ζ : Ω} {N : ℕ} [NeZero N] (hζ : IsPrimitiveRoot ζ N) (σ : Ω ≃ₐ[R] Ω) (q : ℕ)
    (hσ : σ ζ = ζ ^ q) : (hζ.autToPow R σ : ZMod N) = q := by
  have h := hζ.autToPow_spec R σ
  rw [hσ, ← Nat.mod_add_div q N, pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one] at h
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hv := hζ.pow_inj (ZMod.val_lt _) (Nat.mod_lt q hN) h
  rw [← ZMod.natCast_zmod_val (hζ.autToPow R σ : ZMod N), hv, ZMod.natCast_mod]

/-- **The image of the Frobenius in `Γ_n` is `cycFrob`**: if `σ ζ = ζ^q` on a primitive
`2ⁿ⁺²`-th root of unity and `e ∈ Γ_n` is the image of the cyclotomic character of `σ`, then
`e = cycFrob q hq n`. -/
theorem proj_eq_cycFrob {Ω : Type u} [Field Ω] {R : Type v} [CommRing R] [Algebra R Ω]
    {ζ : Ω} {n : ℕ} (hζ : IsPrimitiveRoot ζ (2 ^ (n + 2))) (σ : Ω ≃ₐ[R] Ω) (q : ℕ)
    (hq : Odd (q : ℤ)) (hσ : σ ζ = ζ ^ q) (e : CycGroup n)
    (he : IsCycProj n (hζ.autToPow R σ : ZMod (2 ^ (n + 2))) e) : e = cycFrob q hq n := by
  rw [autToPow_eq_of_pow hζ σ q hσ] at he
  have h := cycFrob_isCycProj (q : ℤ) hq n
  rw [Int.cast_natCast] at h
  exact isCycProj_unique he h

/-- The Galois action on the coefficient `P_n = ℤ/2ⁿ[Γ_n]` is the inverse deck action through
`γ : G → Γ_n`: `g • x = [γ g]⁻¹ x` (tex 6842–6843). This `G`-structure is an input from the
coefficient module. -/
def IsInverseDeckAction {G : Type w} (n : ℕ) (act : G → cycLevel n → cycLevel n)
    (γ : G → CycGroup n) : Prop :=
  ∀ g x, act g x = MonoidAlgebra.single (γ g)⁻¹ 1 * x

/-- **The Frobenius acts on `P_n` by `[cycFrob q hq n]⁻¹`.** -/
theorem frob_acts_on_Pn {Ω : Type u} [Field Ω] {R : Type v} [CommRing R] [Algebra R Ω]
    {ζ : Ω} {n : ℕ} (hζ : IsPrimitiveRoot ζ (2 ^ (n + 2)))
    (act : (Ω ≃ₐ[R] Ω) → cycLevel n → cycLevel n) (γ : (Ω ≃ₐ[R] Ω) → CycGroup n)
    (hact : IsInverseDeckAction n act γ)
    (hγ : ∀ g, IsCycProj n (hζ.autToPow R g : ZMod (2 ^ (n + 2))) (γ g))
    (Φ : Ω ≃ₐ[R] Ω) (q : ℕ) (hq : Odd (q : ℤ)) (hΦ : Φ ζ = ζ ^ q) (x : cycLevel n) :
    act Φ x = MonoidAlgebra.single (cycFrob q hq n)⁻¹ 1 * x := by
  rw [hact, proj_eq_cycFrob hζ Φ q hq hΦ (γ Φ) (hγ Φ)]

section FrobLift

attribute [local instance] IsSepClosure.sep_closed

variable {K₀ : Type u} {K : Type v} {Ω : Type w} [Field K₀] [Field K] [Field Ω]
  [Algebra K₀ Ω] [Algebra K Ω] [IsSepClosure K Ω] {O : ValuationSubring Ω} {ϖ : K}

/-- **For the Frobenius lift of `K16TameRelation`** (acting on the residue field as `x ↦ x^q`),
the image in `Γ_n` of its cyclotomic character on `μ_{2ⁿ⁺²}` is `cycFrob q n`, and it acts on
`P_n` (inverse deck action) by `[cycFrob q n]⁻¹`. -/
theorem frobLift_proj_eq_cycFrob (h : InertiaValuationData K Ω O ϖ) (Φ : Ω ≃ₐ[K₀] Ω) (q : ℕ)
    (hres : ∀ y ∈ O, O.valuation (Φ y - y ^ q) < 1) (n : ℕ) (e : CycGroup n)
    (he : IsCycProj n ((Frobenius.isPrimitiveRoot_zeta h.two_ne_zero (n + 2)).autToPow K₀ Φ :
      ZMod (2 ^ (n + 2))) e) :
    e = cycFrob q (by exact_mod_cast frobLift_q_odd h Φ q hres) n :=
  proj_eq_cycFrob _ Φ q _ (frobLift_zeta h Φ q hres (n + 2)) e he

theorem frobLift_acts_on_Pn (h : InertiaValuationData K Ω O ϖ) (Φ : Ω ≃ₐ[K₀] Ω) (q : ℕ)
    (hres : ∀ y ∈ O, O.valuation (Φ y - y ^ q) < 1) (n : ℕ)
    (act : (Ω ≃ₐ[K₀] Ω) → cycLevel n → cycLevel n) (γ : (Ω ≃ₐ[K₀] Ω) → CycGroup n)
    (hact : IsInverseDeckAction n act γ)
    (hγ : ∀ g, IsCycProj n ((Frobenius.isPrimitiveRoot_zeta h.two_ne_zero (n + 2)).autToPow K₀ g :
      ZMod (2 ^ (n + 2))) (γ g)) (x : cycLevel n) :
    act Φ x = MonoidAlgebra.single
      (cycFrob q (by exact_mod_cast frobLift_q_odd h Φ q hres) n)⁻¹ 1 * x :=
  frob_acts_on_Pn _ act γ hact hγ Φ q _ (frobLift_zeta h Φ q hres (n + 2)) x

end FrobLift

/-- The level-`n` image of `σ_q⁻¹ = (cycFrobUnit q hq)⁻¹` is `[cycFrob q hq n]⁻¹`. -/
theorem proj_cycFrobUnit_inv (q : ℤ) (hq : Odd q) (n : ℕ) :
    seqRingLimProj cycTransition n (((cycFrobUnit q hq)⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) =
      MonoidAlgebra.single (cycFrob q hq n)⁻¹ 1 := rfl

/-- **The Frobenius acts on `P_n` by the level image of `σ_q⁻¹`**, the scalar of lane L3's level
cone `cycConeN b Fr (cycFrobUnit q hq) n`. -/
theorem frob_acts_on_Pn_cycFrobUnit {Ω : Type u} [Field Ω] {R : Type v} [CommRing R]
    [Algebra R Ω] {ζ : Ω} {n : ℕ} (hζ : IsPrimitiveRoot ζ (2 ^ (n + 2)))
    (act : (Ω ≃ₐ[R] Ω) → cycLevel n → cycLevel n) (γ : (Ω ≃ₐ[R] Ω) → CycGroup n)
    (hact : IsInverseDeckAction n act γ)
    (hγ : ∀ g, IsCycProj n (hζ.autToPow R g : ZMod (2 ^ (n + 2))) (γ g))
    (Φ : Ω ≃ₐ[R] Ω) (q : ℕ) (hq : Odd (q : ℤ)) (hΦ : Φ ζ = ζ ^ q) (x : cycLevel n) :
    act Φ x = seqRingLimProj cycTransition n
      (((cycFrobUnit (q : ℤ) hq)⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) * x := by
  rw [proj_cycFrobUnit_inv]
  exact frob_acts_on_Pn hζ act γ hact hγ Φ q hq hΦ x

end ZInQ.Contrib.K16LocalCone
