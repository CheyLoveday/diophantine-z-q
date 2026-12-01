import ZInQKernel.Contrib.OneProof.Ms7Mx.E9.Split.LocalRows
import ZInQKernel.Contrib.TauCeti.NumberTheory.LocalField.Teichmuller

/-!
# The maximal abelian pro-`2` quotient of a local Galois group, and `Hom_cont(G_{K_w}, M)`

Manuscript `diophantine_zq.tex`, the split local model at the new place (tex 4857–4863).

* `muTwo K w` (definition): the `2`-power roots of unity of `K_w`;
* **`LocalAbTwoQuotient`** (definition; a row in print form): Neukirch–Schmidt–Wingberg,
  *Cohomology of number fields*, 7.5.9 (p. 415) at `ℓ = 2`: for a finite place `w ∤ 2` of a
  number field `K`, with `2^s = #μ(K_w)(2)`, the maximal abelian pro-`2` quotient of `G_{K_w}` is
  `ℤ/2^s ⊕ ℤ₂` as a topological group: there is a continuous surjection
  `π : G_{K_w} → ℤ/2^s × ℤ₂` through which every continuous homomorphism to a finite discrete
  abelian `2`-group (order a power of `2`) factors continuously;
* `card_eq_two_pow_of_smul` (PROVED): a finite abelian group killed by `2^e` has order a power of
  `2` (Mathlib's `IsPGroup.iff_card`, i.e. Cauchy);
* **`localH1HomTrivialQ1_of_ab`** (PROVED): `LocalAbTwoQuotient → LocalH1HomTrivialQ1`, by
  evaluation at lifts of the two generators; the needed `2^s · M = 0` comes from
  `(q − 1) · M = 0` and `μ_{q−1} ⊂ K_w` (Tau Ceti's Teichmüller lift);
* **`localCohomTrivialQ1_of_ab`** (PROVED): `LocalCohomVanishGe3 → LocalAbTwoQuotient →
  LocalH2TrivialQ1 → LocalCohomTrivialQ1`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E9

open NumberField IsDedekindDomain TauCeti ValuativeRel
open ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.Local (odd_natCard_residueField)

/-- **The `2`-power roots of unity of `K_w`** (`μ(K_w)(2)`). Kind: definition. -/
def muTwo (K : Type) [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K)) : Type :=
  {ζ : (w.adicCompletion K)ˣ // ∃ n : ℕ, ζ ^ (2 ^ n) = 1}

/-- **The maximal abelian pro-`2` quotient of a local Galois group** (a row in print form;
Neukirch–Schmidt–Wingberg, *Cohomology of number fields*, 7.5.9, p. 415, at `ℓ = 2`; `w ∤ 2`
means `ℓ` is not the residue characteristic): with `2^s = #μ(K_w)(2)`,
`G_{K_w}(2)^{ab} ≅ ℤ/2^s ⊕ ℤ₂` as topological groups, in the form: a continuous surjection
`π : G_{K_w} → ℤ/2^s × ℤ₂` through which every continuous homomorphism from `G_{K_w}` to a
finite discrete abelian `2`-group (of order `2^n`) factors continuously. Kind: definition (named
input). -/
def LocalAbTwoQuotient : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K)), (2 : 𝓞 K) ∉ w.asIdeal →
    ∃ s : ℕ, 2 ^ s = Nat.card (muTwo K w) ∧
      ∃ π : Gloc K w →* Multiplicative (ZMod (2 ^ s) × ℤ_[2]), Continuous π ∧
        Function.Surjective π ∧
        ∀ (A : Type) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [Finite A],
          (∃ n : ℕ, Nat.card A = 2 ^ n) →
          ∀ f : Gloc K w →* Multiplicative A, Continuous f →
            ∃ h : Multiplicative (ZMod (2 ^ s) × ℤ_[2]) →* Multiplicative A,
              Continuous h ∧ f = h.comp π

/-! ### Torsion of a trivial module with `q = 1` -/

/-- **A `2`-primary group killed by `2^t u` with `u` odd is killed by `2^t`.** Kind: PROVED. -/
theorem two_pow_smul_of_odd {M : Type} [AddCommGroup M] {t u e : ℕ} (hu : Odd u)
    (h1 : ∀ m : M, (2 ^ t * u) • m = 0) (h2 : ∀ m : M, 2 ^ e • m = 0) (m : M) :
    2 ^ t • m = 0 := by
  have hcop : Nat.Coprime u (2 ^ e) :=
    (Nat.Coprime.pow_left e (Nat.coprime_two_left.mpr hu)).symm
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.mpr hcop
  have hx1 : (u : ℤ) • (2 ^ t • m) = 0 := by
    rw [natCast_zsmul, smul_smul, mul_comm]
    exact h1 m
  have hx2 : ((2 ^ e : ℕ) : ℤ) • (2 ^ t • m) = 0 := by
    rw [natCast_zsmul, smul_comm]
    rw [h2 m, smul_zero]
  calc 2 ^ t • m = (1 : ℤ) • (2 ^ t • m) := (one_smul ℤ _).symm
    _ = (a * u + b * ((2 ^ e : ℕ) : ℤ)) • (2 ^ t • m) := by rw [hab]
    _ = 0 := by rw [add_smul, mul_smul, mul_smul, hx1, hx2, smul_zero, smul_zero, add_zero]

variable {K : Type} [Field K] [NumberField K] {w : HeightOneSpectrum (𝓞 K)}

/-- **`μ(K_w)(2)` has at least `2^t` elements when `2^t ∣ q − 1`** (Tau Ceti's Teichmüller lift of
an element of order `2^t` of `𝓀(K_w)ˣ`). Kind: PROVED. -/
theorem two_pow_le_card_muTwo {t u : ℕ} (hq : Nat.card 𝓀[w.adicCompletion K] - 1 = 2 ^ t * u)
    (hu : u ≠ 0) (hfin : Finite (muTwo K w)) : 2 ^ t ≤ Nat.card (muTwo K w) := by
  classical
  set F := 𝓀[w.adicCompletion K]
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  rw [Nat.card_units, hq] at hg
  have hb : orderOf (g ^ u) = 2 ^ t := by
    rw [orderOf_pow' g hu, hg, Nat.gcd_mul_left_left, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hu)]
  let L := teichmullerLift (w.adicCompletion K)
  have hne : ∀ x : Fˣ, ((L (x : F) : (valuation (w.adicCompletion K)).integer) :
      w.adicCompletion K) ≠ 0 := by
    intro x h0
    have h1 : L (x : F) = 0 := Subtype.ext h0
    have h2 := residue_teichmullerLift (w.adicCompletion K) (x : F)
    rw [h1, map_zero] at h2
    exact x.ne_zero h2.symm
  have hpow : ∀ x : Fˣ, x ^ (2 ^ t) = 1 →
      ((L (x : F) : (valuation (w.adicCompletion K)).integer) : w.adicCompletion K) ^ (2 ^ t) =
        1 := by
    intro x hx
    rw [← SubmonoidClass.coe_pow, ← map_pow, ← Units.val_pow_eq_pow_val, hx, Units.val_one,
      map_one]
    rfl
  have hy : ∀ i : ℕ, ((g ^ u) ^ i) ^ (2 ^ t) = 1 := fun i => by
    rw [← pow_mul, mul_comm, pow_mul, ← hb, pow_orderOf_eq_one, one_pow]
  let ι : Fin (2 ^ t) → muTwo K w := fun i =>
    ⟨Units.mk0 _ (hne ((g ^ u) ^ (i : ℕ))), t, by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
      exact hpow _ (hy i)⟩
  have hinj : Function.Injective ι := by
    intro i j hij
    have h1 : ((ι i).1 : w.adicCompletion K) = (ι j).1 := by rw [hij]
    have h2 : L (((g ^ u) ^ (i : ℕ) : Fˣ) : F) = L (((g ^ u) ^ (j : ℕ) : Fˣ) : F) :=
      Subtype.ext h1
    have h3 := congrArg (IsLocalRing.residue (valuation (w.adicCompletion K)).integer) h2
    rw [residue_teichmullerLift, residue_teichmullerLift] at h3
    have h4 : (g ^ u) ^ (i : ℕ) = (g ^ u) ^ (j : ℕ) := Units.ext h3
    have hi : (i : ℕ) ∈ Set.Iio (orderOf (g ^ u)) := by rw [hb]; exact i.2
    have hj : (j : ℕ) ∈ Set.Iio (orderOf (g ^ u)) := by rw [hb]; exact j.2
    exact Fin.ext (pow_injOn_Iio_orderOf hi hj h4)
  have := Nat.card_le_card_of_injective ι hinj
  rwa [Nat.card_eq_fintype_card, Fintype.card_fin] at this

/-- **A finite abelian group of exponent dividing `2^e` is a `2`-group** (order `2^n`; Cauchy, via
Mathlib's `IsPGroup.iff_card`). Kind: PROVED. -/
theorem card_eq_two_pow_of_smul {M : Type} [AddCommGroup M] [Finite M] {e : ℕ}
    (h : ∀ m : M, 2 ^ e • m = 0) : ∃ n : ℕ, Nat.card M = 2 ^ n := by
  have hp : IsPGroup 2 (Multiplicative M) := fun g => ⟨e, by
    rw [← ofAdd_toAdd g, ← ofAdd_nsmul, h, ofAdd_zero]⟩
  have : Finite (Multiplicative M) := ‹Finite M›
  exact (IsPGroup.iff_card (G := Multiplicative M)).mp hp

/-! ### Homomorphisms out of `ℤ/2^s × ℤ₂` -/

/-- A continuous additive map `ℤ₂ → M` (discrete) vanishing at `1` is zero. Kind: PROVED. -/
theorem padic_hom_eq_zero {M : Type} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    (φ : ℤ_[2] →+ M) (hφ : Continuous φ) (h1 : φ 1 = 0) (y : ℤ_[2]) : φ y = 0 := by
  refine PadicInt.denseRange_intCast.induction_on y ?_ fun n => ?_
  · exact (isClosed_discrete {(0 : M)}).preimage hφ
  · rw [← Int.smul_one_eq_cast, map_zsmul, h1, smul_zero]

/-- An additive map `ℤ/n → M` vanishing at `1` is zero. Kind: PROVED. -/
theorem zmod_hom_eq_zero {M : Type} [AddCommGroup M] {n : ℕ} (φ : ZMod n →+ M) (h1 : φ 1 = 0)
    (x : ZMod n) : φ x = 0 := by
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
  rw [← Int.smul_one_eq_cast, map_zsmul, h1, smul_zero]

/-- The additive map `ℤ/n → M` sending `1` to `a`, for `n • a = 0`. Kind: definition. -/
def zmodLift {M : Type} [AddCommGroup M] (n : ℕ) (a : M) (ha : n • a = 0) : ZMod n →+ M :=
  ZMod.lift n ⟨zmultiplesHom M a, by rw [zmultiplesHom_apply, natCast_zsmul, ha]⟩

theorem zmodLift_one {M : Type} [AddCommGroup M] (n : ℕ) (a : M) (ha : n • a = 0) :
    zmodLift n a ha 1 = a := by
  rw [zmodLift, ← Int.cast_one, ZMod.lift_coe, zmultiplesHom_apply, one_smul]

/-! ### The derivation -/

/-- **`Hom_cont(G_{K_w}, M) ≃ M × M` from the maximal abelian pro-`2` quotient** (NSW 7.5.9):
evaluation at lifts of the two generators. Kind: PROVED. -/
theorem localH1HomTrivialQ1_of_ab (hab : LocalAbTwoQuotient) : LocalH1HomTrivialQ1 := by
  intro K _ _ w h2 R _ M _ _ _ _ _ _ _ _ _ htr hq he
  obtain ⟨s, hs, π, hπc, hπs, hfac⟩ := hab K w h2
  obtain ⟨e, he⟩ := he
  have h2M : ∀ m : M, 2 ^ e • m = 0 := fun m => by
    rw [← Nat.cast_smul_eq_nsmul R, Nat.cast_pow, Nat.cast_ofNat, he, zero_smul]
  -- `q − 1 = 2^t u` and `2^s · M = 0`
  set q := Nat.card 𝓀[w.adicCompletion K] with hqdef
  have hqodd : Odd q := odd_natCard_residueField h2
  have hq0 : q - 1 ≠ 0 := by
    have hpos : 0 < Nat.card (𝓀[w.adicCompletion K])ˣ := Nat.card_pos
    rw [Nat.card_units] at hpos
    omega
  obtain ⟨t, u, hu, htu⟩ := Nat.exists_eq_two_pow_mul_odd hq0
  have hqm : ∀ m : M, (2 ^ t * u) • m = 0 := fun m => by
    have h1 : 1 ≤ q := hqodd.pos
    rw [← htu, ← Nat.cast_smul_eq_nsmul R, Nat.cast_sub h1, Nat.cast_one, sub_smul, one_smul,
      hq m, sub_self]
  have htM : ∀ m : M, 2 ^ t • m = 0 := two_pow_smul_of_odd hu hqm h2M
  have hfin : Finite (muTwo K w) := (Nat.card_pos_iff.mp (by rw [← hs]; positivity)).2
  have hts : t ≤ s := by
    have := two_pow_le_card_muTwo htu (Nat.pos_of_ne_zero (by rintro rfl; simp at hu)).ne' hfin
    rw [← hs] at this
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp this
  have hsM : ∀ m : M, 2 ^ s • m = 0 := fun m => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hts
    rw [pow_add, mul_comm, mul_smul, htM, smul_zero]
  -- the generators
  obtain ⟨g₁, hg₁⟩ := hπs (Multiplicative.ofAdd ((1 : ZMod (2 ^ s)), (0 : ℤ_[2])))
  obtain ⟨g₂, hg₂⟩ := hπs (Multiplicative.ofAdd ((0 : ZMod (2 ^ s)), (1 : ℤ_[2])))
  let Φ : contHom R (Gloc K w) M →ₗ[R] M × M :=
    { toFun := fun f => ((f : Gloc K w → M) g₁, (f : Gloc K w → M) g₂)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨LinearEquiv.ofBijective Φ ⟨?_, ?_⟩⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have hf2 : Continuous (f : Gloc K w → M) ∧
        ∀ a b, (f : Gloc K w → M) (a * b) = (f : Gloc K w → M) a + (f : Gloc K w → M) b := f.2
    have hf1 : (f : Gloc K w → M) 1 = 0 := by
      have := hf2.2 1 1
      rw [mul_one] at this
      simpa using this
    let F : Gloc K w →* Multiplicative M :=
      { toFun := fun g => Multiplicative.ofAdd ((f : Gloc K w → M) g)
        map_one' := by rw [hf1]; rfl
        map_mul' := fun a b => by rw [hf2.2 a b]; rfl }
    obtain ⟨h, hhc, hfh⟩ := hfac M (card_eq_two_pow_of_smul h2M) F (continuous_ofAdd.comp hf2.1)
    let hA : ZMod (2 ^ s) × ℤ_[2] →+ M :=
      { toFun := fun x => Multiplicative.toAdd (h (Multiplicative.ofAdd x))
        map_zero' := by rw [ofAdd_zero, map_one, toAdd_one]
        map_add' := fun x y => by rw [ofAdd_add, map_mul, toAdd_mul] }
    have hAc : Continuous hA := continuous_toAdd.comp (hhc.comp continuous_ofAdd)
    have key : ∀ g, (f : Gloc K w → M) g = hA (Multiplicative.toAdd (π g)) := fun g =>
      congrArg Multiplicative.toAdd (congrArg (fun φ : Gloc K w →* Multiplicative M => φ g) hfh)
    have hv1 : hA (1, 0) = 0 := by
      have := key g₁
      rw [hg₁, toAdd_ofAdd] at this
      rw [← this]
      exact congrArg Prod.fst hf
    have hv2 : hA (0, 1) = 0 := by
      have := key g₂
      rw [hg₂, toAdd_ofAdd] at this
      rw [← this]
      exact congrArg Prod.snd hf
    have hA0 : ∀ x, hA x = 0 := by
      rintro ⟨x, y⟩
      have hsplit : ((x, y) : ZMod (2 ^ s) × ℤ_[2]) = (x, 0) + (0, y) := by simp
      rw [hsplit, map_add]
      have e1 := zmod_hom_eq_zero (hA.comp (AddMonoidHom.inl _ _)) hv1 x
      have e2 := padic_hom_eq_zero (hA.comp (AddMonoidHom.inr _ _))
        (hAc.comp (continuous_const.prodMk continuous_id)) hv2 y
      rw [AddMonoidHom.comp_apply, AddMonoidHom.inl_apply] at e1
      rw [AddMonoidHom.comp_apply, AddMonoidHom.inr_apply] at e2
      rw [e1, e2, add_zero]
    apply Subtype.ext
    funext g
    rw [key, hA0]
    rfl
  · rintro ⟨a, b⟩
    let χ := zmodLift (2 ^ s) a (hsM a)
    let ψ : ℤ_[2] →+ M :=
      (zmodLift (2 ^ e) b (h2M b)).comp (PadicInt.toZModPow e).toAddMonoidHom
    let hA : ZMod (2 ^ s) × ℤ_[2] →+ M :=
      χ.comp (AddMonoidHom.fst _ _) + ψ.comp (AddMonoidHom.snd _ _)
    have hψc : Continuous ψ :=
      (continuous_of_discreteTopology (f := zmodLift (2 ^ e) b (h2M b))).comp
        (PadicInt.continuous_toZModPow e)
    have hAc : Continuous hA := by
      have hp : Continuous fun x : ZMod (2 ^ s) × ℤ_[2] => (χ x.1, ψ x.2) :=
        ((continuous_of_discreteTopology (f := χ)).comp continuous_fst).prodMk
          (hψc.comp continuous_snd)
      exact (continuous_of_discreteTopology (f := fun p : M × M => p.1 + p.2)).comp hp
    let f : Gloc K w → M := fun g => hA (Multiplicative.toAdd (π g))
    have hmem : f ∈ contHom R (Gloc K w) M := by
      refine ⟨hAc.comp (continuous_toAdd.comp hπc), fun x y => ?_⟩
      change hA (Multiplicative.toAdd (π (x * y))) = hA (Multiplicative.toAdd (π x)) +
        hA (Multiplicative.toAdd (π y))
      rw [map_mul, toAdd_mul, map_add]
    refine ⟨⟨f, hmem⟩, ?_⟩
    change (hA (Multiplicative.toAdd (π g₁)), hA (Multiplicative.toAdd (π g₂))) = (a, b)
    rw [hg₁, hg₂]
    change (χ 1 + ψ 0, χ 0 + ψ 1) = (a, b)
    rw [map_zero, map_zero, add_zero, zero_add, zmodLift_one]
    change (a, zmodLift (2 ^ e) b (h2M b) (PadicInt.toZModPow e 1)) = (a, b)
    rw [map_one, zmodLift_one]

/-- **The local cohomology of a trivial module with `q = 1`, from the print-form rows**: degrees
`0`, `1` proved, degree `1` completed by `LocalAbTwoQuotient` (NSW 7.5.9), degree `2` by
`LocalH2TrivialQ1`, degrees `≥ 3` by `LocalCohomVanishGe3` (NSW 7.1.8). Kind: PROVED. -/
theorem localCohomTrivialQ1_of_ab (h3 : LocalCohomVanishGe3) (hab : LocalAbTwoQuotient)
    (h2r : LocalH2TrivialQ1) : LocalCohomTrivialQ1 :=
  localCohomTrivialQ1_of_rows h3 (localH1HomTrivialQ1_of_ab hab) h2r

end ZInQ.Contrib.OneProof.Ms7Mx.E9
