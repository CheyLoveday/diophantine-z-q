import ZInQKernel.Contrib.OneProof.RC.Even.AppEAssembledEllV1
import ZInQKernel.Contrib.OneProof.RC.Even.KatoLSCycFrob
import ZInQKernel.Contrib.OneProof.K16KatoChiFac

/-!
# The canonical factorization datum of a character of `Gal(Ω/ℚ)` (PROVED)

For a character `χ : Gal(Ω/ℚ) →* ℤˣ` with `Ω = katoGTOmega`, a factorization at an odd level `D` is a pair
`(ψ, ψ₂)` with `χ σ = ψ (κ_D σ) * ψ₂ (κ_8 σ)` for all `σ`. This file
* proves the cyclotomic facts used: existence of primitive roots in `Ω`, compatibility `κ_d = κ_n mod d` for `d ∣ n`,
  surjectivity of `κ_n`, and joint surjectivity of `(κ_D, κ_8)` for odd `D`;
* proves uniqueness of the pair `(ψ, ψ₂)` at a given odd level;
* defines the canonical datum `chiFacP χ : Option (KatoChiFac χ)` (the factorization structure `KatoChiFac`): the least
  odd level with a factorization and its unique pair;
* proves that at the constituent's character `χ_x` and at its two companions the canonical level is `|h_x|` and the
  canonical pair is the constituent's `(ψ, ψ₂)`, `(ψ, 1)` and `(ψ, χ₄)` respectively.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.FamilyCharFac

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Even.Assembled
  ZInQ.Contrib.K16CoeffSheaf Polynomial

/-! ## Cyclotomic facts on `Ω` -/

theorem exists_isPrimitiveRoot (n : ℕ) [NeZero n] : ∃ ζ : katoGTOmega, IsPrimitiveRoot ζ n := by
  have hdeg : (cyclotomic n katoGTOmega).degree ≠ 0 := by
    rw [degree_cyclotomic]
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos n)).ne'
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root _ hdeg
  exact ⟨ζ, (isRoot_cyclotomic_iff).mp hζ⟩

/-- Two exponents of a primitive root agree iff they agree modulo the order (on `ZMod` values). -/
theorem units_eq_of_pow_eq {n : ℕ} [NeZero n] {ζ : katoGTOmega} (hζ : IsPrimitiveRoot ζ n) {u v : (ZMod n)ˣ}
    (h : ζ ^ (u : ZMod n).val = ζ ^ (v : ZMod n).val) : u = v := by
  have := hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h
  exact Units.ext (ZMod.val_injective n this)

/-- `κ_d` is `κ_n` reduced modulo `d`, for `d ∣ n` (PROVED). -/
theorem katoCycD_compat {d n : ℕ} [NeZero d] [NeZero n] (hdn : d ∣ n) (σ : Gal(katoGTOmega/ℚ)) :
    katoCycD d σ = ZMod.unitsMap hdn (katoCycD n σ) := by
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot n
  obtain ⟨k, hk⟩ := hdn
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact NeZero.ne n (by simpa using hk)
  have hη : IsPrimitiveRoot (ζ ^ k) d := by
    have h1 := hζ.pow_of_dvd hk0 (by rw [hk]; exact dvd_mul_left k d)
    rwa [hk, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hk0)] at h1
  apply units_eq_of_pow_eq hη
  have hd1 : (ζ ^ k) ^ d = 1 := hη.pow_eq_one
  rw [← katoCycD_spec d σ hd1, map_pow, katoCycD_spec n σ hζ.pow_eq_one, ← pow_mul, mul_comm, pow_mul,
    ZMod.unitsMap_val, ZMod.cast_eq_val, ZMod.val_natCast]
  conv_rhs => rw [show d = orderOf (ζ ^ k) from hη.eq_orderOf, pow_mod_orderOf]

/-- `κ_n` is surjective (PROVED): automorphisms of `ℚ(ζ_n)` realize every unit, and lift to `Ω`. -/
theorem katoCycD_surjective (n : ℕ) [NeZero n] : Function.Surjective (katoCycD n) := by
  intro u
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot n
  set K : IntermediateField ℚ katoGTOmega := IntermediateField.adjoin ℚ {ζ} with hK
  have hcyc : IsCyclotomicExtension {n} ℚ K := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {n} ℚ K
  have hirr := cyclotomic.irreducible_rat (NeZero.pos n)
  set τ : K ≃ₐ[ℚ] K := (IsCyclotomicExtension.autEquivPow K hirr).symm u with hτ
  obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := K) katoGTOmega τ
  refine ⟨σ, ?_⟩
  set μ : K := IsCyclotomicExtension.zeta n ℚ K with hμ
  have hμp : IsPrimitiveRoot μ n := IsCyclotomicExtension.zeta_spec n ℚ K
  have hμΩ : IsPrimitiveRoot (μ : katoGTOmega) n := hμp.map_of_injective (algebraMap K katoGTOmega).injective
  have hτμ : τ μ = μ ^ (u : ZMod n).val := by
    have h1 := hμp.autToPow_spec ℚ τ
    have h2 : IsCyclotomicExtension.autEquivPow K hirr τ = u := by
      rw [hτ, MulEquiv.apply_symm_apply]
    rw [IsCyclotomicExtension.autEquivPow_apply] at h2
    rw [← h1]
    congr 3
  apply units_eq_of_pow_eq hμΩ
  rw [← katoCycD_spec n σ hμΩ.pow_eq_one]
  have h3 : ((AlgEquiv.restrictNormalHom K σ) μ : katoGTOmega) = σ (μ : katoGTOmega) :=
    AlgEquiv.restrictNormalHom_apply K σ μ
  rw [← h3, hσ, hτμ]
  push_cast
  rfl

/-- `(κ_D, κ_8)` is jointly surjective for odd `D` (PROVED): surjectivity of `κ_{8D}` and the Chinese remainder theorem. -/
theorem katoCycD_joint_surjective {D : ℕ} [NeZero D] (hD : Odd D) (a : (ZMod D)ˣ) (b : (ZMod 8)ˣ) :
    ∃ σ : Gal(katoGTOmega/ℚ), katoCycD D σ = a ∧ katoCycD 8 σ = b := by
  have hcop : Nat.Coprime 8 D := by
    have : Nat.Coprime 2 D := (Nat.coprime_two_left).mpr hD
    simpa using Nat.Coprime.pow_left 3 this
  have : NeZero (8 * D) := ⟨Nat.mul_ne_zero (by norm_num) (NeZero.ne D)⟩
  set e := ZMod.chineseRemainder hcop with he
  have hfst : ∀ x : ZMod (8 * D), (e x).1 = (x.cast : ZMod 8) := by
    intro x
    have := RingHom.ext_zmod ((RingHom.fst (ZMod 8) (ZMod D)).comp e.toRingHom)
      (ZMod.castHom (dvd_mul_right 8 D) (ZMod 8))
    exact congrArg (fun f => f x) this
  have hsnd : ∀ x : ZMod (8 * D), (e x).2 = (x.cast : ZMod D) := by
    intro x
    have := RingHom.ext_zmod ((RingHom.snd (ZMod 8) (ZMod D)).comp e.toRingHom)
      (ZMod.castHom (dvd_mul_left D 8) (ZMod D))
    exact congrArg (fun f => f x) this
  let w : (ZMod (8 * D))ˣ :=
    { val := e.symm ((b : ZMod 8), (a : ZMod D))
      inv := e.symm (((b⁻¹ : (ZMod 8)ˣ) : ZMod 8), ((a⁻¹ : (ZMod D)ˣ) : ZMod D))
      val_inv := by rw [← map_mul]; simp
      inv_val := by rw [← map_mul]; simp }
  obtain ⟨σ, hσ⟩ := katoCycD_surjective (8 * D) w
  refine ⟨σ, ?_, ?_⟩
  · rw [katoCycD_compat (dvd_mul_left D 8) σ, hσ]
    apply Units.ext
    rw [ZMod.unitsMap_val, ← hsnd]
    simp [w]
  · rw [katoCycD_compat (dvd_mul_right 8 D) σ, hσ]
    apply Units.ext
    rw [ZMod.unitsMap_val, ← hfst]
    simp [w]

/-! ## The canonical datum -/

/-- `χ` factors at the odd level `n`. -/
def FacAt (χ : Gal(katoGTOmega/ℚ) →* ℤˣ) (n : ℕ) : Prop :=
  ∃ hn : 0 < n, Odd n ∧ ∃ (ψ : (ZMod n)ˣ →* ℤˣ) (ψ₂ : FullGroup 1 →* ℤˣ),
    ∀ σ, χ σ = ψ (@katoCycD n (NeZero.of_pos hn) σ) * katoDyChar ψ₂ σ

/-- **Uniqueness of the pair at a given odd level** (PROVED). -/
theorem fac_unique {n : ℕ} [NeZero n] (hodd : Odd n) {ψ ψ' : (ZMod n)ˣ →* ℤˣ} {ψ₂ ψ₂' : FullGroup 1 →* ℤˣ}
    (h : ∀ σ, ψ (katoCycD n σ) * katoDyChar ψ₂ σ = ψ' (katoCycD n σ) * katoDyChar ψ₂' σ) :
    ψ = ψ' ∧ ψ₂ = ψ₂' := by
  constructor
  · ext a
    obtain ⟨σ, h1, h2⟩ := katoCycD_joint_surjective hodd a 1
    have := h σ
    simp only [katoDyChar, MonoidHom.coe_comp, Function.comp_apply, h1, h2, map_one, mul_one] at this
    rw [this]
  · ext b
    obtain ⟨σ, h1, h2⟩ := katoCycD_joint_surjective hodd 1 b
    have := h σ
    simp only [katoDyChar, MonoidHom.coe_comp, Function.comp_apply, h1, h2, map_one, one_mul] at this
    rw [this]

/-- The datum built from a factorization at the level `n`. -/
def mkFac (χ : Gal(katoGTOmega/ℚ) →* ℤˣ) (n : ℕ) (hn : FacAt χ n) : KatoChiFac χ where
  D := ⟨n, hn.1⟩
  hodd := hn.2.1
  ψ := Classical.choose hn.2.2
  ψ₂ := Classical.choose (Classical.choose_spec hn.2.2)
  hfac := Classical.choose_spec (Classical.choose_spec hn.2.2)

open Classical in
/-- **The canonical factorization datum** of `χ`: the least odd level with a factorization and its unique pair;
`none` if there is no factorization at an odd level. -/
def chiFacP (χ : Gal(katoGTOmega/ℚ) →* ℤˣ) (_hχ : IsOpen (χ.ker : Set Gal(katoGTOmega/ℚ))) :
    Option (KatoChiFac χ) :=
  if h : ∃ n, FacAt χ n then some (mkFac χ (Nat.find h) (Nat.find_spec h)) else none

theorem mkFac_eq (χ : Gal(katoGTOmega/ℚ) →* ℤˣ) (n : ℕ) (hn : FacAt χ n) (F : KatoChiFac χ)
    (hnF : n = (F.D : ℕ)) : mkFac χ n hn = F := by
  obtain ⟨D, hodd, ψ, ψ₂, hfac⟩ := F
  subst hnF
  have hc := Classical.choose_spec (Classical.choose_spec hn.2.2)
  obtain ⟨h1, h2⟩ := fac_unique hodd (fun σ => (hc σ).symm.trans (hfac σ))
  simp only [mkFac]
  congr

/-- **The canonical datum is a factorization at a minimal odd level** (PROVED). -/
theorem chiFacP_eq_some {χ : Gal(katoGTOmega/ℚ) →* ℤˣ} (hχ : IsOpen (χ.ker : Set Gal(katoGTOmega/ℚ)))
    (F : KatoChiFac χ) (hmin : ∀ n, FacAt χ n → (F.D : ℕ) ≤ n) : chiFacP χ hχ = some F := by
  classical
  have hF : FacAt χ F.D := ⟨F.D.pos, F.hodd, F.ψ, F.ψ₂, F.hfac⟩
  have h : ∃ n, FacAt χ n := ⟨_, hF⟩
  unfold chiFacP
  split_ifs
  congr 1
  exact mkFac_eq χ _ _ F (le_antisymm (Nat.find_min' h hF) (hmin _ (Nat.find_spec h)))

/-! ## The odd level of the constituent's character -/

/-- **A factorization of `χ_x` at an odd level `n` forces `|h_x| ∣ n`** (PROVED): `√h_x` is fixed by the automorphisms
fixing `ℚ(ζ_{8n})`, so it lies in that cyclotomic field, and every odd prime of `h_x` divides `8n` (KatoLS M2). -/
theorem familyChar_dvd_of_facAt {N : ℕ} (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) {n : ℕ}
    (hF : FacAt (familyChar Qb fam x) n) : (fam.h x).natAbs ∣ n := by
  obtain ⟨hn, hodd, ψ, ψ₂, hfac⟩ := hF
  have : NeZero n := NeZero.of_pos hn
  have hm0 : NeZero (8 * n) := ⟨Nat.mul_ne_zero (by norm_num) (NeZero.ne n)⟩
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot (8 * n)
  set K : IntermediateField ℚ katoGTOmega := IntermediateField.adjoin ℚ {ζ} with hK
  have hcyc : IsCyclotomicExtension {8 * n} ℚ K := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  set s : katoGTOmega := familySqrt Qb fam x with hsdef
  have hs : s ^ 2 = ((fam.h x : ℤ) : katoGTOmega) := by
    have := familySqrt_sq Qb fam x
    rw [hsdef]
    exact_mod_cast this
  -- every automorphism fixing `K` fixes `s`
  have hfix : s ∈ IntermediateField.fixedField K.fixingSubgroup := by
    intro ⟨σ, hσ⟩
    have hσζ : σ ζ = ζ := hσ ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩
    have hκ : katoCycD (8 * n) σ = 1 := by
      apply units_eq_of_pow_eq hζ
      rw [← katoCycD_spec (8 * n) σ hζ.pow_eq_one, hσζ]
      simp only [Units.val_one, ZMod.val_one_eq_one_mod]
      rw [Nat.mod_eq_of_lt (by omega), pow_one]
    have hκn : katoCycD n σ = 1 := by
      rw [katoCycD_compat (dvd_mul_left n 8) σ, hκ, map_one]
    have hκ8 : katoCycD 8 σ = 1 := by
      rw [katoCycD_compat (dvd_mul_right 8 n) σ, hκ, map_one]
    have hχ := hfac σ
    simp only [katoDyChar, MonoidHom.coe_comp, Function.comp_apply, hκn, hκ8, map_one, mul_one] at hχ
    have : (familyChar Qb fam x) σ = if σ s = s then 1 else -1 := rfl
    rw [this] at hχ
    change σ s = s
    split_ifs at hχ with h1
    · exact h1
    · exact absurd hχ (by decide)
  rw [InfiniteGalois.fixedField_fixingSubgroup K] at hfix
  set s' : K := ⟨s, hfix⟩
  have hs' : s' ^ 2 = ((fam.h x : ℤ) : K) := by
    apply Subtype.ext
    simpa using hs
  have hsq : Squarefree (fam.h x) := fam.sqfree x
  have hoddh : Odd (fam.h x) := fam.odd x
  -- every prime factor of `|h|` divides `n`
  have hpd : ∀ q ∈ (fam.h x).natAbs.primeFactors, q ∣ n := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqh : q ∣ (fam.h x).natAbs := Nat.dvd_of_mem_primeFactors hq
    have hq2 : q ≠ 2 := by
      rintro rfl
      have : (2 : ℤ) ∣ fam.h x := Int.natCast_dvd.mpr (by simpa using hqh)
      exact (Int.not_even_iff_odd.mpr hoddh) (even_iff_two_dvd.mpr this)
    have hqhz : (q : ℤ) ∣ fam.h x := Int.natCast_dvd.mpr hqh
    have h8n := KatoLS.dvd_of_sqrt_mem_cyclotomic (D := 8 * n) (L := K) hs' hsq hqp hq2 hqhz
    have hcop : Nat.Coprime q 8 := by
      have : Nat.Coprime q 2 := (Nat.coprime_primes hqp Nat.prime_two).mpr hq2
      simpa using Nat.Coprime.pow_right 3 this
    exact hcop.dvd_of_dvd_mul_left h8n
  have hsqn : Squarefree (fam.h x).natAbs := Int.squarefree_natAbs.mpr hsq
  rw [← Nat.prod_primeFactors_of_squarefree hsqn]
  exact Finset.prod_primes_dvd n (fun q hq => (Nat.prime_of_mem_primeFactors hq).prime) hpd

/-- A factorization at an odd level, multiplied by a dyadic character, is a factorization at the same level. -/
theorem facAt_of_mul_dy {χ χ' : Gal(katoGTOmega/ℚ) →* ℤˣ} {n : ℕ} (hF : FacAt χ n) (φ : FullGroup 1 →* ℤˣ)
    (h : ∀ σ, χ' σ = χ σ * katoDyChar φ σ) : FacAt χ' n := by
  obtain ⟨hn, hodd, ψ, ψ₂, hfac⟩ := hF
  refine ⟨hn, hodd, ψ, ψ₂ * φ, fun σ => ?_⟩
  rw [h σ, hfac σ]
  simp only [katoDyChar, MonoidHom.coe_comp, Function.comp_apply, MonoidHom.mul_apply]
  rw [mul_assoc]

/-- The minimality bound at the three read sites, from `familyChar_dvd_of_facAt`. -/
theorem le_of_facAt_familyChar {N : ℕ} (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) {n : ℕ}
    (hF : FacAt (familyChar Qb fam x) n) : (fam.h x).natAbs ≤ n :=
  Nat.le_of_dvd hF.1 (familyChar_dvd_of_facAt fam x hF)

theorem katoEllD_odd' {N : ℕ} (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) :
    Odd ((katoEllD fam x : ℕ+) : ℕ) := by
  change Odd (fam.h x).natAbs
  exact Int.natAbs_odd.mpr (fam.odd x)

/-! ## The three read sites -/

/-- **The constituent's character** (PROVED): the canonical datum of `χ_x` is `(|h_x|, ψ_x, ψ₂_x)`. -/
theorem chiFacP_familyChar {N : ℕ} (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2)
    (hχ : IsOpen ((familyChar Qb fam x).ker : Set Gal(katoGTOmega/ℚ))) :
    ∃ (hodd : Odd ((katoEllD fam x : ℕ+) : ℕ))
      (hfac : ∀ σ, familyChar Qb fam x σ =
        ellψ fam x (katoCycD (katoEllD fam x) σ) * katoDyChar (ellψ₂ fam x) σ),
      chiFacP (familyChar Qb fam x) hχ = some ⟨katoEllD fam x, hodd, ellψ fam x, ellψ₂ fam x, hfac⟩ := by
  refine ⟨katoEllD_odd' fam x, fun σ => ellψ_spec fam x σ, ?_⟩
  exact chiFacP_eq_some hχ _ (fun n hn => le_of_facAt_familyChar fam x hn)

/-- **The companion `χ_o = ψ_x ∘ κ_{|h_x|}`** (PROVED): its canonical datum is `(|h_x|, ψ_x, 1)`. -/
theorem chiFacP_chiO {N : ℕ} (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2)
    (hχ : IsOpen ((katoEllChiO fam x (ellψ fam x)).ker : Set Gal(katoGTOmega/ℚ))) :
    ∃ (hodd : Odd ((katoEllD fam x : ℕ+) : ℕ))
      (hfac : ∀ σ, katoEllChiO fam x (ellψ fam x) σ =
        ellψ fam x (katoCycD (katoEllD fam x) σ) * katoDyChar 1 σ),
      chiFacP (katoEllChiO fam x (ellψ fam x)) hχ = some ⟨katoEllD fam x, hodd, ellψ fam x, 1, hfac⟩ := by
  have hfac : ∀ σ, katoEllChiO fam x (ellψ fam x) σ =
      ellψ fam x (katoCycD (katoEllD fam x) σ) * katoDyChar 1 σ := by
    intro σ
    simp [katoEllChiO, katoDyChar]
    rfl
  refine ⟨katoEllD_odd' fam x, hfac, chiFacP_eq_some hχ _ (fun n hn => ?_)⟩
  refine le_of_facAt_familyChar fam x (facAt_of_mul_dy hn (ellψ₂ fam x) (fun σ => ?_))
  rw [ellψ_spec fam x σ]
  simp [katoEllChiO, katoDyChar]

/-- **The companion `χ_m = χ_o · χ₋₄ ∘ κ₈`** (PROVED): for every `χ_m` with `χ_m = χ_o · katoDyChar chi4Unit`, its
canonical datum is `(|h_x|, ψ_x, chi4Unit)`. -/
theorem chiFacP_chiM {N : ℕ} (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2)
    (χm : Gal(katoGTOmega/ℚ) →* ℤˣ) (hχm : IsOpen (χm.ker : Set Gal(katoGTOmega/ℚ)))
    (hfacm : ∀ σ, χm σ = katoEllChiO fam x (ellψ fam x) σ * katoDyChar chi4Unit σ) :
    ∃ (hodd : Odd ((katoEllD fam x : ℕ+) : ℕ))
      (hfac : ∀ σ, χm σ = ellψ fam x (katoCycD (katoEllD fam x) σ) * katoDyChar chi4Unit σ),
      chiFacP χm hχm = some ⟨katoEllD fam x, hodd, ellψ fam x, chi4Unit, hfac⟩ := by
  have hfac : ∀ σ, χm σ = ellψ fam x (katoCycD (katoEllD fam x) σ) * katoDyChar chi4Unit σ := by
    intro σ
    rw [hfacm σ]
    rfl
  refine ⟨katoEllD_odd' fam x, hfac, chiFacP_eq_some hχm _ (fun n hn => ?_)⟩
  refine le_of_facAt_familyChar fam x
    (facAt_of_mul_dy hn (chi4Unit⁻¹ * ellψ₂ fam x) (fun σ => ?_))
  rw [ellψ_spec fam x σ, hfac σ]
  simp only [katoDyChar, MonoidHom.coe_comp, Function.comp_apply, MonoidHom.mul_apply,
    MonoidHom.inv_apply]
  group
  rfl

end ZInQ.Manuscript.RC.Even.FamilyCharFac
