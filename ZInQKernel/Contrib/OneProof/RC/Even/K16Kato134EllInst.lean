import ZInQKernel.Contrib.OneProof.K16Kato134Ecurve
import ZInQKernel.Contrib.OneProof.K16KatoLamNoeth
import ZInQKernel.Contrib.OneProof.K16KatoFrobCyc
import ZInQKernel.Contrib.OneProof.K16KatoNorm812cWrap
import ZInQKernel.Contrib.OneProof.K16KatoDyadic
import ZInQKernel.Contrib.OneProof.K16EllDet
import ZInQKernel.Contrib.OneProof.RC.Even.AppEEllKatoK5
import ZInQKernel.Contrib.OneProof.RC.Even.AppEAssembledEllK15Defs
import ZInQKernel.Contrib.OneProof.RC.Even.AppEKato134iZD

/-! # Kato 13.4 (2) at a constituent of `E_ℓ`: the (K15) input `EllKatoBound`

The instance of `kato134TwoTate_dyadic_ecurve` at the constituent `x` of a family of `E_ℓ`:
`χ₀ = χ_odd = katoEllChiO fam x (ellψ fam x)` (`ψ ∘ κ_{|h|}`), `χ₁ = familyChar fam x`,
`ψ̄ = ellψ₂ fam x`, `z = katoZDTwClass Z χ₀ … (d := |h|)`, `aug = katoShapAugEquiv`, and the Euler-system
property from lane (b)'s `katoZDTwClass_normc` (leaf `KatoNorm812c`). PROVED here:

* `katoCycD_of_inertia`: an inertia element at a prime `p ∤ D` has `κ_D = 1` (as `katoCycD_of_frob`);
* `ellChiO_unram`: `χ_odd` is unramified outside `prime(h)`; hence the setting 13.1 (`ellChiO_setting`);
* `not_dvd_of_padicValRat_eq_zero`, `ecurveZ_good`: good reduction of the integral model `ecurveZ ℓ`
  outside `ellBadSet ℓ` as non-divisibility of the discriminant;
* `milneEC2Prop83_mono`, `ecurveZ_milne83`: Milne 8.3 at `ecurveZ ℓ` on any `Sg ⊇ ellBadSet ℓ` (from the
  constrained node `MilneEC2Prop83C`);
* `katoFrobPoly_twist`: `P_ℓ` for `T₂E(χ)` from Milne 8.3 (`charpoly (χ(σ)ρ_E(σ)) = X² − χ(σ)a_q X + q`);
* `ellChiO_frob`: `χ_odd(Fr_q) = ψ(q mod |h|)`; with `W.a_good` this gives `KatoFrobPoly` at
  `tr q = ψ(q mod |h|)·W.a q` (`ellFrobPoly`), the `tr` of `katoZDTwClass_normc`;
* `ellK5_hcd6`, `ellK5_hdcop`: `(c·d_s, 6N) = 1` and `(|h|, c·d_s) = 1` from (K5) (`K5Shape`, lane (d));
* **`ell_hKato𝔮`**: `EllKatoBound ℓ W fam Z x` (the definition in `AppEAssembledEllK15Defs`), i.e. (K15)'s input
  at the constituent;
* **`ell_hKato𝔮_of_companions`**: the same with Kato 13.4 (i) from lane (c)'s `kato134i_katoZDTwClass`
  (inputs at the two companion characters);
* `ell_finitePresentation`: `katoNAH M (Ecurve ℓ) (familyChar fam x) _ 1` is finitely presented over `Λ`
  (from Kato (12.2.1) `EllConstituentKato.h1221`).

The localisation map is used only through its kernel.

Local instances: `katoK16EllM_neZero`, `katoK16Ell_isElliptic`, `katoEllNeZero`, `katoEllFNeZero`
(as in `AppEYNonzeroEll`), and the `KatoNewformRep` module fields.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.Assembled

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.Even ZInQ.Contrib.K16LocalCone
  ZInQ.Contrib.K16KatoTwist ZInQ.Contrib.K16Kato134IVV ZInQ.Contrib.K16CoeffSheaf
  ZInQ.Contrib.KatoDeltaComponent ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.K16Kato134
  ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.AppE ZInQ.Manuscript.RC.Even.ExpStar Polynomial

attribute [local instance] katoK16EllM_neZero katoK16Ell_isElliptic katoEllNeZero katoEllFNeZero

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

/-! ## Inertia and the cyclotomic character -/

/-- **`κ_D` is trivial on inertia at `p ∤ D`** (PROVED; the argument of `katoCycD_of_frob` with the
exponent `1`). -/
theorem katoCycD_of_inertia (D : ℕ) [NeZero D] (p : ℕ) (hpD : Nat.Coprime p D)
    (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) (𝔓 : Ideal (integralClosure ℤ katoGTOmega))
    (h𝔓 : 𝔓.IsPrime) (hp𝔓 : ((p : ℤ) : integralClosure ℤ katoGTOmega) ∈ 𝔓)
    (hin : ∀ x : integralClosure ℤ katoGTOmega, ∃ y : integralClosure ℤ katoGTOmega,
      (y : katoGTOmega) = σ (x : katoGTOmega) ∧ y - x ∈ 𝔓) :
    ((katoCycD D σ : (ZMod D)ˣ) : ZMod D) = 1 := by
  set ζ : integralClosure ℤ katoGTOmega := ⟨katoZetaRoot D, katoZetaRoot_integral D⟩ with hζdef
  have hζD : ζ ^ D = 1 := Subtype.ext (by simpa using (katoZetaRoot_spec D).pow_eq_one)
  obtain ⟨y, hy, hy𝔓⟩ := hin ζ
  set k := ((katoCycD D σ : (ZMod D)ˣ) : ZMod D).val with hk
  have hσζ : σ (katoZetaRoot D) = katoZetaRoot D ^ k :=
    katoCycD_spec D σ (katoZetaRoot_spec D).pow_eq_one
  have hyk : y = ζ ^ k := Subtype.ext (by simpa [hζdef] using hy.trans hσζ)
  rw [hyk] at hy𝔓
  have hpow : katoZetaRoot D ^ k = katoZetaRoot D ^ 1 := by
    by_contra hne
    set ω : integralClosure ℤ katoGTOmega := ζ ^ (k + (D - 1)) with hω
    have hωD : ω ^ D = 1 := by
      rw [hω, ← pow_mul, show (k + (D - 1)) * D = D * (k + (D - 1)) by ring, pow_mul, hζD, one_pow]
    have hDpos : 1 ≤ D := Nat.pos_of_ne_zero (NeZero.ne D)
    have hωζ : ω * ζ = ζ ^ k := by
      rw [hω, ← pow_succ]
      have : k + (D - 1) + 1 = k + D := by omega
      rw [this, pow_add, hζD, mul_one]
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
    have hωmod : ω - 1 ∈ 𝔓 := by
      have h2 : ζ * (ω - 1) ∈ 𝔓 := by
        have : ζ * (ω - 1) = ζ ^ k - ζ := by rw [mul_sub, mul_one, mul_comm, hωζ]
        rw [this]
        exact hy𝔓
      rcases h𝔓.mem_or_mem h2 with h | h
      · have hu : ζ * ζ ^ (D - 1) = 1 := by
          rw [← pow_succ']
          have : D - 1 + 1 = D := by omega
          rw [this, hζD]
        have h1 : (1 : integralClosure ℤ katoGTOmega) ∈ 𝔓 := by
          rw [← hu]
          exact 𝔓.mul_mem_right _ h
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
      rw [heq] at hs
      simpa using 𝔓.neg_mem hs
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
  have hDpos : 0 < D := Nat.pos_of_ne_zero (NeZero.ne D)
  have hpow' : katoZetaRoot D ^ k = katoZetaRoot D ^ (1 % D) := by
    rw [hpow]
    conv_lhs => rw [← Nat.mod_add_div 1 D]
    rw [pow_add, pow_mul, (katoZetaRoot_spec D).pow_eq_one, one_pow, mul_one]
  have hinj := (katoZetaRoot_spec D).pow_inj (ZMod.val_lt _) (Nat.mod_lt _ hDpos) hpow'
  rw [← ZMod.natCast_zmod_val ((katoCycD D σ : (ZMod D)ˣ) : ZMod D), hinj, ZMod.natCast_mod,
    Nat.cast_one]

/-! ## Good reduction of `ecurveZ ℓ` and Milne 8.3 on a larger set -/

theorem not_dvd_of_padicValRat_eq_zero {p : ℕ} (hp : p.Prime) {n : ℤ} (hn : n ≠ 0)
    (h : padicValRat p (n : ℚ) = 0) : ¬ (p : ℤ) ∣ n := by
  have := Fact.mk hp
  intro hd
  rw [padicValRat.of_int] at h
  have h1 := (padicValInt_dvd_iff (p := p) 1 n).mp (by simpa using hd)
  rcases h1 with h1 | h1
  · exact hn h1
  · have : (padicValInt p n : ℤ) = 0 := by exact_mod_cast h
    omega

variable {ℓ : ℕ} [NeZero ℓ]

theorem ecurveZ_Δ_ne_zero : (ecurveZ ℓ).Δ ≠ 0 := by
  intro h0
  have hu := (Ecurve ℓ).isUnit_Δ
  rw [← ecurveZ_map ℓ, WeierstrassCurve.map_Δ, h0, map_zero] at hu
  exact not_isUnit_zero hu

/-- Good reduction of `ecurveZ ℓ` outside `ellBadSet ℓ`, as non-divisibility (PROVED). -/
theorem ecurveZ_good : ∀ p : ℕ, p.Prime → p ∉ ellBadSet ℓ → ¬ (p : ℤ) ∣ (ecurveZ ℓ).Δ := by
  intro p hp hpS
  apply not_dvd_of_padicValRat_eq_zero hp ecurveZ_Δ_ne_zero
  have h := katoK16Ell_hΔW (ℓ := ℓ) p hp hpS
  rwa [WeierstrassCurve.map_Δ, eq_intCast] at h

theorem ecurveZ_isElliptic : ((ecurveZ ℓ).map (Int.castRingHom ℚ)).IsElliptic := by
  rw [ecurveZ_map ℓ]
  infer_instance

attribute [local instance] ecurveZ_isElliptic

theorem milneEC2Prop83_mono (W : WeierstrassCurve ℤ) [(W.map (Int.castRingHom ℚ)).IsElliptic]
    {S S' : Finset ℕ} (hS : S ⊆ S') (h : MilneEC2Prop83 W S) : MilneEC2Prop83 W S' :=
  fun p hp hpS' σ hσ => h p hp (fun hm => hpS' (hS hm)) σ hσ

/-- Milne 8.3 at `ecurveZ ℓ` on any `Sg ⊇ ellBadSet ℓ` (PROVED from the constrained node). -/
theorem ecurveZ_milne83 (hM83C : MilneEC2Prop83C (ecurveZ ℓ) (ellBadSet ℓ)) {Sg : Finset ℕ}
    (hSg : ellBadSet ℓ ⊆ Sg) : MilneEC2Prop83 (ecurveZ ℓ) Sg := by
  refine milneEC2Prop83_mono (ecurveZ ℓ) hSg (hM83C (two_mem_ellBadSet ℓ) ?_)
  rw [ecurveZ_map]
  exact ecurve_Δ_unit_outside (NeZero.ne ℓ)

/-! ## `P_ℓ` for `T₂E(χ)` -/

/-- **`KatoFrobPoly` for `T₂E(χ)` from Milne 8.3** (PROVED): if `tr q = χ(σ)·a_q` at every
arithmetic Frobenius `σ` at `q ∉ Sg`. -/
theorem katoFrobPoly_twist (E : WeierstrassCurve ℚ) [E.IsElliptic] (Wz : WeierstrassCurve ℤ)
    [(Wz.map (Int.castRingHom ℚ)).IsElliptic] (hWz : Wz.map (Int.castRingHom ℚ) = E)
    (Sg : Finset ℕ) (hM83 : MilneEC2Prop83 Wz Sg) (χ : Gal(Qb/ℚ) →* ℤˣ) (tr : ℕ → ℤ)
    (htr : ∀ q : ℕ, q.Prime → q ∉ Sg → ∀ σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega,
      IsGalArithFrobAt katoGTOmega σ q → tr q = ((χ σ : ℤˣ) : ℤ) * ellTraceOfFrob Wz q) :
    KatoFrobPoly (katoRTTwistRep E χ) Sg tr := by
  subst hWz
  intro q hq hqS σ hσ
  obtain ⟨htr', hdet⟩ := hM83 q hq hqS σ hσ
  have e : katoRTTwistRep (Wz.map (Int.castRingHom ℚ)) χ σ =
      (((χ σ : ℤˣ) : ℤ) : ℤ_[2]) •
        (ellTateRep (Wz.map (Int.castRingHom ℚ)) (AlgebraicClosure ℚ) σ).toLinearMap := by
    ext t
    rw [katoRTTwistRep_apply, LinearMap.smul_apply, LinearEquiv.coe_coe]
  rw [charpoly_eq_of_finrank_two (finrank_ellTate _ _), e, map_smul,
    LinearMap.det_smul, finrank_ellTate, htr', hdet, htr q hq hqS σ hσ]
  have h2 : (((χ σ : ℤˣ) : ℤ) : ℤ_[2]) ^ 2 = 1 := by
    rw [← Int.cast_pow, sq, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  rw [h2, one_mul, smul_eq_mul]
  push_cast
  ring

/-! ## The constituent -/

variable {N : ℕ} (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2)

/-- `χ_odd = ψ ∘ κ_{|h|}`. -/
abbrev ellChiO : Gal(Qb/ℚ) →* ℤˣ := katoEllChiO fam x (ellψ fam x)

theorem isOpen_ker_ellChiO : IsOpen ((ellChiO fam x).ker : Set Gal(Qb/ℚ)) :=
  isOpen_ker_katoEllChiO fam x (ellψ fam x)

/-- **`χ_odd` is unramified at every prime `p ∤ h`** (PROVED). -/
theorem ellChiO_unram (p : ℕ) (hpD : Nat.Coprime p (fam.h x).natAbs)
    (P : Ideal (integralClosure ℤ katoGTOmega)) (hP : P.IsPrime)
    (hcomap : P.comap (algebraMap ℤ (integralClosure ℤ katoGTOmega)) = Ideal.span {(p : ℤ)})
    (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega)
    (hσ : ∀ x : integralClosure ℤ katoGTOmega, ∃ y : integralClosure ℤ katoGTOmega,
      (y : katoGTOmega) = σ (x : katoGTOmega) ∧ y - x ∈ P) :
    ellChiO fam x σ = 1 := by
  have hpP : ((p : ℤ) : integralClosure ℤ katoGTOmega) ∈ P := by
    have hm := hcomap.ge (Ideal.subset_span (Set.mem_singleton (p : ℤ)))
    rw [Ideal.mem_comap, eq_intCast] at hm
    exact hm
  have h1 := katoCycD_of_inertia (fam.h x).natAbs p hpD σ P hP hpP hσ
  have hu : katoCycD (fam.h x).natAbs σ = 1 := Units.ext (by rw [h1, Units.val_one])
  change ellψ fam x (katoCycD (fam.h x).natAbs σ) = 1
  rw [hu, map_one]

/-- `χ_odd(Fr_q) = ψ(q mod |h|)` (PROVED from `katoCycD_of_frob`). -/
theorem ellChiO_frob (q : ℕ) (hq : Nat.Coprime q (fam.h x).natAbs)
    (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) (hσ : IsGalArithFrobAt katoGTOmega σ q) :
    ellChiO fam x σ = ellψ fam x (katoUnitMod (fam.h x).natAbs q) := by
  have h1 := katoCycD_of_frob (fam.h x).natAbs q hq σ hσ
  have hu : katoCycD (fam.h x).natAbs σ = katoUnitMod (fam.h x).natAbs q :=
    Units.ext (by rw [h1, katoUnitMod_coe hq])
  change ellψ fam x (katoCycD (fam.h x).natAbs σ) = _
  rw [hu]

/-- The finite set `Σ = ellBadSet ℓ ∪ prime(2·c·d_s·N·|h|)` (CHOICE). -/
def ellSg (W : KatoNewformRep (Ecurve ℓ)) (Z : KatoZetaData W (ellFamilyM ℓ fam)) : Finset ℕ :=
  ellBadSet ℓ ∪ (2 * (Z.c * Z.ds) * W.N * (fam.h x).natAbs).primeFactors

/-- `tr q = ψ(q mod |h|) · a_q(f)`. -/
def ellTr (W : KatoNewformRep (Ecurve ℓ)) : ℕ → ℤ :=
  fun q => ((ellψ fam x (katoUnitMod (fam.h x).natAbs q) : ℤˣ) : ℤ) * W.a q

theorem ellBadSet_subset_ellSg (W : KatoNewformRep (Ecurve ℓ))
    (Z : KatoZetaData W (ellFamilyM ℓ fam)) : ellBadSet ℓ ⊆ ellSg fam x W Z :=
  Finset.subset_union_left

theorem coprime_of_not_mem_ellSg (W : KatoNewformRep (Ecurve ℓ))
    (Z : KatoZetaData W (ellFamilyM ℓ fam)) (hprod : 2 * (Z.c * Z.ds) * W.N * (fam.h x).natAbs ≠ 0)
    {q : ℕ} (hq : q.Prime) (hqS : q ∉ ellSg fam x W Z) : Nat.Coprime q (fam.h x).natAbs := by
  rw [Nat.Prime.coprime_iff_not_dvd hq]
  intro hd
  exact hqS (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hq, dvd_mul_of_dvd_right hd _, hprod⟩))

/-- **The setting 13.1 at `χ_odd`** (PROVED). -/
theorem ellChiO_setting (hM81C : MilneEC2Prop81C (Ecurve ℓ) (ellBadSet ℓ))
    (W : KatoNewformRep (Ecurve ℓ)) (Z : KatoZetaData W (ellFamilyM ℓ fam))
    (hprod : 2 * (Z.c * Z.ds) * W.N * (fam.h x).natAbs ≠ 0) :
    Kato131Setting (katoRTTwistRep (Ecurve ℓ) (ellChiO fam x)) (ellSg fam x W Z) :=
  kato131Setting_twist (Ecurve ℓ) (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ) (two_mem_ellBadSet ℓ)
    (ecurve_Δ_unit_outside (NeZero.ne ℓ)) hM81C (ellChiO fam x) (isOpen_ker_ellChiO fam x)
    (ellSg fam x W Z) (ellBadSet_subset_ellSg fam x W Z)
    (fun p hp hpS P hP hcomap σ hσ => ellChiO_unram fam x p
      (coprime_of_not_mem_ellSg fam x W Z hprod hp hpS) P hP hcomap σ hσ)

/-- **`KatoFrobPoly` at `χ_odd` with `tr = ellTr`** (PROVED from Milne 8.3, `W.a_good` and
`ellChiO_frob`). -/
theorem ellFrobPoly (hM83C : MilneEC2Prop83C (ecurveZ ℓ) (ellBadSet ℓ))
    (W : KatoNewformRep (Ecurve ℓ)) (Z : KatoZetaData W (ellFamilyM ℓ fam))
    (hprod : 2 * (Z.c * Z.ds) * W.N * (fam.h x).natAbs ≠ 0) :
    KatoFrobPoly (katoRTTwistRep (Ecurve ℓ) (ellChiO fam x)) (ellSg fam x W Z) (ellTr fam x W) := by
  refine katoFrobPoly_twist (Ecurve ℓ) (ecurveZ ℓ) (ecurveZ_map ℓ) (ellSg fam x W Z)
    (ecurveZ_milne83 hM83C (ellBadSet_subset_ellSg fam x W Z)) (ellChiO fam x) (ellTr fam x W) ?_
  intro q hq hqS σ hσ
  have hcop := coprime_of_not_mem_ellSg fam x W Z hprod hq hqS
  have hgood : ¬ (q : ℤ) ∣ (ecurveZ ℓ).Δ :=
    ecurveZ_good q hq (fun hm => hqS (ellBadSet_subset_ellSg fam x W Z hm))
  rw [ellTr, ellChiO_frob fam x q hcop σ hσ, W.a_good (ecurveZ ℓ) (ecurveZ_map ℓ) q hq hgood]

/-! ## (K5) -/

theorem ellK5_hcd6 {W : KatoNewformRep (Ecurve ℓ)} {Z : KatoZetaData W (ellFamilyM ℓ fam)} {e : ℕ}
    (hK5 : K5Shape W.N (familyF fam) e Z.c Z.ds) : Nat.Coprime (Z.c * Z.ds) (6 * W.N) := by
  have h6 := k5_hcd6 hK5
  have hdN := k5_hdN hK5
  have hc : Z.ds = Z.c := hK5.d_eq
  rw [← Int.isCoprime_iff_gcd_eq_one] at h6 hdN
  have hcN : IsCoprime (Z.c : ℤ) (W.N : ℤ) := by rw [← hc]; exact hdN
  rw [← Nat.isCoprime_iff_coprime]
  push_cast
  exact h6.mul_right (hcN.mul_left hdN)

theorem ellK5_hdcop {W : KatoNewformRep (Ecurve ℓ)} {Z : KatoZetaData W (ellFamilyM ℓ fam)} {e : ℕ}
    (hK5 : K5Shape W.N (familyF fam) e Z.c Z.ds) (hN0 : W.N ≠ 0) :
    Nat.Coprime ((katoEllD fam x : ℕ+) : ℕ) (Z.c * Z.ds) := by
  have hdisj := k5_hcdS hK5 (D := 4 * (fam.h x).natAbs) (hpar := fam.h x) dvd_rfl
    (natAbs_dvd_familyF fam x)
  have hcd0 : Z.c * Z.ds ≠ 0 := by
    intro h0
    have := ellK5_hcd6 fam hK5
    rw [h0, Nat.coprime_zero_left] at this
    omega
  have hh0 : (fam.h x).natAbs ≠ 0 := (katoEllD fam x).ne_zero
  rw [show (((Z.c : ℤ) * (Z.ds : ℤ)).natAbs) = Z.c * Z.ds by rw [Int.natAbs_mul]; rfl] at hdisj
  have hcop : Nat.Coprime (Z.c * Z.ds) (2 * (4 * (fam.h x).natAbs) * W.N) :=
    (Nat.disjoint_primeFactors hcd0 (by positivity)).mp hdisj
  exact (Nat.Coprime.coprime_dvd_right
    (Dvd.intro_left _ (by ring : 8 * W.N * (fam.h x).natAbs = 2 * (4 * (fam.h x).natAbs) * W.N))
    hcop).symm

/-! ## (K15)'s input at the constituent -/

variable (ℓ) in
/-- **Kato 13.4 (2) at the constituent `x`** (PROVED): `EllKatoBound ℓ W fam Z x`. -/
theorem ell_hKato𝔮 (hM81C : MilneEC2Prop81C (Ecurve ℓ) (ellBadSet ℓ))
    (hM83C : MilneEC2Prop83C (ecurveZ ℓ) (ellBadSet ℓ)) (hM94 : ∀ p, MilneEC2Thm94 (ecurveZ ℓ) p)
    (hS : SerreOpenImage2 (Ecurve ℓ)) (h1 : EllNoCMOpen)
    (W : KatoNewformRep (Ecurve ℓ)) (hN0 : W.N ≠ 0) (Z : KatoZetaData W (ellFamilyM ℓ fam))
    {e : ℕ} (hK5 : K5Shape W.N (familyF fam) e Z.c Z.ds) (hP : KatoNorm812c Z)
    (hnode : Kato134TwoTate (ellFamilyM ℓ fam) (Ecurve ℓ) (ellChiO fam x) (isOpen_ker_ellChiO fam x)
      (katoRTTwistRep_cont (ellChiO fam x) (isOpen_ker_ellChiO fam x)) (ellSg fam x W Z)
      (ellTr fam x W)
      (katoZDTwClass Z (ellChiO fam x) (isOpen_ker_ellChiO fam x) (d := katoEllD fam x) (ellψ fam x)
        (fun _ => rfl)))
    (hi : Kato134i (katoRTTwistRep (Ecurve ℓ) (ellChiO fam x))
      (katoRTTwistRep_cont (ellChiO fam x) (isOpen_ker_ellChiO fam x)) (ellFamilyM ℓ fam)
      (katoZDTwClass Z (ellChiO fam x) (isOpen_ker_ellChiO fam x) (d := katoEllD fam x) (ellψ fam x)
        (fun _ => rfl) 1)) :
    EllKatoBound ℓ W fam Z x := by
  unfold EllKatoBound
  have hcd6 := ellK5_hcd6 fam hK5
  have hdcop := ellK5_hdcop fam x hK5 hN0
  have hcd0 : Z.c * Z.ds ≠ 0 := by
    intro h0
    rw [h0, Nat.coprime_zero_left] at hcd6
    omega
  have hh0 : (fam.h x).natAbs ≠ 0 := (katoEllD fam x).ne_zero
  have hprod : 2 * (Z.c * Z.ds) * W.N * (fam.h x).natAbs ≠ 0 := by positivity
  have hSg : ∀ p, p.Prime → p ∣ 2 * (Z.c * Z.ds) * W.N * ((katoEllD fam x : ℕ+) : ℕ) →
      p ∈ ellSg fam x W Z := fun p hp hd =>
    Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp, hd, hprod⟩)
  have hES := katoZDTwClass_normc Z (χ := ellChiO fam x) (hχ := isOpen_ker_ellChiO fam x)
    (d := katoEllD fam x) (ψ := ellψ fam x) (hψ := fun _ => rfl) hP hcd6 hN0 (katoEllD_odd)
    hdcop (ellSg fam x W Z) hSg (ellTr fam x W) (fun _ _ => rfl)
  exact kato134TwoTate_dyadic_ecurve (ellFamilyM ℓ fam) ℓ (Nat.pos_of_ne_zero (NeZero.ne ℓ))
    (ecurveZ ℓ) (ecurveZ_map ℓ) (ellSg fam x W Z)
    (fun p hp hpS => ecurveZ_good p hp (fun hm => hpS (ellBadSet_subset_ellSg fam x W Z hm)))
    (ecurveZ_milne83 hM83C (ellBadSet_subset_ellSg fam x W Z)) hM94 hS h1
    (ellChiO fam x) (isOpen_ker_ellChiO fam x)
    (katoRTTwistRep_cont (ellChiO fam x) (isOpen_ker_ellChiO fam x))
    (ellChiO_setting fam x hM81C W Z hprod) (ellTr fam x W) (ellFrobPoly fam x hM83C W Z hprod)
    _ hnode hES hi
    (katoShapAugEquiv (katoRTTwistRep_cont (ellChiO fam x) (isOpen_ker_ellChiO fam x))
      (ellFamilyM ℓ fam))
    (ellψ₂ fam x) (katoDyChar (ellψ₂ fam x)) (katoDyChar_spec (ellψ₂ fam x))
    (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
    (katoDy_hρ (ellChiO fam x) (ellψ₂ fam x) (familyChar Qb fam x) (ellψ_spec fam x))
    (katoRTTwistRep_cont (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x))

/-! ## With hypothesis (i) from lane (c) -/

variable (ℓ) in
/-- **`EllKatoBound` with Kato 13.4 (i) discharged by lane (c)'s `kato134i_katoZDTwClass`**
(PROVED): the hypothesis `hi` of `ell_hKato𝔮` is replaced by the inputs at the two companion
characters `χp = χ_odd · ψ̄_p ∘ κ₈` (`ψ̄_p(−1) = 1`) and `χm = χ_odd · ψ̄_m ∘ κ₈` (`ψ̄_m(−1) = −1`):
the specialization semilinearity `hsmul` and Kato's printed characters bundle, each an instance of the
corresponding v1 family (for the companion equal to `familyChar fam x`, literally v1's binders). -/
theorem ell_hKato𝔮_of_companions (hM81C : MilneEC2Prop81C (Ecurve ℓ) (ellBadSet ℓ))
    (hM83C : MilneEC2Prop83C (ecurveZ ℓ) (ellBadSet ℓ)) (hM94 : ∀ p, MilneEC2Thm94 (ecurveZ ℓ) p)
    (hS : SerreOpenImage2 (Ecurve ℓ)) (h1 : EllNoCMOpen)
    (W : KatoNewformRep (Ecurve ℓ)) (hN0 : W.N ≠ 0) (Z : KatoZetaData W (ellFamilyM ℓ fam))
    {e : ℕ} (hK5 : K5Shape W.N (familyF fam) e Z.c Z.ds) (hP : KatoNorm812c Z)
    (hnode : Kato134TwoTate (ellFamilyM ℓ fam) (Ecurve ℓ) (ellChiO fam x) (isOpen_ker_ellChiO fam x)
      (katoRTTwistRep_cont (ellChiO fam x) (isOpen_ker_ellChiO fam x)) (ellSg fam x W Z)
      (ellTr fam x W)
      (katoZDTwClass Z (ellChiO fam x) (isOpen_ker_ellChiO fam x) (d := katoEllD fam x) (ellψ fam x)
        (fun _ => rfl)))
    (ψbp ψbm : FullGroup 1 →* ℤˣ) (hψbp : ψbp (-1) = 1) (hψbm : ψbm (-1) = -1)
    (χp : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχp : IsOpen (χp.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (hfacp : ∀ σ, χp σ = ellChiO fam x σ * katoDyChar ψbp σ)
    (χm : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχm : IsOpen (χm.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (hfacm : ∀ σ, χm σ = ellChiO fam x σ * katoDyChar ψbm σ)
    (hsmulp : ∀ (ζ : AppE.katoOddChar) (l : KatoLam)
      (m : katoNAH (ellFamilyM ℓ fam) (Ecurve ℓ) χp hχp 1),
      Z.spTw χp hχp ζ (l • m) = katoEv ζ l • Z.spTw χp hχp ζ m)
    (hsmulm : ∀ (ζ : AppE.katoOddChar) (l : KatoLam)
      (m : katoNAH (ellFamilyM ℓ fam) (Ecurve ℓ) χm hχm 1),
      Z.spTw χm hχm ζ (l • m) = katoEv ζ l • Z.spTw χm hχm ζ m)
    (hPp : KatoYPrintedCharsDy Z χp hχp (katoEllD fam x) (ellψ fam x) ψbp
      (katoZDDyNat Z (ellChiO fam x) (isOpen_ker_ellChiO fam x) ψbp χp hχp hfacp (katoEllD fam x)
        (ellψ fam x) (fun _ => rfl)) (Z.spTw χp hχp))
    (hPm : KatoYPrintedCharsDy Z χm hχm (katoEllD fam x) (ellψ fam x) ψbm
      (katoZDDyNat Z (ellChiO fam x) (isOpen_ker_ellChiO fam x) ψbm χm hχm hfacm (katoEllD fam x)
        (ellψ fam x) (fun _ => rfl)) (Z.spTw χm hχm)) :
    EllKatoBound ℓ W fam Z x :=
  ell_hKato𝔮 ℓ fam x hM81C hM83C hM94 hS h1 W hN0 Z hK5 hP hnode
    (kato134i_katoZDTwClass Z (ellChiO fam x) (isOpen_ker_ellChiO fam x) (d := katoEllD fam x)
      (ellψ fam x) (fun _ => rfl) ψbp ψbm hψbp hψbm χp hχp hfacp χm hχm hfacm hsmulp hsmulm hPp hPm)

/-! ## Finite presentation of `𝐇¹` at `familyChar` -/

/-- **`familyChar` is unramified at every odd prime `p ∤ h`** (PROVED: `χ_odd` by
`ellChiO_unram`, the dyadic factor by `katoCycD_of_inertia` at `D = 8`). -/
theorem familyChar_unram' (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hpD : Nat.Coprime p (fam.h x).natAbs)
    (P : Ideal (integralClosure ℤ katoGTOmega)) (hP : P.IsPrime)
    (hcomap : P.comap (algebraMap ℤ (integralClosure ℤ katoGTOmega)) = Ideal.span {(p : ℤ)})
    (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega)
    (hσ : ∀ x : integralClosure ℤ katoGTOmega, ∃ y : integralClosure ℤ katoGTOmega,
      (y : katoGTOmega) = σ (x : katoGTOmega) ∧ y - x ∈ P) :
    familyChar Qb fam x σ = 1 := by
  have hpP : ((p : ℤ) : integralClosure ℤ katoGTOmega) ∈ P := by
    have hm := hcomap.ge (Ideal.subset_span (Set.mem_singleton (p : ℤ)))
    rw [Ideal.mem_comap, eq_intCast] at hm
    exact hm
  have hp8 : Nat.Coprime p 8 := by
    have : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).mpr hp2
    exact Nat.Coprime.pow_right 3 this
  have h8 := katoCycD_of_inertia 8 p hp8 σ P hP hpP hσ
  have hu8 : katoCycD 8 σ = 1 := Units.ext (by rw [h8, Units.val_one])
  have ho : ellψ fam x (katoCycD (fam.h x).natAbs σ) = 1 := ellChiO_unram fam x p hpD P hP hcomap σ hσ
  rw [ellψ_spec fam x σ, ho, hu8, map_one, one_mul]

/-- **`katoNAH M (Ecurve ℓ) (familyChar fam x) _ 1` is finitely presented over `Λ`** (PROVED from
Kato's (12.2.1) for `T₂E(familyChar)`, `EllConstituentKato.h1221`, and Milne 8.1). -/
theorem ell_finitePresentation (hM81C : MilneEC2Prop81C (Ecurve ℓ) (ellBadSet ℓ))
    (h1221 : KatoNAProp1221 (ellFamilyM ℓ fam) (ellTate (Ecurve ℓ) Qb)
      (katoRTTwistRep (Ecurve ℓ) (familyChar Qb fam x))) :
    Module.FinitePresentation KatoLam (katoNAH (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x)
      (isOpen_ker_familyChar Qb fam x) 1) := by
  have hset : Kato131Setting (katoRTTwistRep (Ecurve ℓ) (familyChar Qb fam x))
      (ellBadSet ℓ ∪ (fam.h x).natAbs.primeFactors) :=
    kato131Setting_twist (Ecurve ℓ) (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ) (two_mem_ellBadSet ℓ)
      (ecurve_Δ_unit_outside (NeZero.ne ℓ)) hM81C (familyChar Qb fam x)
      (isOpen_ker_familyChar Qb fam x) _ Finset.subset_union_left
      (fun p hp hpS P hP hcomap σ hσ => by
        have hp2 : p ≠ 2 := fun h => hpS (Finset.mem_union_left _ (h ▸ two_mem_ellBadSet ℓ))
        have hpD : Nat.Coprime p (fam.h x).natAbs := by
          rw [Nat.Prime.coprime_iff_not_dvd hp]
          intro hd
          exact hpS (Finset.mem_union_right _
            (Nat.mem_primeFactors.mpr ⟨hp, hd, (katoEllD fam x).ne_zero⟩))
        exact familyChar_unram' fam x p hp hp2 hpD P hP hcomap σ hσ)
  have hT : KatoGlobalTHyp katoGTOmega (ellTate (Ecurve ℓ) Qb)
      (katoRTTwistRep (Ecurve ℓ) (familyChar Qb fam x)) :=
    ⟨hset.finite, hset.cont, ⟨_, hset.unram⟩⟩
  have hfin := (h1221 hT).fg_one
  have hfin' : Module.Finite KatoLam (katoNAH (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x)
      (isOpen_ker_familyChar Qb fam x) 1) :=
    Module.Finite.equiv (katoR1TateEquivLam (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x)
      (isOpen_ker_familyChar Qb fam x) 1 hT.cont)
  exact katoLam_finitePresentation_of_finite _ hfin'

end ZInQ.Manuscript.RC.Even.Assembled
