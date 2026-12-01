import ZInQKernel.Contrib.OneProof.RC.Even.AppEAssembledEllV25
import ZInQKernel.Contrib.OneProof.RC.Even.EllMilne81All
import ZInQKernel.Contrib.OneProof.RC.Even.EllMilneDetPoints
import ZInQKernel.Contrib.OneProof.K16Kato134RZB
import ZInQKernel.Contrib.OneProof.RC.Even.EllE1NoCMPrintedLocal
import ZInQKernel.Contrib.OneProof.EtaleGaloisLocallyConstant
import ZInQKernel.Contrib.OneProof.K16KatoDSCons
import ZInQKernel.Contrib.OneProof.K16KatoHtorEll
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosEllShape

/-!
# Theorem 5.3, App E for `E_ℓ`: the assembled boundary (version 2.6, draft)

`evenScalar32_Ecurve_v26` is version 2.5's statement (version 2.4's with the cores `EllKatoCoreNT`) with these binders
replaced:
* Milne EC II Prop. 8.1: one universal statement `MilneEC2Prop81All` (all elliptic curves over `ℚ`, all place sets)
  in place of its instance at `E_ℓ`; the cores' field `P.hM` is another instance of it;
* Milne EC II Prop. 8.3 (`MilneEC2Prop83C`): the three printed statements `MilneEC2Prop83Tr`, `MilneEC2Red83`,
  `MilneEC2Deg46Frob`, from which it is proved (`milneEC2Prop83C_of_points`);
* Serre's open image: the printed RZB corollary (`serreOpenImage2_of_rzb`);
* "`E₁` has no CM": the printed local potentially-good-reduction statement (`ellNoCMOpen_of_printed'`);
* the étale–Galois comparison bijections at the tower levels: ADT II 2.13(a) (`ADTII213aGlobal`) and ADT II 2.9 at
  `r = 1` at the tower levels, from which they are proved (`etaleGaloisCqBij_one_tower`);
* the newform representation: `K.W` is pinned to the Deligne–Serre construction `ofDS` from the printed data `W₀`
  and the printed Deligne–Serre lemma `hDS`;
* the constituent inputs take Kato 12.4(1) at the twist curve (`hmodh`) in place of the torsion of Kato's `𝐇²`, which
  is derived (`htor_of_hmodh`).
-/

universe w

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AssembledV2

open IsLocalRing NumberField
open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Even.Assembled ZInQ.Contrib.K16LocalCone
  ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.K16KatoModular ZInQ.Contrib.CloudB3RC53
  ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.K16Shapiro ZInQ.Manuscript.RC.Even.ExpStar
  ZInQ.Manuscript.RC.Even.AppE ZInQ.Contrib.GaloisPT CategoryTheory
  ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.MilneII29Printed
  ZInQ.Manuscript.RC.Even.FamilyCharFac

open scoped TensorProduct

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra
  katoGapAResidueTowerAlgebra katoGapAResidueAlgebra
  katoGapAΩAlgebra katoGapAΩ_isScalarTower katoGapAΩ'FracAlgebra katoGapAΩ'StrictAlgebra
  katoGapAΩ'_isScalarTowerFrac katoGapAΩ'_isScalarTowerStrict katoGapAΩ_isSeparableHensel
  katoK16ConcΩField katoK16ConcΩ'Field katoK16ConcΩResAlgebra katoK16ConcΩ'FracStrictAlgebra
  katoK16ConcΩ_isSepClosure katoK16ConcΩ'_isSepClosure katoK16ConcΩ_isSepClosed
  katoK16ConcΩ'_isSepClosed k16Place_compactSpace k16Place_t2Space k16Place_totallyDisconnectedSpace

attribute [local instance] katoK16EllM_neZero katoK16Ell_isElliptic katoEllNeZero katoEllFNeZero

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

attribute [local instance] katoNAAlgOfCyc katoNAAlgLamOfCyc katoELAtPrimeAlgebra

variable (ℓ : ℕ) [NeZero ℓ] {N : ℕ}

attribute [local instance] ellE_isElliptic_fam

section Arith

/-- The discriminant of `y² = x³ + 2t x² − 3t² x` (PROVED). -/
theorem e7Shape_Δ (t : ℚ) :
    ({ a₁ := 0, a₂ := 2 * t, a₃ := 0, a₄ := -3 * t ^ 2, a₆ := 0 } : WeierstrassCurve ℚ).Δ = 2304 * t ^ 6 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  ring

/-- `2304 t⁶` is a `p`-adic unit for a prime `p ∉ {2, 3}` not dividing `t` (PROVED). -/
theorem padicValRat_e7Shape_Δ {t : ℤ} {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3)
    (ht : ¬ (p : ℤ) ∣ t) : padicValRat p ((2304 : ℚ) * (t : ℚ) ^ 6) = 0 := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hcast : ((2304 : ℚ) * (t : ℚ) ^ 6) = (((2304 : ℤ) * t ^ 6 : ℤ) : ℚ) := by push_cast; ring
  have : Fact p.Prime := ⟨hp⟩
  have hz : padicValInt p ((2304 : ℤ) * t ^ 6) = 0 := by
    apply padicValInt.eq_zero_of_not_dvd
    intro hd
    rcases hpZ.dvd_or_dvd hd with h | h
    · have h' : p ∣ 2304 := by exact_mod_cast h
      have h'' : p ∣ 2 ^ 8 * 3 ^ 2 := by norm_num; exact h'
      rcases (Nat.Prime.dvd_mul hp).1 h'' with h4 | h4
      · exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h4))
      · exact h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 (hp.dvd_of_dvd_pow h4))
    · exact ht (hpZ.dvd_of_dvd_pow h)
  rw [hcast, padicValRat.of_int, hz]
  rfl

/-- `2 ∈ ellBadSet ℓ` (PROVED). -/
theorem two_mem_ellBadSet (ℓ : ℕ) : 2 ∈ ellBadSet ℓ := by
  rw [ellBadSet.eq_1]
  simp

/-- `E_ℓ` has good reduction outside `ellBadSet ℓ = {2, 3} ∪ prime(ℓ)` (PROVED: `Δ = 2304 ℓ⁶`). -/
theorem ellBadSet_padicValRat_Δ (ℓ : ℕ) [NeZero ℓ] :
    ∀ p : ℕ, p.Prime → p ∉ ellBadSet ℓ → padicValRat p (Ecurve ℓ).Δ = 0 := by
  intro p hp hS
  rw [ellBadSet.eq_1] at hS
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Nat.mem_primeFactors, not_or] at hS
  rw [Ecurve_eq_E7, e7Shape_Δ]
  have := padicValRat_e7Shape_Δ (t := (ℓ : ℤ)) hp hS.1.1 hS.1.2
    (fun hd => hS.2 ⟨hp, Int.natCast_dvd_natCast.1 hd, NeZero.ne ℓ⟩)
  simpa using this

/-- The twist `ellE ℓ h` has good reduction at primes `p ∉ {2, 3}` dividing neither `ℓ` nor `h` (PROVED). -/
theorem ellE_padicValRat_Δ {ℓ : ℕ} {h : ℤ} {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3)
    (hℓ : ¬ p ∣ ℓ) (hh : ¬ (p : ℤ) ∣ h) : padicValRat p (ellE ℓ h).Δ = 0 := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rw [ellE_eq_E7, e7Shape_Δ]
  have := padicValRat_e7Shape_Δ (t := (ℓ : ℤ) * h) hp h2 h3 (fun hd => by
    rcases hpZ.dvd_or_dvd hd with h' | h'
    · exact hℓ (Int.natCast_dvd_natCast.1 h')
    · exact hh h')
  simpa using this

/-- An integral model of `ellE ℓ h`. -/
def ellEZ (ℓ : ℕ) (h : ℤ) : WeierstrassCurve ℤ :=
  { a₁ := 0, a₂ := 2 * ((ℓ : ℤ) * h), a₃ := 0, a₄ := -3 * ((ℓ : ℤ) * h) ^ 2, a₆ := 0 }

theorem ellEZ_map (ℓ : ℕ) (h : ℤ) : (ellEZ ℓ h).map (Int.castRingHom ℚ) = ellE ℓ h := by
  rw [ellE_eq_E7]
  ext <;> simp [ellEZ]

/-- `2 ∈ k16S M` (PROVED). -/
theorem two_mem_k16S (M : ℕ) [NeZero M] : 2 ∈ k16S M := by
  simp [k16S, Nat.mem_primeFactors, NeZero.ne M, Nat.prime_two]

/-- The twist `ellE ℓ (fam.h x)` has good reduction outside `k16S (ellFamilyM ℓ fam)` (PROVED). -/
theorem ellE_padicValRat_Δ_k16S (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) :
    ∀ p : ℕ, p.Prime → p ∉ k16S (ellFamilyM ℓ fam) → padicValRat p (ellE ℓ (fam.h x)).Δ = 0 := by
  intro p hp hS
  have hM0 : 2 * ellFamilyM ℓ fam ≠ 0 := Nat.mul_ne_zero two_ne_zero (NeZero.ne _)
  have hnd : ¬ p ∣ 2 * ellFamilyM ℓ fam := fun hd => hS (Nat.mem_primeFactors.2 ⟨hp, hd, hM0⟩)
  have hM : ellFamilyM ℓ fam = 3 * ℓ * familyF fam := rfl
  apply ellE_padicValRat_Δ hp
  · rintro rfl
    exact hnd (dvd_mul_right 2 _)
  · rintro rfl
    exact hnd (dvd_mul_of_dvd_right (by rw [hM]; exact dvd_mul_of_dvd_left (dvd_mul_right 3 ℓ) _) 2)
  · intro hl
    exact hnd (dvd_mul_of_dvd_right (by rw [hM]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hl 3) _) 2)
  · intro hh
    have h1 : p ∣ (fam.h x).natAbs := Int.ofNat_dvd_left.1 hh
    have h2 : p ∣ familyF fam := h1.trans (Finset.dvd_lcm (Finset.mem_univ x))
    exact hnd (dvd_mul_of_dvd_right (by rw [hM]; exact dvd_mul_of_dvd_right h2 _) 2)

end Arith

/-- The tower `towerCq` of `ellE ℓ (fam.h x)` at the family's place set is finite of `2`-power order (PROVED, from
the universal Prop. 8.1). -/
theorem ellTowerCq_isFiniteTwoPower (hM81 : MilneEC2Prop81All) (fam : BinaryFamily N)
    (x : Fin fam.b → ZMod 2) (n : ℕ) :
    IsFiniteTwoPower (towerCq (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) n) :=
  towerCq_isFiniteTwoPower (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x))
    (hM81.apply (ellE ℓ (fam.h x)) (k16S (ellFamilyM ℓ fam))) (ellEZ ℓ (fam.h x)) (ellEZ_map ℓ (fam.h x))
    (two_mem_k16S _) (ellE_padicValRat_Δ_k16S ℓ fam x) n

/-- **The comparison bijections at the tower levels** (PROVED: C2's route (d)), from ADT II 2.13(a) and ADT II 2.9 at
`r = 1` at the tower levels. -/
theorem ellHB_of_route_d (hM81 : MilneEC2Prop81All) (hFin : ADTII213aGlobal)
    (hP29 : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) (n : ℕ),
      MilneADTII29Printed (ellFamilyM ℓ fam)
        ((k16SModuleSheaf (ellFamilyM ℓ fam)).obj (towerCq (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) n))
        (galoisSheafLocallyConstant (ellFamilyM ℓ fam) _ (ellTowerCq_isFiniteTwoPower ℓ hM81 fam x n))
        (towerCq (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) n)
        (k16GenericStalk_nonempty (ellFamilyM ℓ fam) _) 1)
    (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) (n : ℕ) :
    EtaleGaloisCqBij (ellFamilyM ℓ fam) (etaleGaloisExactE (ellFamilyM ℓ fam))
      (towerCq (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) n) 1 :=
  etaleGaloisCqBij_one_tower (ellFamilyM ℓ fam) hFin (towerCq (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)))
    (ellTowerCq_isFiniteTwoPower ℓ hM81 fam x) (hP29 fam x) n

/-- The 2.9 binder does not depend on the finiteness proof inside it (proof irrelevance): at two proofs of
`MilneEC2Prop81All` the binders are equal by `rfl`. -/
example (hM81 hM81' : MilneEC2Prop81All) (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) (n : ℕ) :
    MilneADTII29Printed (ellFamilyM ℓ fam)
        ((k16SModuleSheaf (ellFamilyM ℓ fam)).obj (towerCq (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) n))
        (galoisSheafLocallyConstant (ellFamilyM ℓ fam) _ (ellTowerCq_isFiniteTwoPower ℓ hM81 fam x n))
        (towerCq (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) n)
        (k16GenericStalk_nonempty (ellFamilyM ℓ fam) _) 1 =
      MilneADTII29Printed (ellFamilyM ℓ fam)
        ((k16SModuleSheaf (ellFamilyM ℓ fam)).obj (towerCq (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) n))
        (galoisSheafLocallyConstant (ellFamilyM ℓ fam) _ (ellTowerCq_isFiniteTwoPower ℓ hM81' fam x n))
        (towerCq (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) n)
        (k16GenericStalk_nonempty (ellFamilyM ℓ fam) _) 1 := rfl

/-- **The constituent's Kato-side inputs, version 2.6**: version 2.4's (`EllConstituentKatoE`) with the torsion of
Kato's `𝐇²` derived (`htor_of_hmodh`) from the modularity input `hmodh` (Kato 12.4(1) at the twist curve's
newform). -/
structure EllConstituentKatoF (W : KatoNewformRep (Ecurve ℓ))
    (fam : BinaryFamily N) (Z : KatoZetaData W (ellFamilyM ℓ fam)) (x : Fin fam.b → ZMod 2) :
    Prop where
  /-- PRINTED: Ribet, Theorem 3, at the twist. -/
  hRibet : ZInQ.Contrib.MjTorsionFree.RibetVanishing
    (fun g => (concσV (Ecurve ℓ) g).toAddMonoidHom) (ribetH (familySqrt Qb fam x))
  /-- PRINTED: Kato (12.2.1). -/
  h1221 : KatoNAProp1221 (ellFamilyM ℓ fam) (ellTate (Ecurve ℓ) Qb)
    (katoRTTwistRep (Ecurve ℓ) (familyChar Qb fam x))
  /-- PRINTED: Kato (12.2.2). -/
  h1222 : KatoNAProp1222 (ellFamilyM ℓ fam) (ellTate (Ecurve ℓ) Qb)
    (katoRTTwistRep (Ecurve ℓ) (familyChar Qb fam x)) qbConj
  /-- PRINTED (Kato 12.4(1), p. 221) up to the node reading for the twist curve's newform. -/
  hmodh : ZInQ.Contrib.K16KatoModular.KatoModularWith (qtwist (Ecurve ℓ) (fam.h x))
    (ZInQ.Contrib.K16KatoModular.Kato124One (ellFamilyM ℓ fam))
  /-- PRINTED (family `KatoYPrintedCharsDy`, without the link): at the constituent's character. -/
  hPy : KatoYPrintedCharsDyNLR Z (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
    (katoEllD fam x) (ellψ fam x) (ellψ₂ fam x)
    (katoZDDyNat Z (katoEllChiO fam x (ellψ fam x)) (isOpen_ker_katoEllChiO fam x (ellψ fam x))
      (ellψ₂ fam x) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) (ellψ_spec fam x)
      (katoEllD fam x) (ellψ fam x) (fun _ => rfl))
    (Z.spTw (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x))
  /-- PRINTED: the Kato 13.4 node at `χ_o` (lane (a)'s `Kato134TwoTate`). -/
  hnode : ZInQ.Contrib.K16Kato134.Kato134TwoTate (ellFamilyM ℓ fam) (Ecurve ℓ) (ellChiO fam x)
    (isOpen_ker_katoEllChiO fam x (ellψ fam x))
    (katoRTTwistRep_cont _ (isOpen_ker_katoEllChiO fam x (ellψ fam x))) (ellSg fam x W Z)
    (ellTr fam x W)
    (katoZDTwClass Z (ellChiO fam x) (isOpen_ker_katoEllChiO fam x (ellψ fam x))
      (d := katoEllD fam x) (ellψ fam x) (fun _ => rfl))
  /-- PRINTED (family `KatoYPrintedCharsDy`, without the link): at the companion `χ_p = χ_o`. -/
  hPp : KatoYPrintedCharsDyNLR Z (katoEllChiO fam x (ellψ fam x))
    (isOpen_ker_katoEllChiO fam x (ellψ fam x)) (katoEllD fam x) (ellψ fam x) 1
    (katoZDDyNat Z (katoEllChiO fam x (ellψ fam x)) (isOpen_ker_katoEllChiO fam x (ellψ fam x)) 1
      (katoEllChiO fam x (ellψ fam x)) (isOpen_ker_katoEllChiO fam x (ellψ fam x))
      (hfac_dyChar_one (katoEllChiO fam x (ellψ fam x))) (katoEllD fam x) (ellψ fam x)
      (fun _ => rfl))
    (Z.spTw (katoEllChiO fam x (ellψ fam x)) (isOpen_ker_katoEllChiO fam x (ellψ fam x)))
  /-- PRINTED (the same family, without the link): at the companion `χ_m = χ_o · χ₋₄ ∘ κ₈`. -/
  hm : ∃ (χm : Gal(katoGTOmega/ℚ) →* ℤˣ) (hχm : IsOpen (χm.ker : Set Gal(katoGTOmega/ℚ)))
      (hfacm : ∀ σ, χm σ = katoEllChiO fam x (ellψ fam x) σ * katoDyChar chi4Unit σ),
    KatoYPrintedCharsDyNLR Z χm hχm (katoEllD fam x) (ellψ fam x) chi4Unit
      (katoZDDyNat Z (katoEllChiO fam x (ellψ fam x)) (isOpen_ker_katoEllChiO fam x (ellψ fam x))
        chi4Unit χm hχm hfacm (katoEllD fam x) (ellψ fam x) (fun _ => rfl))
      (Z.spTw χm hχm)

/-- **Version 2.6's constituent inputs give version 2.4's** (PROVED): the torsion of Kato's `𝐇²` from `hmodh`
(`htor_of_hmodh`). -/
theorem EllConstituentKatoF.toE {W : KatoNewformRep (Ecurve ℓ)} {fam : BinaryFamily N}
    {Z : KatoZetaData W (ellFamilyM ℓ fam)} {x : Fin fam.b → ZMod 2} (hF : EllConstituentKatoF ℓ W fam Z x) :
    EllConstituentKatoE ℓ W fam Z x :=
  ⟨hF.hRibet, hF.h1221, hF.h1222, fun hc => ZInQ.Contrib.K16KatoTwist.htor_of_hmodh fam x hF.hmodh hc, hF.hPy,
    hF.hnode, hF.hPp, hF.hm⟩

/-- **(3.2) for `E_ℓ`, assembled** (PROVED: assembly; version 2.6, draft). Version 2.5's statement with the binders
listed in the module docstring replaced by the printed statements they are proved from. -/
theorem evenScalar32_Ecurve_v26 [HasDerivedCategory.{w} AddCommGrpCat.{0}]
    (hN : EllPinnedN ℓ N) (hN6 : N.primeFactors ⊆ (6 * ℓ).primeFactors) (hAdm : Adm ℓ)
    (L : CentralNormalization (Ecurve ℓ))
    (hM42b : MilneEC2Cor42bAll)
    (hM81 : MilneEC2Prop81All)
    (hTr : MilneEC2Prop83Tr (ecurveZ ℓ) (ellBadSet ℓ))
    (hRed : MilneEC2Red83 (ecurveZ ℓ) (ellBadSet ℓ))
    (hDeg : MilneEC2Deg46Frob (ecurveZ ℓ) (ellBadSet ℓ))
    (hM2 : MilneADT_I_3_3 2)
    (hM94 : ∀ p : ℕ, ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 (ecurveZ ℓ) p)
    (hRZB : ZInQ.Contrib.K16Kato134IVV.RZB15Cor13 (Ecurve ℓ))
    (hMom' : MomoseCMPotGoodE1')
    (W₀ : ZInQ.Contrib.K16KatoDS.KatoNewformRep₀ (Ecurve ℓ))
    (hDS : ZInQ.Contrib.K16KatoDS.DeligneSerre32)
    (hSix : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2), CorankZero (Ecurve ℓ) (fam.h x) →
      EllSixTermHyp.{w} (h := fam.h x) hN (unusedPrimes fam.support (fam.h x)))
    (cE : ℕ)
    (hFin : ADTII213aGlobal)
    (hP29 : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) (n : ℕ),
      MilneADTII29Printed (ellFamilyM ℓ fam)
        ((k16SModuleSheaf (ellFamilyM ℓ fam)).obj (towerCq (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) n))
        (galoisSheafLocallyConstant (ellFamilyM ℓ fam) _ (ellTowerCq_isFiniteTwoPower ℓ hM81 fam x n))
        (towerCq (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) n)
        (k16GenericStalk_nonempty (ellFamilyM ℓ fam) _) 1)
    (hmain : ∃ F₂ Fbad : PowerSeries ℤ_[2],
      (∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime],
        𝔭.height = 1 →
        algebraMap lamHalf (Localization.AtPrime 𝔭) (lamOf F₂) ≠ 0 ∧
        Module.length (Localization.AtPrime 𝔭) (katoELH2loc ℓ (NeZero.ne ℓ) fam x 𝔭) ≤
          Module.length (Localization.AtPrime 𝔭) (Localization.AtPrime 𝔭 ⧸
            Ideal.span {algebraMap lamHalf (Localization.AtPrime 𝔭) (lamOf F₂)}) ∧
        algebraMap lamHalf (Localization.AtPrime 𝔭) (lamOf Fbad) ≠ 0 ∧
        ∑ q ∈ @Finset.filter (ellCone ℓ fam x 𝔭).ι
            (fun q => katoK16EllType ℓ fam x q = .oldBad)
            (fun _ => instDecidableEqOddPrimeType _ _) Finset.univ,
          Module.length (Localization.AtPrime 𝔭)
            (Localization.AtPrime 𝔭 ⧸ Ideal.span {LinearMap.det ((ellCone ℓ fam x 𝔭).φ q)}) ≤
          Module.length (Localization.AtPrime 𝔭) (Localization.AtPrime 𝔭 ⧸
            Ideal.span {algebraMap lamHalf (Localization.AtPrime 𝔭) (lamOf Fbad)})) ∧
      ∃ K : EllKatoUniform ℓ N (NeZero.ne ℓ) hN L cE,
      K.W = ZInQ.Contrib.K16KatoDS.KatoNewformRep.ofDS W₀ hDS
        (ZInQ.Contrib.K16Kato134IVV.serreOpenImage2_of_rzb (Ecurve ℓ) hRZB)
        (ZInQ.Contrib.K16KatoTwist.ellNoCM_ecurve (ellNoCMOpen_of_printed' hMom')
          (Nat.pos_of_ne_zero (NeZero.ne ℓ)) inferInstance)
        (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ) (two_mem_ellBadSet ℓ) (ellBadSet_padicValRat_Δ ℓ) hTr
        (hM81.apply (Ecurve ℓ) (ellBadSet ℓ)) ∧
      ∀ fam : BinaryFamily N, ∃ (Zl : KatoZetaDataLoc K.W (ellFamilyM ℓ fam) K.Pd) (zl : Zl.ZlocCoord)
        (_hzl : KatoZlocNativeCompat Zl zl) (_hEq : KatoExpStarEquivariant Zl)
        (_hSf1 : Module.finrank ℚ (ellNode Zl zl).Sf = 1 ∧ (ellNode Zl zl).f₀ ≠ 0) (e : ℕ)
        (hK5 : ExpStar.K5Shape K.W.N (familyF fam) e (ellNode Zl zl).c (ellNode Zl zl).ds)
        (hP : KatoNorm812c (ellNode Zl zl)),
        (∀ x, EllConstituentKatoF ℓ K.W fam (ellNode Zl zl) x) ∧
        ∃ (M : AppE.EvenWedgeModel lamHalf fam.b cE)
          (Nn : AppE.EvenNativeModel M Outer.coeLam_mem_lamHalf (Outer.LamGroupRing fam.b)
            (Outer.lamGroupToOuter fam.b)),
          (∀ (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime], 𝔭.height = 1 →
            Nonempty (Nn.InnerDataMF x (Localization.AtPrime 𝔭)
              (Outer.lamGroupToAtPrime lamHalf Outer.coeLam_mem_lamHalf x 𝔭)
              (ellCone ℓ fam x 𝔭).Mj (ellY ℓ K.W fam (ellNode Zl zl) x 𝔭) (ellF ℓ F₂ Fbad fam x 𝔭)
              (ellCone ℓ fam x 𝔭).H2full)) ∧
          (∀ (x : Fin fam.b → ZMod 2) (hcz : CorankZero (Ecurve ℓ) (fam.h x)),
            ∃ Pn : ExpStar.EllKatoCoreNT (ellKatoAtLevel ℓ K (ellFamilyM ℓ fam)) fam x
                (hSix fam x hcz).invv (hSix fam x hcz).invR (hSix fam x hcz).h1' (hSix fam x hcz).hloc'
                (hSix fam x hcz).C (hSix fam x hcz).eM,
            ∃ (hZ : (⟨Pn.Zl, Pn.zl⟩ : Σ Z' : KatoZetaDataLoc K.W (ellFamilyM ℓ fam) K.Pd, Z'.ZlocCoord) = ⟨Zl.withNativeSpTw ellFac, zl⟩)
              (FE : ℤ_[2]) (hFE : (FE : ℚ_[2]) = Pn.FE0)
              (he : ExpStar.NativeExpStarIdentification Pn.toFull (ExpStar.hMk_ellFamilyM rfl hN6))
              (b : (hSix fam x hcz).C.P),
              ((((hSix fam x hcz).C.π b : ↥(LinearMap.ker (hSix fam x hcz).C.ρ)) : (hSix fam x hcz).C.M) =
                (2 : ℤ_[2]) • (ExpStar.ellKatoConstituentOfCmpV2 Pn.toFull (ExpStar.hMk_ellFamilyM rfl hN6) (etaleGaloisExactE (ellFamilyM ℓ fam))
                  (ellHB_of_route_d ℓ hM81 hFin hP29 fam x) (ExpStar.hTr_of_native_zero Pn.toFull (ExpStar.hMk_ellFamilyM rfl hN6) (etaleGaloisExactE (ellFamilyM ℓ fam)) (ellHB_of_route_d ℓ hM81 hFin hP29 fam x) he)
                  (norm812c_of_tie hZ hP) (k5Shape_of_tie hZ hK5) FE hFE
                  (ExpStar.sixTermHyp_HR1_two_smul (hSix fam x hcz))).z) ∧
              Nonempty (Nn.toCommon.CentralAt x (centralSpec x) (hSix fam x hcz).C.P
                (hSix fam x hcz).C.H2p ((hSix fam x hcz).C.a Pn.t₀) b (hSix fam x hcz).C.p₀
                (hSix fam x hcz).C.lH2p))) :
    EvenScalar32 (Ecurve ℓ) N L := by
  obtain ⟨F₂, Fbad, hF, K, -, hfam⟩ := hmain
  refine evenScalar32_Ecurve_v25_noCM ℓ hN hN6 hAdm L hM42b (hM81.apply (Ecurve ℓ) (ellBadSet ℓ))
    (milneEC2Prop83C_of_points (ecurveZ ℓ) (ellBadSet ℓ) hTr hRed hDeg) hM2 hM94
    (ZInQ.Contrib.K16Kato134IVV.serreOpenImage2_of_rzb (Ecurve ℓ) hRZB) (ellNoCMOpen_of_printed' hMom') hSix cE
    (ellHB_of_route_d ℓ hM81 hFin hP29) ⟨F₂, Fbad, hF, K, fun fam => ?_⟩
  obtain ⟨Zl, zl, hzl, hEq, hSf1, e, hK5, hP, hE, M, Nn, hInner, hKx⟩ := hfam fam
  exact ⟨Zl, zl, hzl, hEq, hSf1, e, hK5, hP, fun x => (hE x).toE ℓ, M, Nn, hInner, hKx⟩

end ZInQ.Manuscript.RC.Even.AssembledV2
