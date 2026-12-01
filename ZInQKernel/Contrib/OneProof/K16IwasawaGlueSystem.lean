import ZInQKernel.Contrib.OneProof.K16IwasawaGlueBad
import ZInQKernel.Contrib.OneProof.K16CoeffSheaf
import ZInQKernel.Contrib.OneProof.K16GapAFinal
import ZInQKernel.Contrib.OneProof.K16PlaceFrobLiftLevel

/-! # The K16 cone data over a tensor coefficient system, with the closed Gap A instance

`katoK16ConeDataOfSystem` is `katoK16ConeDataOfGapABad'` with:
* Gap A: `data := katoGapAStrictSectionsDataInst` at every place, so the Gap A structure is
  `katoK16GapAOfClosures Ω Ω'` (`katoK16GapAOfData_inst_eq`, by `rfl`), for any families of
  separable closures `Ω`, `Ω'`;
* the coefficient sheaves `X := coeffX S`, `τ := coeffτ S`, `act := coeffAct S` of a tensor system
  `S = GaloisCoeffSystem.ofTensor A Pc …` (`M_n = A_n ⊗ Pc_n`), with `hc := coeff_hc`,
  `htors := coeff_htors`, `hNfin := coeff_hNfin_all'`, and `ιs`, `hτ`, `hg` from `coeffιs`,
  `coeff_hτ`, `coeff_hg` with `eloc := coeffLocalIsoOfTensor`, `hτloc := coeffOfTensor_hτloc`,
  `hgloc := coeffOfTensor_hgloc` (inputs: inertia trivial on `res Pc_n` (`hPI`), and
  `hact : act n [g] = 1 ⊗ rG n g`), at every deleted odd place via `coeffEmbedding`;
* the L4 level modules `N_{v,n} = res A_n`, `P_{v,n} = descend (res Pc_n)`;
* `q_v = #κ(v)`: odd by `k16Place_q_odd`, hence `q_v² ≠ 1` (`katoK16PlaceQ_sq_ne_one`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open IsLocalRing NumberField
open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.ProcyclicCohomology ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.TwistedCoefficients
  ZInQ.Contrib.K16Finiteness ZInQ.Contrib.K16LocalCone ZInQ.Contrib.TwoAdicCohomology
  ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.EtaleGaloisComparison

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

section PlaceQ

variable (K : Type) [Field K] [NumberField K] {M : ℕ} [NeZero M] (v : oddClosedSupport K M)
  (Ω : Type) [Field Ω] [Algebra (katoOddPlaceLocalRing K v) Ω]
  [Algebra (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsScalarTower (katoOddPlaceLocalRing K v) (ResidueField (katoOddPlaceLocalRing K v)) Ω]

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra

variable (Ω' : Type) [Field Ω'] [Algebra (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (FractionRing (katoOddPlaceLocalRing K v)) Ω']
  [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (katoOddPlaceStrict K v Ω) Ω']
  [IsScalarTower (katoOddPlaceStrict K v Ω) (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsSepClosure (FractionRing (katoOddPlaceStrict K v Ω)) Ω']

/-- `q_v = #κ(v)` as an integer. -/
abbrev katoK16PlaceQ : ℤ := (Nat.card (ResidueField (katoOddPlaceLocalRing K v)) : ℤ)

include Ω Ω' in
theorem katoK16PlaceQ_odd : Odd (katoK16PlaceQ K v) :=
  (Int.odd_coe_nat _).mpr (k16Place_q_odd K v Ω Ω')

include Ω Ω' in
theorem katoK16PlaceQ_sq_ne_one : katoK16PlaceQ K v ^ 2 ≠ 1 := by
  have hodd := k16Place_q_odd K v Ω Ω'
  have hne : Nat.card (ResidueField (katoOddPlaceLocalRing K v)) ≠ 0 := by
    rintro h
    rw [h] at hodd
    exact Nat.not_odd_zero hodd
  have : Finite (ResidueField (katoOddPlaceLocalRing K v)) := Nat.finite_of_card_ne_zero hne
  have h1 : 1 < Nat.card (ResidueField (katoOddPlaceLocalRing K v)) := Finite.one_lt_card
  obtain ⟨m, hm⟩ := hodd
  have h3 : (3 : ℤ) ≤ katoK16PlaceQ K v := by
    have : 3 ≤ Nat.card (ResidueField (katoOddPlaceLocalRing K v)) := by omega
    exact_mod_cast this
  nlinarith

end PlaceQ

section System

variable {K : Type} [Field K] [NumberField K] {M : ℕ} [NeZero M]

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra
  katoGapAResidueTowerAlgebra katoGapAResidueAlgebra

variable {Ω : oddClosedSupport K M → Type} [∀ v, Field (Ω v)]
  [∀ v, Algebra (katoOddPlaceLocalRing K v) (Ω v)]
  [∀ v, Algebra (ResidueField (katoOddPlaceLocalRing K v)) (Ω v)]
  [∀ v, IsScalarTower (katoOddPlaceLocalRing K v) (ResidueField (katoOddPlaceLocalRing K v)) (Ω v)]
  {Ω' : oddClosedSupport K M → Type} [∀ v, Field (Ω' v)]
  [∀ v, Algebra (FractionRing (katoOddPlaceStrict K v (Ω v))) (Ω' v)]
  [∀ v, Algebra (FractionRing (katoOddPlaceLocalRing K v)) (Ω' v)]
  [∀ v, IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v (Ω v))) (Ω' v)]
  [∀ v, Algebra (katoOddPlaceStrict K v (Ω v)) (Ω' v)]
  [∀ v, IsScalarTower (katoOddPlaceStrict K v (Ω v)) (FractionRing (katoOddPlaceStrict K v (Ω v)))
    (Ω' v)]
  [∀ v, IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) (Ω v)]
  [∀ v, IsSepClosure (FractionRing (katoOddPlaceStrict K v (Ω v))) (Ω' v)]
  [∀ v, IsSepClosed (Ω v)] [∀ v, Algebra.IsSeparable (ResidueField (katoOddPlaceHensel K v)) (Ω v)]
  [∀ v, IsSepClosed (Ω' v)]

variable (Ω Ω') in
/-- **The closed Gap A instance is `katoK16GapAOfData` at the strict-sections data** (by `rfl`). -/
theorem katoK16GapAOfData_inst_eq :
    katoK16GapAOfData (fun v => katoGapAStrictSectionsDataInst K v (Ω v) (Ω' v)) =
      katoK16GapAOfClosures (M := M) Ω Ω' :=
  rfl

variable {ΩK : Type} [Field ΩK] [Algebra K ΩK] [IsSepClosed ΩK] [Algebra.IsSeparable K ΩK]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (π : (ΩK ≃ₐ[K] ΩK) →* H) (hπ : Continuous π)
  (A Pc : ℕ → DiscMod H) (τA : ∀ n, A (n + 1) ⟶ A n) (τPc : ∀ n, Pc (n + 1) ⟶ Pc n)
  (actS : ∀ n, cycLevel n →+* End (show DiscreteModCat H from tensObj (A n) (Pc n)))
  (compat : IsCompatAction cycTransition
    (fun n => (show DiscreteModCat H from tensObj (A n) (Pc n)))
    (fun n => tensMap (τA n) (Pc (n + 1)) ≫ tensMapRight (A n) (τPc n)) actS)
  (tors : ∀ n, (2 ^ n : ℕ) • 𝟙 (show DiscreteModCat H from tensObj (A n) (Pc n)) = 0)
  (hPI : ∀ v n, ∀ i ∈ katoOddPlaceI K v (Ω v) (Ω' v),
    (DiscMod.obj ((coeffLocRes (coeffEmbedding v (Ω v) (Ω' v) ΩK) π hπ).obj (Pc n))).ρ i = 1)

/-- The coefficient system `S = A ⊗ Pc`. -/
abbrev katoK16Sys : GaloisCoeffSystem H :=
  GaloisCoeffSystem.ofTensor A Pc τA τPc actS compat tors

/-- `N_{v,n} = res_{D_v} A_n`. -/
abbrev katoK16SysN (v : oddClosedSupport K M) (n : ℕ) : DiscMod (katoOddPlaceD K v (Ω v) (Ω' v)) :=
  (coeffLocRes (coeffEmbedding v (Ω v) (Ω' v) ΩK) π hπ).obj (A n)

/-- `P_{v,n} = res_{D_v} Pc_n`, descended to `D_v ⧸ I_v`. -/
abbrev katoK16SysP (v : oddClosedSupport K M) (n : ℕ) :
    DiscMod (katoOddPlaceD K v (Ω v) (Ω' v) ⧸ katoOddPlaceI K v (Ω v) (Ω' v)) :=
  descendDisc (katoOddPlaceI K v (Ω v) (Ω' v))
    ((coeffLocRes (coeffEmbedding v (Ω v) (Ω' v) ΩK) π hπ).obj (Pc n)) (hPI v n)

/-- **The K16 cone data over a tensor coefficient system with the closed Gap A instance.** -/
def katoK16ConeDataOfSystem
    [∀ n, Finite (ObjectProperty.FullSubcategory.obj
      ((katoK16Sys A Pc τA τPc actS compat tors).mod n)).V]
    [∀ v n, Module.Free ℤ (katoK16SysP π hπ Pc hPI v n).obj.V]
    [∀ v n, Module.Finite ℤ (katoK16SysP π hπ Pc hPI v n).obj.V]
    (rG : ∀ n, CycGroup n → (Pc n ⟶ Pc n))
    (hact : ∀ n (g : CycGroup n), (actS n (MonoidAlgebra.single g 1)).asHom =
      tensMapRight (A n) (rG n g))
    (W : oddClosedSupport K M → Type) [∀ v, AddCommGroup (W v)] [∀ v, Module ℤ_[2] (W v)]
    [∀ v, Module.Finite ℤ_[2] (W v)]
    (h1 : ∀ v n, (subgroupCoh (katoOddPlaceI K v (Ω v) (Ω' v)) 1
      (katoK16SysN π hπ A v n)).obj.V ≃+ W v ⧸ pw (W v) n)
    (eP : ∀ v n, (katoK16SysP π hπ Pc hPI v n).obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (FrW : ∀ v, W v →ₗ[ℤ_[2]] W v)
    (hFrob : ∀ v n (w : (subgroupCoh (katoOddPlaceI K v (Ω v) (Ω' v)) 1
        (katoK16SysN π hπ A v n)).obj.V),
      h1 v n (((subgroupCoh (katoOddPlaceI K v (Ω v) (Ω' v)) 1 (katoK16SysN π hπ A v n)).obj.ρ
        (k16PlaceFrobLift K v (Ω v) (Ω' v) :
          katoOddPlaceD K v (Ω v) (Ω' v) ⧸ katoOddPlaceI K v (Ω v) (Ω' v))).asHom.hom w) =
        pwEndo (FrW v).toAddMonoidHom n (h1 v n w))
    (hP : ∀ v n (p : (katoK16SysP π hπ Pc hPI v n).obj.V), intToLevel n (eP v n
        (((katoK16SysP π hπ Pc hPI v n).obj.ρ (k16PlaceFrobLift K v (Ω v) (Ω' v) :
          katoOddPlaceD K v (Ω v) (Ω' v) ⧸ katoOddPlaceI K v (Ω v) (Ω' v))).asHom.hom p)) =
      seqRingLimProj cycTransition n (((cycFrobUnit (katoK16PlaceQ K v)
          (katoK16PlaceQ_odd K v (Ω v) (Ω' v)))⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
        intToLevel n (eP v n p))
    (hh1 : ∀ v n w, h1 v n (((subgroupCohFunctor (katoOddPlaceI K v (Ω v) (Ω' v)) 1).map
        ((coeffLocRes (coeffEmbedding v (Ω v) (Ω' v) ΩK) π hπ).map (τA n))).hom.hom.hom w) =
      pwTrans (W v) n (h1 v (n + 1) w))
    (hcP : ∀ v n p, eP v n ((descendDiscMap (katoOddPlaceI K v (Ω v) (Ω' v)) (hPI v (n + 1))
        (hPI v n) ((coeffLocRes (coeffEmbedding v (Ω v) (Ω' v) ΩK) π hπ).map
          (τPc n))).hom.hom.hom p) = intGroupReduction n (eP v (n + 1) p))
    (hrmul : ∀ v n g p, eP v n ((descendDiscMap (katoOddPlaceI K v (Ω v) (Ω' v)) (hPI v n)
        (hPI v n) ((coeffLocRes (coeffEmbedding v (Ω v) (Ω' v) ΩK) π hπ).map
          (rG n g))).hom.hom.hom p) = eP v n p * MonoidAlgebra.single g 1)
    (hrank : ∀ v, Module.finrank ℤ_[2] (badFree (W v)) ≤ 2)
    (R : Type) [CommRing R] [IsDomain R] [Algebra cycIwasawaRing R] [Module.Flat cycIwasawaRing R]
    (hR : Function.Injective (algebraMap cycIwasawaRing R)) (h2 : IsUnit (2 : R)) :
    K16ConeData R :=
  katoK16ConeDataOfGapABad' (X := coeffX ΩK π hπ (katoK16Sys A Pc τA τPc actS compat tors))
    (τ := coeffτ ΩK π hπ (katoK16Sys A Pc τA τPc actS compat tors))
    (act := coeffAct ΩK π hπ (katoK16Sys A Pc τA τPc actS compat tors))
    W (fun v => katoGapAStrictSectionsDataInst K v (Ω v) (Ω' v))
    (katoK16SysP π hπ Pc hPI) (katoK16SysN π hπ A)
    (fun v n g => descendDiscMap (katoOddPlaceI K v (Ω v) (Ω' v)) (hPI v n) (hPI v n)
      ((coeffLocRes (coeffEmbedding v (Ω v) (Ω' v) ΩK) π hπ).map (rG n g)))
    (fun v n => (coeffLocRes (coeffEmbedding v (Ω v) (Ω' v) ΩK) π hπ).map (τA n))
    (fun v n => descendDiscMap (katoOddPlaceI K v (Ω v) (Ω' v)) (hPI v (n + 1)) (hPI v n)
      ((coeffLocRes (coeffEmbedding v (Ω v) (Ω' v) ΩK) π hπ).map (τPc n)))
    h1 eP FrW (fun v => katoK16PlaceQ K v) (fun v => katoK16PlaceQ_odd K v (Ω v) (Ω' v))
    hFrob hP hh1 hcP hrmul
    (fun v n => coeffιs (coeffEmbedding v (Ω v) (Ω' v) ΩK) coeff_hGS π hπ
      (katoK16Sys A Pc τA τPc actS compat tors) (katoOddPlaceI K v (Ω v) (Ω' v))
      (katoK16SysP π hπ Pc hPI v) (katoK16SysN π hπ A v)
      (fun n => coeffLocalIsoOfTensor (coeffEmbedding v (Ω v) (Ω' v) ΩK) π hπ
        (katoOddPlaceI K v (Ω v) (Ω' v)) (A n) (Pc n) (hPI v n)) n)
    (fun v n => coeff_hτ (coeffEmbedding v (Ω v) (Ω' v) ΩK) coeff_hGS π hπ
      (katoK16Sys A Pc τA τPc actS compat tors) (katoOddPlaceI K v (Ω v) (Ω' v))
      (katoK16SysP π hπ Pc hPI v) (katoK16SysN π hπ A v)
      (fun n => (coeffLocRes (coeffEmbedding v (Ω v) (Ω' v) ΩK) π hπ).map (τA n))
      (fun n => descendDiscMap (katoOddPlaceI K v (Ω v) (Ω' v)) (hPI v (n + 1)) (hPI v n)
        ((coeffLocRes (coeffEmbedding v (Ω v) (Ω' v) ΩK) π hπ).map (τPc n)))
      (fun n => coeffLocalIsoOfTensor (coeffEmbedding v (Ω v) (Ω' v) ΩK) π hπ
        (katoOddPlaceI K v (Ω v) (Ω' v)) (A n) (Pc n) (hPI v n))
      (coeffOfTensor_hτloc (coeffEmbedding v (Ω v) (Ω' v) ΩK) π hπ
        (katoOddPlaceI K v (Ω v) (Ω' v)) A Pc τA τPc actS compat tors (hPI v)) n)
    (fun v n g => coeff_hg (coeffEmbedding v (Ω v) (Ω' v) ΩK) coeff_hGS π hπ
      (katoK16Sys A Pc τA τPc actS compat tors) (katoOddPlaceI K v (Ω v) (Ω' v))
      (katoK16SysP π hπ Pc hPI v) (katoK16SysN π hπ A v)
      (fun n g => descendDiscMap (katoOddPlaceI K v (Ω v) (Ω' v)) (hPI v n) (hPI v n)
        ((coeffLocRes (coeffEmbedding v (Ω v) (Ω' v) ΩK) π hπ).map (rG n g)))
      (fun n => coeffLocalIsoOfTensor (coeffEmbedding v (Ω v) (Ω' v) ΩK) π hπ
        (katoOddPlaceI K v (Ω v) (Ω' v)) (A n) (Pc n) (hPI v n))
      (coeffOfTensor_hgloc (coeffEmbedding v (Ω v) (Ω' v) ΩK) π hπ
        (katoOddPlaceI K v (Ω v) (Ω' v)) A Pc τA τPc actS compat tors (hPI v) rG hact) n g)
    (coeff_hc ΩK π hπ (katoK16Sys A Pc τA τPc actS compat tors))
    (coeff_htors ΩK π hπ (katoK16Sys A Pc τA τPc actS compat tors))
    (coeff_hNfin_all' π hπ (katoK16Sys A Pc τA τPc actS compat tors))
    (fun v => katoK16PlaceQ_sq_ne_one K v (Ω v) (Ω' v)) hrank R hR h2

end System

end ZInQ.Manuscript.RC.KatoSupport
