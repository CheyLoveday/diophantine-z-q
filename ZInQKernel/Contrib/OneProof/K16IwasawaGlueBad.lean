import ZInQKernel.Contrib.OneProof.K16IwasawaGlueApproxGapA
import ZInQKernel.Contrib.OneProof.K16BadPlaceApproxTwist
import ZInQKernel.Contrib.OneProof.K16PlaceFrobLift
import ZInQKernel.Contrib.OneProof.K16CurveInputs
import ZInQKernel.Contrib.OneProof.K16BadDetForm
import ZInQKernel.Contrib.OneProof.K16BadPlaceApproxLam

/-! # K16 cone data with L4 edition 6's level maps at every deleted odd place

`katoK16ConeDataOfGapABad'` instantiates `katoK16ConeDataOfGapAApprox'` with:
* `μ v n := badTwistLevel` (L4 edition 6) at every deleted odd place, with `μfrob :=
  badTwistLevel_frob_sub` and `μtrans := badTwistLevel_trans`;
* the kernel and cokernel bounds `kerB`, `kerC`, `cokB`, `cokC` from `badTwistLevel_ker`,
  `badTwistLevel_surjective` and `badTwistLevel_frob_sub` (snake lemma, `apxSnake_*`) at the uniform
  exponent `k = max_v torsExp W_v` (`katoK16TorsExpMax`, `le_katoK16TorsExpMax`);
* `Φ v := k16PlaceFrobLift`, with `hΦ := k16PlaceFrobLift_mk`;
* the cone at `v`: `badFreeIdx W_v`, `badFree W_v`, `badFreeBasis W_v`, `badFreeFr W_v FrW_v`, and
  `σ_v = cycFrobUnit q_v hq_v`;
* `hφ` from the determinant form `badDetForm` (`det(cycCone) = 1 − a σ⁻¹ + c σ⁻²`) through
  `cycFrob_D_ne_zero` (`cycCone_hφ_of_detForm`), for a domain `R` into which `Λ` injects.
* `katoK16CurveInputs_hφ_inactive`: what `K16CurveInputs` supplies at a single good inactive place
  (`inactive_hφ_ofCurve`), for the cone of `inactiveFr` on `T`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open IsLocalRing NumberField Polynomial
open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.ProcyclicCohomology ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.TwistedCoefficients
  ZInQ.Contrib.K16Finiteness ZInQ.Contrib.K16LocalCone ZInQ.Contrib.TwoAdicCohomology

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

section Snake

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (g : X →+ Y) (f : X →+ X) (ψ : Y →+ Y)
  (hc : ∀ x, g (f x) = -ψ (g x)) {a k : ℕ} (hak : a ≤ k)
  (hker : ∀ x, g x = 0 → (2 ^ a : ℕ) • x = 0) (hsurj : Function.Surjective g)

omit [AddCommGroup Y] in
include hak in
theorem two_pow_nsmul_of_le' {x : X} (h : (2 ^ a : ℕ) • x = 0) : (2 ^ k : ℕ) • x = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hak
  rw [pow_add, mul_nsmul, h, nsmul_zero]

include hak hker in
theorem apxSnake_kerB (y : X) (_hy : f y = 0) (hg : g y = 0) : (2 ^ k : ℕ) • y = 0 :=
  two_pow_nsmul_of_le' hak (hker y hg)

include hc hak hker hsurj in
theorem apxSnake_kerC (z : Y) (hz : ψ z = 0) : ∃ y, f y = 0 ∧ g y = (2 ^ k : ℕ) • z := by
  obtain ⟨x, rfl⟩ := hsurj z
  refine ⟨(2 ^ k : ℕ) • x, ?_, map_nsmul g _ x⟩
  rw [map_nsmul]
  exact two_pow_nsmul_of_le' hak (hker _ (by rw [hc, hz, neg_zero]))

include hc hak hker hsurj in
theorem apxSnake_cokB (y : X) (hy : ∃ w, ψ w = g y) : ∃ y', f y' = (2 ^ k : ℕ) • y := by
  obtain ⟨w, hw⟩ := hy
  obtain ⟨x, rfl⟩ := hsurj w
  have h0 : g (y + f x) = 0 := by rw [map_add, hc, ← hw, add_neg_cancel]
  have h1 := two_pow_nsmul_of_le' hak (hker _ h0)
  refine ⟨-((2 ^ k : ℕ) • x), ?_⟩
  rw [map_neg, map_nsmul, eq_comm, ← add_eq_zero_iff_eq_neg, ← nsmul_add]
  exact h1

include hsurj in
theorem apxSnake_cokC (z : Y) : ∃ y, (2 ^ k : ℕ) • z - g y = 0 := by
  obtain ⟨y, hy⟩ := hsurj ((2 ^ k : ℕ) • z)
  exact ⟨y, by rw [hy, sub_self]⟩

end Snake

section DetForm

/-- **`hφ` from the determinant form** `det(cycCone) = 1 − a σ⁻¹ + c σ⁻²` with
`σ = cycFrobUnit q hq` (`cycFrob_D_ne_zero`), for a domain `R` into which `Λ` injects. -/
theorem cycCone_hφ_of_detForm {V : Type} [AddCommGroup V] [Module ℤ_[2] V] [Module.Free ℤ_[2] V]
    [Module.Finite ℤ_[2] V] (Fr : V →ₗ[ℤ_[2]] V) (q : ℤ) (hq : Odd q) (hq1 : q ^ 2 ≠ 1)
    (hdet : ∃ a c : ℤ_[2], LinearMap.det (cycCone Fr (cycFrobUnit q hq)) =
      1 - algebraMap ℤ_[2] cycIwasawaRing a *
        (((cycFrobUnit q hq)⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) +
      algebraMap ℤ_[2] cycIwasawaRing c *
        (((cycFrobUnit q hq)⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) ^ 2)
    (R : Type) [CommRing R] [IsDomain R] [Algebra cycIwasawaRing R]
    (hR : Function.Injective (algebraMap cycIwasawaRing R)) :
    Function.Injective ((cycCone Fr (cycFrobUnit q hq)).baseChange R) := by
  obtain ⟨a, c, h⟩ := hdet
  have hne : LinearMap.det (cycCone Fr (cycFrobUnit q hq)) ≠ 0 := by
    rw [h]
    exact cycFrob_D_ne_zero q hq hq1 a c
  have hdetR : LinearMap.det ((cycCone Fr (cycFrobUnit q hq)).baseChange R) ≠ 0 := by
    rw [LinearMap.det_baseChange]
    exact (map_ne_zero_iff _ hR).mpr hne
  exact (ZInQ.Manuscript.RC.K16Shapiro.injective_iff_det_ne_zero _).mpr hdetR

end DetForm

section Bad

variable {K : Type} [Field K] [NumberField K] {M : ℕ} [NeZero M]
  {X : ℕ → EtaleAb (k16U K M)} {τ : ∀ n, X (n + 1) ⟶ X n}
  {act : ∀ n, cycLevel n →+* End (X n)}

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra
  katoGapAResidueTowerAlgebra katoGapAResidueAlgebra

/-- The odd places form a finite type. -/
local instance katoK16BadOddFintype : Fintype (oddClosedSupport K M) := Fintype.ofFinite _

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
  (W : oddClosedSupport K M → Type) [∀ v, AddCommGroup (W v)] [∀ v, Module ℤ_[2] (W v)]
  [∀ v, Module.Finite ℤ_[2] (W v)]

/-- **The uniform exponent** `max_v torsExp W_v` over the finitely many deleted odd places. -/
def katoK16TorsExpMax : ℕ := Finset.univ.sup fun v => torsExp (W v)

theorem le_katoK16TorsExpMax (v : oddClosedSupport K M) : torsExp (W v) ≤ katoK16TorsExpMax W :=
  Finset.le_sup (f := fun v => torsExp (W v)) (Finset.mem_univ v)

variable (data : ∀ v, KatoGapAStrictSectionsData K v (Ω v) (Ω' v))
  (P : ∀ v, ℕ → DiscMod (katoOddPlaceD K v (Ω v) (Ω' v) ⧸ katoOddPlaceI K v (Ω v) (Ω' v)))
  [∀ v n, Module.Free ℤ (P v n).obj.V] [∀ v n, Module.Finite ℤ (P v n).obj.V]
  (N : ∀ v, ℕ → DiscMod (katoOddPlaceD K v (Ω v) (Ω' v)))
  (rmul : ∀ v n, CycGroup n → (P v n ⟶ P v n))
  (πN : ∀ v n, N v (n + 1) ⟶ N v n) (πP : ∀ v n, P v (n + 1) ⟶ P v n)
  (h1 : ∀ v n, (subgroupCoh (katoOddPlaceI K v (Ω v) (Ω' v)) 1 (N v n)).obj.V ≃+ W v ⧸ pw (W v) n)
  (eP : ∀ v n, (P v n).obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
  (FrW : ∀ v, W v →ₗ[ℤ_[2]] W v) (q : oddClosedSupport K M → ℤ) (hq : ∀ v, Odd (q v))
  (hFrob : ∀ v n (w : (subgroupCoh (katoOddPlaceI K v (Ω v) (Ω' v)) 1 (N v n)).obj.V),
    h1 v n (((subgroupCoh (katoOddPlaceI K v (Ω v) (Ω' v)) 1 (N v n)).obj.ρ
      (k16PlaceFrobLift K v (Ω v) (Ω' v) :
        katoOddPlaceD K v (Ω v) (Ω' v) ⧸ katoOddPlaceI K v (Ω v) (Ω' v))).asHom.hom w) =
      pwEndo (FrW v).toAddMonoidHom n (h1 v n w))
  (hP : ∀ v n (p : (P v n).obj.V), intToLevel n (eP v n (((P v n).obj.ρ
      (k16PlaceFrobLift K v (Ω v) (Ω' v) :
        katoOddPlaceD K v (Ω v) (Ω' v) ⧸ katoOddPlaceI K v (Ω v) (Ω' v))).asHom.hom p)) =
    seqRingLimProj cycTransition n (((cycFrobUnit (q v) (hq v))⁻¹ : cycIwasawaRingˣ) :
      cycIwasawaRing) * intToLevel n (eP v n p))
  (hh1 : ∀ v n w, h1 v n (((subgroupCohFunctor (katoOddPlaceI K v (Ω v) (Ω' v)) 1).map
      (πN v n)).hom.hom.hom w) = pwTrans (W v) n (h1 v (n + 1) w))
  (hcP : ∀ v n p, eP v n ((πP v n).hom.hom.hom p) = intGroupReduction n (eP v (n + 1) p))

/-- L4's twisted level map at `v`, level `n`. -/
abbrev katoK16BadLevel (v : oddClosedSupport K M) (n : ℕ) :
    (subgroupCoh (katoOddPlaceI K v (Ω v) (Ω' v)) 1
      (levelTwist (katoOddPlaceI K v (Ω v) (Ω' v)) (P v n) (N v n))).obj.V →+
      cycConeLevel (badFreeIdx (W v)) n :=
  badTwistLevel (katoOddPlaceI K v (Ω v) (Ω' v)) (P v n) n (N v n) (h1 v n) (eP v n)

omit [∀ v, IsSepClosed (Ω v)] [∀ v, Algebra.IsSeparable (ResidueField (katoOddPlaceHensel K v)) (Ω v)]
  [∀ v, IsSepClosed (Ω' v)] in
include hFrob hP in
theorem katoK16BadLevel_frob (v : oddClosedSupport K M) (n : ℕ) (y) :
    katoK16BadLevel W P N h1 eP v n (((subgroupCoh (katoOddPlaceI K v (Ω v) (Ω' v)) 1
      (levelTwist (katoOddPlaceI K v (Ω v) (Ω' v)) (P v n) (N v n))).obj.ρ
        (k16PlaceFrobLift K v (Ω v) (Ω' v) :
          katoOddPlaceD K v (Ω v) (Ω' v) ⧸ katoOddPlaceI K v (Ω v) (Ω' v))).asHom.hom y - y) =
      -(cycConeN (badFreeBasis (W v)) (badFreeFr (W v) (FrW v)) (cycFrobUnit (q v) (hq v)) n
        (katoK16BadLevel W P N h1 eP v n y)) :=
  badTwistLevel_frob_sub (katoOddPlaceI K v (Ω v) (Ω' v)) (P v n) n (N v n) (h1 v n) (eP v n)
    (k16PlaceFrobLift K v (Ω v) (Ω' v)) (FrW v) (cycFrobUnit (q v) (hq v)) (hFrob v n) (hP v n) y

/-- `Φ − 1` on L4's level module at the canonical Frobenius lift. -/
abbrev katoK16BadFrobSub (v : oddClosedSupport K M) (n : ℕ) :=
  ((frobSub _ (k16PlaceFrobLift K v (Ω v) (Ω' v) :
      katoOddPlaceD K v (Ω v) (Ω' v) ⧸ katoOddPlaceI K v (Ω v) (Ω' v))).app
    (subgroupCoh (katoOddPlaceI K v (Ω v) (Ω' v)) 1
      (levelTwist (katoOddPlaceI K v (Ω v) (Ω' v)) (P v n) (N v n)))).hom

omit [∀ v, IsSepClosed (Ω v)] [∀ v, Algebra.IsSeparable (ResidueField (katoOddPlaceHensel K v)) (Ω v)]
  [∀ v, IsSepClosed (Ω' v)] in
include hFrob hP in
theorem katoK16BadLevel_frob' (v : oddClosedSupport K M) (n : ℕ) (y) :
    katoK16BadLevel W P N h1 eP v n (katoK16BadFrobSub P N v n y) =
      -(cycConeN (badFreeBasis (W v)) (badFreeFr (W v) (FrW v)) (cycFrobUnit (q v) (hq v)) n
        (katoK16BadLevel W P N h1 eP v n y)) :=
  katoK16BadLevel_frob W P N h1 eP FrW q hq hFrob hP v n y

omit [∀ v, IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v (Ω v))) (Ω' v)]
  [∀ v, IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) (Ω v)] [∀ v, IsSepClosed (Ω v)]
  [∀ v, Algebra.IsSeparable (ResidueField (katoOddPlaceHensel K v)) (Ω v)]
  [∀ v, IsSepClosed (Ω' v)] in
theorem katoK16BadLevel_ker (v : oddClosedSupport K M) (n : ℕ) (y)
    (hy : katoK16BadLevel W P N h1 eP v n y = 0) : (2 ^ torsExp (W v) : ℕ) • y = 0 :=
  badTwistLevel_ker (katoOddPlaceI K v (Ω v) (Ω' v)) (P v n) n (N v n) (h1 v n) (eP v n) y hy

/-- **The K16 cone data with L4 edition 6's level maps at every deleted odd place**, the Gap A
instance, no `FinitenessLiterature`. -/
def katoK16ConeDataOfGapABad'
    (hrmul : ∀ v n g p, eP v n ((rmul v n g).hom.hom.hom p) = eP v n p * MonoidAlgebra.single g 1)
    (ιs : ∀ v n, (katoGapANFunctor K v (Ω v) (Ω' v)).obj (X n) ≅
      levelTwist (katoOddPlaceI K v (Ω v) (Ω' v)) (P v n) (N v n))
    (hτ : ∀ v n, (katoGapANFunctor K v (Ω v) (Ω' v)).map (τ n) ≫ (ιs v n).hom =
      (ιs v (n + 1)).hom ≫ levelTwistMap (katoOddPlaceI K v (Ω v) (Ω' v)) (πN v n) (πP v n))
    (hg : ∀ v n g, (katoGapANFunctor K v (Ω v) (Ω' v)).map (act n (MonoidAlgebra.single g 1)).asHom ≫
        (ιs v n).hom =
      (ιs v n).hom ≫ tensMapRight (N v n)
        ((inflationFunctor (katoOddPlaceI K v (Ω v) (Ω' v))).map (rmul v n g)))
    (hc : IsCompatAction cycTransition X τ act)
    (htors : ∀ n, ∃ k : ℕ, (2 ^ k : ℕ) • 𝟙 (X n) = 0)
    (hNfin : ∀ v n, Finite ((katoGapANFunctor K v (Ω v) (Ω' v)).obj (X n)).obj.V)
    (hq1 : ∀ v, q v ^ 2 ≠ 1)
    (hrank : ∀ v, Module.finrank ℤ_[2] (badFree (W v)) ≤ 2)
    (R : Type) [CommRing R] [IsDomain R] [Algebra cycIwasawaRing R] [Module.Flat cycIwasawaRing R]
    (hR : Function.Injective (algebraMap cycIwasawaRing R)) (h2 : IsUnit (2 : R)) :
    K16ConeData R :=
  katoK16ConeDataOfGapAApprox' (κ := fun v => badFreeIdx (W v)) (Wb := fun v => badFree (W v))
    (b := fun v => badFreeBasis (W v)) (Fr := fun v => badFreeFr (W v) (FrW v))
    (σ := fun v => cycFrobUnit (q v) (hq v)) (k := katoK16TorsExpMax W)
    data P N rmul πN πP (fun v => k16PlaceFrobLift K v (Ω v) (Ω' v))
    (fun v => k16PlaceFrobLift_mk K v (Ω v) (Ω' v))
    (katoK16BadLevel W P N h1 eP) (katoK16BadLevel_frob W P N h1 eP FrW q hq hFrob hP)
    (fun v n g y => badTwistLevel_groupAct (katoOddPlaceI K v (Ω v) (Ω' v)) (P v n) n (N v n)
      (h1 v n) (eP v n) (rmul v n) (hrmul v n) g y)
    (fun v n y => badTwistLevel_trans (katoOddPlaceI K v (Ω v) (Ω' v)) n (πN v n) (πP v n)
      (h1 v n) (h1 v (n + 1)) (eP v n) (eP v (n + 1)) (hh1 v n) (hcP v n) y)
    (fun v n y hy hl => apxSnake_kerB (katoK16BadLevel W P N h1 eP v n) (katoK16BadFrobSub P N v n)
      (le_katoK16TorsExpMax W v) (katoK16BadLevel_ker W P N h1 eP v n) y hy hl)
    (fun v n z hz => apxSnake_kerC (katoK16BadLevel W P N h1 eP v n) (katoK16BadFrobSub P N v n)
      (cycConeN (badFreeBasis (W v)) (badFreeFr (W v) (FrW v)) (cycFrobUnit (q v) (hq v))
        n).toAddMonoidHom
      (katoK16BadLevel_frob' W P N h1 eP FrW q hq hFrob hP v n) (le_katoK16TorsExpMax W v)
      (katoK16BadLevel_ker W P N h1 eP v n)
      (badTwistLevel_surjective (katoOddPlaceI K v (Ω v) (Ω' v)) (P v n) n (N v n) (h1 v n)
        (eP v n)) z hz)
    (fun v n y hy => apxSnake_cokB (katoK16BadLevel W P N h1 eP v n) (katoK16BadFrobSub P N v n)
      (cycConeN (badFreeBasis (W v)) (badFreeFr (W v) (FrW v)) (cycFrobUnit (q v) (hq v))
        n).toAddMonoidHom
      (katoK16BadLevel_frob' W P N h1 eP FrW q hq hFrob hP v n) (le_katoK16TorsExpMax W v)
      (katoK16BadLevel_ker W P N h1 eP v n)
      (badTwistLevel_surjective (katoOddPlaceI K v (Ω v) (Ω' v)) (P v n) n (N v n) (h1 v n)
        (eP v n)) y hy)
    (fun v n z => by
      obtain ⟨y, hy⟩ := apxSnake_cokC (k := katoK16TorsExpMax W) (katoK16BadLevel W P N h1 eP v n)
        (badTwistLevel_surjective (katoOddPlaceI K v (Ω v) (Ω' v)) (P v n) n (N v n) (h1 v n)
          (eP v n)) z
      exact ⟨y, by rw [hy]; exact Submodule.zero_mem _⟩)
    ιs hτ hg hc htors hNfin R h2
    (fun v => cycCone_hφ_of_detForm (badFreeFr (W v) (FrW v)) (q v) (hq v) (hq1 v)
      (badDetForm (W v) (FrW v) (cycFrobUnit (q v) (hq v)) (hrank v)) R hR)

end Bad

section Curve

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

omit [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
  (FractionRing (katoOddPlaceStrict K v Ω)) Ω'] in
/-- **`hφ` at a good inactive place from `K16CurveInputs`** (`inactive_hφ_ofCurve`), for the cone
of `inactiveFr Fr₀ χq qinv` on `T` at `σ = cycFrobUnit q hq`. -/
theorem katoK16CurveInputs_hφ_inactive {T : Type} [AddCommGroup T] [Module ℤ_[2] T]
    [Module.Free ℤ_[2] T] [Module.Finite ℤ_[2] T]
    {ρT : katoOddPlaceD K v Ω Ω' →* AddMonoid.End T} {Fr₀ : T →ₗ[ℤ_[2]] T} {a : ℤ} {qq : ℕ}
    {Φ : katoOddPlaceD K v Ω Ω'} {good active : Prop} {ε : katoOddPlaceD K v Ω Ω' →* ℤˣ}
    (h : K16CurveInputs K v Ω Ω' ρT Fr₀ a qq Φ good active ε) (hg : good)
    (b : Module.Basis (Fin 2) ℤ_[2] T) (χq qinv : ℤ_[2]) (hχ : χq ^ 2 = 1)
    (hqinv : (qq : ℤ_[2]) * qinv = 1) (hq : Odd (qq : ℤ)) (hq1 : (qq : ℤ) ^ 2 ≠ 1)
    (R : Type) [CommRing R] [IsDomain R] [Algebra cycIwasawaRing R]
    (hR : Function.Injective (algebraMap cycIwasawaRing R)) :
    Function.Injective
      ((cycCone (inactiveFr Fr₀ χq qinv) (cycFrobUnit (qq : ℤ) hq)).baseChange R) :=
  inactive_hφ_ofCurve h hg b χq qinv hχ hqinv hq hq1 R hR

end Curve

end ZInQ.Manuscript.RC.KatoSupport
