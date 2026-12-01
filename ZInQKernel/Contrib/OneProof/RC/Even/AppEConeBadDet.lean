import ZInQKernel.Contrib.OneProof.RC.Even.AppEConeLamLength
import ZInQKernel.Contrib.OneProof.RC.Even.AppEAssembledEll
import ZInQKernel.Contrib.OneProof.K16EllDet
import ZInQKernel.Contrib.OneProof.K16ConcMilneDet

/-!
# Appendix E: bad-place determinants of the elliptic cone

At a place `q` of the elliptic cone the determinant of the local endomorphism `φ q` is the image of
a global Iwasawa element (the bad-place cone determinant of the local coinvariant module).

PROVED:
* `localDet`, `localDet_congr` — the bad-place determinant of a local module depends only on the
  decomposition-group action;
* `gen_det_exists` — for the generic construction, `det (φ v)` is the image of one global element,
  uniformly in the coefficient ring;
* `gen_det_eq_of_ρT_eq` — two characters with the same twisted local representation at `v` give
  the same determinant at `v`;
* `ellDet`, `ellDet_spec`, `ellDet_ne_zero` — the global element attached to a family, a twist and
  a place;
* `ellCone_det_level` — the determinant at a place does not depend on the level used to build the
  cone (kernel defeq);
* `ellDet_eq_of_ρT_eq` — two twists whose local representations at a common prime agree have the
  same global determinant there.

Local instances only. The data-carrying instance arguments of the generic statements are implicit
binders, so specialisations unify them against the concrete cone instead of re-synthesising them.
-/

namespace ZInQ.Manuscript.RC.Even.ConeBad

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.Even ZInQ.Contrib.K16LocalCone
  ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.TwoAdicCohomology
  ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even.Assembled

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra
  katoGapAResidueTowerAlgebra katoGapAResidueAlgebra
  katoGapAΩAlgebra katoGapAΩ_isScalarTower katoGapAΩ'FracAlgebra katoGapAΩ'StrictAlgebra
  katoGapAΩ'_isScalarTowerFrac katoGapAΩ'_isScalarTowerStrict katoGapAΩ_isSeparableHensel
  katoK16ConcΩField katoK16ConcΩ'Field katoK16ConcΩResAlgebra katoK16ConcΩ'FracStrictAlgebra
  katoK16ConcΩ_isSepClosure katoK16ConcΩ'_isSepClosure katoK16ConcΩ_isSepClosed
  katoK16ConcΩ'_isSepClosed k16Place_compactSpace k16Place_t2Space k16Place_totallyDisconnectedSpace
  katoK16ConcGenAcgW katoK16ConcGenModW

attribute [local instance] katoK16Ell_isElliptic K16ConeData.acgW K16ConeData.modW K16ConeData.finι
  Nat.fact_prime_two katoK16EllM_neZero

universe u

/-! ## The local determinant of a coinvariant module -/

section LocalDet

/-- The bad-place cone determinant of the coinvariant module of `T`, for an action `J` of the
decomposition group `D` on `T`. -/
noncomputable def localDet {D : Type u} [Group D] [TopologicalSpace D] (I : Subgroup D) [I.Normal]
    (N' : Subgroup I) (F : I) (T : Type) [AddCommGroup T] [Module ℤ_[2] T]
    [J : DistribMulAction D T] [s : SMulCommClass D ℤ_[2] T] (hq : HasTwoAdicFrobenius N' F)
    (hT : IsTwoAdicDiscrete I T) (Φ : D) (hψN : ∀ m ∈ N', conjInv I Φ m ∈ N') (q : ℕ)
    (hodd : Odd q) (htame : ∀ U : Subgroup I, IsOpen (U : Set I) → F⁻¹ * conjInv I Φ F ^ q ∈ N' ⊔ U)
    (hFr : ∀ (g : I) (t : T), frobTOfAction Φ (conjInv I Φ g • t) = g • frobTOfAction Φ t)
    (σ : cycIwasawaRingˣ) : cycIwasawaRing :=
  badConeDet (↥(invNSub N' T) ⧸ frobRangeSub N' F T)
    (badFrobW I hq hT Φ hψN q hodd htame (frobTOfAction Φ) hFr) σ

/-- The local determinant depends on the decomposition-group action only (PROVED). -/
theorem localDet_congr {D : Type u} [Group D] [TopologicalSpace D] (I : Subgroup D) [I.Normal]
    (N' : Subgroup I) (F : I) (T : Type) [AddCommGroup T] [Module ℤ_[2] T]
    (J₁ J₂ : DistribMulAction D T) (hJ : J₁ = J₂)
    (s₁ : letI := J₁; SMulCommClass D ℤ_[2] T) (s₂ : letI := J₂; SMulCommClass D ℤ_[2] T)
    (hq : HasTwoAdicFrobenius N' F)
    (hT₁ : letI := J₁; IsTwoAdicDiscrete I T) (hT₂ : letI := J₂; IsTwoAdicDiscrete I T) (Φ : D)
    (hψN : ∀ m ∈ N', conjInv I Φ m ∈ N') (q : ℕ) (hodd : Odd q)
    (htame : ∀ U : Subgroup I, IsOpen (U : Set I) → F⁻¹ * conjInv I Φ F ^ q ∈ N' ⊔ U)
    (hFr₁ : letI := J₁;
      ∀ (g : I) (t : T), frobTOfAction Φ (conjInv I Φ g • t) = g • frobTOfAction Φ t)
    (hFr₂ : letI := J₂;
      ∀ (g : I) (t : T), frobTOfAction Φ (conjInv I Φ g • t) = g • frobTOfAction Φ t)
    (σ : cycIwasawaRingˣ) :
    localDet I N' F T (J := J₁) (s := s₁) hq hT₁ Φ hψN q hodd htame hFr₁ σ =
      localDet I N' F T (J := J₂) (s := s₂) hq hT₂ Φ hψN q hodd htame hFr₂ σ := by
  subst hJ
  rfl

end LocalDet

/-! ## The generic construction -/

section Gen

variable {M : ℕ} [NeZero M] {Ω : ↑(oddClosedSupport ℚ M) → Type}
    {i1 : ∀ v, Field (Ω v)} {i2 : ∀ v, Algebra (katoOddPlaceLocalRing ℚ v) (Ω v)}
    {i3 : ∀ v, Algebra (IsLocalRing.ResidueField (katoOddPlaceLocalRing ℚ v)) (Ω v)}
    [i4 : ∀ v, IsScalarTower (katoOddPlaceLocalRing ℚ v)
      (IsLocalRing.ResidueField (katoOddPlaceLocalRing ℚ v)) (Ω v)]
    {Ω' : ↑(oddClosedSupport ℚ M) → Type} {i5 : ∀ v, Field (Ω' v)}
    {i6 : ∀ v, Algebra (FractionRing (katoOddPlaceStrict ℚ v (Ω v))) (Ω' v)}
    {i7 : ∀ v, Algebra (FractionRing (katoOddPlaceLocalRing ℚ v)) (Ω' v)}
    [i8 : ∀ v, IsScalarTower (FractionRing (katoOddPlaceLocalRing ℚ v))
      (FractionRing (katoOddPlaceStrict ℚ v (Ω v))) (Ω' v)]
    {i9 : ∀ v, Algebra (katoOddPlaceStrict ℚ v (Ω v)) (Ω' v)}
    [i10 : ∀ v, IsScalarTower (katoOddPlaceStrict ℚ v (Ω v))
      (FractionRing (katoOddPlaceStrict ℚ v (Ω v))) (Ω' v)]
    [i11 : ∀ v, IsSepClosure (IsLocalRing.ResidueField (katoOddPlaceLocalRing ℚ v)) (Ω v)]
    [i12 : ∀ v, IsSepClosure (FractionRing (katoOddPlaceStrict ℚ v (Ω v))) (Ω' v)]
    [i13 : ∀ v, IsSepClosed (Ω v)]
    [i14 : ∀ v, Algebra.IsSeparable (IsLocalRing.ResidueField (katoOddPlaceHensel ℚ v)) (Ω v)]
    [i15 : ∀ v, IsSepClosed (Ω' v)]

/-- For the generic construction, the determinant at `v` is the image of one global element,
uniformly in the coefficient ring (PROVED). -/
theorem gen_det_exists (E : WeierstrassCurve ℚ) [E.IsElliptic] (χ : Gal(Qb/ℚ) →* ℤˣ)
    (hχ : IsOpen (χ.ker : Set (Gal(Qb/ℚ)))) (v : ↑(oddClosedSupport ℚ M)) :
    ∃ d : cycIwasawaRing, ∀ (R : Type) {_ : CommRing R} {_ : Algebra cycIwasawaRing R}
      {_ : Module.Flat cycIwasawaRing R} (_ : IsDomain R)
      (hR : Function.Injective (algebraMap cycIwasawaRing R)) (h2 : IsUnit (2 : R)),
      LinearMap.det ((katoK16ConeDataConcGen Ω Ω' E χ hχ R hR h2).φ v) =
        algebraMap cycIwasawaRing R d :=
  ⟨_, fun _ _ _ _ _ hR h2 => katoK16ConcGen_det _ _ _ _ hR h2 v⟩

/-- Two characters with the same twisted local representation at `v` give the same determinant at
`v` (PROVED). -/
theorem gen_det_eq_of_ρT_eq (E : WeierstrassCurve ℚ) [E.IsElliptic] (χ₁ χ₂ : Gal(Qb/ℚ) →* ℤˣ)
    (hχ₁ : IsOpen (χ₁.ker : Set (Gal(Qb/ℚ)))) (hχ₂ : IsOpen (χ₂.ker : Set (Gal(Qb/ℚ))))
    (R : Type) {_ : CommRing R} {_ : Algebra cycIwasawaRing R} {_ : Module.Flat cycIwasawaRing R}
    (_ : IsDomain R) (hR : Function.Injective (algebraMap cycIwasawaRing R)) (h2 : IsUnit (2 : R))
    (v : ↑(oddClosedSupport ℚ M))
    (h : katoK16GenρT Ω Ω' E χ₁ v = katoK16GenρT Ω Ω' E χ₂ v) :
    LinearMap.det ((katoK16ConeDataConcGen Ω Ω' E χ₁ hχ₁ R hR h2).φ v) =
      LinearMap.det ((katoK16ConeDataConcGen Ω Ω' E χ₂ hχ₂ R hR h2).φ v) := by
  rw [katoK16ConcGen_det _ _ _ _ hR h2 v, katoK16ConcGen_det _ _ _ _ hR h2 v]
  congr 1
  refine localDet_congr _ _ _ _ _ _ ?_ _ _ _ _ _ _ _ _ _ _ _ _ _
  apply DistribMulAction.ext
  funext g t
  change (katoK16GenρT Ω Ω' E χ₁ v g) t = (katoK16GenρT Ω Ω' E χ₂ v g) t
  rw [h]

end Gen

/-! ## The elliptic cone -/

section Ell

-- reason: unifying the generic cone with the elliptic cone unfolds the level-`M` construction
set_option maxHeartbeats 300000 in
/-- The determinant of the elliptic cone at a place is the image of one global element, uniformly
in the prime `𝔭` (PROVED). -/
theorem ellCone_det_exists (ℓ : ℕ) [NeZero ℓ] {N : ℕ} (fam : BinaryFamily N)
    (x : Fin fam.b → ZMod 2) (q : ↑(oddClosedSupport ℚ (ellFamilyM ℓ fam))) :
    ∃ d : cycIwasawaRing, ∀ (𝔭 : Ideal ↥lamHalf) [𝔭.IsPrime] (q' : (ellCone ℓ fam x 𝔭).ι),
      (q' : ↑(oddClosedSupport ℚ (ellFamilyM ℓ fam))) = q →
      LinearMap.det ((ellCone ℓ fam x 𝔭).φ q') = cycToLocalization 𝔭 d := by
  obtain ⟨d, hd⟩ := gen_det_exists (M := ellFamilyM ℓ fam) (Ω := katoGapAΩ ℚ)
    (Ω' := katoGapAΩ' ℚ)
    (i1 := fun v => katoK16ConcΩField v) (i2 := fun v => katoGapAΩAlgebra ℚ v)
    (i3 := fun v => katoK16ConcΩResAlgebra v) (i5 := fun v => katoK16ConcΩ'Field v)
    (i6 := fun v => katoK16ConcΩ'FracStrictAlgebra v) (i7 := fun v => katoGapAΩ'FracAlgebra ℚ v)
    (i9 := fun v => katoGapAΩ'StrictAlgebra ℚ v)
    (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_quadChar _ _ _) q
  refine ⟨d, fun 𝔭 _ q' hq' => ?_⟩
  subst hq'
  exact hd _ (k16RSide 𝔭).isDomain (k16RSide 𝔭).hR (k16RSide 𝔭).h2

/-- The global determinant attached to a family, a twist and a place. -/
noncomputable def ellDet (ℓ : ℕ) [NeZero ℓ] {N : ℕ} (fam : BinaryFamily N)
    (x : Fin fam.b → ZMod 2) (q : ↑(oddClosedSupport ℚ (ellFamilyM ℓ fam))) : cycIwasawaRing :=
  Classical.choose (ellCone_det_exists ℓ fam x q)

/-- The defining property of `ellDet` (PROVED). -/
theorem ellDet_spec (ℓ : ℕ) [NeZero ℓ] {N : ℕ} (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2)
    (𝔭 : Ideal ↥lamHalf) [𝔭.IsPrime] (q : (ellCone ℓ fam x 𝔭).ι) :
    LinearMap.det ((ellCone ℓ fam x 𝔭).φ q) = cycToLocalization 𝔭 (ellDet ℓ fam x q) :=
  Classical.choose_spec (ellCone_det_exists ℓ fam x q) 𝔭 q rfl

/-- The global determinant is nonzero in every localisation (PROVED). -/
theorem ellDet_ne_zero (ℓ : ℕ) [NeZero ℓ] {N : ℕ} (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2)
    (𝔭 : Ideal ↥lamHalf) [𝔭.IsPrime] (q : (ellCone ℓ fam x 𝔭).ι) :
    cycToLocalization 𝔭 (ellDet ℓ fam x q) ≠ 0 := by
  rw [← ellDet_spec]
  exact katoK16Ell_det_ne_zero ℓ fam x 𝔭 q

/-- The determinant at a prime does not depend on the level used to build the cone (PROVED, kernel
defeq). -/
theorem ellCone_det_level (ℓ : ℕ) [NeZero ℓ] (χ : Gal(Qb/ℚ) →* ℤˣ)
    (hχ : IsOpen (χ.ker : Set (Gal(Qb/ℚ)))) (M₁ M₂ : ℕ) [NeZero M₁] [NeZero M₂]
    (𝔭 : Ideal ↥lamHalf) [𝔭.IsPrime]
    (q₁ : (katoK16ConeDataConcAtPrime (M := M₁) (Ecurve ℓ) χ hχ 𝔭).ι)
    (q₂ : (katoK16ConeDataConcAtPrime (M := M₂) (Ecurve ℓ) χ hχ 𝔭).ι)
    (hq : (q₁ : ↑(oddClosedSupport ℚ M₁)).val = (q₂ : ↑(oddClosedSupport ℚ M₂)).val) :
    LinearMap.det ((katoK16ConeDataConcAtPrime (M := M₁) (Ecurve ℓ) χ hχ 𝔭).φ q₁) =
      LinearMap.det ((katoK16ConeDataConcAtPrime (M := M₂) (Ecurve ℓ) χ hχ 𝔭).φ q₂) := by
  obtain ⟨P, h₁⟩ := q₁
  obtain ⟨P', h₂⟩ := q₂
  dsimp only at hq
  subst hq
  rfl

end Ell

end ZInQ.Manuscript.RC.Even.ConeBad
