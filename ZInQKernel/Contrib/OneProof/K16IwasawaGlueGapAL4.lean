import ZInQKernel.Contrib.OneProof.K16IwasawaGlueGapA

/-! # The level data at the places of `ι` from L4 and the Gap A instance

For `q ∈ ι` with odd place `v_q = part.symm (inl q)`, the decomposition group
`D_q = katoOddPlaceD` is compact (`katoOddPlaceD_compact`), Hausdorff (`katoOddPlaceD_t2`) and
totally disconnected (`katoOddPlaceD_totallyDisconnected`), so L4's level identifications apply
with `D_q`, `I_q = katoOddPlaceI`.

`katoK16LevelCycDataOfGapA` builds `K16LevelCycData` for `katoK16GapAOfData data` from:
* L4's level data at each `q ∈ ι` (`P`, `N`, `eN`, `eP`, `rmul`, the tame Frobenius data, the
  transitions `πN`, `πP`);
* a lift `Φ q` of `katoOddPlaceFrob`;
* identifications `ιs q n : N_{v_q}(X n) ≅ levelTwist I_q P_{q,n} N_{q,n}` of the generic stalk of
  `X n` with L4's coefficient module, compatible with the transitions (`hτ`) and with the group
  elements (`hg`: the generic stalk of `act n [g]` is `1 ⊗ rmul g`).
The fields `frob`, `trans` come from L4 (`K16LevelCycData.ofL4`), `linear` from
`katoK16LevelCycOfL4_linear` (the global half `hg` plus L4's `levelCycEquiv_lamSmul`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open IsLocalRing NumberField
open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.ProcyclicCohomology ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.TwistedCoefficients
  ZInQ.Contrib.K16Finiteness ZInQ.Contrib.K16LocalCone ZInQ.Contrib.TwoAdicCohomology

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

section Profinite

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

omit [Algebra (katoOddPlaceStrict K v Ω) Ω']
  [IsScalarTower (katoOddPlaceStrict K v Ω) (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω] in
include Ω in
/-- `Ω'` is a separable closure of `Frac O_v`. -/
theorem katoOddPlace_isSepClosure :
    IsSepClosure (FractionRing (katoOddPlaceLocalRing K v)) Ω' :=
  StrictHenselizationGalois.isSepClosure (katoOddPlaceLocalRing K v) Ω
    (FractionRing (katoOddPlaceLocalRing K v)) (FractionRing (katoOddPlaceStrict K v Ω)) Ω'

omit [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω] in
/-- `D_v` is Hausdorff. -/
theorem katoOddPlaceD_t2 : T2Space (katoOddPlaceD K v Ω Ω') :=
  have := katoOddPlace_isSepClosure K v Ω Ω'
  have : T2Space Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v)) := krullTopology_t2
  inferInstance

omit [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω] in
/-- `D_v` is totally disconnected (the Galois group is profinite). -/
theorem katoOddPlaceD_totallyDisconnected : TotallyDisconnectedSpace (katoOddPlaceD K v Ω Ω') :=
  have := katoOddPlace_isSepClosure K v Ω Ω'
  have : TotallyDisconnectedSpace Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v)) :=
    (InfiniteGalois.continuousMulEquivToLimit (FractionRing (katoOddPlaceLocalRing K v))
      Ω').toHomeomorph.symm.totallyDisconnectedSpace
  inferInstance

omit [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω] in
/-- `D_v` is compact. -/
theorem katoOddPlaceD_compact : CompactSpace (katoOddPlaceD K v Ω Ω') :=
  StrictHenselizationGalois.compactSpace_decomp (katoOddPlaceLocalRing K v) Ω
    (FractionRing (katoOddPlaceLocalRing K v)) (FractionRing (katoOddPlaceStrict K v Ω)) Ω'

end Profinite

section LevelData

variable {K : Type} [Field K] [NumberField K] {M : ℕ} [NeZero M]
  {X : ℕ → EtaleAb (k16U K M)} {τ : ∀ n, X (n + 1) ⟶ X n}
  {act : ∀ n, cycLevel n →+* End (X n)}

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
  [∀ v, IsSepClosed (Ω' v)] (data : ∀ v, KatoGapAStrictSectionsData K v (Ω v) (Ω' v))
  {ι Act : Type} (part : oddClosedSupport K M ≃ ι ⊕ Act)
  {κι : ι → Type} [∀ q, Fintype (κι q)] [∀ q, DecidableEq (κι q)] {Wb : ι → Type}
  [∀ q, AddCommGroup (Wb q)] [∀ q, Module ℤ_[2] (Wb q)]
  {b : ∀ q, Module.Basis (κι q) ℤ_[2] (Wb q)} {Fr : ∀ q, Wb q →ₗ[ℤ_[2]] Wb q}
  {σ : ι → cycIwasawaRingˣ}

/-- The decomposition group at the place of `q ∈ ι`. -/
abbrev katoK16GapAD (q : ι) : Type :=
  katoOddPlaceD K (part.symm (Sum.inl q)) (Ω (part.symm (Sum.inl q))) (Ω' (part.symm (Sum.inl q)))

/-- The inertia group at the place of `q ∈ ι`. -/
abbrev katoK16GapAI (q : ι) : Subgroup (katoK16GapAD part (Ω := Ω) (Ω' := Ω') q) :=
  katoOddPlaceI K (part.symm (Sum.inl q)) (Ω (part.symm (Sum.inl q))) (Ω' (part.symm (Sum.inl q)))

/-- **`K16LevelCycData` for the Gap A instance from L4's level data.** -/
def katoK16LevelCycDataOfGapA
    (P : ∀ q, ℕ → DiscMod (katoK16GapAD part (Ω := Ω) (Ω' := Ω') q ⧸
      katoK16GapAI part (Ω := Ω) (Ω' := Ω') q))
    [∀ q n, Module.Free ℤ (P q n).obj.V] [∀ q n, Module.Finite ℤ (P q n).obj.V]
    {N' : ∀ q, Subgroup (katoK16GapAI part (Ω := Ω) (Ω' := Ω') q)}
    {Fq : ∀ q, katoK16GapAI part (Ω := Ω) (Ω' := Ω') q}
    (hq : ∀ q, HasTwoAdicFrobenius (N' q) (Fq q))
    (N : ∀ q, ℕ → DiscMod (katoK16GapAD part (Ω := Ω) (Ω' := Ω') q))
    (htriv : ∀ q n (g : katoK16GapAI part (Ω := Ω) (Ω' := Ω') q) (m : (N q n).obj.V), g • m = m)
    (eN : ∀ q n, (N q n).obj.V ≃+ (κι q → ZMod (2 ^ n)))
    (eP : ∀ q n, (P q n).obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (rmul : ∀ q n, CycGroup n → (P q n ⟶ P q n))
    (hrmul : ∀ q n g p, eP q n ((rmul q n g).hom.hom.hom p) = eP q n p * MonoidAlgebra.single g 1)
    (Φ : ∀ q, katoK16GapAD part (Ω := Ω) (Ω' := Ω') q)
    (hΦ : ∀ q, (Φ q : katoK16GapAD part (Ω := Ω) (Ω' := Ω') q ⧸
        katoK16GapAI part (Ω := Ω) (Ω' := Ω') q) =
      katoOddPlaceFrob K (part.symm (Sum.inl q)) (Ω (part.symm (Sum.inl q)))
        (Ω' (part.symm (Sum.inl q))))
    (qq qinv : ι → ℕ)
    (htame : ∀ q (U : Subgroup (katoK16GapAI part (Ω := Ω) (Ω' := Ω') q)), IsOpen (U : Set (katoK16GapAI part (Ω := Ω) (Ω' := Ω') q)) →
      (Fq q)⁻¹ * conjInv (katoK16GapAI part (Ω := Ω) (Ω' := Ω') q) (Φ q) (Fq q) ^ qq q ∈ N' q ⊔ U)
    (hqinv : ∀ q n (m : (N q n).obj.V), (qinv q * qq q) • m = m)
    (hFr : ∀ q n (m : (N q n).obj.V), eN q n (qinv q • ((N q n).obj.ρ (Φ q)).asHom.hom m) =
      (frModMatrix (b q) (Fr q) n).mulVec (eN q n m))
    (hP : ∀ q n (p : (P q n).obj.V),
      intToLevel n (eP q n (((P q n).obj.ρ (Φ q : katoK16GapAD part (Ω := Ω) (Ω' := Ω') q ⧸
          katoK16GapAI part (Ω := Ω) (Ω' := Ω') q)).asHom.hom p)) =
        seqRingLimProj cycTransition n (((σ q)⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
          intToLevel n (eP q n p))
    (πN : ∀ q n, N q (n + 1) ⟶ N q n) (πP : ∀ q n, P q (n + 1) ⟶ P q n)
    (hcN : ∀ q n a i, eN q n ((πN q n).hom.hom.hom a) i = cycCoeffReduction n (eN q (n + 1) a i))
    (hcP : ∀ q n p, eP q n ((πP q n).hom.hom.hom p) = intGroupReduction n (eP q (n + 1) p))
    (ιs : ∀ q n, (katoGapANFunctor K (part.symm (Sum.inl q)) (Ω (part.symm (Sum.inl q)))
        (Ω' (part.symm (Sum.inl q)))).obj (X n) ≅
      levelTwist (katoK16GapAI part (Ω := Ω) (Ω' := Ω') q) (P q n) (N q n))
    (hτ : ∀ q n, (katoGapANFunctor K (part.symm (Sum.inl q)) (Ω (part.symm (Sum.inl q)))
        (Ω' (part.symm (Sum.inl q)))).map (τ n) ≫ (ιs q n).hom =
      (ιs q (n + 1)).hom ≫ levelTwistMap (katoK16GapAI part (Ω := Ω) (Ω' := Ω') q) (πN q n) (πP q n))
    (hg : ∀ q n g, (katoGapANFunctor K (part.symm (Sum.inl q)) (Ω (part.symm (Sum.inl q)))
        (Ω' (part.symm (Sum.inl q)))).map (act n (MonoidAlgebra.single g 1)).asHom ≫ (ιs q n).hom =
      (ιs q n).hom ≫ tensMapRight (N q n)
        ((inflationFunctor (katoK16GapAI part (Ω := Ω) (Ω' := Ω') q)).map (rmul q n g))) :
    K16LevelCycData K M (X := X) (τ := τ) (act := act) (katoK16GapAOfData data) part κι Wb b Fr σ :=
  haveI : ∀ q, CompactSpace (katoK16GapAD part (Ω := Ω) (Ω' := Ω') q) := fun q =>
    katoOddPlaceD_compact K (part.symm (Sum.inl q)) _ _
  haveI : ∀ q, T2Space (katoK16GapAD part (Ω := Ω) (Ω' := Ω') q) := fun q =>
    katoOddPlaceD_t2 K (part.symm (Sum.inl q)) _ _
  haveI : ∀ q, TotallyDisconnectedSpace (katoK16GapAD part (Ω := Ω) (Ω' := Ω') q) := fun q =>
    katoOddPlaceD_totallyDisconnected K (part.symm (Sum.inl q)) _ _
  K16LevelCycData.ofL4 (A := katoK16GapAOfData data) (fun q => katoK16GapAD part (Ω := Ω) (Ω' := Ω') q)
    (fun q => katoK16GapAI part (Ω := Ω) (Ω' := Ω') q) P hq N htriv eN eP rmul hrmul Φ qq qinv
    htame hqinv hFr hP πN πP hcN hcP
    (fun q n => katoGapAε K _ _ _ (X n) (ιs q n))
    (fun q n x => katoGapAε_frob K _ _ _ (X n) (ιs q n) (Φ q) (hΦ q) x)
    (fun q n x => katoGapAε_trans K _ _ _ (τ n) (ιs q n) (ιs q (n + 1)) _ (hτ q n) x)
    (katoK16LevelCycOfL4_linear (A := katoK16GapAOfData data)
      (fun q => katoK16GapAD part (Ω := Ω) (Ω' := Ω') q)
      (fun q => katoK16GapAI part (Ω := Ω) (Ω' := Ω') q) P hq N htriv eN eP rmul hrmul
      (fun q n => katoGapAε K _ _ _ (X n) (ιs q n))
      (fun q n g x => katoGapAε_groupAct K _ _ _ (X n) _ (P q n) (N q n) (rmul q n) g (ιs q n)
        (hg q n g) x))

end LevelData

end ZInQ.Manuscript.RC.KatoSupport
