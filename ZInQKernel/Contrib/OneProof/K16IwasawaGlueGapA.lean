import ZInQKernel.Contrib.OneProof.K16GapAEdition3
import ZInQKernel.Contrib.OneProof.K16IwasawaGlueConeL4

/-! # K16 cone data with the Gap A instance

The Gap A lane's `katoK16GapAOfData data : K16GapA K M` (with `W_v = H¹(I_v, N_v(-))`, `N_v(F)` the
generic geometric stalk of `t_{U,v}^* F` as a discrete `D_v`-module, and `φ_v = F − 1` for
`katoOddPlaceFrob`) is fed into the finiteness-free cone data `katoK16ConeDataOfGluePow'`.

* `katoK16GapA_hWfin`: the Gap A modules are finite when the generic stalks `N_v(X n)` are
  (`katoOddPlaceW_finite`; `W_v` is literally `subgroupCoh I_v 1 N_v`, so the identification is
  the identity).
* `KatoGapAActiveTwist`, `katoGapAW_two_nsmul_of_active`: at an active place, if
  `N_v(X n) ≅ N ⊗ P` with `N` killed by `2^k`, `I_v` trivial on `N` and acting on `P` through the
  ramified quadratic character, then `W_v(X n)` is killed by `2` (`katoOddPlaceTwistActive`).
* `katoGapAε`, `katoGapAε_frob`, `katoGapAε_trans`: the comparison of `W_v(X n)` with another
  `H¹(I_v, M)` induced by a discrete-module isomorphism `N_v(X n) ≅ M`; it carries `F − 1` to
  `ρ(Φ) − 1` for any lift `Φ` of `katoOddPlaceFrob`, and the transitions to `H¹(I_v, -)` of the
  transported maps. This is the shape of the `ε`, `hεφ`, `hετ` inputs of `K16LevelCycData.ofL4`
  with `M = levelTwist I P_n N_n`.
* `katoK16ConeDataOfGapA`: `katoK16ConeDataOfGluePow'` with `A := katoK16GapAOfData data`, `hWfin`
  and the active-place bound discharged; no `FinitenessLiterature`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open IsLocalRing NumberField DerivedCategory
open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.ProcyclicCohomology ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.TwistedCoefficients
  ZInQ.Contrib.K16Finiteness ZInQ.Contrib.K16LocalCone

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

section Generic

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] (I : Subgroup D) [I.Normal]

/-- **The comparison induced by a discrete-module isomorphism** `ι : N₁ ≅ N₂`:
`H¹(I, N₁) ≃+ H¹(I, N₂)`. -/
def subgroupCohOneEquivOfIso {N₁ N₂ : DiscMod D} (ι : N₁ ≅ N₂) :
    (subgroupCoh I 1 N₁).obj.V ≃+ (subgroupCoh I 1 N₂).obj.V :=
  ((forgetV _).mapIso ((subgroupCohFunctor I 1).mapIso ι)).addCommGroupIsoToAddEquiv

/-- **`F − 1` is carried to `ρ(Φ) − 1`** for any `Φ` with image `F'` in `D ⧸ I`. -/
theorem subgroupCohOneEquivOfIso_frob {N₁ N₂ : DiscMod D} (ι : N₁ ≅ N₂) (F' : D ⧸ I) (Φ : D)
    (hΦ : (Φ : D ⧸ I) = F') (x : (subgroupCoh I 1 N₁).obj.V) :
    subgroupCohOneEquivOfIso I ι (((frobSub _ F').app (subgroupCoh I 1 N₁)).hom x) =
      ((subgroupCoh I 1 N₂).obj.ρ (Φ : D ⧸ I)).asHom.hom (subgroupCohOneEquivOfIso I ι x) -
        subgroupCohOneEquivOfIso I ι x := by
  subst hΦ
  have h := congrArg (fun f => f.hom x) ((frobSub _ (Φ : D ⧸ I)).naturality
    ((subgroupCohFunctor I 1).map ι.hom))
  exact h.symm

/-- **Transitions are carried to `H¹(I, -)` of the transported maps.** -/
theorem subgroupCohOneEquivOfIso_trans {N₁ N₂ N₁' N₂' : DiscMod D} (ι : N₁ ≅ N₂) (ι' : N₁' ≅ N₂')
    (t : N₁' ⟶ N₁) (s : N₂' ⟶ N₂) (hts : t ≫ ι.hom = ι'.hom ≫ s) (x : (subgroupCoh I 1 N₁').obj.V) :
    subgroupCohOneEquivOfIso I ι (((subgroupCohFunctor I 1).map t).hom.hom.hom x) =
      ((subgroupCohFunctor I 1).map s).hom.hom.hom (subgroupCohOneEquivOfIso I ι' x) := by
  have h := congrArg (fun f => ((forgetV _).map ((subgroupCohFunctor I 1).map f)).hom x) hts
  simp only [Functor.map_comp, AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp] at h
  exact h

end Generic

section Place

variable (K : Type) [Field K] [NumberField K] {M : ℕ} [NeZero M] (v : oddClosedSupport K M)
  (Ω : Type) [Field Ω] [Algebra (katoOddPlaceLocalRing K v) Ω]
  [Algebra (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsScalarTower (katoOddPlaceLocalRing K v) (ResidueField (katoOddPlaceLocalRing K v)) Ω]

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra
  katoGapAResidueTowerAlgebra katoGapAResidueAlgebra

variable (Ω' : Type) [Field Ω'] [Algebra (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (FractionRing (katoOddPlaceLocalRing K v)) Ω']
  [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (katoOddPlaceStrict K v Ω) Ω']
  [IsScalarTower (katoOddPlaceStrict K v Ω) (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsSepClosure (FractionRing (katoOddPlaceStrict K v Ω)) Ω']

/-- **The Gap A module is finite** when the generic stalk is finite and killed by `2^k`
(`katoOddPlaceW_finite`; `katoGapAW` is literally `subgroupCoh I_v 1 N_v`). -/
theorem katoGapAW_finite (F : EtaleAb (k16U K M)) (k : ℕ) (hF : (2 ^ k : ℕ) • 𝟙 F = 0)
    [Finite ((katoGapANFunctor K v Ω Ω').obj F).obj.V] :
    Finite ((katoGapAW K v Ω Ω').obj F) :=
  letI : HasDerivedCategory.{1} AddCommGrpCat.{0} := HasDerivedCategory.standard _
  katoOddPlaceW_finite.{1, 0} K v Ω Ω' _ k (katoGapAN_two_pow K v Ω Ω' F k hF)

/-- **The active-place data**: the generic stalk of `F` is `N ⊗ P` with `N` killed by `2^k`,
`I_v` trivial on `N`, and `I_v` acting on `P` through the ramified quadratic character. -/
structure KatoGapAActiveTwist (F : EtaleAb (k16U K M)) where
  N : DiscMod (katoOddPlaceD K v Ω Ω')
  P : DiscMod (katoOddPlaceD K v Ω Ω')
  iso : (katoGapANFunctor K v Ω Ω').obj F ≅ tensObj N P
  k : ℕ
  hN : ∀ x : N.obj.V, 2 ^ k • x = 0
  hNI : ∀ σ ∈ katoOddPlaceI K v Ω Ω', ∀ n : N.obj.V, (N.obj.ρ σ).asHom.hom n = n
  hPfix : KatoOddPlaceQuadFix K v Ω Ω' P
  hPneg : KatoOddPlaceQuadNeg K v Ω Ω' P

/-- **The Gap A module at an active place is killed by `2`** (`katoOddPlace_W_two_nsmul_of_active`
through the identification induced by `iso`). -/
theorem katoGapAW_two_nsmul_of_active (F : EtaleAb (k16U K M)) (T : KatoGapAActiveTwist K v Ω Ω' F)
    (w : (katoGapAW K v Ω Ω').obj F) : 2 • w = 0 :=
  katoOddPlace_W_two_nsmul_of_active K v Ω Ω' T.N T.P
    (subgroupCohOneEquivOfIso (katoOddPlaceI K v Ω Ω') T.iso) T.k T.hN T.hNI T.hPfix T.hPneg w

/-- **The comparison with another `H¹(I_v, M)`** induced by `ι : N_v(F) ≅ M` (the `ε` input of
`K16LevelCycData.ofL4` with `M = levelTwist I P N`). -/
abbrev katoGapAε (F : EtaleAb (k16U K M)) {Mv : DiscMod (katoOddPlaceD K v Ω Ω')}
    (ι : (katoGapANFunctor K v Ω Ω').obj F ≅ Mv) :
    (katoGapAW K v Ω Ω').obj F ≃+ (subgroupCoh (katoOddPlaceI K v Ω Ω') 1 Mv).obj.V :=
  subgroupCohOneEquivOfIso (katoOddPlaceI K v Ω Ω') ι

/-- `ε` carries `φ_v = F − 1` to `ρ(Φ) − 1` for any lift `Φ` of `katoOddPlaceFrob` (`hεφ`). -/
theorem katoGapAε_frob (F : EtaleAb (k16U K M)) {Mv : DiscMod (katoOddPlaceD K v Ω Ω')}
    (ι : (katoGapANFunctor K v Ω Ω').obj F ≅ Mv) (Φ : katoOddPlaceD K v Ω Ω')
    (hΦ : (Φ : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω') = katoOddPlaceFrob K v Ω Ω')
    (x : (katoGapAW K v Ω Ω').obj F) :
    katoGapAε K v Ω Ω' F ι (((katoGapAφ K v Ω Ω').app F).hom x) =
      ((subgroupCoh (katoOddPlaceI K v Ω Ω') 1 Mv).obj.ρ
          (Φ : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω')).asHom.hom
        (katoGapAε K v Ω Ω' F ι x) - katoGapAε K v Ω Ω' F ι x :=
  subgroupCohOneEquivOfIso_frob (katoOddPlaceI K v Ω Ω') ι _ Φ hΦ x

/-- `ε` carries `W_v(α)` to `H¹(I_v, s)` when `ι` intertwines `N_v(α)` with `s` (`hετ`). -/
theorem katoGapAε_trans {F G : EtaleAb (k16U K M)} (α : F ⟶ G)
    {Mv Mv' : DiscMod (katoOddPlaceD K v Ω Ω')} (ι : (katoGapANFunctor K v Ω Ω').obj G ≅ Mv)
    (ι' : (katoGapANFunctor K v Ω Ω').obj F ≅ Mv') (s : Mv' ⟶ Mv)
    (hs : (katoGapANFunctor K v Ω Ω').map α ≫ ι.hom = ι'.hom ≫ s) (x : (katoGapAW K v Ω Ω').obj F) :
    katoGapAε K v Ω Ω' G ι (((katoGapAW K v Ω Ω').map α).hom x) =
      ((subgroupCohFunctor (katoOddPlaceI K v Ω Ω') 1).map s).hom.hom.hom
        (katoGapAε K v Ω Ω' F ι' x) :=
  subgroupCohOneEquivOfIso_trans (katoOddPlaceI K v Ω Ω') ι ι' _ s hs x

/-- **The global half of the `[g]`-compatibility at one place.** If the generic-stalk functor
sends the sheaf endomorphism `e` (e.g. `act n [g]`) to `1 ⊗ rmul g` under `ι : N_v(F) ≅ N ⊗ P`,
then `ε` carries `W_v(e)` to L4's `levelGroupAct g` (`= levelCoeffEnd I P N (rmul g)`). -/
theorem katoGapAε_groupAct (F : EtaleAb (k16U K M)) (e : F ⟶ F)
    (Pq : DiscMod (katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω'))
    (Nq : DiscMod (katoOddPlaceD K v Ω Ω')) {n : ℕ} (rmul : CycGroup n → (Pq ⟶ Pq)) (g : CycGroup n)
    (ι : (katoGapANFunctor K v Ω Ω').obj F ≅ ZInQ.Contrib.K16LocalCone.levelTwist
      (katoOddPlaceI K v Ω Ω') Pq Nq)
    (hs : (katoGapANFunctor K v Ω Ω').map e ≫ ι.hom =
      ι.hom ≫ tensMapRight Nq ((inflationFunctor (katoOddPlaceI K v Ω Ω')).map (rmul g)))
    (x : (katoGapAW K v Ω Ω').obj F) :
    katoGapAε K v Ω Ω' F ι (((katoGapAW K v Ω Ω').map e).hom x) =
      ZInQ.Contrib.K16LocalCone.levelGroupAct (katoOddPlaceI K v Ω Ω') Pq n Nq rmul g
        (katoGapAε K v Ω Ω' F ι x) :=
  katoGapAε_trans K v Ω Ω' e ι ι _ hs x

end Place

section Glue

variable (K : Type) [Field K] [NumberField K] (M : ℕ) [NeZero M]
  {X : ℕ → EtaleAb (k16U K M)} {τ : ∀ n, X (n + 1) ⟶ X n}
  {act : ∀ n, cycLevel n →+* End (X n)} (hc : IsCompatAction cycTransition X τ act)
  (htors : ∀ n, ∃ k : ℕ, (2 ^ k : ℕ) • 𝟙 (X n) = 0)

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

include htors in
/-- **`hWfin` for the Gap A instance**: every `W_v(X n)` is finite when the generic stalks are. -/
theorem katoK16GapA_hWfin
    (hNfin : ∀ v n, Finite ((katoGapANFunctor K v (Ω v) (Ω' v)).obj (X n)).obj.V) :
    ∀ v n, Finite (((katoK16GapAOfData data).W v).obj (X n)) := fun v n =>
  haveI := hNfin v n
  katoGapAW_finite K v (Ω v) (Ω' v) (X n) (htors n).choose (htors n).choose_spec

variable {ι Act : Type} {part : oddClosedSupport K M ≃ ι ⊕ Act}

/-- **The bound on the non-`ι` Gap A modules**, per place: active places from
`katoGapAW_two_nsmul_of_active`, the others (old bad) from `hold`. -/
theorem katoK16GapA_hW_two_pow (k : ℕ) (hk : 1 ≤ k) (isActive : Act → Prop)
    (actData : ∀ a, isActive a → ∀ n,
      KatoGapAActiveTwist K (part.symm (Sum.inr a)) (Ω (part.symm (Sum.inr a)))
        (Ω' (part.symm (Sum.inr a))) (X n))
    (hold : ∀ a, ¬ isActive a → ∀ n (w : (katoGapAW K (part.symm (Sum.inr a)) (Ω (part.symm (Sum.inr a)))
        (Ω' (part.symm (Sum.inr a)))).obj (X n)),
      (2 ^ k : ℕ) • w = 0) :
    ∀ a n (w : ((katoK16GapAOfData data).W (part.symm (Sum.inr a))).obj (X n)), (2 ^ k : ℕ) • w = 0 :=
  katoK16_W_two_pow_of_places (A := katoK16GapAOfData data) k hk isActive
    (fun a ha n w => katoGapAW_two_nsmul_of_active K _ _ _ (X n) (actData a ha n) w) hold

variable {κι : ι → Type} [∀ q, Fintype (κι q)] [∀ q, DecidableEq (κι q)] {Wb : ι → Type}
  [∀ q, AddCommGroup (Wb q)] [∀ q, Module ℤ_[2] (Wb q)]
  {b : ∀ q, Module.Basis (κι q) ℤ_[2] (Wb q)} {Fr : ∀ q, Wb q →ₗ[ℤ_[2]] Wb q}
  {σ : ι → cycIwasawaRingˣ}

/-- **The K16 cone data from the Gap A instance, without `FinitenessLiterature`.**
`katoK16ConeDataOfGluePow'` with `A := katoK16GapAOfData data`; `hWfin` from finiteness of the
generic stalks, the active summand bound per place (active: `katoOddPlaceTwistActive`; old bad:
`hold`). -/
def katoK16ConeDataOfGapA [∀ q, Module.Free ℤ_[2] (Wb q)] [∀ q, Module.Finite ℤ_[2] (Wb q)]
    [Fintype ι] [DecidableEq ι]
    (L : K16LevelCycData K M (X := X) (τ := τ) (act := act) (katoK16GapAOfData data) part κι Wb b Fr σ)
    (hNfin : ∀ v n, Finite ((katoGapANFunctor K v (Ω v) (Ω' v)).obj (X n)).obj.V)
    (R : Type) [CommRing R] [Algebra cycIwasawaRing R] [Module.Flat cycIwasawaRing R]
    (h2' : IsUnit (2 : R)) (k : ℕ) (hk : 1 ≤ k)
    (hφ : ∀ q, Function.Injective ((cycCone (Fr q) (σ q)).baseChange R))
    (isActive : Act → Prop)
    (actData : ∀ a, isActive a → ∀ n,
      KatoGapAActiveTwist K (part.symm (Sum.inr a)) (Ω (part.symm (Sum.inr a)))
        (Ω' (part.symm (Sum.inr a))) (X n))
    (hold : ∀ a, ¬ isActive a → ∀ n (w : (katoGapAW K (part.symm (Sum.inr a)) (Ω (part.symm (Sum.inr a)))
        (Ω' (part.symm (Sum.inr a)))).obj (X n)),
      (2 ^ k : ℕ) • w = 0) :
    K16ConeData R :=
  katoK16ConeDataOfGluePow' hc htors L (katoK16GapA_hWfin K M htors data hNfin) R h2' k hφ
    (katoK16_hE1Pow_of_W k (katoK16GapA_hW_two_pow K M data k hk isActive actData hold))
    (katoK16_hE2Pow_of_W k (katoK16GapA_hW_two_pow K M data k hk isActive actData hold))

end Glue

section Linear

open ZInQ.Contrib.K16LocalCone ZInQ.Contrib.TwoAdicCohomology

variable {K : Type} [Field K] [NumberField K] {M : ℕ} [NeZero M]
  {X : ℕ → EtaleAb (k16U K M)} {act : ∀ n, cycLevel n →+* End (X n)}
  {A : K16GapA K M} {ι Act : Type} {part : oddClosedSupport K M ≃ ι ⊕ Act}
  {κι : ι → Type}
  (D : ι → Type) [∀ q, Group (D q)] [∀ q, TopologicalSpace (D q)]
  [∀ q, IsTopologicalGroup (D q)] [∀ q, CompactSpace (D q)]
  [∀ q, TotallyDisconnectedSpace (D q)] [∀ q, T2Space (D q)]
  (I : ∀ q, Subgroup (D q)) [∀ q, (I q).Normal]
  (P : ∀ q, ℕ → DiscMod (D q ⧸ I q)) [∀ q n, Module.Free ℤ (P q n).obj.V]
  [∀ q n, Module.Finite ℤ (P q n).obj.V]
  {N' : ∀ q, Subgroup (I q)} {Fq : ∀ q, I q} (hq : ∀ q, HasTwoAdicFrobenius (N' q) (Fq q))
  (N : ∀ q, ℕ → DiscMod (D q)) (htriv : ∀ q n (g : I q) (m : (N q n).obj.V), g • m = m)
  (eN : ∀ q n, (N q n).obj.V ≃+ (κι q → ZMod (2 ^ n)))
  (eP : ∀ q n, (P q n).obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
  (rmul : ∀ q n, CycGroup n → (P q n ⟶ P q n))
  (hrmul : ∀ q n g p, eP q n ((rmul q n g).hom.hom.hom p) = eP q n p * MonoidAlgebra.single g 1)
  (ε : ∀ q n, (A.W (part.symm (Sum.inl q))).obj (X n) ≃+
    (subgroupCoh (I q) 1 (levelTwist (I q) (P q n) (N q n))).obj.V)

/-- **`hlin` from the global half.** If `ε` carries the étale action of every group element
`[g]` (`act n [g]`) to L4's `levelGroupAct g`, then `levelCyc = ε ≫ levelCycLinEquiv` is
`Λ`-linear: the `hlin` input of `K16LevelCycData.ofL4`. -/
theorem katoK16LevelCycOfL4_linear
    (hεg : ∀ q n g x, ε q n (((A.W (part.symm (Sum.inl q))).map
        (act n (MonoidAlgebra.single g 1)).asHom).hom x) =
      levelGroupAct (I q) (P q n) n (N q n) (rmul q n) g (ε q n x))
    (q : ι) (n : ℕ) (l : cycIwasawaRing) (x) :
    katoK16LevelCycOfL4 D I P hq N htriv eN eP rmul hrmul ε q n
        (((A.W (part.symm (Sum.inl q))).map (act n (seqRingLimProj cycTransition n l)).asHom).hom x) =
      l • katoK16LevelCycOfL4 D I P hq N htriv eN eP rmul hrmul ε q n x := by
  have : (A.W (part.symm (Sum.inl q))).Additive := A.additive (part.symm (Sum.inl q))
  have hz : seqRingLimProj cycTransition n l =
      (seqRingLimProj cycTransition n l).coeff.sum fun g c => c.val • MonoidAlgebra.single g 1 := by
    have h := levelMul_eq_sum n (seqRingLimProj cycTransition n l) 1
    simp only [mul_one] at h
    exact h
  have key : ((A.W (part.symm (Sum.inl q))).map (act n (seqRingLimProj cycTransition n l)).asHom).hom x =
      (seqRingLimProj cycTransition n l).coeff.sum fun g c => c.val •
        ((A.W (part.symm (Sum.inl q))).map (act n (MonoidAlgebra.single g 1)).asHom).hom x := by
    let ev : AddMonoid.End ((A.W (part.symm (Sum.inl q))).obj (X n)) →+
        (A.W (part.symm (Sum.inl q))).obj (X n) := AddMonoidHom.mk' (fun f => f x) (fun _ _ => rfl)
    have he : ((A.W (part.symm (Sum.inl q))).map (act n (seqRingLimProj cycTransition n l)).asHom).hom x =
        ev (((endToAddMonoidEnd (A.W (part.symm (Sum.inl q))) (X n)).comp (act n))
          (seqRingLimProj cycTransition n l)) := rfl
    rw [he]
    conv_lhs => rw [hz]
    rw [map_finsuppSum, map_finsuppSum]
    refine Finsupp.sum_congr fun g _ => ?_
    rw [map_nsmul, map_nsmul]
    rfl
  rw [katoK16LevelCycOfL4_apply, katoK16LevelCycOfL4_apply, key, map_finsuppSum]
  have hsum : ((seqRingLimProj cycTransition n l).coeff.sum fun g c => ε q n (c.val •
        ((A.W (part.symm (Sum.inl q))).map (act n (MonoidAlgebra.single g 1)).asHom).hom x)) =
      levelLamSmul (I q) (P q n) n (N q n) (rmul q n) l (ε q n x) := by
    refine Finsupp.sum_congr fun g _ => ?_
    rw [map_nsmul, hεg]
  rw [hsum]
  exact levelCycEquiv_lamSmul (I q) (P q n) n (hq q) (N q n) (htriv q n) (eN q n) (eP q n)
    (rmul q n) (hrmul q n) (tensIsoNaturalRight_rmul (I q) (P q n) n (N q n) (rmul q n)) l (ε q n x)

end Linear

end ZInQ.Manuscript.RC.KatoSupport
