import ZInQKernel.Contrib.OneProof.K16IwasawaGlueApprox
import ZInQKernel.Contrib.OneProof.K16IwasawaGlueGapAL4

/-! # Approximate level data for the Gap A instance from L4-side level maps

Every deleted odd place `v` is a cone place, with `D_v = katoOddPlaceD`, `I_v = katoOddPlaceI`.
The L4 side supplies, at each `v` and level `n`, an additive map
`μ v n : H¹(I_v, N_{v,n} ⊗ P_{v,n}) →+ cycConeLevel (κ v) n` (L4's `badTwistLevel`, edition 6) with:
`Φ − 1 ↦ −cycConeN` (`badTwistLevel_frob_sub`), `[g]`-equivariance for `levelGroupAct g`
(`= levelCoeffEnd I P N (rmul g)`, owed by L4 edition 7), compatibility with
`H¹(levelTwistMap πN πP)` (`badTwistLevel_trans`), and the `2^k` bounds on the induced maps of
kernels and cokernels of `Φ − 1` (L4's snake adapter). The coefficient-sheaf side supplies
`ιs v n : N_v(X n) ≅ levelTwist I_v P_{v,n} N_{v,n}` with `hτ`, `hg`.

* `subgroupCohOneEquivOfIso_lamSmul`: under `hg`, `ε` carries the étale action of `l ∈ Λ` to L4's
  `levelLamSmul`; `levelLamSmul_of_groupAct`: a `[g]`-equivariant `μ` is `Λ`-linear.
* `K16LevelApproxData.ofGapA`: the approximate level data `lev v n = μ v n ∘ ε v n` for
  `katoK16GapAOfData data`.
* `katoK16ConeDataOfGapAApprox'`: the K16 cone data, all deleted odd places as cone places, no
  `FinitenessLiterature`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open IsLocalRing NumberField
open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.ProcyclicCohomology ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.TwistedCoefficients
  ZInQ.Contrib.K16Finiteness ZInQ.Contrib.K16LocalCone ZInQ.Contrib.TwoAdicCohomology

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

section Generic

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] (I : Subgroup D) [I.Normal]

/-- **`ε` carries the `Λ`-action to `levelLamSmul`**, for a coefficient functor `Nf` whose image
of every `[g]` is `1 ⊗ rmul g` under `ι`. -/
theorem subgroupCohOneEquivOfIso_lamSmul {C : Type*} [Category C] [Preadditive C]
    (Nf : C ⥤ DiscMod D) [Nf.Additive] {F : C} {n : ℕ} (actn : cycLevel n →+* End F)
    (Pq : DiscMod (D ⧸ I)) (Nq : DiscMod D) (rmul : CycGroup n → (Pq ⟶ Pq))
    (ι : Nf.obj F ≅ levelTwist I Pq Nq)
    (hg : ∀ g, Nf.map (actn (MonoidAlgebra.single g 1)).asHom ≫ ι.hom =
      ι.hom ≫ tensMapRight Nq ((inflationFunctor I).map (rmul g)))
    (l : cycIwasawaRing) (x : ((Nf ⋙ subgroupCohFunctor I 1 ⋙ forgetV _).obj F)) :
    subgroupCohOneEquivOfIso I ι (((Nf ⋙ subgroupCohFunctor I 1 ⋙ forgetV _).map
        (actn (seqRingLimProj cycTransition n l)).asHom).hom x) =
      levelLamSmul I Pq n Nq rmul l (subgroupCohOneEquivOfIso I ι x) := by
  have hz : seqRingLimProj cycTransition n l =
      (seqRingLimProj cycTransition n l).coeff.sum fun g c => c.val • MonoidAlgebra.single g 1 := by
    have h := levelMul_eq_sum n (seqRingLimProj cycTransition n l) 1
    simp only [mul_one] at h
    exact h
  have key : ((Nf ⋙ subgroupCohFunctor I 1 ⋙ forgetV _).map
        (actn (seqRingLimProj cycTransition n l)).asHom).hom x =
      (seqRingLimProj cycTransition n l).coeff.sum fun g c => c.val •
        ((Nf ⋙ subgroupCohFunctor I 1 ⋙ forgetV _).map (actn (MonoidAlgebra.single g 1)).asHom).hom x := by
    let ev : AddMonoid.End ((Nf ⋙ subgroupCohFunctor I 1 ⋙ forgetV _).obj F) →+
        (Nf ⋙ subgroupCohFunctor I 1 ⋙ forgetV _).obj F :=
      AddMonoidHom.mk' (fun f => f x) (fun _ _ => rfl)
    have he : ((Nf ⋙ subgroupCohFunctor I 1 ⋙ forgetV _).map
          (actn (seqRingLimProj cycTransition n l)).asHom).hom x =
        ev (((endToAddMonoidEnd (Nf ⋙ subgroupCohFunctor I 1 ⋙ forgetV _) F).comp actn)
          (seqRingLimProj cycTransition n l)) := rfl
    rw [he]
    conv_lhs => rw [hz]
    rw [map_finsuppSum, map_finsuppSum]
    refine Finsupp.sum_congr fun g _ => ?_
    rw [map_nsmul, map_nsmul]
    rfl
  rw [key]
  erw [map_finsuppSum]
  rw [levelLamSmul]
  refine Finsupp.sum_congr fun g _ => ?_
  erw [map_nsmul]
  congr 1
  exact subgroupCohOneEquivOfIso_trans I ι ι _ _ (hg g) x

/-- An additive map that is `[g]`-equivariant is `Λ`-linear for `levelLamSmul`. -/
theorem levelLamSmul_of_groupAct {κ : Type} {n : ℕ} (Pq : DiscMod (D ⧸ I)) (Nq : DiscMod D)
    (rmul : CycGroup n → (Pq ⟶ Pq))
    (μ : (subgroupCoh I 1 (levelTwist I Pq Nq)).obj.V →+ cycConeLevel κ n)
    (μgrp : ∀ g y, μ (levelGroupAct I Pq n Nq rmul g y) = fun i => MonoidAlgebra.single g 1 * μ y i)
    (l : cycIwasawaRing) (y) : μ (levelLamSmul I Pq n Nq rmul l y) = l • μ y := by
  rw [levelLamSmul, map_finsuppSum, cycConeLevel_smul_eq_sum]
  refine Finsupp.sum_congr fun g _ => ?_
  rw [map_nsmul, μgrp]

end Generic


section Transport

variable {W Y C : Type} [AddCommGroup W] [AddCommGroup Y] [AddCommGroup C] (e : W ≃+ Y)
  (φ : W →+ W) (ψ : Y →+ Y) (he : ∀ x, e (φ x) = ψ (e x)) (μ : Y →+ C) (k : ℕ)

include he in
theorem apx_kerBound (hB : ∀ y, ψ y = 0 → μ y = 0 → (2 ^ k : ℕ) • y = 0) (x : W) (hx : φ x = 0)
    (hl : μ (e x) = 0) : (2 ^ k : ℕ) • x = 0 := by
  apply e.injective
  rw [map_nsmul, map_zero]
  exact hB (e x) (by rw [← he, hx, map_zero]) hl

include he in
theorem apx_kerCover {Pz : C → Prop} (hC : ∀ z, Pz z → ∃ y, ψ y = 0 ∧ μ y = (2 ^ k : ℕ) • z)
    (z : C) (hz : Pz z) : ∃ x, φ x = 0 ∧ μ (e x) = (2 ^ k : ℕ) • z := by
  obtain ⟨y, hy, hμ⟩ := hC z hz
  refine ⟨e.symm y, e.injective ?_, ?_⟩
  · rw [he, AddEquiv.apply_symm_apply, hy, map_zero]
  · rw [AddEquiv.apply_symm_apply, hμ]

include he in
theorem apx_cokBound (Pm : C → Prop) (hB : ∀ y, Pm (μ y) → ∃ y', ψ y' = (2 ^ k : ℕ) • y)
    (x : W) (hx : Pm (μ (e x))) : (2 ^ k : ℕ) • x ∈ φ.range := by
  obtain ⟨y', hy'⟩ := hB (e x) hx
  refine ⟨e.symm y', e.injective ?_⟩
  rw [he, AddEquiv.apply_symm_apply, hy', map_nsmul]

include he in
theorem apx_frob (ψn : C →+ C) (hμ : ∀ y, μ (ψ y) = -ψn (μ y)) (x : W) :
    μ (e (φ x)) = -ψn (μ (e x)) := by
  rw [he, hμ]

theorem apx_cokCover (Pm : C → Prop) (hC : ∀ z, ∃ y, Pm ((2 ^ k : ℕ) • z - μ y)) (z : C) :
    ∃ x, Pm ((2 ^ k : ℕ) • z - μ (e x)) := by
  obtain ⟨y, hy⟩ := hC z
  exact ⟨e.symm y, by rw [AddEquiv.apply_symm_apply]; exact hy⟩

end Transport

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
  {κ : oddClosedSupport K M → Type} [∀ v, Fintype (κ v)] [∀ v, DecidableEq (κ v)]
  {Wb : oddClosedSupport K M → Type} [∀ v, AddCommGroup (Wb v)] [∀ v, Module ℤ_[2] (Wb v)]
  {b : ∀ v, Module.Basis (κ v) ℤ_[2] (Wb v)} {Fr : ∀ v, Wb v →ₗ[ℤ_[2]] Wb v}
  {σ : oddClosedSupport K M → cycIwasawaRingˣ} {k : ℕ}
  (P : ∀ v, ℕ → DiscMod (katoOddPlaceD K v (Ω v) (Ω' v) ⧸ katoOddPlaceI K v (Ω v) (Ω' v)))
  (N : ∀ v, ℕ → DiscMod (katoOddPlaceD K v (Ω v) (Ω' v)))
  (rmul : ∀ v n, CycGroup n → (P v n ⟶ P v n))
  (πN : ∀ v n, N v (n + 1) ⟶ N v n) (πP : ∀ v n, P v (n + 1) ⟶ P v n)
  (Φ : ∀ v, katoOddPlaceD K v (Ω v) (Ω' v))
  (hΦ : ∀ v, (Φ v : katoOddPlaceD K v (Ω v) (Ω' v) ⧸ katoOddPlaceI K v (Ω v) (Ω' v)) =
    katoOddPlaceFrob K v (Ω v) (Ω' v))
  (μ : ∀ v n, (subgroupCoh (katoOddPlaceI K v (Ω v) (Ω' v)) 1
    (levelTwist (katoOddPlaceI K v (Ω v) (Ω' v)) (P v n) (N v n))).obj.V →+ cycConeLevel (κ v) n)
  (μfrob : ∀ v n y, μ v n (((subgroupCoh (katoOddPlaceI K v (Ω v) (Ω' v)) 1
      (levelTwist (katoOddPlaceI K v (Ω v) (Ω' v)) (P v n) (N v n))).obj.ρ
        (Φ v : katoOddPlaceD K v (Ω v) (Ω' v) ⧸ katoOddPlaceI K v (Ω v) (Ω' v))).asHom.hom y - y) =
    -(cycConeN (b v) (Fr v) (σ v) n (μ v n y)))
  (μgrp : ∀ v n g y, μ v n (levelGroupAct (katoOddPlaceI K v (Ω v) (Ω' v)) (P v n) n (N v n)
      (rmul v n) g y) = fun i => MonoidAlgebra.single g 1 * μ v n y i)
  (μtrans : ∀ v n y, μ v n (((subgroupCohFunctor (katoOddPlaceI K v (Ω v) (Ω' v)) 1).map
      (levelTwistMap (katoOddPlaceI K v (Ω v) (Ω' v)) (πN v n) (πP v n))).hom.hom.hom y) =
    cycConeTrans (κ v) n (μ v (n + 1) y))
  (kerB : ∀ v n y, ((subgroupCoh (katoOddPlaceI K v (Ω v) (Ω' v)) 1
      (levelTwist (katoOddPlaceI K v (Ω v) (Ω' v)) (P v n) (N v n))).obj.ρ
        (Φ v : katoOddPlaceD K v (Ω v) (Ω' v) ⧸ katoOddPlaceI K v (Ω v) (Ω' v))).asHom.hom y - y = 0 →
    μ v n y = 0 → (2 ^ k : ℕ) • y = 0)
  (kerC : ∀ v n z, cycConeN (b v) (Fr v) (σ v) n z = 0 → ∃ y,
    ((subgroupCoh (katoOddPlaceI K v (Ω v) (Ω' v)) 1
      (levelTwist (katoOddPlaceI K v (Ω v) (Ω' v)) (P v n) (N v n))).obj.ρ
        (Φ v : katoOddPlaceD K v (Ω v) (Ω' v) ⧸ katoOddPlaceI K v (Ω v) (Ω' v))).asHom.hom y - y = 0 ∧
    μ v n y = (2 ^ k : ℕ) • z)
  (cokB : ∀ v n y, μ v n y ∈ LinearMap.range (cycConeN (b v) (Fr v) (σ v) n) → ∃ y',
    ((subgroupCoh (katoOddPlaceI K v (Ω v) (Ω' v)) 1
      (levelTwist (katoOddPlaceI K v (Ω v) (Ω' v)) (P v n) (N v n))).obj.ρ
        (Φ v : katoOddPlaceD K v (Ω v) (Ω' v) ⧸ katoOddPlaceI K v (Ω v) (Ω' v))).asHom.hom y' - y' =
      (2 ^ k : ℕ) • y)
  (cokC : ∀ v n z, ∃ y, (2 ^ k : ℕ) • z - μ v n y ∈ LinearMap.range (cycConeN (b v) (Fr v) (σ v) n))
  (ιs : ∀ v n, (katoGapANFunctor K v (Ω v) (Ω' v)).obj (X n) ≅
    levelTwist (katoOddPlaceI K v (Ω v) (Ω' v)) (P v n) (N v n))
  (hτ : ∀ v n, (katoGapANFunctor K v (Ω v) (Ω' v)).map (τ n) ≫ (ιs v n).hom =
    (ιs v (n + 1)).hom ≫ levelTwistMap (katoOddPlaceI K v (Ω v) (Ω' v)) (πN v n) (πP v n))
  (hg : ∀ v n g, (katoGapANFunctor K v (Ω v) (Ω' v)).map (act n (MonoidAlgebra.single g 1)).asHom ≫
      (ιs v n).hom =
    (ιs v n).hom ≫ tensMapRight (N v n)
      ((inflationFunctor (katoOddPlaceI K v (Ω v) (Ω' v))).map (rmul v n g)))

/-- `Φ − 1` on L4's `H¹(I_v, N ⊗ P)`, as an additive map. -/
def katoK16L4FrobSub (v : oddClosedSupport K M) (n : ℕ) :
    (subgroupCoh (katoOddPlaceI K v (Ω v) (Ω' v)) 1
      (levelTwist (katoOddPlaceI K v (Ω v) (Ω' v)) (P v n) (N v n))).obj.V →+
    (subgroupCoh (katoOddPlaceI K v (Ω v) (Ω' v)) 1
      (levelTwist (katoOddPlaceI K v (Ω v) (Ω' v)) (P v n) (N v n))).obj.V :=
  ((frobSub _ (Φ v : katoOddPlaceD K v (Ω v) (Ω' v) ⧸ katoOddPlaceI K v (Ω v) (Ω' v))).app
    (subgroupCoh (katoOddPlaceI K v (Ω v) (Ω' v)) 1
      (levelTwist (katoOddPlaceI K v (Ω v) (Ω' v)) (P v n) (N v n)))).hom

/-- The level map `μ v n ∘ ε v n` on the Gap A module. -/
abbrev katoK16GapALev (v : oddClosedSupport K M) (n : ℕ) :
    (katoGapAW K v (Ω v) (Ω' v)).obj (X n) →+ cycConeLevel (κ v) n :=
  (μ v n).comp (katoGapAε K v (Ω v) (Ω' v) (X n) (ιs v n)).toAddMonoidHom

include μfrob μgrp μtrans kerB kerC cokB cokC hΦ hτ hg in
/-- **The approximate level data for the Gap A instance** from the L4-side maps `μ`. -/
def K16LevelApproxData.ofGapA :
    K16LevelApproxData K M (X := X) (τ := τ) (act := act) (katoK16GapAOfData data) κ Wb b Fr σ k where
  lev := katoK16GapALev P N μ ιs
  frob v n x :=
    apx_frob (katoGapAε K v (Ω v) (Ω' v) (X n) (ιs v n))
      ((katoGapAφ K v (Ω v) (Ω' v)).app (X n)).hom (katoK16L4FrobSub P N Φ v n)
      (katoGapAε_frob K v (Ω v) (Ω' v) (X n) (ιs v n) (Φ v) (hΦ v)) (μ v n)
      (cycConeN (b v) (Fr v) (σ v) n).toAddMonoidHom (μfrob v n) x
  linear v n l x :=
    (congrArg (μ v n) (subgroupCohOneEquivOfIso_lamSmul (katoOddPlaceI K v (Ω v) (Ω' v))
      (katoGapANFunctor K v (Ω v) (Ω' v)) (act n) (P v n) (N v n) (rmul v n) (ιs v n) (hg v n) l
      x)).trans (levelLamSmul_of_groupAct (katoOddPlaceI K v (Ω v) (Ω' v)) (P v n) (N v n)
        (rmul v n) (μ v n) (μgrp v n) l _)
  trans v n x :=
    (congrArg (μ v n) (subgroupCohOneEquivOfIso_trans (katoOddPlaceI K v (Ω v) (Ω' v)) (ιs v n)
      (ιs v (n + 1)) _ _ (hτ v n) x)).trans (μtrans v n _)
  kerBound v n :=
    apx_kerBound (katoGapAε K v (Ω v) (Ω' v) (X n) (ιs v n))
      ((katoGapAφ K v (Ω v) (Ω' v)).app (X n)).hom (katoK16L4FrobSub P N Φ v n)
      (katoGapAε_frob K v (Ω v) (Ω' v) (X n) (ιs v n) (Φ v) (hΦ v)) (μ v n) k (kerB v n)
  kerCover v n :=
    apx_kerCover (katoGapAε K v (Ω v) (Ω' v) (X n) (ιs v n))
      ((katoGapAφ K v (Ω v) (Ω' v)).app (X n)).hom (katoK16L4FrobSub P N Φ v n)
      (katoGapAε_frob K v (Ω v) (Ω' v) (X n) (ιs v n) (Φ v) (hΦ v)) (μ v n) k (kerC v n)
  cokBound v n :=
    apx_cokBound (katoGapAε K v (Ω v) (Ω' v) (X n) (ιs v n))
      ((katoGapAφ K v (Ω v) (Ω' v)).app (X n)).hom (katoK16L4FrobSub P N Φ v n)
      (katoGapAε_frob K v (Ω v) (Ω' v) (X n) (ιs v n) (Φ v) (hΦ v)) (μ v n) k
      (fun c => c ∈ LinearMap.range (cycConeN (b v) (Fr v) (σ v) n)) (cokB v n)
  cokCover v n :=
    apx_cokCover (katoGapAε K v (Ω v) (Ω' v) (X n) (ιs v n)) (μ v n) k
      (fun c => c ∈ LinearMap.range (cycConeN (b v) (Fr v) (σ v) n)) (cokC v n)

include μfrob μgrp μtrans kerB kerC cokB cokC hΦ hτ hg in
/-- **The K16 cone data for the Gap A instance with approximate level maps, without
`FinitenessLiterature`.** Every deleted odd place is a cone place. -/
def katoK16ConeDataOfGapAApprox' [∀ v, Module.Free ℤ_[2] (Wb v)] [∀ v, Module.Finite ℤ_[2] (Wb v)]
    (hc : IsCompatAction cycTransition X τ act)
    (htors : ∀ n, ∃ k : ℕ, (2 ^ k : ℕ) • 𝟙 (X n) = 0)
    (hNfin : ∀ v n, Finite ((katoGapANFunctor K v (Ω v) (Ω' v)).obj (X n)).obj.V)
    (R : Type) [CommRing R] [Algebra cycIwasawaRing R] [Module.Flat cycIwasawaRing R]
    (h2 : IsUnit (2 : R))
    (hφ : ∀ v, Function.Injective ((cycCone (Fr v) (σ v)).baseChange R)) :
    K16ConeData R :=
  katoK16ConeDataApprox' (K16LevelApproxData.ofGapA data P N rmul πN πP Φ hΦ μ μfrob μgrp μtrans
      kerB kerC cokB cokC ιs hτ hg) hc htors
    (katoK16GapA_hWfin K M htors data hNfin) R h2 hφ

end LevelData

end ZInQ.Manuscript.RC.KatoSupport
