import ZInQKernel.Contrib.OneProof.K16IwasawaGlueConeActive
import ZInQKernel.Contrib.OneProof.K16LocalConeLevelLamN
import ZInQKernel.Contrib.OneProof.KatoOddPlaceTwistedActive
import ZInQKernel.Contrib.OneProof.KatoOddPlaceInertiaCohomologyOne
import ZInQKernel.Contrib.OneProof.IwasawaLimitConeDataActivePow
import ZInQKernel.Contrib.OneProof.K16LocalConeLevelLamTransH1

/-! # K16 cone data from the glue: L4's level identifications, the active summands, and the
finiteness-free variant

1. `K16LevelCycData.ofL4`: the fields `levelCyc`, `frob`, `trans` of `K16LevelCycData` from L4's
   `Λ`-linear level identifications (`levelCycLinEquiv`, `levelCycLinEquiv_frob_sub`,
   `levelTransLinH`, `levelCycLinEquiv_transH`, with `hT := tensIsoNaturalRight_rmul` and
   `hB := tensIsoNaturalRight_ed4`). The input is an identification
   `ε q n : W_q(X n) ≃+ W(N_{q,n} ⊗ P_{q,n})` of the Gap A module with L4's module carrying `φ`
   to `Φ − 1` and the transitions to `W(πN ⊗ πP)`. The field `linear` stays a hypothesis.
2. The active summands are killed by `2`: `katoK16_hE1_of_W`, `katoK16_hE2_of_W` (kernels and
   cokernels of `φ` on a module killed by `2`), and `katoOddPlace_W_two_nsmul_of_active` (the
   Gap A module at an active place, identified with `H¹(I_v, N ⊗ P)`, is killed by `2`, by
   `katoOddPlaceTwistActive`).
3. Finiteness without `FinitenessLiterature`: `katoK16Lam_finite_Hc1` (`H¹(RΓ(Y, B_n))` embeds in
   `∀ v, W_v(X n)`), `katoOddPlace_W_finite_of_iso` (the Gap A module identified with
   `subgroupCoh I 1 N` is finite, by `katoOddPlaceW_finite`), `katoK16Lam_iwasawa_exact_of_finite_cofiber`
   (exactness of the `Λ`-linear tower from L3's `k16_iwasawa_exact`), and
   `katoK16ConeDataOfGlue'`: the cone data through `K16ConeData.ofLimitsR`, with no
   `FinitenessLiterature` argument.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open NumberField IsLocalRing
open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.K16Finiteness ZInQ.Manuscript.RC.Even
  ZInQ.Contrib.K16LocalCone ZInQ.Contrib.HochschildSerre ZInQ.Contrib.TwoAdicCohomology
  ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.ProcyclicCohomology ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.TwistedCoefficients

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

section OfL4

variable {K : Type} [Field K] [NumberField K] {M : ℕ} [NeZero M]
  {X : ℕ → EtaleAb (k16U K M)} {τ : ∀ n, X (n + 1) ⟶ X n}
  {act : ∀ n, cycLevel n →+* End (X n)}
  {A : K16GapA K M} {ι Act : Type} {part : oddClosedSupport K M ≃ ι ⊕ Act}
  {κι : ι → Type} [∀ q, Fintype (κι q)] [∀ q, DecidableEq (κι q)] {Wb : ι → Type}
  [∀ q, AddCommGroup (Wb q)] [∀ q, Module ℤ_[2] (Wb q)]
  {b : ∀ q, Module.Basis (κι q) ℤ_[2] (Wb q)} {Fr : ∀ q, Wb q →ₗ[ℤ_[2]] Wb q}
  {σ : ι → cycIwasawaRingˣ}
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
  (Φ : ∀ q, D q) (qq qinv : ι → ℕ)
  (htame : ∀ q (U : Subgroup (I q)), IsOpen (U : Set (I q)) →
    (Fq q)⁻¹ * conjInv (I q) (Φ q) (Fq q) ^ qq q ∈ N' q ⊔ U)
  (hqinv : ∀ q n (m : (N q n).obj.V), (qinv q * qq q) • m = m)
  (hFr : ∀ q n (m : (N q n).obj.V), eN q n (qinv q • ((N q n).obj.ρ (Φ q)).asHom.hom m) =
    (frModMatrix (b q) (Fr q) n).mulVec (eN q n m))
  (hP : ∀ q n (p : (P q n).obj.V),
    intToLevel n (eP q n (((P q n).obj.ρ (Φ q : D q ⧸ I q)).asHom.hom p)) =
      seqRingLimProj cycTransition n (((σ q)⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
        intToLevel n (eP q n p))
  (πN : ∀ q n, N q (n + 1) ⟶ N q n) (πP : ∀ q n, P q (n + 1) ⟶ P q n)
  (hcN : ∀ q n a i, eN q n ((πN q n).hom.hom.hom a) i = cycCoeffReduction n (eN q (n + 1) a i))
  (hcP : ∀ q n p, eP q n ((πP q n).hom.hom.hom p) = intGroupReduction n (eP q (n + 1) p))
  (ε : ∀ q n, (A.W (part.symm (Sum.inl q))).obj (X n) ≃+
    (subgroupCoh (I q) 1 (levelTwist (I q) (P q n) (N q n))).obj.V)
  (hεφ : ∀ q n x, ε q n (((A.φ (part.symm (Sum.inl q))).app (X n)).hom x) =
    ((subgroupCoh (I q) 1 (levelTwist (I q) (P q n) (N q n))).obj.ρ (Φ q : D q ⧸ I q)).asHom.hom
      (ε q n x) - ε q n x)
  (hετ : ∀ q n x, ε q n (((A.W (part.symm (Sum.inl q))).map (τ n)).hom x) =
    ((subgroupCohFunctor (I q) 1).map (levelTwistMap (I q) (πN q n) (πP q n))).hom.hom.hom
      (ε q (n + 1) x))

/-- The level identification `W_q(X n) ≃+ cycConeLevel (κι q) n`: `ε` followed by L4's
`levelCycLinEquiv` (as an additive equivalence). -/
def katoK16LevelCycOfL4 (q : ι) (n : ℕ) :
    (A.W (part.symm (Sum.inl q))).obj (X n) ≃+ cycConeLevel (κι q) n :=
  letI := levelLamModule (I q) (P q n) n (hq q) (N q n) (htriv q n) (eN q n)
    (eP q n) (rmul q n) (hrmul q n) (tensIsoNaturalRight_rmul (I q) (P q n) n (N q n) (rmul q n))
  (ε q n).trans
    (levelCycLinEquiv (I q) (P q n) n (hq q) (N q n) (htriv q n) (eN q n) (eP q n) (rmul q n)
      (hrmul q n) (tensIsoNaturalRight_rmul (I q) (P q n) n (N q n) (rmul q n))).toAddEquiv

omit [∀ q, Fintype (κι q)] [∀ q, DecidableEq (κι q)] in
theorem katoK16LevelCycOfL4_apply (q : ι) (n : ℕ) (x) :
    katoK16LevelCycOfL4 D I P hq N htriv eN eP rmul hrmul ε q n x =
      levelCycLinEquiv (I q) (P q n) n (hq q) (N q n) (htriv q n) (eN q n) (eP q n) (rmul q n)
        (hrmul q n) (tensIsoNaturalRight_rmul (I q) (P q n) n (N q n) (rmul q n)) (ε q n x) :=
  rfl

include hεφ htame hqinv hFr hP in
theorem katoK16LevelCycOfL4_frob (q : ι) (n : ℕ) (x) :
    katoK16LevelCycOfL4 D I P hq N htriv eN eP rmul hrmul ε q n
        (((A.φ (part.symm (Sum.inl q))).app (X n)).hom x) =
      -(cycConeN (b q) (Fr q) (σ q) n (katoK16LevelCycOfL4 D I P hq N htriv eN eP rmul hrmul ε q n x)) := by
  rw [katoK16LevelCycOfL4_apply, katoK16LevelCycOfL4_apply, hεφ,
    ← levelFrobSubLin_apply (I q) (P q n) n (b q) (Fr q) (σ q) (hq q) (N q n) (htriv q n) (eN q n)
      (eP q n) (rmul q n) (hrmul q n)
      (tensIsoNaturalRight_rmul (I q) (P q n) n (N q n) (rmul q n)) (Φ q) (qq q) (qinv q)
      (htame q) (hqinv q n) (hFr q n) (hP q n)]
  exact levelCycLinEquiv_frob_sub (I q) (P q n) n (b q) (Fr q) (σ q) (hq q) (N q n) (htriv q n)
    (eN q n) (eP q n) (rmul q n) (hrmul q n)
    (tensIsoNaturalRight_rmul (I q) (P q n) n (N q n) (rmul q n)) (Φ q) (qq q) (qinv q)
    (htame q) (hqinv q n) (hFr q n) (hP q n) (ε q n x)

include hετ hcN hcP in
omit [∀ q, Fintype (κι q)] [∀ q, DecidableEq (κι q)] in
theorem katoK16LevelCycOfL4_trans (q : ι) (n : ℕ) (x) :
    katoK16LevelCycOfL4 D I P hq N htriv eN eP rmul hrmul ε q n
        (((A.W (part.symm (Sum.inl q))).map (τ n)).hom x) =
      cycConeTrans (κι q) n (katoK16LevelCycOfL4 D I P hq N htriv eN eP rmul hrmul ε q (n + 1) x) := by
  rw [katoK16LevelCycOfL4_apply, katoK16LevelCycOfL4_apply, hετ,
    ← levelTransLinH_apply (I q) n (hq q) (πN q n) (πP q n) (htriv q (n + 1)) (htriv q n)
      (eN q n) (eP q n) (eN q (n + 1)) (eP q (n + 1)) (rmul q n) (rmul q (n + 1)) (hrmul q n)
      (hrmul q (n + 1)) (tensIsoNaturalRight_rmul (I q) (P q n) n (N q n) (rmul q n))
      (tensIsoNaturalRight_rmul (I q) (P q (n + 1)) (n + 1) (N q (n + 1)) (rmul q (n + 1)))
      (tensIsoNaturalRight_ed4 (I q) (N q n) (πP q n)) (hcN q n) (hcP q n)]
  exact levelCycLinEquiv_transH (I q) n (hq q) (πN q n) (πP q n) (htriv q (n + 1)) (htriv q n)
    (eN q n) (eP q n) (eN q (n + 1)) (eP q (n + 1)) (rmul q n) (rmul q (n + 1)) (hrmul q n)
    (hrmul q (n + 1)) (tensIsoNaturalRight_rmul (I q) (P q n) n (N q n) (rmul q n))
    (tensIsoNaturalRight_rmul (I q) (P q (n + 1)) (n + 1) (N q (n + 1)) (rmul q (n + 1)))
    (tensIsoNaturalRight_ed4 (I q) (N q n) (πP q n)) (hcN q n) (hcP q n) (ε q (n + 1) x)

include hεφ hετ htame hqinv hFr hP hcN hcP in
/-- **`K16LevelCycData` from L4 edition 4.** `levelCyc`, `frob` and `trans` are L4's; the
`Λ`-linearity `hlin` (the local half `W(1 ⊗ [g]) ↔ levelGroupAct g`, together with the global
half for `ε`) is the remaining hypothesis. -/
def K16LevelCycData.ofL4
    (hlin : ∀ q n (l : cycIwasawaRing) x,
      katoK16LevelCycOfL4 D I P hq N htriv eN eP rmul hrmul ε q n
        (((A.W (part.symm (Sum.inl q))).map (act n (seqRingLimProj cycTransition n l)).asHom).hom x) =
      l • katoK16LevelCycOfL4 D I P hq N htriv eN eP rmul hrmul ε q n x) :
    K16LevelCycData K M (X := X) (τ := τ) (act := act) A part κι Wb b Fr σ where
  levelCyc := katoK16LevelCycOfL4 D I P hq N htriv eN eP rmul hrmul ε
  frob := katoK16LevelCycOfL4_frob D I P hq N htriv eN eP rmul hrmul Φ qq qinv htame hqinv hFr hP
    ε hεφ
  linear := hlin
  trans := katoK16LevelCycOfL4_trans D I P hq N htriv eN eP rmul hrmul πN πP hcN hcP ε hετ

end OfL4

section Active

variable {K : Type} [Field K] [NumberField K] {M : ℕ} [NeZero M]
  {X : ℕ → EtaleAb (k16U K M)} {act : ∀ n, cycLevel n →+* End (X n)}
  {A : K16GapA K M} {ι Act : Type} {part : oddClosedSupport K M ≃ ι ⊕ Act}

/-- **`E¹` is killed by `2`** when the active Gap A modules are. -/
theorem katoK16_hE1_of_W (hW : ∀ a n (w : (A.W (part.symm (Sum.inr a))).obj (X n)), 2 • w = 0)
    (n : ℕ) (z : katoK16E1 (X := X) (act := act) (A := A) (part := part) n) : 2 • z = 0 := by
  funext a
  exact Subtype.ext (hW a n (z a).1)

/-- **`E²` is killed by `2`** when the active Gap A modules are. -/
theorem katoK16_hE2_of_W (hW : ∀ a n (w : (A.W (part.symm (Sum.inr a))).obj (X n)), 2 • w = 0)
    (n : ℕ) (z : katoK16E2 (X := X) (act := act) (A := A) (part := part) n) : 2 • z = 0 := by
  funext a
  change 2 • z a = 0
  obtain ⟨w, hw⟩ := QuotientAddGroup.mk_surjective (z a)
  rw [← hw, ← QuotientAddGroup.mk_nsmul, hW a n w]
  rfl

/-- **`E¹` is killed by `2^k`** when every non-`ι` Gap A module is. -/
theorem katoK16_hE1Pow_of_W (k : ℕ)
    (hW : ∀ a n (w : (A.W (part.symm (Sum.inr a))).obj (X n)), (2 ^ k : ℕ) • w = 0)
    (n : ℕ) (z : katoK16E1 (X := X) (act := act) (A := A) (part := part) n) :
    (2 ^ k : ℕ) • z = 0 := by
  funext a
  exact Subtype.ext (hW a n (z a).1)

/-- **`E²` is killed by `2^k`** when every non-`ι` Gap A module is. -/
theorem katoK16_hE2Pow_of_W (k : ℕ)
    (hW : ∀ a n (w : (A.W (part.symm (Sum.inr a))).obj (X n)), (2 ^ k : ℕ) • w = 0)
    (n : ℕ) (z : katoK16E2 (X := X) (act := act) (A := A) (part := part) n) :
    (2 ^ k : ℕ) • z = 0 := by
  funext a
  change (2 ^ k : ℕ) • z a = 0
  obtain ⟨w, hw⟩ := QuotientAddGroup.mk_surjective (z a)
  rw [← hw, ← QuotientAddGroup.mk_nsmul, hW a n w]
  rfl

/-- "Killed by `2`" gives "killed by `2^k`" for `k ≥ 1`. -/
theorem two_pow_nsmul_of_two_nsmul {L : Type} [AddCommGroup L] {k : ℕ} (hk : 1 ≤ k) {w : L}
    (h : 2 • w = 0) : (2 ^ k : ℕ) • w = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add, pow_one, mul_nsmul, h, nsmul_zero]

/-- **Per-place discharge of the bound.** Split the non-`ι` places into active ones (Gap A
module killed by `2`, e.g. by `katoOddPlace_W_two_nsmul_of_active`) and the rest (old bad, killed
by `2^k`); then all are killed by `2^k`, `k ≥ 1`. -/
theorem katoK16_W_two_pow_of_places (k : ℕ) (hk : 1 ≤ k) (isActive : Act → Prop)
    (hact : ∀ a, isActive a → ∀ n (w : (A.W (part.symm (Sum.inr a))).obj (X n)), 2 • w = 0)
    (hold : ∀ a, ¬ isActive a → ∀ n (w : (A.W (part.symm (Sum.inr a))).obj (X n)),
      (2 ^ k : ℕ) • w = 0) :
    ∀ a n (w : (A.W (part.symm (Sum.inr a))).obj (X n)), (2 ^ k : ℕ) • w = 0 := by
  intro a n w
  by_cases h : isActive a
  · exact two_pow_nsmul_of_two_nsmul hk (hact a h n w)
  · exact hold a h n w

end Active

section ActivePlace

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

/-- A group identified with a discrete module `Y` with `2 • 𝟙 Y = 0` is killed by `2`. -/
theorem two_nsmul_of_equiv_of_id {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Wv : Type} [AddCommGroup Wv] {Y : DiscMod G} (e : Wv ≃+ Y.obj.V) (h : 2 • 𝟙 Y = 0)
    (w : Wv) : 2 • w = 0 := by
  apply e.injective
  rw [map_nsmul, map_zero]
  have h' := discMod_nsmul_apply (𝟙 Y) 2 (e w)
  rw [h] at h'
  exact h'.symm.trans rfl

/-- **The Gap A module at an active place is killed by `2`.** If it is identified with
`H¹(I_v, N ⊗ P)` with `N` killed by `2^k`, `I_v` trivial on `N`, and `I_v` acting on `P`
through the ramified quadratic character, it is killed by `2` (`katoOddPlaceTwistActive`). -/
theorem katoOddPlace_W_two_nsmul_of_active {Wv : Type} [AddCommGroup Wv]
    (N P : DiscMod (katoOddPlaceD K v Ω Ω'))
    (e : Wv ≃+ (subgroupCoh (katoOddPlaceI K v Ω Ω') 1 (tensObj N P)).obj.V)
    (k : ℕ) (hN : ∀ x : N.obj.V, 2 ^ k • x = 0)
    (hNI : ∀ σ ∈ katoOddPlaceI K v Ω Ω', ∀ n : N.obj.V, (N.obj.ρ σ).asHom.hom n = n)
    (hPfix : KatoOddPlaceQuadFix K v Ω Ω' P) (hPneg : KatoOddPlaceQuadNeg K v Ω Ω' P)
    (w : Wv) : 2 • w = 0 := by
  let _ : HasDerivedCategory.{1} AddCommGrpCat.{0} := HasDerivedCategory.standard _
  exact two_nsmul_of_equiv_of_id e
    (katoOddPlaceTwistActive.{1, 0} K v Ω Ω' N P k hN hNI hPfix hPneg).1 w

/-- **The Gap A module is finite** when it is identified with `subgroupCoh I_v 1 N` for a finite
`N` killed by `2^k` (`katoOddPlaceW_finite`). -/
theorem katoOddPlace_W_finite_of_iso {Wv : Type} [AddCommGroup Wv]
    (N : DiscMod ((StrictHenselizationGalois.integralClosureValuationSubring
      (katoOddPlaceLocalRing K v) Ω (FractionRing (katoOddPlaceStrict K v Ω)) Ω').decompositionSubgroup
        (FractionRing (katoOddPlaceLocalRing K v))))
    [Finite N.obj.V] (k : ℕ) (hN : ∀ x : N.obj.V, 2 ^ k • x = 0)
    (e : Wv ≃+ (subgroupCoh ((StrictHenselizationGalois.integralClosureValuationSubring
      (katoOddPlaceLocalRing K v) Ω (FractionRing (katoOddPlaceStrict K v Ω)) Ω').inertiaSubgroup
        (FractionRing (katoOddPlaceLocalRing K v))) 1 N).obj.V) : Finite Wv :=
  let _ : HasDerivedCategory.{1} AddCommGrpCat.{0} := HasDerivedCategory.standard _
  have := katoOddPlaceW_finite.{1, 0} K v Ω Ω' N k hN
  Finite.of_equiv _ e.symm.toEquiv

end ActivePlace

section Finite

variable {K : Type} [Field K] [NumberField K] {M : ℕ} [NeZero M]
  {X : ℕ → EtaleAb (k16U K M)} {τ : ∀ n, X (n + 1) ⟶ X n}
  {act : ∀ n, cycLevel n →+* End (X n)} (hc : IsCompatAction cycTransition X τ act)

/-- The odd places form a finite type. -/
local instance katoK16FiniteOddFintype : Fintype (oddClosedSupport K M) := Fintype.ofFinite _

/-- **`H¹(RΓ(Y, B_n))` is finite** when every Gap A module `W_v(X n)` is: it is
`∀ v, ker φ_v ⊆ ∀ v, W_v(X n)`. -/
theorem katoK16Lam_finite_Hc1 (A : K16GapA K M) (htors : ∀ n, ∃ k : ℕ, (2 ^ k : ℕ) • 𝟙 (X n) = 0)
    (hWfin : ∀ v n, Finite ((A.W v).obj (X n))) (n : ℕ) :
    Finite ((katoK16LamTower K M hc).E n).Hc1 := by
  have : ∀ v, Finite ((A.W v).obj (X n)) := fun v => hWfin v n
  have : ∀ v, Finite (((A.φ v).app (X n)).hom.ker) := fun v =>
    Finite.of_injective _ Subtype.val_injective
  exact Finite.of_equiv _ (katoK16ZOne K M A htors n).symm.toEquiv

omit [NumberField K] [NeZero M] in
/-- **Exactness of the `Λ`-linear tower from finite cofiber cohomology** (L3's
`k16_iwasawa_exact`; no `FinitenessLiterature`). -/
theorem katoK16Lam_iwasawa_exact_of_finite_cofiber
    (hfin : ∀ n, Finite ((katoK16LamTower K M hc).E n).Hc1) :
    Function.Injective (katoK16LamTower K M hc).limF₁ ∧
      Function.Exact (katoK16LamTower K M hc).limF₁ (katoK16LamTower K M hc).limPi₁ ∧
      Function.Exact (katoK16LamTower K M hc).limF₂ (katoK16LamTower K M hc).limC₂ :=
  k16_iwasawa_exact (katoK16LamTower K M hc)
    (fun n => (etaleK16GlueLevel_exact (katoFullOpen K M) (X n)).1)
    (fun n => (etaleK16GlueLevel_exact (katoFullOpen K M) (X n)).2.1)
    (fun n => (etaleK16GlueLevel_exact (katoFullOpen K M) (X n)).2.2.2.1)
    (fun n => (etaleK16GlueLevel_exact (katoFullOpen K M) (X n)).2.2.2.2)
    hfin

variable {A : K16GapA K M} (htors : ∀ n, ∃ k : ℕ, (2 ^ k : ℕ) • 𝟙 (X n) = 0)
  {ι Act : Type} {part : oddClosedSupport K M ≃ ι ⊕ Act}
  {κι : ι → Type} [∀ q, Fintype (κι q)] [∀ q, DecidableEq (κι q)] {Wb : ι → Type}
  [∀ q, AddCommGroup (Wb q)] [∀ q, Module ℤ_[2] (Wb q)]
  {b : ∀ q, Module.Basis (κι q) ℤ_[2] (Wb q)} {Fr : ∀ q, Wb q →ₗ[ℤ_[2]] Wb q}
  {σ : ι → cycIwasawaRingˣ}
  (L : K16LevelCycData K M (X := X) (τ := τ) (act := act) A part κι Wb b Fr σ)

/-- **The cone data from the glue, active summand killed by `2^k`** (L3 edition 7's
`ofEtaleCycWithActivePow`). -/
def katoK16ConeDataOfGluePow [∀ q, Module.Free ℤ_[2] (Wb q)] [∀ q, Module.Finite ℤ_[2] (Wb q)]
    [Fintype ι] [DecidableEq ι] (hL : FinitenessLiterature.{0}) (hM : M ≠ 0)
    (hloc : ∀ n, IsFiniteLocallyConstantTwoPower (X n))
    (R : Type) [CommRing R] [Algebra cycIwasawaRing R] [Module.Flat cycIwasawaRing R]
    (h2 : IsUnit (2 : R)) (k : ℕ)
    (hφ : ∀ q, Function.Injective ((cycCone (Fr q) (σ q)).baseChange R))
    (hE1 : ∀ n (z : katoK16E1 (X := X) (act := act) (A := A) (part := part) n), (2 ^ k : ℕ) • z = 0)
    (hE2 : ∀ n (z : katoK16E2 (X := X) (act := act) (A := A) (part := part) n), (2 ^ k : ℕ) • z = 0) :
    K16ConeData R :=
  K16ConeData.ofEtaleCycWithActivePow K M hc hL hM hloc R h2 k κι Wb b Fr σ hφ
    (fun n => katoK16E1 (X := X) (act := act) (A := A) (part := part) n) (katoK16PE1 hc) hE1
    (katoK16EOne hc htors L) (katoK16EOne_trans hc htors L)
    (fun n => katoK16E2 (X := X) (act := act) (A := A) (part := part) n) (katoK16PE2 hc) hE2
    (katoK16ETwo hc htors L) (katoK16ETwo_trans hc htors L)

/-- **Edition 3's `katoK16ConeDataOfGlue` is the case `k = 1`.** -/
theorem katoK16ConeDataOfGlue_eq_pow [∀ q, Module.Free ℤ_[2] (Wb q)]
    [∀ q, Module.Finite ℤ_[2] (Wb q)] [Fintype ι] [DecidableEq ι]
    (hL : FinitenessLiterature.{0}) (hM : M ≠ 0)
    (hloc : ∀ n, IsFiniteLocallyConstantTwoPower (X n))
    (R : Type) [CommRing R] [Algebra cycIwasawaRing R] [Module.Flat cycIwasawaRing R]
    (h2 : IsUnit (2 : R))
    (hφ : ∀ q, Function.Injective ((cycCone (Fr q) (σ q)).baseChange R))
    (hE1 : ∀ n (z : katoK16E1 (X := X) (act := act) (A := A) (part := part) n), 2 • z = 0)
    (hE2 : ∀ n (z : katoK16E2 (X := X) (act := act) (A := A) (part := part) n), 2 • z = 0) :
    katoK16ConeDataOfGlue hc htors L hL hM hloc R h2 hφ hE1 hE2 =
      katoK16ConeDataOfGluePow hc htors L hL hM hloc R h2 1 hφ
        (fun n => two_pow_one_nsmul_of_two_nsmul (hE1 n))
        (fun n => two_pow_one_nsmul_of_two_nsmul (hE2 n)) :=
  rfl

/-- **The cone data from the glue, without `FinitenessLiterature`, active summand killed by
`2^k`.** Exactness comes from the finite-cofiber route
(`katoK16Lam_iwasawa_exact_of_finite_cofiber`), with finiteness of `H¹(RΓ(Y, B_n))` from
finiteness of the Gap A modules (`hWfin`; see `katoOddPlace_W_finite_of_iso`). The
identifications are those of `katoK16ConeDataOfGlue`. -/
def katoK16ConeDataOfGluePow' [∀ q, Module.Free ℤ_[2] (Wb q)] [∀ q, Module.Finite ℤ_[2] (Wb q)]
    [Fintype ι] [DecidableEq ι]
    (hWfin : ∀ v n, Finite ((A.W v).obj (X n)))
    (R : Type) [CommRing R] [Algebra cycIwasawaRing R] [Module.Flat cycIwasawaRing R]
    (h2 : IsUnit (2 : R)) (k : ℕ)
    (hφ : ∀ q, Function.Injective ((cycCone (Fr q) (σ q)).baseChange R))
    (hE1 : ∀ n (z : katoK16E1 (X := X) (act := act) (A := A) (part := part) n), (2 ^ k : ℕ) • z = 0)
    (hE2 : ∀ n (z : katoK16E2 (X := X) (act := act) (A := A) (part := part) n), (2 ^ k : ℕ) • z = 0) :
    K16ConeData R :=
  K16ConeData.ofLimitsR R (katoK16LamTower K M hc)
    (fun q => TensorProduct ℤ_[2] cycIwasawaRing (Wb q)) (fun q => cycCone (Fr q) (σ q))
    (katoK16Lam_iwasawa_exact_of_finite_cofiber hc (katoK16Lam_finite_Hc1 hc A htors hWfin))
    (coneKerEquivActivePow R (katoK16LamTower K M hc)
      (fun q => TensorProduct ℤ_[2] cycIwasawaRing (Wb q)) (fun q => cycCone (Fr q) (σ q))
      (coneE₃ActivePow (katoK16LamTower K M hc) (fun q => TensorProduct ℤ_[2] cycIwasawaRing (Wb q))
        (fun q => cycCone (Fr q) (σ q)) (fun q => cycConeLevel (κι q)) (fun q => cycConeTrans (κι q))
        (fun q => cycConeN (b q) (Fr q) (σ q)) (fun q => cycConeN_isSeqHom (b q) (Fr q) (σ q))
        (fun q => cycKappa (b q)) (fun q => cycKappa_cone (b q) (Fr q) (σ q))
        (fun n => katoK16E1 (X := X) (act := act) (A := A) (part := part) n) (katoK16PE1 hc)
        (katoK16EOne hc htors L) (katoK16EOne_trans hc htors L))
      k (seqLim_two_pow_nsmul (O := cycIwasawaRing)
        (E := fun n => katoK16E1 (X := X) (act := act) (A := A) (part := part) n) (katoK16PE1 hc) k hE1) h2)
    (coneCokEquivActivePow R (katoK16LamTower K M hc)
      (fun q => TensorProduct ℤ_[2] cycIwasawaRing (Wb q)) (fun q => cycCone (Fr q) (σ q))
      (coneE₆ActivePow (katoK16LamTower K M hc) (fun q => TensorProduct ℤ_[2] cycIwasawaRing (Wb q))
        (fun q => cycCone (Fr q) (σ q)) (fun q => cycConeLevel (κι q)) (fun q => cycConeTrans (κι q))
        (fun q => cycConeN (b q) (Fr q) (σ q)) (fun q => cycConeN_isSeqHom (b q) (Fr q) (σ q))
        (fun q => cycKappa (b q)) (fun q => cycKappa_cone (b q) (Fr q) (σ q))
        (fun _ n => cycConeLevel_finite n)
        (fun n => katoK16E2 (X := X) (act := act) (A := A) (part := part) n) (katoK16PE2 hc)
        (katoK16ETwo hc htors L) (katoK16ETwo_trans hc htors L))
      k (seqLim_two_pow_nsmul (O := cycIwasawaRing)
        (E := fun n => katoK16E2 (X := X) (act := act) (A := A) (part := part) n) (katoK16PE2 hc) k hE2) h2) hφ

/-- **The finiteness-free cone data, `k = 1`** (active summand killed by `2`). -/
def katoK16ConeDataOfGlue' [∀ q, Module.Free ℤ_[2] (Wb q)] [∀ q, Module.Finite ℤ_[2] (Wb q)]
    [Fintype ι] [DecidableEq ι]
    (hWfin : ∀ v n, Finite ((A.W v).obj (X n)))
    (R : Type) [CommRing R] [Algebra cycIwasawaRing R] [Module.Flat cycIwasawaRing R]
    (h2 : IsUnit (2 : R))
    (hφ : ∀ q, Function.Injective ((cycCone (Fr q) (σ q)).baseChange R))
    (hE1 : ∀ n (z : katoK16E1 (X := X) (act := act) (A := A) (part := part) n), 2 • z = 0)
    (hE2 : ∀ n (z : katoK16E2 (X := X) (act := act) (A := A) (part := part) n), 2 • z = 0) :
    K16ConeData R :=
  katoK16ConeDataOfGluePow' hc htors L hWfin R h2 1 hφ
    (fun n => two_pow_one_nsmul_of_two_nsmul (hE1 n))
    (fun n => two_pow_one_nsmul_of_two_nsmul (hE2 n))

end Finite

end ZInQ.Manuscript.RC.KatoSupport
