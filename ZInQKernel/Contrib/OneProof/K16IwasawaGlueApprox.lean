import ZInQKernel.Contrib.OneProof.K16IwasawaGlueGapA
import ZInQKernel.Contrib.OneProof.IwasawaLimitConeDataApprox

/-! # K16 cone data from approximate level maps, without `FinitenessLiterature`

Every deleted odd place is a cone place. At each place `v` and level `n`, an approximate level
map `lev v n : W_v(X n) →+ cycConeLevel (κ v) n` (e.g. L4's map to `W̄_v/2ⁿ ⊗ P_n`) carries `φ_v`
to `−cycConeN`, is `Λ`-linear and compatible with the transitions; the induced maps on kernels
and cokernels of `φ_v` have kernels and cokernels killed by `2^k` uniformly
(`K16LevelApproxData`).

* `katoK16F1`, `katoK16F2`: `H^i(RΓ(Y, B_n)) → ∀ v, ker / coker cycConeN_{v,n}`, the splitting,
  Gap A's `e1` / `e2`, and the induced level maps; `Λ`-linear maps of systems with kernels and
  cokernels killed by `2^k` (`katoK16F1_ker`, `katoK16F1_cok`, `katoK16F2_ker`,
  `katoK16F2_cok`, `katoK16F1_isSeqHom`, `katoK16F2_isSeqHom`).
* `katoK16Lam_finite_Hc2`: `H²(RΓ(Y, B_n))` is finite when every `W_v(X n)` is.
* `katoK16ConeDataApprox'`: the cone data through `K16ConeData.ofLimitsR` with L3's
  `coneKerEquivApprox` / `coneCokEquivApprox`; exactness from the finite-cofiber route.
* `katoK16ConeDataOfGapAApprox'`: the same for the Gap A instance `katoK16GapAOfData data`,
  with `hWfin` from finiteness of the generic stalks.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open NumberField IsLocalRing
open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.K16Finiteness ZInQ.Manuscript.RC.Even
  ZInQ.Contrib.K16LocalCone ZInQ.Contrib.HochschildSerre ZInQ.Contrib.TwoAdicCohomology
  ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.ProcyclicCohomology ZInQ.Contrib.EtaleFieldGalois

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

section Approx

variable (K : Type) [Field K] [NumberField K] (M : ℕ) [NeZero M]
  {X : ℕ → EtaleAb (k16U K M)} {τ : ∀ n, X (n + 1) ⟶ X n}
  {act : ∀ n, cycLevel n →+* End (X n)}

/-- The odd places form a finite type. -/
local instance katoK16ApproxOddFintype : Fintype (oddClosedSupport K M) := Fintype.ofFinite _

/-- Decidable equality of odd places (classical). -/
local instance katoK16ApproxOddDecEq : DecidableEq (oddClosedSupport K M) := Classical.decEq _

variable (A : K16GapA K M)
  (κ : oddClosedSupport K M → Type) [∀ v, Fintype (κ v)] [∀ v, DecidableEq (κ v)]
  (Wb : oddClosedSupport K M → Type) [∀ v, AddCommGroup (Wb v)] [∀ v, Module ℤ_[2] (Wb v)]
  (b : ∀ v, Module.Basis (κ v) ℤ_[2] (Wb v)) (Fr : ∀ v, Wb v →ₗ[ℤ_[2]] Wb v)
  (σ : oddClosedSupport K M → cycIwasawaRingˣ) (k : ℕ)

/-- **Approximate level maps at every odd place.** `lev v n : W_v(X n) →+ cycConeLevel (κ v) n`
carries `φ_v` to `−cycConeN`, is `Λ`-linear and compatible with the transitions; the induced
maps on kernels and cokernels of `φ_v` have kernels and cokernels killed by `2^k`. -/
structure K16LevelApproxData where
  lev : ∀ v n, (A.W v).obj (X n) →+ cycConeLevel (κ v) n
  frob : ∀ v n x, lev v n (((A.φ v).app (X n)).hom x) = -(cycConeN (b v) (Fr v) (σ v) n (lev v n x))
  linear : ∀ v n (l : cycIwasawaRing) x,
    lev v n (((A.W v).map (act n (seqRingLimProj cycTransition n l)).asHom).hom x) = l • lev v n x
  trans : ∀ v n x, lev v n (((A.W v).map (τ n)).hom x) = cycConeTrans (κ v) n (lev v (n + 1) x)
  kerBound : ∀ v n x, ((A.φ v).app (X n)).hom x = 0 → lev v n x = 0 → (2 ^ k : ℕ) • x = 0
  kerCover : ∀ v n y, cycConeN (b v) (Fr v) (σ v) n y = 0 →
    ∃ x, ((A.φ v).app (X n)).hom x = 0 ∧ lev v n x = (2 ^ k : ℕ) • y
  cokBound : ∀ v n x, lev v n x ∈ LinearMap.range (cycConeN (b v) (Fr v) (σ v) n) →
    (2 ^ k : ℕ) • x ∈ ((A.φ v).app (X n)).hom.range
  cokCover : ∀ v n y, ∃ x, (2 ^ k : ℕ) • y - lev v n x ∈ LinearMap.range (cycConeN (b v) (Fr v) (σ v) n)

variable {K M A κ Wb b Fr σ k}
variable (L : K16LevelApproxData K M (X := X) (τ := τ) (act := act) A κ Wb b Fr σ k)

/-- The induced map on kernels. -/
def K16LevelApproxData.kerHom (v : oddClosedSupport K M) (n : ℕ) :
    ((A.φ v).app (X n)).hom.ker →+ LinearMap.ker (cycConeN (b v) (Fr v) (σ v) n) where
  toFun z := ⟨L.lev v n z.1, by
    rw [LinearMap.mem_ker, ← neg_eq_zero, ← L.frob, (AddMonoidHom.mem_ker).mp z.2, map_zero]⟩
  map_zero' := Subtype.ext (map_zero (L.lev v n))
  map_add' z z' := Subtype.ext (map_add (L.lev v n) z.1 z'.1)

theorem K16LevelApproxData.range_le_ker (v : oddClosedSupport K M) (n : ℕ) :
    ((A.φ v).app (X n)).hom.range ≤
      (((LinearMap.range (cycConeN (b v) (Fr v) (σ v) n)).mkQ.toAddMonoidHom).comp
        (L.lev v n)).ker := by
  rintro _ ⟨y, rfl⟩
  rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, L.frob]
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    (Submodule.neg_mem _ (LinearMap.mem_range_self _ _))

/-- The induced map on cokernels. -/
def K16LevelApproxData.cokHom (v : oddClosedSupport K M) (n : ℕ) :
    ((A.W v).obj (X n) ⧸ ((A.φ v).app (X n)).hom.range) →+ cokFam (cycConeN (b v) (Fr v) (σ v)) n :=
  QuotientAddGroup.lift _ (((LinearMap.range (cycConeN (b v) (Fr v) (σ v) n)).mkQ.toAddMonoidHom).comp
    (L.lev v n)) (L.range_le_ker v n)

theorem K16LevelApproxData.cokHom_mk (v : oddClosedSupport K M) (n : ℕ) (y) :
    L.cokHom v n (QuotientAddGroup.mk y) = Submodule.Quotient.mk (L.lev v n y) := rfl

theorem K16LevelApproxData.cokHom_smul (v : oddClosedSupport K M) (n : ℕ) (l : cycIwasawaRing) (z) :
    L.cokHom v n (QuotientAddGroup.map _ _ ((A.W v).map
      (act n (seqRingLimProj cycTransition n l)).asHom).hom (natTrans_range_le (A.φ v) _) z) =
      l • L.cokHom v n z := by
  induction z using QuotientAddGroup.induction_on with
  | H y =>
    rw [QuotientAddGroup.map_mk, L.cokHom_mk, L.cokHom_mk, L.linear]
    rfl

theorem K16LevelApproxData.cokHom_trans (v : oddClosedSupport K M) (n : ℕ) (z) :
    L.cokHom v n (QuotientAddGroup.map _ _ ((A.W v).map (τ n)).hom (natTrans_range_le (A.φ v) _) z) =
      cokTrans (cycConeTrans (κ v)) (cycConeN (b v) (Fr v) (σ v))
        (cycConeN_isSeqHom (b v) (Fr v) (σ v)) n (L.cokHom v (n + 1) z) := by
  induction z using QuotientAddGroup.induction_on with
  | H y =>
    rw [QuotientAddGroup.map_mk, L.cokHom_mk, L.cokHom_mk, L.trans]
    rfl

variable (hc : IsCompatAction cycTransition X τ act)
  (htors : ∀ n, ∃ k : ℕ, (2 ^ k : ℕ) • 𝟙 (X n) = 0)

/-- `f1` as an additive map. -/
def katoK16F1Add (n : ℕ) :
    (k16TermC (katoFullOpen K M) 1).obj (X n) →+ ∀ v, LinearMap.ker (cycConeN (b v) (Fr v) (σ v) n) :=
  AddMonoidHom.mk' (fun x v => L.kerHom v n (katoK16ZOne K M A htors n x v)) fun x y => by
    funext v
    rw [map_add, Pi.add_apply, map_add]
    rfl

theorem katoK16F1Add_apply (n : ℕ) (x) (v : oddClosedSupport K M) :
    katoK16F1Add L htors n x v = L.kerHom v n (katoK16ZOne K M A htors n x v) := rfl

theorem katoK16F1Add_map {m n : ℕ} (e : X m ⟶ X n) (x) (v : oddClosedSupport K M) :
    (katoK16F1Add L htors n (((k16TermC (katoFullOpen K M) 1).map e).hom x) v :
        cycConeLevel (κ v) n) =
      L.lev v n (((A.W v).map e).hom (katoK16ZOne K M A htors m x v)) := by
  change L.lev v n (katoK16ZOne K M A htors n (((k16TermC (katoFullOpen K M) 1).map e).hom x) v).1 = _
  rw [katoK16ZOne_naturality]

/-- **`f1`**: `H¹(RΓ(Y, B_n)) →ₗ[Λ] ∀ v, ker cycConeN_{v,n}`. -/
def katoK16F1 (n : ℕ) : ((katoK16LamTower K M hc).E n).Hc1 →ₗ[cycIwasawaRing]
    ∀ v, LinearMap.ker (cycConeN (b v) (Fr v) (σ v) n) :=
  { katoK16F1Add L htors n with
    map_smul' := fun l x => by
      change katoK16F1Add L htors n (((k16TermC (katoFullOpen K M) 1).map
          (act n (seqRingLimProj cycTransition n l)).asHom).hom x) = _
      funext v
      apply Subtype.ext
      refine (katoK16F1Add_map L htors _ x v).trans ?_
      rw [L.linear]
      rfl }

theorem katoK16F1_isSeqHom :
    IsSeqHom (katoK16LamTower K M hc).pHc1
      (piTrans (P := fun v n => LinearMap.ker (cycConeN (b v) (Fr v) (σ v) n))
        fun v => kerTrans (cycConeTrans (κ v)) (cycConeN (b v) (Fr v) (σ v))
          (cycConeN_isSeqHom (b v) (Fr v) (σ v))) (katoK16F1 L hc htors) := by
  intro n x
  change katoK16F1Add L htors n (((k16TermC (katoFullOpen K M) 1).map (τ n)).hom x) = _
  funext v
  apply Subtype.ext
  refine (katoK16F1Add_map L htors _ x v).trans ?_
  rw [L.trans]
  rfl

theorem katoK16F1_ker (n : ℕ) (x) (hx : katoK16F1 L hc htors n x = 0) : (2 ^ k : ℕ) • x = 0 := by
  have h : ∀ v, (2 ^ k : ℕ) • katoK16ZOne K M A htors n x v = 0 := fun v => by
    apply Subtype.ext
    refine L.kerBound v n _ (katoK16ZOne K M A htors n x v).2 ?_
    exact congrArg Subtype.val (congrFun hx v)
  have key : (2 ^ k : ℕ) • (show (k16TermC (katoFullOpen K M) 1).obj (X n) from x) = 0 := by
    apply (katoK16ZOne K M A htors n).injective
    rw [map_nsmul, map_zero]
    exact funext h
  exact key

theorem katoK16F1_cok (n : ℕ) (y) : ∃ x, katoK16F1 L hc htors n x = (2 ^ k : ℕ) • y := by
  choose z hz using fun v => L.kerCover v n (y v).1 (y v).2
  refine ⟨(katoK16ZOne K M A htors n).symm fun v => ⟨z v, (hz v).1⟩, ?_⟩
  funext v
  apply Subtype.ext
  change L.lev v n ((katoK16ZOne K M A htors n) ((katoK16ZOne K M A htors n).symm
    fun v => ⟨z v, (hz v).1⟩) v).1 = _
  rw [AddEquiv.apply_symm_apply]
  exact (hz v).2

/-- `f2` as an additive map. -/
def katoK16F2Add (n : ℕ) :
    (k16TermC (katoFullOpen K M) 2).obj (X n) →+ ∀ v, cokFam (cycConeN (b v) (Fr v) (σ v)) n :=
  AddMonoidHom.mk' (fun x v => L.cokHom v n (katoK16ZTwo K M A htors n x v)) fun x y => by
    funext v
    rw [map_add, Pi.add_apply, map_add]
    rfl

theorem katoK16F2Add_map {m n : ℕ} (e : X m ⟶ X n) (x) (v : oddClosedSupport K M) :
    katoK16F2Add L htors n (((k16TermC (katoFullOpen K M) 2).map e).hom x) v =
      L.cokHom v n (QuotientAddGroup.map _ _ ((A.W v).map e).hom (natTrans_range_le (A.φ v) e)
        (katoK16ZTwo K M A htors m x v)) := by
  change L.cokHom v n (katoK16ZTwo K M A htors n (((k16TermC (katoFullOpen K M) 2).map e).hom x) v) = _
  rw [katoK16ZTwo_naturality]

/-- **`f2`**: `H²(RΓ(Y, B_n)) →ₗ[Λ] ∀ v, coker cycConeN_{v,n}`. -/
def katoK16F2 (n : ℕ) : ((katoK16LamTower K M hc).E n).Hc2 →ₗ[cycIwasawaRing]
    ∀ v, cokFam (cycConeN (b v) (Fr v) (σ v)) n :=
  { katoK16F2Add L htors n with
    map_smul' := fun l x => by
      change katoK16F2Add L htors n (((k16TermC (katoFullOpen K M) 2).map
          (act n (seqRingLimProj cycTransition n l)).asHom).hom x) = _
      funext v
      exact (katoK16F2Add_map L htors _ x v).trans (L.cokHom_smul v n l _) }

theorem katoK16F2_isSeqHom :
    IsSeqHom (katoK16LamTower K M hc).pHc2
      (piTrans (P := fun v n => cokFam (cycConeN (b v) (Fr v) (σ v)) n)
        fun v => cokTrans (cycConeTrans (κ v)) (cycConeN (b v) (Fr v) (σ v))
          (cycConeN_isSeqHom (b v) (Fr v) (σ v))) (katoK16F2 L hc htors) := by
  intro n x
  change katoK16F2Add L htors n (((k16TermC (katoFullOpen K M) 2).map (τ n)).hom x) = _
  funext v
  exact (katoK16F2Add_map L htors _ x v).trans (L.cokHom_trans v n _)

theorem katoK16F2_ker (n : ℕ) (x) (hx : katoK16F2 L hc htors n x = 0) : (2 ^ k : ℕ) • x = 0 := by
  have h : ∀ v, (2 ^ k : ℕ) • katoK16ZTwo K M A htors n x v = 0 := fun v => by
    have hv : L.cokHom v n (katoK16ZTwo K M A htors n x v) = 0 := congrFun hx v
    obtain ⟨w, hw⟩ := QuotientAddGroup.mk_surjective (katoK16ZTwo K M A htors n x v)
    rw [← hw] at hv ⊢
    rw [L.cokHom_mk, Submodule.Quotient.mk_eq_zero] at hv
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact L.cokBound v n w hv
  have key : (2 ^ k : ℕ) • (show (k16TermC (katoFullOpen K M) 2).obj (X n) from x) = 0 := by
    apply (katoK16ZTwo K M A htors n).injective
    rw [map_nsmul, map_zero]
    exact funext h
  exact key

theorem katoK16F2_cok (n : ℕ) (y) : ∃ x, katoK16F2 L hc htors n x = (2 ^ k : ℕ) • y := by
  choose z hz using fun v => Submodule.Quotient.mk_surjective _ (y v)
  choose w hw using fun v => L.cokCover v n (z v)
  refine ⟨(katoK16ZTwo K M A htors n).symm fun v => QuotientAddGroup.mk (w v), ?_⟩
  funext v
  change L.cokHom v n ((katoK16ZTwo K M A htors n) ((katoK16ZTwo K M A htors n).symm
    fun v => QuotientAddGroup.mk (w v)) v) = _
  rw [AddEquiv.apply_symm_apply, L.cokHom_mk, Pi.smul_apply, ← hz v, ← Submodule.Quotient.mk_smul,
    eq_comm, Submodule.Quotient.eq]
  exact hw v

/-- **`H²(RΓ(Y, B_n))` is finite** when every Gap A module `W_v(X n)` is: it is
`∀ v, coker φ_v`, a quotient of `∀ v, W_v(X n)`. -/
theorem katoK16Lam_finite_Hc2 (A : K16GapA K M) (htors : ∀ n, ∃ k : ℕ, (2 ^ k : ℕ) • 𝟙 (X n) = 0)
    (hWfin : ∀ v n, Finite ((A.W v).obj (X n))) (n : ℕ) :
    Finite ((katoK16LamTower K M hc).E n).Hc2 := by
  have : ∀ v, Finite ((A.W v).obj (X n)) := fun v => hWfin v n
  have : ∀ v, Finite ((A.W v).obj (X n) ⧸ ((A.φ v).app (X n)).hom.range) := fun v =>
    Finite.of_surjective _ (QuotientAddGroup.mk_surjective)
  exact Finite.of_equiv _ (katoK16ZTwo K M A htors n).symm.toEquiv

/-- **The cone data from approximate level maps, without `FinitenessLiterature`.** All deleted
odd places are cone places; `ofLimitsR` with L3's `coneKerEquivApprox` / `coneCokEquivApprox`
for `katoK16F1`, `katoK16F2`; exactness from the finite-cofiber route. -/
def katoK16ConeDataApprox' [∀ v, Module.Free ℤ_[2] (Wb v)] [∀ v, Module.Finite ℤ_[2] (Wb v)]
    (hWfin : ∀ v n, Finite ((A.W v).obj (X n)))
    (R : Type) [CommRing R] [Algebra cycIwasawaRing R] [Module.Flat cycIwasawaRing R]
    (h2 : IsUnit (2 : R))
    (hφ : ∀ v, Function.Injective ((cycCone (Fr v) (σ v)).baseChange R)) :
    K16ConeData R :=
  K16ConeData.ofLimitsR R (katoK16LamTower K M hc)
    (fun v => TensorProduct ℤ_[2] cycIwasawaRing (Wb v)) (fun v => cycCone (Fr v) (σ v))
    (katoK16Lam_iwasawa_exact_of_finite_cofiber hc (katoK16Lam_finite_Hc1 hc A htors hWfin))
    (coneKerEquivApprox R (katoK16LamTower K M hc)
      (fun v => TensorProduct ℤ_[2] cycIwasawaRing (Wb v)) (fun v => cycCone (Fr v) (σ v))
      (fun v => cycConeLevel (κ v)) (fun v => cycConeTrans (κ v))
      (fun v => cycConeN (b v) (Fr v) (σ v)) (fun v => cycConeN_isSeqHom (b v) (Fr v) (σ v))
      (fun v => cycKappa (b v)) (fun v => cycKappa_cone (b v) (Fr v) (σ v))
      (katoK16F1 L hc htors) (katoK16F1_isSeqHom L hc htors)
      (katoK16Lam_finite_Hc1 hc A htors hWfin) h2 k
      (katoK16F1_ker L hc htors) (katoK16F1_cok L hc htors))
    (coneCokEquivApprox R (katoK16LamTower K M hc)
      (fun v => TensorProduct ℤ_[2] cycIwasawaRing (Wb v)) (fun v => cycCone (Fr v) (σ v))
      (fun v => cycConeLevel (κ v)) (fun v => cycConeTrans (κ v))
      (fun v => cycConeN (b v) (Fr v) (σ v)) (fun v => cycConeN_isSeqHom (b v) (Fr v) (σ v))
      (fun v => cycKappa (b v)) (fun v => cycKappa_cone (b v) (Fr v) (σ v))
      (fun _ n => cycConeLevel_finite n)
      (katoK16F2 L hc htors) (katoK16F2_isSeqHom L hc htors)
      (katoK16Lam_finite_Hc2 hc A htors hWfin) h2 k
      (katoK16F2_ker L hc htors) (katoK16F2_cok L hc htors)) hφ

end Approx

end ZInQ.Manuscript.RC.KatoSupport
