import ZInQKernel.Contrib.OneProof.K16LocalConeLevelLam

/-!
# K16 local cones at finite level: `Λ`-linearity of the transitions

Setting of `K16LocalConeLevelCycTrans` and `K16LocalConeLevelLam`: coefficient reductions
`πN : N_{n+1} ⟶ N_n` (in `DiscMod D`) and `πP : P_{n+1} ⟶ P_n` (in `DiscMod (D ⧸ I)`), coordinates
`eN, eP` at level `n` and `eN', eP'` at level `n + 1`, right multiplications `rmul`, `rmul'`, and
`W(πN ⊗ πP) = (subgroupCohFunctor I 1).map (levelTwistMap I πN πP)`. Both `W`'s carry
`levelLamModule`.

Inputs as in `levelCycEquiv_trans`: the named hypotheses `LevelH1Natural` (for `πN`) and
`TensIsoNaturalRight` (for `πP`, and, for the module structures, for every `rmul g`, `rmul' g`),
and the coordinate conditions `hcN`, `hcP`.

* `frobSub_levelTwistMap`: `Φ - 1` commutes with `W(πN ⊗ πP)` (no hypothesis).
* **L3** `levelTransLin`: `W(πN ⊗ πP)` is `Λ`-linear. `levelCycLinEquiv_trans` and
  `levelCycLinEquiv_comp_trans`: `levelCycLinEquiv` intertwines it with `cycConeTrans ι n`.
* `levelKerTransLin`, `levelCycKerLinEquiv_trans`: the induced map on `ker(Φ - 1)` and its
  compatibility with lane L3's `kerTrans`.
* `levelCokerTransLin`, `levelCycCokerLinEquiv_trans`: the induced map on `coker(Φ - 1)` and its
  compatibility with lane L3's `cokTrans`.
These are the per-place shapes of `heOne` and `heTwo` in `K16ConeData.ofEtaleCyc`.
-/

universe u

noncomputable section

namespace ZInQ.Contrib.K16LocalCone

open CategoryTheory Limits TensorProduct ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.HochschildSerre ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.ProcyclicCohomology
  ZInQ.Contrib.TwistedCoefficients ZInQ.Contrib.TwoAdicCohomology
  ZInQ.Manuscript.RC.IwasawaLimit

section Frob

variable {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] (I : Subgroup D)
  [I.Normal] {P P' : DiscMod (D ⧸ I)}

/-- `Φ - 1` commutes with `W(πN ⊗ πP)` (naturality of the `D ⧸ I`-action). -/
theorem frobSub_levelTwistMap {N Nn : DiscMod D} (πN : Nn ⟶ N) (πP : P' ⟶ P) (Φ : D ⧸ I)
    (x : (subgroupCoh I 1 (levelTwist I P' Nn)).obj.V) :
    ((frobSub (D ⧸ I) Φ).app (subgroupCoh I 1 (levelTwist I P N))).hom
        (((subgroupCohFunctor I 1).map (levelTwistMap I πN πP)).hom.hom.hom x) =
      ((subgroupCohFunctor I 1).map (levelTwistMap I πN πP)).hom.hom.hom
        (((frobSub (D ⧸ I) Φ).app (subgroupCoh I 1 (levelTwist I P' Nn))).hom x) := by
  rw [frobSub_app_apply, frobSub_app_apply, map_sub]
  congr 1
  exact (hom_ρ_apply ((subgroupCohFunctor I 1).map (levelTwistMap I πN πP)).hom Φ x).symm

end Frob

section Trans

variable {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  [TotallyDisconnectedSpace D] [T2Space D] (I : Subgroup D) [I.Normal]
  {P P' : DiscMod (D ⧸ I)} [Module.Free ℤ P.obj.V] [Module.Finite ℤ P.obj.V]
  [Module.Free ℤ P'.obj.V] [Module.Finite ℤ P'.obj.V] {ι : Type} (n : ℕ)

/-- **L3**: `W(πN ⊗ πP)` is `Λ`-linear for the two `levelLamModule` structures. -/
def levelTransLin {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    {N Nn : DiscMod D} (πN : Nn ⟶ N) (πP : P' ⟶ P)
    (htNn : ∀ (g : I) (m : Nn.obj.V), g • m = m) (htN : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (eN' : Nn.obj.V ≃+ (ι → ZMod (2 ^ (n + 1))))
    (eP' : P'.obj.V ≃+ MonoidAlgebra ℤ (CycGroup (n + 1)))
    (rmul : CycGroup n → (P ⟶ P)) (rmul' : CycGroup (n + 1) → (P' ⟶ P'))
    (hrmul : ∀ g p, eP ((rmul g).hom.hom.hom p) = eP p * MonoidAlgebra.single g 1)
    (hrmul' : ∀ g p, eP' ((rmul' g).hom.hom.hom p) = eP' p * MonoidAlgebra.single g 1)
    (hT : ∀ g, TensIsoNaturalRight I N (rmul g)) (hT' : ∀ g, TensIsoNaturalRight I Nn (rmul' g))
    (hA : LevelH1Natural I hq πN htNn
      (isTwoPrimary_of_two_pow (n + 1) (two_pow_smul_eq_zero_of_coord (n + 1) eN')) htN
      (isTwoPrimary_of_two_pow n (two_pow_smul_eq_zero_of_coord n eN)))
    (hB : TensIsoNaturalRight I N πP)
    (hcN : ∀ a i, eN (πN.hom.hom.hom a) i = cycCoeffReduction n (eN' a i))
    (hcP : ∀ p, eP (πP.hom.hom.hom p) = intGroupReduction n (eP' p)) :
    letI := levelLamModule I P' (n + 1) hq Nn htNn eN' eP' rmul' hrmul' hT'
    letI := levelLamModule I P n hq N htN eN eP rmul hrmul hT
    (subgroupCoh I 1 (levelTwist I P' Nn)).obj.V →ₗ[cycIwasawaRing]
      (subgroupCoh I 1 (levelTwist I P N)).obj.V :=
  letI := levelLamModule I P' (n + 1) hq Nn htNn eN' eP' rmul' hrmul' hT'
  letI := levelLamModule I P n hq N htN eN eP rmul hrmul hT
  { toFun := ((subgroupCohFunctor I 1).map (levelTwistMap I πN πP)).hom.hom.hom
    map_add' := map_add _
    map_smul' := fun l x => by
      apply (levelCycEquiv I P n hq N htN eN eP).injective
      have e1 := levelCycEquiv_trans I n hq πN πP htNn htN eN eP eN' eP' hA hB hcN hcP
        (levelLamSmul I P' (n + 1) Nn rmul' l x)
      have e2 := levelCycEquiv_lamSmul I P' (n + 1) hq Nn htNn eN' eP' rmul' hrmul' hT' l x
      have e3 := levelCycEquiv_lamSmul I P n hq N htN eN eP rmul hrmul hT l
        (((subgroupCohFunctor I 1).map (levelTwistMap I πN πP)).hom.hom.hom x)
      have e4 := levelCycEquiv_trans I n hq πN πP htNn htN eN eP eN' eP' hA hB hcN hcP x
      rw [e2] at e1
      rw [e4] at e3
      refine e1.trans (Eq.trans ?_ e3.symm)
      exact map_smul (cycConeTrans ι n) l _ }

theorem levelTransLin_apply {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    {N Nn : DiscMod D} (πN : Nn ⟶ N) (πP : P' ⟶ P)
    (htNn : ∀ (g : I) (m : Nn.obj.V), g • m = m) (htN : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (eN' : Nn.obj.V ≃+ (ι → ZMod (2 ^ (n + 1))))
    (eP' : P'.obj.V ≃+ MonoidAlgebra ℤ (CycGroup (n + 1)))
    (rmul : CycGroup n → (P ⟶ P)) (rmul' : CycGroup (n + 1) → (P' ⟶ P'))
    (hrmul : ∀ g p, eP ((rmul g).hom.hom.hom p) = eP p * MonoidAlgebra.single g 1)
    (hrmul' : ∀ g p, eP' ((rmul' g).hom.hom.hom p) = eP' p * MonoidAlgebra.single g 1)
    (hT : ∀ g, TensIsoNaturalRight I N (rmul g)) (hT' : ∀ g, TensIsoNaturalRight I Nn (rmul' g))
    (hA : LevelH1Natural I hq πN htNn
      (isTwoPrimary_of_two_pow (n + 1) (two_pow_smul_eq_zero_of_coord (n + 1) eN')) htN
      (isTwoPrimary_of_two_pow n (two_pow_smul_eq_zero_of_coord n eN)))
    (hB : TensIsoNaturalRight I N πP)
    (hcN : ∀ a i, eN (πN.hom.hom.hom a) i = cycCoeffReduction n (eN' a i))
    (hcP : ∀ p, eP (πP.hom.hom.hom p) = intGroupReduction n (eP' p))
    (x : (subgroupCoh I 1 (levelTwist I P' Nn)).obj.V) :
    levelTransLin I n hq πN πP htNn htN eN eP eN' eP' rmul rmul' hrmul hrmul' hT hT' hA hB hcN hcP x =
      ((subgroupCohFunctor I 1).map (levelTwistMap I πN πP)).hom.hom.hom x :=
  rfl

/-- **L3, compatibility**: `levelCycLinEquiv n (W(πN ⊗ πP) x) = cycConeTrans ι n
(levelCycLinEquiv (n + 1) x)`. -/
theorem levelCycLinEquiv_trans {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    {N Nn : DiscMod D} (πN : Nn ⟶ N) (πP : P' ⟶ P)
    (htNn : ∀ (g : I) (m : Nn.obj.V), g • m = m) (htN : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (eN' : Nn.obj.V ≃+ (ι → ZMod (2 ^ (n + 1))))
    (eP' : P'.obj.V ≃+ MonoidAlgebra ℤ (CycGroup (n + 1)))
    (rmul : CycGroup n → (P ⟶ P)) (rmul' : CycGroup (n + 1) → (P' ⟶ P'))
    (hrmul : ∀ g p, eP ((rmul g).hom.hom.hom p) = eP p * MonoidAlgebra.single g 1)
    (hrmul' : ∀ g p, eP' ((rmul' g).hom.hom.hom p) = eP' p * MonoidAlgebra.single g 1)
    (hT : ∀ g, TensIsoNaturalRight I N (rmul g)) (hT' : ∀ g, TensIsoNaturalRight I Nn (rmul' g))
    (hA : LevelH1Natural I hq πN htNn
      (isTwoPrimary_of_two_pow (n + 1) (two_pow_smul_eq_zero_of_coord (n + 1) eN')) htN
      (isTwoPrimary_of_two_pow n (two_pow_smul_eq_zero_of_coord n eN)))
    (hB : TensIsoNaturalRight I N πP)
    (hcN : ∀ a i, eN (πN.hom.hom.hom a) i = cycCoeffReduction n (eN' a i))
    (hcP : ∀ p, eP (πP.hom.hom.hom p) = intGroupReduction n (eP' p))
    (x : (subgroupCoh I 1 (levelTwist I P' Nn)).obj.V) :
    levelCycLinEquiv I P n hq N htN eN eP rmul hrmul hT (levelTransLin I n hq πN πP htNn htN eN eP eN' eP' rmul rmul' hrmul hrmul' hT hT' hA hB hcN hcP x) =
      cycConeTrans ι n (levelCycLinEquiv I P' (n + 1) hq Nn htNn eN' eP' rmul' hrmul' hT' x) :=
  levelCycEquiv_trans I n hq πN πP htNn htN eN eP eN' eP' hA hB hcN hcP x

/-- **L3, as an equality of `Λ`-linear maps**. -/
theorem levelCycLinEquiv_comp_trans {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    {N Nn : DiscMod D} (πN : Nn ⟶ N) (πP : P' ⟶ P)
    (htNn : ∀ (g : I) (m : Nn.obj.V), g • m = m) (htN : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (eN' : Nn.obj.V ≃+ (ι → ZMod (2 ^ (n + 1))))
    (eP' : P'.obj.V ≃+ MonoidAlgebra ℤ (CycGroup (n + 1)))
    (rmul : CycGroup n → (P ⟶ P)) (rmul' : CycGroup (n + 1) → (P' ⟶ P'))
    (hrmul : ∀ g p, eP ((rmul g).hom.hom.hom p) = eP p * MonoidAlgebra.single g 1)
    (hrmul' : ∀ g p, eP' ((rmul' g).hom.hom.hom p) = eP' p * MonoidAlgebra.single g 1)
    (hT : ∀ g, TensIsoNaturalRight I N (rmul g)) (hT' : ∀ g, TensIsoNaturalRight I Nn (rmul' g))
    (hA : LevelH1Natural I hq πN htNn
      (isTwoPrimary_of_two_pow (n + 1) (two_pow_smul_eq_zero_of_coord (n + 1) eN')) htN
      (isTwoPrimary_of_two_pow n (two_pow_smul_eq_zero_of_coord n eN)))
    (hB : TensIsoNaturalRight I N πP)
    (hcN : ∀ a i, eN (πN.hom.hom.hom a) i = cycCoeffReduction n (eN' a i))
    (hcP : ∀ p, eP (πP.hom.hom.hom p) = intGroupReduction n (eP' p)) :
    letI := levelLamModule I P' (n + 1) hq Nn htNn eN' eP' rmul' hrmul' hT'
    letI := levelLamModule I P n hq N htN eN eP rmul hrmul hT
    (levelCycLinEquiv I P n hq N htN eN eP rmul hrmul hT).toLinearMap ∘ₗ
        levelTransLin I n hq πN πP htNn htN eN eP eN' eP' rmul rmul' hrmul hrmul' hT hT' hA hB hcN hcP =
      cycConeTrans ι n ∘ₗ
        (levelCycLinEquiv I P' (n + 1) hq Nn htNn eN' eP' rmul' hrmul' hT').toLinearMap :=
  letI := levelLamModule I P' (n + 1) hq Nn htNn eN' eP' rmul' hrmul' hT'
  letI := levelLamModule I P n hq N htN eN eP rmul hrmul hT
  LinearMap.ext (levelCycLinEquiv_trans I n hq πN πP htNn htN eN eP eN' eP' rmul rmul' hrmul hrmul' hT hT' hA hB hcN hcP)

variable [Fintype ι] {W : Type} [AddCommGroup W] [Module ℤ_[2] W] [DecidableEq ι]
  (b : Module.Basis ι ℤ_[2] W) (Fr : W →ₗ[ℤ_[2]] W) (σ : cycIwasawaRingˣ)

/-- The map induced by `W(πN ⊗ πP)` on `ker(Φ - 1)`, `Λ`-linearly. -/
def levelKerTransLin {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    {N Nn : DiscMod D} (πN : Nn ⟶ N) (πP : P' ⟶ P)
    (htNn : ∀ (g : I) (m : Nn.obj.V), g • m = m) (htN : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (eN' : Nn.obj.V ≃+ (ι → ZMod (2 ^ (n + 1))))
    (eP' : P'.obj.V ≃+ MonoidAlgebra ℤ (CycGroup (n + 1)))
    (rmul : CycGroup n → (P ⟶ P)) (rmul' : CycGroup (n + 1) → (P' ⟶ P'))
    (hrmul : ∀ g p, eP ((rmul g).hom.hom.hom p) = eP p * MonoidAlgebra.single g 1)
    (hrmul' : ∀ g p, eP' ((rmul' g).hom.hom.hom p) = eP' p * MonoidAlgebra.single g 1)
    (hT : ∀ g, TensIsoNaturalRight I N (rmul g)) (hT' : ∀ g, TensIsoNaturalRight I Nn (rmul' g))
    (hA : LevelH1Natural I hq πN htNn
      (isTwoPrimary_of_two_pow (n + 1) (two_pow_smul_eq_zero_of_coord (n + 1) eN')) htN
      (isTwoPrimary_of_two_pow n (two_pow_smul_eq_zero_of_coord n eN)))
    (hB : TensIsoNaturalRight I N πP)
    (hcN : ∀ a i, eN (πN.hom.hom.hom a) i = cycCoeffReduction n (eN' a i))
    (hcP : ∀ p, eP (πP.hom.hom.hom p) = intGroupReduction n (eP' p))
    (Φ : D) (q qinv : ℕ)
    (htame : ∀ U : Subgroup I, IsOpen (U : Set I) → F⁻¹ * conjInv I Φ F ^ q ∈ N' ⊔ U)
    (hqinv : ∀ m : N.obj.V, (qinv * q) • m = m) (hqinv' : ∀ m : Nn.obj.V, (qinv * q) • m = m)
    (hFr : ∀ m : N.obj.V, eN (qinv • (N.obj.ρ Φ).asHom.hom m) = (frModMatrix b Fr n).mulVec (eN m))
    (hFr' : ∀ m : Nn.obj.V,
      eN' (qinv • (Nn.obj.ρ Φ).asHom.hom m) = (frModMatrix b Fr (n + 1)).mulVec (eN' m))
    (hP : ∀ p : P.obj.V, intToLevel n (eP ((P.obj.ρ (Φ : D ⧸ I)).asHom.hom p)) =
      seqRingLimProj cycTransition n ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
        intToLevel n (eP p))
    (hP' : ∀ p : P'.obj.V, intToLevel (n + 1) (eP' ((P'.obj.ρ (Φ : D ⧸ I)).asHom.hom p)) =
      seqRingLimProj cycTransition (n + 1) ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
        intToLevel (n + 1) (eP' p)) :
    letI := levelLamModule I P' (n + 1) hq Nn htNn eN' eP' rmul' hrmul' hT'
    letI := levelLamModule I P n hq N htN eN eP rmul hrmul hT
    LinearMap.ker (levelFrobSubLin I P' (n + 1) b Fr σ hq Nn htNn eN' eP' rmul' hrmul' hT' Φ q qinv htame hqinv' hFr' hP') →ₗ[cycIwasawaRing]
      LinearMap.ker (levelFrobSubLin I P n b Fr σ hq N htN eN eP rmul hrmul hT Φ q qinv htame hqinv hFr hP) :=
  letI := levelLamModule I P' (n + 1) hq Nn htNn eN' eP' rmul' hrmul' hT'
  letI := levelLamModule I P n hq N htN eN eP rmul hrmul hT
  (levelTransLin I n hq πN πP htNn htN eN eP eN' eP' rmul rmul' hrmul hrmul' hT hT' hA hB hcN hcP).restrict fun x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    have hx' : ((frobSub (D ⧸ I) (Φ : D ⧸ I)).app (subgroupCoh I 1 (levelTwist I P' Nn))).hom x =
      0 := hx
    refine (frobSub_levelTwistMap I πN πP (Φ : D ⧸ I) x).trans ?_
    rw [hx']
    exact map_zero _

/-- **L3, kernels**: compatibility of `levelCycKerLinEquiv` with lane L3's `kerTrans`. -/
theorem levelCycKerLinEquiv_trans {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    {N Nn : DiscMod D} (πN : Nn ⟶ N) (πP : P' ⟶ P)
    (htNn : ∀ (g : I) (m : Nn.obj.V), g • m = m) (htN : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (eN' : Nn.obj.V ≃+ (ι → ZMod (2 ^ (n + 1))))
    (eP' : P'.obj.V ≃+ MonoidAlgebra ℤ (CycGroup (n + 1)))
    (rmul : CycGroup n → (P ⟶ P)) (rmul' : CycGroup (n + 1) → (P' ⟶ P'))
    (hrmul : ∀ g p, eP ((rmul g).hom.hom.hom p) = eP p * MonoidAlgebra.single g 1)
    (hrmul' : ∀ g p, eP' ((rmul' g).hom.hom.hom p) = eP' p * MonoidAlgebra.single g 1)
    (hT : ∀ g, TensIsoNaturalRight I N (rmul g)) (hT' : ∀ g, TensIsoNaturalRight I Nn (rmul' g))
    (hA : LevelH1Natural I hq πN htNn
      (isTwoPrimary_of_two_pow (n + 1) (two_pow_smul_eq_zero_of_coord (n + 1) eN')) htN
      (isTwoPrimary_of_two_pow n (two_pow_smul_eq_zero_of_coord n eN)))
    (hB : TensIsoNaturalRight I N πP)
    (hcN : ∀ a i, eN (πN.hom.hom.hom a) i = cycCoeffReduction n (eN' a i))
    (hcP : ∀ p, eP (πP.hom.hom.hom p) = intGroupReduction n (eP' p))
    (Φ : D) (q qinv : ℕ)
    (htame : ∀ U : Subgroup I, IsOpen (U : Set I) → F⁻¹ * conjInv I Φ F ^ q ∈ N' ⊔ U)
    (hqinv : ∀ m : N.obj.V, (qinv * q) • m = m) (hqinv' : ∀ m : Nn.obj.V, (qinv * q) • m = m)
    (hFr : ∀ m : N.obj.V, eN (qinv • (N.obj.ρ Φ).asHom.hom m) = (frModMatrix b Fr n).mulVec (eN m))
    (hFr' : ∀ m : Nn.obj.V,
      eN' (qinv • (Nn.obj.ρ Φ).asHom.hom m) = (frModMatrix b Fr (n + 1)).mulVec (eN' m))
    (hP : ∀ p : P.obj.V, intToLevel n (eP ((P.obj.ρ (Φ : D ⧸ I)).asHom.hom p)) =
      seqRingLimProj cycTransition n ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
        intToLevel n (eP p))
    (hP' : ∀ p : P'.obj.V, intToLevel (n + 1) (eP' ((P'.obj.ρ (Φ : D ⧸ I)).asHom.hom p)) =
      seqRingLimProj cycTransition (n + 1) ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
        intToLevel (n + 1) (eP' p))
    (x : letI := levelLamModule I P' (n + 1) hq Nn htNn eN' eP' rmul' hrmul' hT';
      LinearMap.ker (levelFrobSubLin I P' (n + 1) b Fr σ hq Nn htNn eN' eP' rmul' hrmul' hT' Φ q qinv htame hqinv' hFr' hP')) :
    levelCycKerLinEquiv I P n b Fr σ hq N htN eN eP rmul hrmul hT Φ q qinv htame hqinv hFr hP
        (levelKerTransLin I n b Fr σ hq πN πP htNn htN eN eP eN' eP' rmul rmul' hrmul hrmul' hT hT' hA hB hcN hcP Φ q qinv htame hqinv hqinv' hFr hFr' hP hP' x) =
      kerTrans (cycConeTrans ι) (cycConeN b Fr σ) (cycConeN_isSeqHom b Fr σ) n
        (levelCycKerLinEquiv I P' (n + 1) b Fr σ hq Nn htNn eN' eP' rmul' hrmul' hT' Φ q qinv
          htame hqinv' hFr' hP' x) :=
  Subtype.ext (levelCycEquiv_trans I n hq πN πP htNn htN eN eP eN' eP' hA hB hcN hcP x.1)

/-- The map induced by `W(πN ⊗ πP)` on `coker(Φ - 1)`, `Λ`-linearly. -/
def levelCokerTransLin {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    {N Nn : DiscMod D} (πN : Nn ⟶ N) (πP : P' ⟶ P)
    (htNn : ∀ (g : I) (m : Nn.obj.V), g • m = m) (htN : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (eN' : Nn.obj.V ≃+ (ι → ZMod (2 ^ (n + 1))))
    (eP' : P'.obj.V ≃+ MonoidAlgebra ℤ (CycGroup (n + 1)))
    (rmul : CycGroup n → (P ⟶ P)) (rmul' : CycGroup (n + 1) → (P' ⟶ P'))
    (hrmul : ∀ g p, eP ((rmul g).hom.hom.hom p) = eP p * MonoidAlgebra.single g 1)
    (hrmul' : ∀ g p, eP' ((rmul' g).hom.hom.hom p) = eP' p * MonoidAlgebra.single g 1)
    (hT : ∀ g, TensIsoNaturalRight I N (rmul g)) (hT' : ∀ g, TensIsoNaturalRight I Nn (rmul' g))
    (hA : LevelH1Natural I hq πN htNn
      (isTwoPrimary_of_two_pow (n + 1) (two_pow_smul_eq_zero_of_coord (n + 1) eN')) htN
      (isTwoPrimary_of_two_pow n (two_pow_smul_eq_zero_of_coord n eN)))
    (hB : TensIsoNaturalRight I N πP)
    (hcN : ∀ a i, eN (πN.hom.hom.hom a) i = cycCoeffReduction n (eN' a i))
    (hcP : ∀ p, eP (πP.hom.hom.hom p) = intGroupReduction n (eP' p))
    (Φ : D) (q qinv : ℕ)
    (htame : ∀ U : Subgroup I, IsOpen (U : Set I) → F⁻¹ * conjInv I Φ F ^ q ∈ N' ⊔ U)
    (hqinv : ∀ m : N.obj.V, (qinv * q) • m = m) (hqinv' : ∀ m : Nn.obj.V, (qinv * q) • m = m)
    (hFr : ∀ m : N.obj.V, eN (qinv • (N.obj.ρ Φ).asHom.hom m) = (frModMatrix b Fr n).mulVec (eN m))
    (hFr' : ∀ m : Nn.obj.V,
      eN' (qinv • (Nn.obj.ρ Φ).asHom.hom m) = (frModMatrix b Fr (n + 1)).mulVec (eN' m))
    (hP : ∀ p : P.obj.V, intToLevel n (eP ((P.obj.ρ (Φ : D ⧸ I)).asHom.hom p)) =
      seqRingLimProj cycTransition n ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
        intToLevel n (eP p))
    (hP' : ∀ p : P'.obj.V, intToLevel (n + 1) (eP' ((P'.obj.ρ (Φ : D ⧸ I)).asHom.hom p)) =
      seqRingLimProj cycTransition (n + 1) ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
        intToLevel (n + 1) (eP' p)) :
    letI := levelLamModule I P' (n + 1) hq Nn htNn eN' eP' rmul' hrmul' hT'
    letI := levelLamModule I P n hq N htN eN eP rmul hrmul hT
    ((subgroupCoh I 1 (levelTwist I P' Nn)).obj.V ⧸ LinearMap.range (levelFrobSubLin I P' (n + 1) b Fr σ hq Nn htNn eN' eP' rmul' hrmul' hT' Φ q qinv htame hqinv' hFr' hP')) →ₗ[cycIwasawaRing]
      ((subgroupCoh I 1 (levelTwist I P N)).obj.V ⧸ LinearMap.range (levelFrobSubLin I P n b Fr σ hq N htN eN eP rmul hrmul hT Φ q qinv htame hqinv hFr hP)) :=
  letI := levelLamModule I P' (n + 1) hq Nn htNn eN' eP' rmul' hrmul' hT'
  letI := levelLamModule I P n hq N htN eN eP rmul hrmul hT
  Submodule.mapQ _ _ (levelTransLin I n hq πN πP htNn htN eN eP eN' eP' rmul rmul' hrmul hrmul' hT hT' hA hB hcN hcP) (by
    rintro _ ⟨y, rfl⟩
    exact ⟨_, frobSub_levelTwistMap I πN πP (Φ : D ⧸ I) y⟩)

/-- **L3, cokernels**: compatibility of `levelCycCokerLinEquiv` with lane L3's `cokTrans`. -/
theorem levelCycCokerLinEquiv_trans {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    {N Nn : DiscMod D} (πN : Nn ⟶ N) (πP : P' ⟶ P)
    (htNn : ∀ (g : I) (m : Nn.obj.V), g • m = m) (htN : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (eN' : Nn.obj.V ≃+ (ι → ZMod (2 ^ (n + 1))))
    (eP' : P'.obj.V ≃+ MonoidAlgebra ℤ (CycGroup (n + 1)))
    (rmul : CycGroup n → (P ⟶ P)) (rmul' : CycGroup (n + 1) → (P' ⟶ P'))
    (hrmul : ∀ g p, eP ((rmul g).hom.hom.hom p) = eP p * MonoidAlgebra.single g 1)
    (hrmul' : ∀ g p, eP' ((rmul' g).hom.hom.hom p) = eP' p * MonoidAlgebra.single g 1)
    (hT : ∀ g, TensIsoNaturalRight I N (rmul g)) (hT' : ∀ g, TensIsoNaturalRight I Nn (rmul' g))
    (hA : LevelH1Natural I hq πN htNn
      (isTwoPrimary_of_two_pow (n + 1) (two_pow_smul_eq_zero_of_coord (n + 1) eN')) htN
      (isTwoPrimary_of_two_pow n (two_pow_smul_eq_zero_of_coord n eN)))
    (hB : TensIsoNaturalRight I N πP)
    (hcN : ∀ a i, eN (πN.hom.hom.hom a) i = cycCoeffReduction n (eN' a i))
    (hcP : ∀ p, eP (πP.hom.hom.hom p) = intGroupReduction n (eP' p))
    (Φ : D) (q qinv : ℕ)
    (htame : ∀ U : Subgroup I, IsOpen (U : Set I) → F⁻¹ * conjInv I Φ F ^ q ∈ N' ⊔ U)
    (hqinv : ∀ m : N.obj.V, (qinv * q) • m = m) (hqinv' : ∀ m : Nn.obj.V, (qinv * q) • m = m)
    (hFr : ∀ m : N.obj.V, eN (qinv • (N.obj.ρ Φ).asHom.hom m) = (frModMatrix b Fr n).mulVec (eN m))
    (hFr' : ∀ m : Nn.obj.V,
      eN' (qinv • (Nn.obj.ρ Φ).asHom.hom m) = (frModMatrix b Fr (n + 1)).mulVec (eN' m))
    (hP : ∀ p : P.obj.V, intToLevel n (eP ((P.obj.ρ (Φ : D ⧸ I)).asHom.hom p)) =
      seqRingLimProj cycTransition n ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
        intToLevel n (eP p))
    (hP' : ∀ p : P'.obj.V, intToLevel (n + 1) (eP' ((P'.obj.ρ (Φ : D ⧸ I)).asHom.hom p)) =
      seqRingLimProj cycTransition (n + 1) ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
        intToLevel (n + 1) (eP' p))
    (x : letI := levelLamModule I P' (n + 1) hq Nn htNn eN' eP' rmul' hrmul' hT';
      (subgroupCoh I 1 (levelTwist I P' Nn)).obj.V ⧸ LinearMap.range (levelFrobSubLin I P' (n + 1) b Fr σ hq Nn htNn eN' eP' rmul' hrmul' hT' Φ q qinv htame hqinv' hFr' hP')) :
    levelCycCokerLinEquiv I P n b Fr σ hq N htN eN eP rmul hrmul hT Φ q qinv htame hqinv hFr hP
        (levelCokerTransLin I n b Fr σ hq πN πP htNn htN eN eP eN' eP' rmul rmul' hrmul hrmul' hT hT' hA hB hcN hcP Φ q qinv htame hqinv hqinv' hFr hFr' hP hP' x) =
      cokTrans (cycConeTrans ι) (cycConeN b Fr σ) (cycConeN_isSeqHom b Fr σ) n
        (levelCycCokerLinEquiv I P' (n + 1) b Fr σ hq Nn htNn eN' eP' rmul' hrmul' hT' Φ q qinv
          htame hqinv' hFr' hP' x) := by
  let _ := levelLamModule I P' (n + 1) hq Nn htNn eN' eP' rmul' hrmul' hT'
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact congrArg Submodule.Quotient.mk (levelCycEquiv_trans I n hq πN πP htNn htN eN eP eN' eP' hA hB hcN hcP y)

end Trans

end ZInQ.Contrib.K16LocalCone
