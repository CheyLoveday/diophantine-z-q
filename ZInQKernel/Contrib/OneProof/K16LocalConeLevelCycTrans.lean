import ZInQKernel.Contrib.OneProof.K16LocalConeLevelCyc

/-!
# K16 local cones at finite level: transitions

Compatibility of `levelCycEquiv` with the transitions of lane L3's coordinate model
(`cycConeTrans ι n`), for coefficient reductions `πN : N_{n+1} ⟶ N_n` (in `DiscMod D`) and
`πP : P_{n+1} ⟶ P_n` (in `DiscMod (D ⧸ I)`).

* `tensMapRight M f : M ⊗ X ⟶ M ⊗ Y` (the right-hand functoriality of `tensObj`, which the base
  tree does not provide) and `levelTwistMap πN πP : N' ⊗ P' ⟶ N ⊗ P`.
* Two named naturality hypotheses, the precise remaining inputs:
  - `LevelH1Natural hq φ …`: `levelH1Equiv` is natural in the unramified coefficient module
    (`levelH1Equiv` is `frobComparison⁻¹` followed by evaluation of cocycles at `F`; evaluation is
    plainly natural, so this is the naturality of `frobComparison` in `M`);
  - `TensIsoNaturalRight N πP`: `subgroupCohTensIsoN I P 1 N` is natural in `P`.
  (Naturality of `subgroupCohTensIsoN` in `N` is the base tree's
  `subgroupCohTensIsoN_naturality` and is used here.)
* `levelCohEquiv_natural`: under these, `levelCohEquiv` intertwines `W(πN ⊗ πP)` with
  `πN ⊗ πP`.
* `levelCycEquiv_trans`: hence, when `πN` and `πP` are coefficient reductions in the coordinates
  `eN`, `eP`, `levelCycEquiv` intertwines `W(πN ⊗ πP)` with `cycConeTrans ι n`.
-/

universe u

noncomputable section

namespace ZInQ.Contrib.K16LocalCone

open CategoryTheory Limits TensorProduct ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.HochschildSerre ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.ProcyclicCohomology
  ZInQ.Contrib.TwistedCoefficients ZInQ.Contrib.TwoAdicCohomology
  ZInQ.Manuscript.RC.IwasawaLimit

section TensRight

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The map `M ⊗ f : M ⊗ X ⟶ M ⊗ Y`. -/
def tensMapRight (M : DiscMod G) {X Y : DiscMod G} (f : X ⟶ Y) : tensObj M X ⟶ tensObj M Y :=
  DiscMod.homMk
    { hom := AddCommGrpCat.ofHom (f.hom.hom.hom.toIntLinearMap.lTensor M.obj.V).toAddMonoidHom
      comm := fun g => tens_hom_ext (A := M.obj.V) (B := X.obj.V) (fun m x => by
        change (M.obj.ρ g).asHom.hom m ⊗ₜ f.hom.hom.hom ((X.obj.ρ g).asHom.hom x) =
          (M.obj.ρ g).asHom.hom m ⊗ₜ (Y.obj.ρ g).asHom.hom (f.hom.hom.hom x)
        rw [hom_ρ_apply f.hom g x]) }

lemma tensMapRight_tmul (M : DiscMod G) {X Y : DiscMod G} (f : X ⟶ Y) (m : M.obj.V)
    (x : X.obj.V) : (tensMapRight M f).hom.hom.hom (m ⊗ₜ x) = m ⊗ₜ f.hom.hom.hom x := rfl

lemma tensMapRight_apply (M : DiscMod G) {X Y : DiscMod G} (f : X ⟶ Y)
    (t : M.obj.V ⊗[ℤ] X.obj.V) :
    (tensMapRight M f).hom.hom.hom t =
      TensorProduct.map LinearMap.id f.hom.hom.hom.toIntLinearMap t := rfl

end TensRight

section Abstract

variable {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  [TotallyDisconnectedSpace D] [T2Space D] (I : Subgroup D) [I.Normal]

/-- The map of twisted level modules `N' ⊗ P' ⟶ N ⊗ P` induced by `πN` and `πP`. -/
def levelTwistMap {P P' : DiscMod (D ⧸ I)} {N N' : DiscMod D} (πN : N' ⟶ N) (πP : P' ⟶ P) :
    levelTwist I P' N' ⟶ levelTwist I P N :=
  tensMap πN ((inflationFunctor I).obj P') ≫ tensMapRight N ((inflationFunctor I).map πP)

/-- **Remaining input (a)**: naturality of `levelH1Equiv` in the unramified coefficient module
along `φ : M ⟶ N`. Since `levelH1Equiv = (frobComparison I −)⁻¹ ≫ h1TrivEquiv` and
`h1TrivEquiv` is evaluation of cocycles at `F`, this is the naturality of `frobComparison`. -/
def LevelH1Natural {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F) {M N : DiscMod D}
    (φ : M ⟶ N) (htM : ∀ (g : I) (m : M.obj.V), g • m = m) (hM : IsTwoPrimary M.obj.V)
    (htN : ∀ (g : I) (m : N.obj.V), g • m = m) (hN : IsTwoPrimary N.obj.V) : Prop :=
  ∀ x : (subgroupCoh I 1 M).obj.V,
    levelH1Equiv I hq N htN hN (((subgroupCohFunctor I 1).map φ).hom.hom.hom x) =
      φ.hom.hom.hom (levelH1Equiv I hq M htM hM x)

/-- **Remaining input (b)**: naturality of `subgroupCohTensIsoN I P 1 N` in `P` along
`πP : P' ⟶ P`. -/
def TensIsoNaturalRight {P P' : DiscMod (D ⧸ I)} [Module.Free ℤ P.obj.V]
    [Module.Finite ℤ P.obj.V] [Module.Free ℤ P'.obj.V] [Module.Finite ℤ P'.obj.V]
    (N : DiscMod D) (πP : P' ⟶ P) : Prop :=
  ∀ x : (subgroupCoh I 1 (levelTwist I P' N)).obj.V,
    (subgroupCohTensIsoN I P 1 N).hom.hom.hom.hom
        (((subgroupCohFunctor I 1).map (tensMapRight N ((inflationFunctor I).map πP))).hom.hom.hom
          x) =
      TensorProduct.map LinearMap.id πP.hom.hom.hom.toIntLinearMap
        ((subgroupCohTensIsoN I P' 1 N).hom.hom.hom.hom x)

variable {P P' : DiscMod (D ⧸ I)} [Module.Free ℤ P.obj.V] [Module.Finite ℤ P.obj.V]
  [Module.Free ℤ P'.obj.V] [Module.Finite ℤ P'.obj.V]

/-- **Naturality of `levelCohEquiv`** along `(πN, πP)`, from `LevelH1Natural` for `πN`,
`TensIsoNaturalRight` for `πP`, and the base tree's naturality of `subgroupCohTensIso` in `N`. -/
theorem levelCohEquiv_natural {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    {N Nn : DiscMod D} (πN : Nn ⟶ N) (πP : P' ⟶ P)
    (htNn : ∀ (g : I) (m : Nn.obj.V), g • m = m) (hNn : IsTwoPrimary Nn.obj.V)
    (htN : ∀ (g : I) (m : N.obj.V), g • m = m) (hN : IsTwoPrimary N.obj.V)
    (hA : LevelH1Natural I hq πN htNn hNn htN hN) (hB : TensIsoNaturalRight I N πP)
    (x : (subgroupCoh I 1 (levelTwist I P' Nn)).obj.V) :
    levelCohEquiv I P hq N htN hN
        (((subgroupCohFunctor I 1).map (levelTwistMap I πN πP)).hom.hom.hom x) =
      TensorProduct.map πN.hom.hom.hom.toIntLinearMap πP.hom.hom.hom.toIntLinearMap
        (levelCohEquiv I P' hq Nn htNn hNn x) := by
  have hstep : ((subgroupCohFunctor I 1).map (levelTwistMap I πN πP)).hom.hom.hom x =
      ((subgroupCohFunctor I 1).map (tensMapRight N ((inflationFunctor I).map πP))).hom.hom.hom
        (((subgroupCohFunctor I 1).map (tensMap πN ((inflationFunctor I).obj P'))).hom.hom.hom
          x) := by
    rw [levelTwistMap, Functor.map_comp]
    rfl
  have hnat := congrArg (fun φ => φ.hom.hom.hom x) (subgroupCohTensIsoN_naturality I P' 1 πN)
  simp only at hnat
  rw [levelCohEquiv_apply, levelCohEquiv_apply, hstep, hB]
  change TensorProduct.map _ LinearMap.id (TensorProduct.map LinearMap.id _
      (((subgroupCohFunctor I 1).map (tensMap πN ((inflationFunctor I).obj P')) ≫
        (subgroupCohTensIsoN I P' 1 N).hom).hom.hom.hom x)) = _
  rw [hnat]
  change TensorProduct.map (levelH1Equiv I hq N htN hN).toIntLinearEquiv.toLinearMap LinearMap.id
      (TensorProduct.map LinearMap.id πP.hom.hom.hom.toIntLinearMap
        (TensorProduct.map ((subgroupCohFunctor I 1).map πN).hom.hom.hom.toIntLinearMap
          LinearMap.id ((subgroupCohTensIsoN I P' 1 Nn).hom.hom.hom.hom x))) = _
  generalize (subgroupCohTensIsoN I P' 1 Nn).hom.hom.hom.hom x = t
  induction t using TensorProduct.inductionOn with
  | tmul a p =>
    change levelH1Equiv I hq N htN hN (((subgroupCohFunctor I 1).map πN).hom.hom.hom a) ⊗ₜ[ℤ]
        πP.hom.hom.hom p =
      πN.hom.hom.hom (levelH1Equiv I hq Nn htNn hNn a) ⊗ₜ[ℤ] πP.hom.hom.hom p
    rw [hA a]
  | add y z hy hz => simp only [map_add, hy, hz]

variable {ι : Type} (n : ℕ)

/-- **Transitions**: if `πN` and `πP` are the coefficient reductions in the coordinates
(`eN (πN a) = (eN' a mod 2ⁿ)`, `eP (πP p) = (eP' p along Γ_{n+1} → Γ_n)`), then, under the
naturality inputs (a) and (b), `levelCycEquiv` intertwines `W(πN ⊗ πP)` with
`cycConeTrans ι n`. -/
theorem levelCycEquiv_trans {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    {N Nn : DiscMod D} (πN : Nn ⟶ N) (πP : P' ⟶ P)
    (htNn : ∀ (g : I) (m : Nn.obj.V), g • m = m) (htN : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (eN' : Nn.obj.V ≃+ (ι → ZMod (2 ^ (n + 1))))
    (eP' : P'.obj.V ≃+ MonoidAlgebra ℤ (CycGroup (n + 1)))
    (hA : LevelH1Natural I hq πN htNn
      (isTwoPrimary_of_two_pow (n + 1) (two_pow_smul_eq_zero_of_coord (n + 1) eN')) htN
      (isTwoPrimary_of_two_pow n (two_pow_smul_eq_zero_of_coord n eN)))
    (hB : TensIsoNaturalRight I N πP)
    (hcN : ∀ a i, eN (πN.hom.hom.hom a) i = cycCoeffReduction n (eN' a i))
    (hcP : ∀ p, eP (πP.hom.hom.hom p) = intGroupReduction n (eP' p))
    (x : (subgroupCoh I 1 (levelTwist I P' Nn)).obj.V) :
    levelCycEquiv I P n hq N htN eN eP
        (((subgroupCohFunctor I 1).map (levelTwistMap I πN πP)).hom.hom.hom x) =
      cycConeTrans ι n (levelCycEquiv I P' (n + 1) hq Nn htNn eN' eP' x) := by
  simp only [levelCycEquiv, AddEquiv.trans_apply]
  rw [levelCohEquiv_natural I hq πN πP htNn _ htN _ hA hB x]
  exact cycTensEquiv_trans n eN eP eN' eP' _ _ hcN hcP _

omit [CompactSpace D] [TotallyDisconnectedSpace D] [T2Space D] in
/-- Bridge check: `TensIsoNaturalRight` holds for the edition-4 isomorphism. -/
theorem tensIsoNaturalRight_ed4 {P P' : DiscMod (D ⧸ I)} [Module.Free ℤ P.obj.V]
    [Module.Finite ℤ P.obj.V] [Module.Free ℤ P'.obj.V] [Module.Finite ℤ P'.obj.V]
    (N : DiscMod D) (πP : P' ⟶ P) : TensIsoNaturalRight I N πP :=
  fun x => subgroupCohTensIsoN_natural_right I P πP 1 N x

end Abstract

end ZInQ.Contrib.K16LocalCone
