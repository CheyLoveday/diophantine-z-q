import ZInQKernel.Contrib.OneProof.K16LevelH1NaturalComparison
import ZInQKernel.Contrib.OneProof.K16LocalConeLevelCycTrans

/-!
# K16 local cones at finite level: `LevelH1Natural` holds

* `levelH1Natural`: the naturality hypothesis `LevelH1Natural I hq φ …` of
  `K16LocalConeLevelCycTrans` holds for every `φ : M ⟶ N` (both sides unramified and
  2-primary). It follows from the naturality of `frobComparison` in the module
  (`frobComparison_naturality`) and the fact that evaluation of cocycles at `F` commutes with
  post-composition by `φ`.
* `levelCohEquiv_natural'` and `levelCycEquiv_trans'`: the base tree's `levelCohEquiv_natural`
  and `levelCycEquiv_trans` with the hypothesis `hA` discharged; `TensIsoNaturalRight` remains
  a hypothesis.
-/

universe u

noncomputable section

namespace ZInQ.Contrib.K16LocalCone

open CategoryTheory Limits TensorProduct ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.HochschildSerre ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.ProcyclicCohomology
  ZInQ.Contrib.TwistedCoefficients ZInQ.Contrib.TwoAdicCohomology
  ZInQ.Manuscript.RC.IwasawaLimit

variable {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  [TotallyDisconnectedSpace D] [T2Space D] (I : Subgroup D) [I.Normal]

/-- **N2. `LevelH1Natural` holds** for every morphism `φ : M ⟶ N` of unramified 2-primary
discrete `D`-modules. -/
theorem levelH1Natural {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    {M N : DiscMod D} (φ : M ⟶ N) (htM : ∀ (g : I) (m : M.obj.V), g • m = m)
    (hM : IsTwoPrimary M.obj.V) (htN : ∀ (g : I) (m : N.obj.V), g • m = m)
    (hN : IsTwoPrimary N.obj.V) : LevelH1Natural I hq φ htM hM htN hN := by
  intro x
  obtain ⟨y, rfl⟩ := (frobComparison I M).surjective x
  induction y using QuotientAddGroup.induction_on with
  | H f =>
    rw [← frobComparison_mk_naturality]
    exact (levelH1Equiv_frobComparison_mk I hq N htN hN _).trans
      (congrArg φ.hom.hom.hom (levelH1Equiv_frobComparison_mk I hq M htM hM f).symm)

variable {P P' : DiscMod (D ⧸ I)} [Module.Free ℤ P.obj.V] [Module.Finite ℤ P.obj.V]
  [Module.Free ℤ P'.obj.V] [Module.Finite ℤ P'.obj.V]

/-- `levelCohEquiv_natural` with the hypothesis `LevelH1Natural` discharged. -/
theorem levelCohEquiv_natural' {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    {N Nn : DiscMod D} (πN : Nn ⟶ N) (πP : P' ⟶ P)
    (htNn : ∀ (g : I) (m : Nn.obj.V), g • m = m) (hNn : IsTwoPrimary Nn.obj.V)
    (htN : ∀ (g : I) (m : N.obj.V), g • m = m) (hN : IsTwoPrimary N.obj.V)
    (hB : TensIsoNaturalRight I N πP)
    (x : (subgroupCoh I 1 (levelTwist I P' Nn)).obj.V) :
    levelCohEquiv I P hq N htN hN
        (((subgroupCohFunctor I 1).map (levelTwistMap I πN πP)).hom.hom.hom x) =
      TensorProduct.map πN.hom.hom.hom.toIntLinearMap πP.hom.hom.hom.toIntLinearMap
        (levelCohEquiv I P' hq Nn htNn hNn x) :=
  levelCohEquiv_natural I hq πN πP htNn hNn htN hN
    (levelH1Natural I hq πN htNn hNn htN hN) hB x

variable {ι : Type} (n : ℕ)

/-- **N3. Transitions** (`levelCycEquiv_trans` with `hA` discharged): if `πN` and `πP` are the
coefficient reductions in the coordinates, then, under `TensIsoNaturalRight` for `πP`,
`levelCycEquiv` intertwines `W(πN ⊗ πP)` with `cycConeTrans ι n`. -/
theorem levelCycEquiv_trans' {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    {N Nn : DiscMod D} (πN : Nn ⟶ N) (πP : P' ⟶ P)
    (htNn : ∀ (g : I) (m : Nn.obj.V), g • m = m) (htN : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (eN' : Nn.obj.V ≃+ (ι → ZMod (2 ^ (n + 1))))
    (eP' : P'.obj.V ≃+ MonoidAlgebra ℤ (CycGroup (n + 1)))
    (hB : TensIsoNaturalRight I N πP)
    (hcN : ∀ a i, eN (πN.hom.hom.hom a) i = cycCoeffReduction n (eN' a i))
    (hcP : ∀ p, eP (πP.hom.hom.hom p) = intGroupReduction n (eP' p))
    (x : (subgroupCoh I 1 (levelTwist I P' Nn)).obj.V) :
    levelCycEquiv I P n hq N htN eN eP
        (((subgroupCohFunctor I 1).map (levelTwistMap I πN πP)).hom.hom.hom x) =
      cycConeTrans ι n (levelCycEquiv I P' (n + 1) hq Nn htNn eN' eP' x) :=
  levelCycEquiv_trans I n hq πN πP htNn htN eN eP eN' eP'
    (levelH1Natural I hq πN htNn _ htN _) hB hcN hcP x

end ZInQ.Contrib.K16LocalCone
