import ZInQKernel.Contrib.OneProof.K16LocalConeLevelLamTransH1

/-!
# K16 lane L4, edition 4: the `Λ`-linear level identifications with no naturality hypothesis

With the transparent twist isomorphism `subgroupCohTensIsoN` (local-cone edition 4) inside
`levelCohEquiv`, the hypothesis `TensIsoNaturalRight` holds for every map of coefficient modules
(`tensIsoNaturalRight_ed4`). So every `hT`/`hT'`/`hB` argument of the `Λ`-linear level files is
discharged by
* `hT := tensIsoNaturalRight_rmul I N rmul`, `hT' := tensIsoNaturalRight_rmul I Nn rmul'`,
* `hB := tensIsoNaturalRight_ed4 I N πP`,
and `LevelH1Natural` by `levelH1Natural`. `levelLamModuleN` and `levelCycLinEquivN` record the
instantiation for the module structure and the level identification.
-/

universe u

noncomputable section

namespace ZInQ.Contrib.K16LocalCone

open CategoryTheory ZInQ.Contrib.HochschildSerre ZInQ.Contrib.TwoAdicCohomology
  ZInQ.Manuscript.RC.IwasawaLimit

variable {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  [TotallyDisconnectedSpace D] [T2Space D] (I : Subgroup D) [I.Normal]
  (P : DiscMod (D ⧸ I)) [Module.Free ℤ P.obj.V] [Module.Finite ℤ P.obj.V] {ι : Type} (n : ℕ)

omit [CompactSpace D] [TotallyDisconnectedSpace D] [T2Space D] in
/-- `TensIsoNaturalRight` for every right multiplication `[g]`. -/
theorem tensIsoNaturalRight_rmul (N : DiscMod D) (rmul : CycGroup n → (P ⟶ P)) :
    ∀ g, TensIsoNaturalRight I N (rmul g) :=
  fun g => tensIsoNaturalRight_ed4 I N (rmul g)

/-- The `Λ`-module structure on `W(N ⊗ P)` with `hT` discharged. -/
@[instance_reducible]
def levelLamModuleN {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    (N : DiscMod D) (htriv : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (rmul : CycGroup n → (P ⟶ P))
    (hrmul : ∀ g p, eP ((rmul g).hom.hom.hom p) = eP p * MonoidAlgebra.single g 1) :
    Module cycIwasawaRing (subgroupCoh I 1 (levelTwist I P N)).obj.V :=
  levelLamModule I P n hq N htriv eN eP rmul hrmul (tensIsoNaturalRight_rmul I P n N rmul)

/-- **`W(N ⊗ P) ≃ₗ[Λ] cycConeLevel ι n`** with no remaining naturality hypothesis. -/
def levelCycLinEquivN {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    (N : DiscMod D) (htriv : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (rmul : CycGroup n → (P ⟶ P))
    (hrmul : ∀ g p, eP ((rmul g).hom.hom.hom p) = eP p * MonoidAlgebra.single g 1) :
    letI := levelLamModuleN I P n hq N htriv eN eP rmul hrmul
    (subgroupCoh I 1 (levelTwist I P N)).obj.V ≃ₗ[cycIwasawaRing] cycConeLevel ι n :=
  levelCycLinEquiv I P n hq N htriv eN eP rmul hrmul (tensIsoNaturalRight_rmul I P n N rmul)

theorem levelCycLinEquivN_apply {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    (N : DiscMod D) (htriv : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (rmul : CycGroup n → (P ⟶ P))
    (hrmul : ∀ g p, eP ((rmul g).hom.hom.hom p) = eP p * MonoidAlgebra.single g 1)
    (x : (subgroupCoh I 1 (levelTwist I P N)).obj.V) :
    levelCycLinEquivN I P n hq N htriv eN eP rmul hrmul x =
      levelCycEquiv I P n hq N htriv eN eP x :=
  rfl

end ZInQ.Contrib.K16LocalCone
