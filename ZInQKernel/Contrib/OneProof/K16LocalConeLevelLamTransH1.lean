import ZInQKernel.Contrib.OneProof.K16LocalConeLevelLamTrans
import ZInQKernel.Contrib.OneProof.K16LevelH1Natural

/-!
# K16 local cones at finite level: `Λ`-linear transitions with `LevelH1Natural` discharged

`K16LocalConeLevelLamTrans` with the hypothesis `LevelH1Natural` supplied by the sibling
sub-lane's `levelH1Natural` (naturality of `levelH1Equiv` in the unramified coefficient module).
The only remaining naturality input is `TensIsoNaturalRight` (for `πP`, and for the right
multiplications `rmul g`, `rmul' g`).

* `levelTransLinH`: `W(πN ⊗ πP)` as a `Λ`-linear map.
* `levelCycLinEquiv_transH`: `levelCycLinEquiv n ∘ W(πN ⊗ πP) = cycConeTrans ι n ∘
  levelCycLinEquiv (n + 1)`.
* `levelCycKerLinEquiv_transH`, `levelCycCokerLinEquiv_transH`: the kernel and cokernel forms
  (lane L3's `kerTrans`, `cokTrans`).
-/

universe u

noncomputable section

namespace ZInQ.Contrib.K16LocalCone

open CategoryTheory Limits TensorProduct ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.HochschildSerre ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.ProcyclicCohomology
  ZInQ.Contrib.TwistedCoefficients ZInQ.Contrib.TwoAdicCohomology
  ZInQ.Manuscript.RC.IwasawaLimit

section Trans

variable {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  [TotallyDisconnectedSpace D] [T2Space D] (I : Subgroup D) [I.Normal]
  {P P' : DiscMod (D ⧸ I)} [Module.Free ℤ P.obj.V] [Module.Finite ℤ P.obj.V]
  [Module.Free ℤ P'.obj.V] [Module.Finite ℤ P'.obj.V] {ι : Type} (n : ℕ)

/-- **L3**: `W(πN ⊗ πP)` is `Λ`-linear (`levelTransLin` with `LevelH1Natural` discharged). -/
def levelTransLinH {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    {N Nn : DiscMod D} (πN : Nn ⟶ N) (πP : P' ⟶ P)
    (htNn : ∀ (g : I) (m : Nn.obj.V), g • m = m) (htN : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (eN' : Nn.obj.V ≃+ (ι → ZMod (2 ^ (n + 1))))
    (eP' : P'.obj.V ≃+ MonoidAlgebra ℤ (CycGroup (n + 1)))
    (rmul : CycGroup n → (P ⟶ P)) (rmul' : CycGroup (n + 1) → (P' ⟶ P'))
    (hrmul : ∀ g p, eP ((rmul g).hom.hom.hom p) = eP p * MonoidAlgebra.single g 1)
    (hrmul' : ∀ g p, eP' ((rmul' g).hom.hom.hom p) = eP' p * MonoidAlgebra.single g 1)
    (hT : ∀ g, TensIsoNaturalRight I N (rmul g)) (hT' : ∀ g, TensIsoNaturalRight I Nn (rmul' g))
    (hB : TensIsoNaturalRight I N πP)
    (hcN : ∀ a i, eN (πN.hom.hom.hom a) i = cycCoeffReduction n (eN' a i))
    (hcP : ∀ p, eP (πP.hom.hom.hom p) = intGroupReduction n (eP' p)) :
    letI := levelLamModule I P' (n + 1) hq Nn htNn eN' eP' rmul' hrmul' hT'
    letI := levelLamModule I P n hq N htN eN eP rmul hrmul hT
    (subgroupCoh I 1 (levelTwist I P' Nn)).obj.V →ₗ[cycIwasawaRing]
      (subgroupCoh I 1 (levelTwist I P N)).obj.V :=
  levelTransLin I n hq πN πP htNn htN eN eP eN' eP' rmul rmul' hrmul hrmul' hT hT' (levelH1Natural I hq πN htNn _ htN _) hB hcN hcP

theorem levelTransLinH_apply {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    {N Nn : DiscMod D} (πN : Nn ⟶ N) (πP : P' ⟶ P)
    (htNn : ∀ (g : I) (m : Nn.obj.V), g • m = m) (htN : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (eN' : Nn.obj.V ≃+ (ι → ZMod (2 ^ (n + 1))))
    (eP' : P'.obj.V ≃+ MonoidAlgebra ℤ (CycGroup (n + 1)))
    (rmul : CycGroup n → (P ⟶ P)) (rmul' : CycGroup (n + 1) → (P' ⟶ P'))
    (hrmul : ∀ g p, eP ((rmul g).hom.hom.hom p) = eP p * MonoidAlgebra.single g 1)
    (hrmul' : ∀ g p, eP' ((rmul' g).hom.hom.hom p) = eP' p * MonoidAlgebra.single g 1)
    (hT : ∀ g, TensIsoNaturalRight I N (rmul g)) (hT' : ∀ g, TensIsoNaturalRight I Nn (rmul' g))
    (hB : TensIsoNaturalRight I N πP)
    (hcN : ∀ a i, eN (πN.hom.hom.hom a) i = cycCoeffReduction n (eN' a i))
    (hcP : ∀ p, eP (πP.hom.hom.hom p) = intGroupReduction n (eP' p))
    (x : (subgroupCoh I 1 (levelTwist I P' Nn)).obj.V) :
    levelTransLinH I n hq πN πP htNn htN eN eP eN' eP' rmul rmul' hrmul hrmul' hT hT' hB hcN hcP x =
      ((subgroupCohFunctor I 1).map (levelTwistMap I πN πP)).hom.hom.hom x :=
  rfl

/-- **L3, compatibility** (only `TensIsoNaturalRight` remains). -/
theorem levelCycLinEquiv_transH {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    {N Nn : DiscMod D} (πN : Nn ⟶ N) (πP : P' ⟶ P)
    (htNn : ∀ (g : I) (m : Nn.obj.V), g • m = m) (htN : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (eN' : Nn.obj.V ≃+ (ι → ZMod (2 ^ (n + 1))))
    (eP' : P'.obj.V ≃+ MonoidAlgebra ℤ (CycGroup (n + 1)))
    (rmul : CycGroup n → (P ⟶ P)) (rmul' : CycGroup (n + 1) → (P' ⟶ P'))
    (hrmul : ∀ g p, eP ((rmul g).hom.hom.hom p) = eP p * MonoidAlgebra.single g 1)
    (hrmul' : ∀ g p, eP' ((rmul' g).hom.hom.hom p) = eP' p * MonoidAlgebra.single g 1)
    (hT : ∀ g, TensIsoNaturalRight I N (rmul g)) (hT' : ∀ g, TensIsoNaturalRight I Nn (rmul' g))
    (hB : TensIsoNaturalRight I N πP)
    (hcN : ∀ a i, eN (πN.hom.hom.hom a) i = cycCoeffReduction n (eN' a i))
    (hcP : ∀ p, eP (πP.hom.hom.hom p) = intGroupReduction n (eP' p))
    (x : (subgroupCoh I 1 (levelTwist I P' Nn)).obj.V) :
    levelCycLinEquiv I P n hq N htN eN eP rmul hrmul hT (levelTransLinH I n hq πN πP htNn htN eN eP eN' eP' rmul rmul' hrmul hrmul' hT hT' hB hcN hcP x) =
      cycConeTrans ι n (levelCycLinEquiv I P' (n + 1) hq Nn htNn eN' eP' rmul' hrmul' hT' x) :=
  levelCycLinEquiv_trans I n hq πN πP htNn htN eN eP eN' eP' rmul rmul' hrmul hrmul' hT hT' (levelH1Natural I hq πN htNn _ htN _) hB hcN hcP x

variable [Fintype ι] {W : Type} [AddCommGroup W] [Module ℤ_[2] W] [DecidableEq ι]
  (b : Module.Basis ι ℤ_[2] W) (Fr : W →ₗ[ℤ_[2]] W) (σ : cycIwasawaRingˣ)

/-- **L3, kernels** (only `TensIsoNaturalRight` remains). -/
theorem levelCycKerLinEquiv_transH {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    {N Nn : DiscMod D} (πN : Nn ⟶ N) (πP : P' ⟶ P)
    (htNn : ∀ (g : I) (m : Nn.obj.V), g • m = m) (htN : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (eN' : Nn.obj.V ≃+ (ι → ZMod (2 ^ (n + 1))))
    (eP' : P'.obj.V ≃+ MonoidAlgebra ℤ (CycGroup (n + 1)))
    (rmul : CycGroup n → (P ⟶ P)) (rmul' : CycGroup (n + 1) → (P' ⟶ P'))
    (hrmul : ∀ g p, eP ((rmul g).hom.hom.hom p) = eP p * MonoidAlgebra.single g 1)
    (hrmul' : ∀ g p, eP' ((rmul' g).hom.hom.hom p) = eP' p * MonoidAlgebra.single g 1)
    (hT : ∀ g, TensIsoNaturalRight I N (rmul g)) (hT' : ∀ g, TensIsoNaturalRight I Nn (rmul' g))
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
        (levelKerTransLin I n b Fr σ hq πN πP htNn htN eN eP eN' eP' rmul rmul' hrmul hrmul' hT hT' (levelH1Natural I hq πN htNn _ htN _) hB hcN hcP Φ q qinv htame hqinv hqinv' hFr hFr' hP hP' x) =
      kerTrans (cycConeTrans ι) (cycConeN b Fr σ) (cycConeN_isSeqHom b Fr σ) n
        (levelCycKerLinEquiv I P' (n + 1) b Fr σ hq Nn htNn eN' eP' rmul' hrmul' hT' Φ q qinv
          htame hqinv' hFr' hP' x) :=
  levelCycKerLinEquiv_trans I n b Fr σ hq πN πP htNn htN eN eP eN' eP' rmul rmul' hrmul hrmul' hT hT' (levelH1Natural I hq πN htNn _ htN _) hB hcN hcP Φ q qinv htame hqinv hqinv' hFr hFr' hP hP' x

/-- **L3, cokernels** (only `TensIsoNaturalRight` remains). -/
theorem levelCycCokerLinEquiv_transH {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    {N Nn : DiscMod D} (πN : Nn ⟶ N) (πP : P' ⟶ P)
    (htNn : ∀ (g : I) (m : Nn.obj.V), g • m = m) (htN : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (eN' : Nn.obj.V ≃+ (ι → ZMod (2 ^ (n + 1))))
    (eP' : P'.obj.V ≃+ MonoidAlgebra ℤ (CycGroup (n + 1)))
    (rmul : CycGroup n → (P ⟶ P)) (rmul' : CycGroup (n + 1) → (P' ⟶ P'))
    (hrmul : ∀ g p, eP ((rmul g).hom.hom.hom p) = eP p * MonoidAlgebra.single g 1)
    (hrmul' : ∀ g p, eP' ((rmul' g).hom.hom.hom p) = eP' p * MonoidAlgebra.single g 1)
    (hT : ∀ g, TensIsoNaturalRight I N (rmul g)) (hT' : ∀ g, TensIsoNaturalRight I Nn (rmul' g))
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
        (levelCokerTransLin I n b Fr σ hq πN πP htNn htN eN eP eN' eP' rmul rmul' hrmul hrmul' hT hT' (levelH1Natural I hq πN htNn _ htN _) hB hcN hcP Φ q qinv htame hqinv hqinv' hFr hFr' hP hP' x) =
      cokTrans (cycConeTrans ι) (cycConeN b Fr σ) (cycConeN_isSeqHom b Fr σ) n
        (levelCycCokerLinEquiv I P' (n + 1) b Fr σ hq Nn htNn eN' eP' rmul' hrmul' hT' Φ q qinv
          htame hqinv' hFr' hP' x) :=
  levelCycCokerLinEquiv_trans I n b Fr σ hq πN πP htNn htN eN eP eN' eP' rmul rmul' hrmul hrmul' hT hT' (levelH1Natural I hq πN htNn _ htN _) hB hcN hcP Φ q qinv htame hqinv hqinv' hFr hFr' hP hP' x

end Trans

end ZInQ.Contrib.K16LocalCone
