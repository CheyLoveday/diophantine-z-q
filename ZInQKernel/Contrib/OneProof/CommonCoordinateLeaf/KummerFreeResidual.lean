import ZInQKernel.Contrib.OneProof.CommonCoordinateLeaf.KummerFreeCount
import ZInQKernel.Contrib.OneProof.CommonCoordinateLeaf.StartShapeStaged

/-!
# The residual Kummer count of the staged presentation from the classical local count

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-local-kummer` (tex 3413–3468) and the residual
local count of Lemma `ex:limits-residual-bound` (tex 4551–4556: "the derived condition has residual
dimensions `(2, 2 + d_w)` in degrees zero and one").

The named input `StagedKummerResidualCount P` of the starting-state shape (`StartShapeStaged.lean`)
asks `h¹ = h⁰ + d_w` for the residual standard old condition at every old Kummer place. This file
reduces it to the classical local count:

* `LocalKummerCount B d` (a proposition, NOT proved): `#B(F)/2B(F) = 2^{2+d}`;
  `StagedLocalKummerCount P`: this at every `w ∈ Pk` for the local twist and `d = d_w`;
* `stagedTwoTorsionRational` (PROVED): the local twists have rational `2`-torsion;
* **`stagedKummerResidualCount_of_local`**, **`stagedKummerResidualCount_of_localCount`** (PROVED):
  `StagedLocalKummerCount P → StagedKummerResidualCount P`.

Kinds: definitions and PROVED; `LocalKummerCount` is a named classical input.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.CommonCoordinateLeaf.KummerFree

open IsLocalRing NumberField IsDedekindDomain
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.HeegnerAlgebra ZInQ.Manuscript.RC.KummerMaps
open ZInQ.Manuscript.RC.TwistDictionary ZInQ.Manuscript.RC.Limits
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx)
open ZInQ.Contrib.RC53Assist.ResidualBounds (standardOldAt)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (gcxBaseChange)
open ZInQ.Contrib.CloudB3E1Torsion (stW stH stagedLabel stagedIota stagedIota_smul)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.StartShape (KummerResidualCount
  StagedKummerResidualCount twoDeg)

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass acoefTop acoefTop_discrete

open scoped Classical in
/-- **The local Kummer count** (tex 4551–4556; Mattuck): `#B(F)/2B(F) = 2^{2+d}` for an elliptic
curve `B` over a local field `F`. For `F = K_w` with `w | 2`, `d = [K_w : ℚ₂]`, and for `w ∤ 2`,
`d = 0`, this is the classical count: for `F/ℚ_p` finite, `B(F)` has a finite-index subgroup
isomorphic to `ℤ_p^{[F : ℚ_p]}`, so `#B(F)/2B(F) = 2^{d} · #B(F)[2]`, and `#B(F)[2] = 4` for rational
`2`-torsion.
Kind: definition (a proposition; the classical local fact, NOT proved here, not an axiom). -/
def LocalKummerCount {F : Type} [Field F] (B : WeierstrassCurve F) (d : ℕ) : Prop :=
  Nat.card (B.toAffine.Point ⧸ dbl B.toAffine.Point) = 2 ^ (2 + d)

/-- **Rational `2`-torsion over a field**: every point of order two of `B(F̄)` lies in `B(F)`.
Kind: definition (a proposition). -/
def LocalTwoTorsionRational (F : Type) [Field F] [DecidableEq F] (B : WeierstrassCurve F) : Prop :=
  ∀ x : PtAlg F B, 2 • x = 0 → x ∈ (basePt F B).range

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ)

open scoped Classical in
/-- **The local count at every old Kummer place** `w ∈ Pk` (the places above `2N`), for the local
twist `E^{(h)}` over `K_w` and `d = d_w` (tex 4551–4556). Kind: definition (a proposition). -/
def StagedLocalKummerCount : Prop :=
  ∀ w ∈ P.Pk, LocalKummerCount (localTwist (stW (ℓ := ℓ) (C := C))
    (stH (Fam := Fam) (x := x) (C := C)) w) (twoDeg w)

open scoped Classical in
/-- Rational `2`-torsion of the local twist at every old Kummer place. Kind: definition. -/
def StagedTwoTorsionRational : Prop :=
  ∀ w ∈ P.Pk, LocalTwoTorsionRational (w.adicCompletion C.K)
    (localTwist (stW (ℓ := ℓ) (C := C)) (stH (Fam := Fam) (x := x) (C := C)) w)

open scoped Classical in
/-- At `w ∈ Pk` the reference coefficient map is `kummerIotaS`. Kind: PROVED. -/
theorem stagedIota_eq (j : ℕ) (v : Places C.K (P.S (j + 1))) (hP : v.1 ∈ P.Pk) :
    stagedIota P (j + 1) j v = kummerIotaS (P.hS (j + 1)) _ (j + 1) (P.sh (j + 1)) (P.hs (j + 1))
      (P.hs0 (j + 1)) (P.alphaF (j + 1) (j + 1)) (HasFullTwoTorsion.full (j + 1)) v := by
  unfold stagedIota
  simp only [hP, ↓reduceIte]

open scoped Classical in
/-- At `w ∈ Pk` the standard old condition is the extended Kummer condition. Kind: PROVED. -/
theorem standardOld_U_eq (j : ℕ) (v : Places C.K (P.S (j + 1))) (hP : v.1 ∈ P.Pk) :
    (standardOldAt C.K (P.S (j + 1)) (Acoef (j + 1))
      (MinS (P.hS (j + 1)) (stW (ℓ := ℓ) (C := C)) (j + 1) (P.alphaF (j + 1) (j + 1))) v
      (stagedLabel P (j + 1) v) (localTwist (stW (ℓ := ℓ) (C := C))
        (stH (Fam := Fam) (x := x) (C := C)) v.1) (2 ^ (j + 1)) (stagedIota P (j + 1) j v)
      (stagedIota_smul P (j + 1) j v)).U =
    kummerConditionIn (Acoef (j + 1)) (stagedIota P (j + 1) j v) (stagedIota_smul P (j + 1) j v) := by
  unfold standardOldAt stagedLabel
  simp only [hP, ↓reduceIte]
  rfl

open scoped Classical in
/-- **The residual Kummer count from the local count** (tex 3413–3438, 4551–4556): at every positive
stage and every `w ∈ Pk ∩ S₀`, the residual standard old (Kummer) condition has `h¹ = h⁰ + d_w`,
given the local count and rational `2`-torsion at the places of `Pk`. `residual_kummer_count` with
`M_{j+1}` free of rank two over `A_{j+1}` (`mcoefBasis`), `ι = kummerIotaS` (`coef_span`, `coef_sep`,
the power basis of `A_{j+1}`). Kind: PROVED. -/
theorem stagedKummerResidualCount_of_local (hcount : StagedLocalKummerCount P)
    (h2 : StagedTwoTorsionRational P) : StagedKummerResidualCount P := by
  intro j v hv0 hP
  unfold KummerResidualCount
  rw [standardOld_U_eq P j v hP]
  let pb := AdjoinRoot.powerBasis' (Polynomial.monic_X_pow (R := ZMod (2 ^ (j + 1))) (j + 1))
  have hT : ∀ t : TorsS C.K (P.S₀ (j + 1)) (stW (ℓ := ℓ) (C := C)) ((2 ^ (j + 1) : ℕ) : ℤ),
      (2 ^ (j + 1)) • t = 0 := fun t => Subtype.ext (AddSubgroup.torsionBy.nsmul_iff.1 t.2)
  let ψe : TorsAlg (v.1.adicCompletion C.K) (localTwist (stW (ℓ := ℓ) (C := C))
        (stH (Fam := Fam) (x := x) (C := C)) v.1) (2 ^ (j + 1)) ≃+
      TorsS C.K (P.S₀ (j + 1)) (stW (ℓ := ℓ) (C := C)) ((2 ^ (j + 1) : ℕ) : ℤ) :=
    (twistTors ((stW (ℓ := ℓ) (C := C)).baseChange (v.1.adicCompletion C.K))
      (algebraMap C.K (v.1.adicCompletion C.K) (stH (Fam := Fam) (x := x) (C := C)))
      two_ne_zero (localSqrt_ne_zero (P.sh (j + 1)) (P.hs0 (j + 1)) v.1)
      (localSqrt_sq (P.sh (j + 1)) (P.hs (j + 1)) v.1) (2 ^ (j + 1))).trans
      (compTorsEquiv (stW (ℓ := ℓ) (C := C)) (2 ^ (j + 1)) (HasFullTwoTorsion.full (j + 1)) v.1).symm
  let Θ : CoefMod (Acoef (j + 1)) (P.alphaF (j + 1) (j + 1))
      (TorsS C.K (P.S₀ (j + 1)) (stW (ℓ := ℓ) (C := C)) ((2 ^ (j + 1) : ℕ) : ℤ)) ≃+
      ResMod (locMap C.K (P.S (j + 1)) v.1)
        (MinS (P.hS (j + 1)) (stW (ℓ := ℓ) (C := C)) (j + 1) (P.alphaF (j + 1) (j + 1))) :=
    AddEquiv.refl _
  have hΘ : ∀ (c : Acoef (j + 1)) x, Θ (RingEquiv.refl (Acoef (j + 1)) c • x) = c • Θ x :=
    fun _ _ => rfl
  have hιeq : ∀ u, stagedIota P (j + 1) j v u =
      Θ (oneTmul (Acoef (j + 1)) (P.alphaF (j + 1) (j + 1)) _ (ψe u)) := by
    intro u
    rw [stagedIota_eq P j v hP]
    rfl
  let b0 : Module.Basis (Fin 2) (Acoef (j + 1))
      (Mcoef C.K (P.S₀ (j + 1)) ((Ecurve ℓ).baseChange C.K) (j + 1) (P.alphaF (j + 1) (j + 1))) :=
    (P.mcoefBasis (j + 1) (j + 1)).mapCoeffs (stageEquiv (j + 1)) (fun _ _ => rfl)
  exact residual_kummer_count (k := Acoef (j + 1)) (m := 2 ^ (j + 1))
    (dvd_pow_self 2 (Nat.succ_ne_zero j)) (h2 v.1 hP)
    (show Nat.card _ = 2 ^ (2 + twoDeg v.1) from hcount v.1 hP)
    (stagedIota P (j + 1) j v) (stagedIota_smul P (j + 1) j v)
    (coef_span _ (RingEquiv.refl _) Θ hΘ ψe _ hιeq)
    (fun i => (pb.basis.coord i).toAddMonoidHom)
    (fun i => Classical.choose (coef_sep _ hT (RingEquiv.refl _) Θ hΘ ψe _ hιeq
      (pb.basis.coord i).toAddMonoidHom))
    (fun i a t => Classical.choose_spec (coef_sep _ hT (RingEquiv.refl _) Θ hΘ ψe _ hιeq
      (pb.basis.coord i).toAddMonoidHom) a t)
    (fun a ha => pb.basis.forall_coord_eq_zero_iff.1 ha) b0

omit [(Ecurve ℓ).IsElliptic] in
open scoped Classical in
/-- **The `2`-torsion of the local twist is rational** at every place (tex 1765–1767): `E_ℓ` is
`y² = x(x − ℓ)(x + 3ℓ)` (`stW_eq_cubic`) and the twist by `h` is `y² = x(x − hℓ)(x + 3hℓ)`.
Kind: PROVED. -/
theorem stagedTwoTorsionRational : StagedTwoTorsionRational P := by
  intro w _ y hy
  have hW := stW_eq_cubic (ℓ := ℓ) (C := C)
  refine twoTorsion_rational _ ?_ ?_
    (algebraMap C.K (w.adicCompletion C.K) ((stH (Fam := Fam) (x := x) (C := C)) * 0))
    (algebraMap C.K (w.adicCompletion C.K) ((stH (Fam := Fam) (x := x) (C := C)) * (ℓ : C.K)))
    (algebraMap C.K (w.adicCompletion C.K)
      ((stH (Fam := Fam) (x := x) (C := C)) * (-3 * (ℓ : C.K)))) ?_ ?_ ?_ y hy <;>
  · simp only [localTwist, twistK, hW, cubicCurve, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.baseChange, WeierstrassCurve.map, map_mul, map_add,
      map_neg, map_zero, map_ofNat, map_natCast]
    try ring

/-- **`StagedKummerResidualCount P` from the local count alone** (tex 4551–4556): the named input of
`staged_heul`, `staged_hh` and `exists_staged_st0_of_pinned_counts` reduces to the classical count
`#E^{(h)}(K_w)/2E^{(h)}(K_w) = 2^{2+d_w}` at the places above `2N`. Kind: PROVED. -/
theorem stagedKummerResidualCount_of_localCount (hcount : StagedLocalKummerCount P) :
    StagedKummerResidualCount P :=
  stagedKummerResidualCount_of_local P hcount (stagedTwoTorsionRational P)

end ZInQ.Contrib.OneProof.CommonCoordinateLeaf.KummerFree
