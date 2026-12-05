import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.ConjTransport

/-!
# A3, part 2: the Kummer conditions above `2N` under the conjugation transport

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-local-kummer` (tex 3413–3438: the Kummer
condition of the local twist `B = E^{(h)}` at `v ∣ 2N`, with coefficients `ι_v`), the transported
conditions of `τ^*C_∅` (tex 2810–2813, 3808–3810: above `2N`, Kummer for the dual twist at the
conjugate place).

For `w = κ(v)`, the local cochain map `f_w` of `ConjTransport.lean` (the compatible pair
`(ρ̄⁻¹ (·) ρ̄, s_w • conjToInv)`) carries the Kummer condition of `E^{(h)}` at `v` (coefficients
`kummerIotaS` into `M(α)`) into the Kummer condition of `E^{(h)}` at `w` (coefficients
`kummerIotaS` into `M(α⁻¹)`):

* `locPt`, `locBase`, `locTors` (definitions): points of a curve `B` over `K_v` transported to
  `B' = ρ(B)` over `K_w` along `ρ̄ = Q2.trLocCl`; `locPt_smul`, `locPt_basePt` (PROVED);
* `compPt_conj` (PROVED): `j_w(s_w · ρ_T(τ) Q) = ρ̄ (j_v Q)` for points `Q` over `K_S`;
* `twistPt_loc` (PROVED): the twist identifications at `v` and `w` correspond along `ρ̄`, up to the
  sign `ρ̄(j_v √h) = ε j_w √h`;
* `conjLocCoef_iota` (PROVED): `f_w ∘ ι_v = c · ι_w ∘ ρ̄` for a unit `c = ε α⁻¹(s_w)`;
* **`conj_kummer_mem`** (PROVED): `f_w` maps `Z_v ⊔ B¹` into `Z_w ⊔ B¹` (the transported Kummer
  cocycle of `P` is `c` times the Kummer cocycle of `ρ(P)`, up to the coboundary of the change of
  division point);
* `conjCondMap` (definition), `conjCondMap_ι` (PROVED): the map of Kummer conditions, with the
  inclusions commuting on the nose.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW

open NumberField IsDedekindDomain CategoryTheory WeierstrassCurve
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.LambdaCoef
  ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.KummerMaps
open ZInQ.Contrib.CloudB3RC53.RankCounts (unramifiedOutside)
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Manuscript.RC.Limits (stageEquiv)
open ZInQ.Contrib.OneProof.Ms7Mx.Q2
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GHom GCx)

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  (C : ActualConj K S)

/-! ### Local points along `ρ̄` -/

section LocPt

open scoped Classical

variable {v w : HeightOneSpectrum (𝓞 K)} (hw : trPlace C.κ v = w)

/-- Base change to the algebraic closures commutes with the transport. PROVED. -/
theorem curveCl (B : WeierstrassCurve (v.adicCompletion K)) :
    (B.baseChange (AlgebraicClosure (v.adicCompletion K))).map
        (trLocCl C.κ hw : _ →+* AlgebraicClosure (w.adicCompletion K)) =
      (B.map (trCompl C.κ hw : _ →+* w.adicCompletion K)).baseChange
        (AlgebraicClosure (w.adicCompletion K)) := by
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
  congr 1
  exact RingHom.ext fun a => trLocCl_algebraMap C.κ hw a

variable (B : WeierstrassCurve (v.adicCompletion K)) (B' : WeierstrassCurve (w.adicCompletion K))
  (hB : B.map (trCompl C.κ hw : _ →+* w.adicCompletion K) = B')

include hB in
/-- The curves over the algebraic closures correspond along `ρ̄`. PROVED. -/
theorem curveCl' :
    (B.baseChange (AlgebraicClosure (v.adicCompletion K))).map
        (trLocCl C.κ hw : _ →+* AlgebraicClosure (w.adicCompletion K)) =
      B'.baseChange (AlgebraicClosure (w.adicCompletion K)) :=
  (curveCl C hw B).trans (congrArg (fun X => X.baseChange (AlgebraicClosure (w.adicCompletion K))) hB)

/-- **The local points transported along `ρ̄`**, `B(K̄_v) → B'(K̄_w)`. Kind: definition. -/
def locPt : PtAlg (v.adicCompletion K) B →+ PtAlg (w.adicCompletion K) B' :=
  (ptEquiv _ _).toAddMonoidHom.comp
    ((trPtAlong (trLocCl C.κ hw : _ →+* AlgebraicClosure (w.adicCompletion K))
      (curveCl' C hw B B' hB)).comp (ptEquiv _ _).symm.toAddMonoidHom)

theorem locPt_ptEquiv (P : (B.baseChange (AlgebraicClosure (v.adicCompletion K))).toAffine.Point) :
    locPt C hw B B' hB (ptEquiv _ _ P) =
      ptEquiv _ _ (trPtAlong (trLocCl C.κ hw : _ →+* AlgebraicClosure (w.adicCompletion K))
        (curveCl' C hw B B' hB) P) := by
  simp only [locPt, AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.symm_apply_apply]

/-- The transported points are compatible with the Galois actions through `trGloc`. PROVED. -/
theorem locPt_smul (g : Gloc K v) (X : PtAlg (v.adicCompletion K) B) :
    locPt C hw B B' hB (g • X) = trGloc C.κ hw g • locPt C hw B B' hB X := by
  obtain ⟨P, rfl⟩ := (ptEquiv _ _).surjective X
  rw [smul_ptEquiv, locPt_ptEquiv, locPt_ptEquiv, smul_ptEquiv]
  congr 1
  rcases P with _ | ⟨x, y, h⟩
  · simp only [← Affine.Point.zero_def, map_zero]
  · rw [Affine.Point.map_some, trPtAlong_some, trPtAlong_some, Affine.Point.map_some]
    refine some_eq_some ?_ ?_ _ _
    · change trLocCl C.κ hw
          ((@id Gal(AlgebraicClosure (v.adicCompletion K)/(v.adicCompletion K)) g) x) =
        trLocCl C.κ hw ((@id Gal(AlgebraicClosure (v.adicCompletion K)/(v.adicCompletion K)) g)
          ((trLocCl C.κ hw).symm (trLocCl C.κ hw x)))
      rw [RingEquiv.symm_apply_apply]
    · change trLocCl C.κ hw
          ((@id Gal(AlgebraicClosure (v.adicCompletion K)/(v.adicCompletion K)) g) y) =
        trLocCl C.κ hw ((@id Gal(AlgebraicClosure (v.adicCompletion K)/(v.adicCompletion K)) g)
          ((trLocCl C.κ hw).symm (trLocCl C.κ hw y)))
      rw [RingEquiv.symm_apply_apply]

/-- The rational local points along `ρ`. Kind: definition. -/
def locBase : B.toAffine.Point →+ B'.toAffine.Point :=
  trPtAlong (trCompl C.κ hw : _ →+* w.adicCompletion K) hB

/-- The transported points are compatible with the base points. PROVED. -/
theorem locPt_basePt (P : B.toAffine.Point) :
    locPt C hw B B' hB (basePt _ _ P) = basePt _ _ (locBase C hw B B' hB P) := by
  rcases P with _ | ⟨x, y, h⟩
  · simp only [← Affine.Point.zero_def, map_zero]
  · refine ((congrArg (locPt C hw B B' hB) (basePt_some h)).trans ?_).trans
      ((congrArg (basePt _ _) (trPtAlong_some _ hB h)).trans (basePt_some _)).symm
    exact (locPt_ptEquiv C hw B B' hB _).trans (congrArg (ptEquiv _ _)
      ((trPtAlong_some _ (curveCl' C hw B B' hB) _).trans
        (some_eq_some (trLocCl_algebraMap C.κ hw x) (trLocCl_algebraMap C.κ hw y) _ _)))

/-- The transported torsion points. Kind: definition. -/
def locTors (m : ℕ) : TorsAlg (v.adicCompletion K) B m →+ TorsAlg (w.adicCompletion K) B' m where
  toFun t := ⟨locPt C hw B B' hB (t : PtAlg _ B), by
    rw [AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.1 t.2,
      map_zero]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add (locPt C hw B B' hB) _ _)

theorem coe_locTors (m : ℕ) (t : TorsAlg (v.adicCompletion K) B m) :
    (locTors C hw B B' hB m t : PtAlg _ B') = locPt C hw B B' hB (t : PtAlg _ B) := rfl

end LocPt

/-! ### The torsion comparison along the conjugation -/

section Comp

open scoped Classical

variable (W : WeierstrassCurve K) (hW : W.map (C.κ : K →+* K) = W)
  {v w : HeightOneSpectrum (𝓞 K)} (hw : trPlace C.κ v = w)

include hW in
/-- The local curves of `W` correspond along `ρ`. PROVED. -/
theorem curveW :
    (W.baseChange (v.adicCompletion K)).map (trCompl C.κ hw : _ →+* w.adicCompletion K) =
      W.baseChange (w.adicCompletion K) := by
  rw [trCurveV C.κ hw W, hW]

/-- `trTauS` is the restriction `C.tau` of `τ`. PROVED. -/
theorem trTauS_eq (x : KS K S) : trTauS C.κ C.τ C.hτ (conjRel C) x = C.tau x :=
  Subtype.ext (by rw [trTauS_apply, C.coe_tau])

/-- **The torsion comparison along the conjugation**: `j_w(s_w · ρ_T(τ) Q) = ρ̄(j_v Q)` for points
`Q` of `W` over `K_S` (as `Q2.trCompPt`, with `ρ_T(τ) = conjPt`). PROVED. -/
theorem compPt_conj (Q : (W.baseChange (KS K S)).toAffine.Point) :
    compPt W w (Affine.Point.map (galS K S (trLocS C.κ hw C.τ C.hτ S)).toAlgHom
        (conjPt C W hW Q)) =
      locPt C hw (W.baseChange (v.adicCompletion K)) (W.baseChange (w.adicCompletion K))
        (curveW C W hW hw) (compPt W v Q) := by
  rcases Q with _ | ⟨x, y, h⟩
  · simp only [← Affine.Point.zero_def, map_zero]
  · have key : ∀ z : KS K S, embS K S w ((galS K S (trLocS C.κ hw C.τ C.hτ S)).toAlgHom (C.tau z)) =
        trLocCl C.κ hw (embS K S v z) := fun z => by
      rw [← trTauS_eq C z]
      exact trEmbS C.κ hw C.τ C.hτ (conjRel C) z
    rw [conjPt_some, Affine.Point.map_some, compPt_some, compPt_some, locPt_ptEquiv]
    exact congrArg (ptEquiv _ _) ((some_eq_some (key x) (key y) _ _).trans
      (trPtAlong_some _ (curveCl' C hw _ _ (curveW C W hW hw)) _).symm)

/-- **The inverse torsion comparisons along the conjugation**:
`j_w⁻¹(ρ̄ X) = s_w · ρ_T(τ)(j_v⁻¹ X)`. PROVED. -/
theorem compTors_conj [W.IsElliptic] (N : ℕ) [NeZero N] (hFull : FullTorsion K S W N)
    (X : TorsAlg (v.adicCompletion K) (W.baseChange (v.adicCompletion K)) N) :
    (compTorsEquiv W N hFull w).symm (locTors C hw _ _ (curveW C W hW hw) N X) =
      trLocS C.κ hw C.τ C.hτ S • conjTors C W hW N ((compTorsEquiv W N hFull v).symm X) := by
  obtain ⟨Q, rfl⟩ := (compTorsEquiv W N hFull v).surjective X
  rw [AddEquiv.symm_apply_apply]
  apply (compTorsEquiv W N hFull w).injective
  rw [AddEquiv.apply_symm_apply]
  apply Subtype.ext
  rw [coe_locTors, compTorsEquiv_apply, compTorsEquiv_apply, coe_compTors, coe_compTors,
    coe_smul_torsS, coe_conjTors, compPt_conj]

end Comp

/-! ### The twist identifications along `ρ̄` -/

section Twist

open scoped Classical

variable (W : WeierstrassCurve K) (hW : W.map (C.κ : K →+* K) = W) {h : K} (hκh : C.κ h = h)
  {v w : HeightOneSpectrum (𝓞 K)} (hw : trPlace C.κ v = w)

include hW hκh in
/-- The local twists correspond along `ρ`: `ρ(E^{(h)}/K_v) = E^{(h)}/K_w`. PROVED. -/
theorem curveTw :
    (localTwist W h v).map (trCompl C.κ hw : _ →+* w.adicCompletion K) = localTwist W h w := by
  rw [localTwist, localTwist, ZInQ.Manuscript.RC.TwistDictionary.twistK_map, curveW C W hW hw,
    RingEquiv.coe_toRingHom, trCompl_algebraMap, hκh]

include hW in
/-- The coefficients of `W` are fixed along `ρ̄`. PROVED. -/
theorem coeff_loc (f : WeierstrassCurve K → K) (hf : ∀ V : WeierstrassCurve K, f (V.map (C.κ : K →+* K)) = C.κ (f V)) :
    trLocCl C.κ hw (algebraMap (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K))
        (algebraMap K (v.adicCompletion K) (f W))) =
      algebraMap (w.adicCompletion K) (AlgebraicClosure (w.adicCompletion K))
        (algebraMap K (w.adicCompletion K) (f W)) := by
  rw [trLocCl_algebraMap, trCompl_algebraMap, ← hf, hW]

variable {qv : AlgebraicClosure (v.adicCompletion K)} (hqv : qv ≠ 0)
  (hqhv : qv ^ 2 = algebraMap (v.adicCompletion K) _ (algebraMap K (v.adicCompletion K) h))
  {qw : AlgebraicClosure (w.adicCompletion K)} (hqw : qw ≠ 0)
  (hqhw : qw ^ 2 = algebraMap (w.adicCompletion K) _ (algebraMap K (w.adicCompletion K) h))
  (ε : ℤˣ) (hε : trLocCl C.κ hw qv = ((ε : ℤ) : AlgebraicClosure (w.adicCompletion K)) * qw)

include hε in
/-- **The twist identifications correspond along `ρ̄`, up to the sign `ε`** of the square roots:
`φ_{q_w}(ρ̄ X) = ε · ρ̄(φ_{q_v} X)` for `ρ̄(q_v) = ε q_w`. PROVED. -/
theorem twistPt_loc (X : PtAlg (v.adicCompletion K) (localTwist W h v)) :
    twistPt (W.baseChange (w.adicCompletion K)) (algebraMap K (w.adicCompletion K) h) two_ne_zero
        hqw hqhw (locPt C hw _ _ (curveTw C W hW hκh hw) X) =
      (ε : ℤ) • locPt C hw _ _ (curveW C W hW hw)
        (twistPt (W.baseChange (v.adicCompletion K)) (algebraMap K (v.adicCompletion K) h)
          two_ne_zero hqv hqhv X) := by
  obtain ⟨P, rfl⟩ := (ptEquiv _ _).surjective X
  rcases P with _ | ⟨x, y, hxy⟩
  · rw [← Affine.Point.zero_def, map_zero, map_zero, map_zero, map_zero, map_zero, smul_zero]
  have h1 := coeff_loc C W hW hw WeierstrassCurve.a₁ (fun V => by simp)
  have h3 := coeff_loc C W hW hw WeierstrassCurve.a₃ (fun V => by simp)
  rw [locPt_ptEquiv, trPtAlong_some, twistPt_some', twistPt_some', locPt_ptEquiv, trPtAlong_some]
  have h2' : (2 : AlgebraicClosure (w.adicCompletion K)) ≠ 0 := by
    rw [← map_ofNat (algebraMap (w.adicCompletion K) (AlgebraicClosure (w.adicCompletion K))) 2]
    exact (map_ne_zero _).2 two_ne_zero
  rcases Int.units_eq_one_or ε with hs | hs
  · rw [hs, Units.val_one, Int.cast_one, one_mul] at hε
    rw [hs, Units.val_one, one_smul]
    congr 1
    simp only [Affine.Point.some.injEq]
    constructor
    · simp only [RingEquiv.coe_toRingHom, map_mul, map_pow, map_inv₀, hε]
    · simp only [RingEquiv.coe_toRingHom, map_add, map_mul, map_pow, map_inv₀, map_div₀, map_neg,
        map_ofNat, hε, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
        WeierstrassCurve.map_a₃] at h1 h3 ⊢
      rw [h1, h3]
  · rw [hs, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hε
    rw [hs, Units.val_neg, Units.val_one, neg_one_zsmul, ← map_neg (ptEquiv _ _),
      Affine.Point.neg_some]
    congr 1
    simp only [Affine.Point.some.injEq]
    constructor
    · simp only [RingEquiv.coe_toRingHom, map_mul, map_pow, map_inv₀, hε, inv_neg, even_two,
        Even.neg_pow]
    · simp only [RingEquiv.coe_toRingHom, map_add, map_mul, map_pow, map_inv₀, map_div₀, map_neg,
        map_ofNat, hε, Affine.negY, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
        WeierstrassCurve.map_a₃] at h1 h3 ⊢
      rw [h1, h3]
      field_simp
      ring

end Twist

/-! ### The Kummer coefficient maps along the conjugation -/

section Iota

open scoped Classical

variable (W : WeierstrassCurve K) [W.IsElliptic] (hW : W.map (C.κ : K →+* K) = W) {h : K}
  (hκh : C.κ h = h) (sh : KS K S) (hs : sh ^ 2 = algebraMap K (KS K S) h) (hs0 : sh ≠ 0)
  {v w : HeightOneSpectrum (𝓞 K)} (hw : trPlace C.κ v = w)

include hκh hs in
/-- **The square roots of `h` at `v` and `w` agree along `ρ̄` up to a sign.** PROVED. -/
theorem exists_sign_sqrt :
    ∃ ε : ℤˣ, trLocCl C.κ hw (localSqrt sh v) =
      ((ε : ℤ) : AlgebraicClosure (w.adicCompletion K)) * localSqrt sh w := by
  set g := (galS K S (trLocS C.κ hw C.τ C.hτ S)).toAlgHom
  have hz : (g (C.tau sh)) ^ 2 = sh ^ 2 := by
    rw [← map_pow, ← map_pow, hs, C.tau_algebraMap, hκh, AlgHom.commutes]
  have key : embS K S w (g (C.tau sh)) = trLocCl C.κ hw (localSqrt sh v) := by
    rw [← trTauS_eq C sh]
    exact trEmbS C.κ hw C.τ C.hτ (conjRel C) sh
  have hNZ : NoZeroDivisors (KS K S) := (GroupWithZero.noZeroDivisors : NoZeroDivisors (KS K S))
  rcases (@sq_eq_sq_iff_eq_or_eq_neg _ _ hNZ _ _).mp hz with h1 | h1
  · refine ⟨1, ?_⟩
    rw [← key, h1, Units.val_one, Int.cast_one, one_mul]
    rfl
  · refine ⟨-1, ?_⟩
    rw [← key, h1, map_neg, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
    rfl

variable (i : ℕ) (α : GKS K S →* (Acoef i)ˣ) (hFull : FullTorsion K S W (2 ^ i))

include hκh in
/-- **The Kummer coefficient maps along the conjugation**:
`s_w · ρ_T(τ)(ι_v t) = c · ι_w(ρ̄ t)` in `M(α⁻¹)`, `c = α⁻¹(s_w) ε` (Acoef level). PROVED. -/
theorem iotaBase_conj (ε : ℤˣ) (hε : trLocCl C.κ hw (localSqrt sh v) =
      ((ε : ℤ) : AlgebraicClosure (w.adicCompletion K)) * localSqrt sh w)
    (t : TorsAlg (v.adicCompletion K) (localTwist W h v) (2 ^ i)) :
    (trLocS C.κ hw C.τ C.hτ S • conjToInv C W hW (Acoef i) α
        (kummerIotaBase W i sh hs hs0 α hFull v t) : Mcoef K S W i (charInv α)) =
      ((((charInv α) (trLocS C.κ hw C.τ C.hτ S) : (Acoef i)ˣ) : Acoef i) * ((ε : ℤ) : Acoef i)) •
        kummerIotaBase W i sh hs hs0 (charInv α) hFull w
          (locTors C hw _ _ (curveTw C W hW hκh hw) (2 ^ i) t) := by
  set s := trLocS C.κ hw C.τ C.hτ S
  set X := (compTorsEquiv W (2 ^ i) hFull v).symm
    (twistTors (W.baseChange (v.adicCompletion K)) (algebraMap K (v.adicCompletion K) h)
      two_ne_zero (localSqrt_ne_zero sh hs0 v) (localSqrt_sq sh hs v) (2 ^ i) t)
  set Y := (compTorsEquiv W (2 ^ i) hFull w).symm
    (twistTors (W.baseChange (w.adicCompletion K)) (algebraMap K (w.adicCompletion K) h)
      two_ne_zero (localSqrt_ne_zero sh hs0 w) (localSqrt_sq sh hs w) (2 ^ i)
      (locTors C hw _ _ (curveTw C W hW hκh hw) (2 ^ i) t))
  have hT : twistTors (W.baseChange (w.adicCompletion K)) (algebraMap K (w.adicCompletion K) h)
      two_ne_zero (localSqrt_ne_zero sh hs0 w) (localSqrt_sq sh hs w) (2 ^ i)
      (locTors C hw _ _ (curveTw C W hW hκh hw) (2 ^ i) t) =
      (ε : ℤ) • locTors C hw _ _ (curveW C W hW hw) (2 ^ i)
        (twistTors (W.baseChange (v.adicCompletion K)) (algebraMap K (v.adicCompletion K) h)
          two_ne_zero (localSqrt_ne_zero sh hs0 v) (localSqrt_sq sh hs v) (2 ^ i) t) := by
    apply Subtype.ext
    rw [coe_twistTors, coe_locTors, AddSubgroup.coe_zsmul, coe_locTors, coe_twistTors]
    exact twistPt_loc C W hW hκh hw (localSqrt_ne_zero sh hs0 v) (localSqrt_sq sh hs v)
      (localSqrt_ne_zero sh hs0 w) (localSqrt_sq sh hs w) ε hε _
  have hY : (ε : ℤ) • Y = s • conjTors C W hW ((2 ^ i : ℕ) : ℤ) X := by
    have hY0 : Y = (ε : ℤ) • (s • conjTors C W hW ((2 ^ i : ℕ) : ℤ) X) := by
      simp only [Y]
      rw [hT, map_zsmul, compTors_conj C W hW hw]
    rw [hY0, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
  rw [kummerIotaBase_apply, kummerIotaBase_apply]
  change s • oneTmul (Acoef i) (charInv α) _ (conjTors C W hW ((2 ^ i : ℕ) : ℤ) X) = _ • oneTmul _ _ _ Y
  rw [oneTmul_apply, oneTmul_apply, CoefMod.smul_tmul, mul_one, ← hY, ← LinearEquiv.map_smul]
  congr 1
  rw [← TensorProduct.smul_tmul, zsmul_eq_mul, mul_comm, TensorProduct.smul_tmul', smul_eq_mul,
    mul_one]

end Iota

/-! ### The Kummer conditions above `2N` -/

section KummerCond

open scoped Classical

variable (W : WeierstrassCurve K) [W.IsElliptic] (hW : W.map (C.κ : K →+* K) = W) {h : K}
  (hκh : C.κ h = h) (sh : KS K S) (hs : sh ^ 2 = algebraMap K (KS K S) h) (hs0 : sh ≠ 0)
  (i : ℕ) [NeZero i] (α : GKS K S →* (Acoef i)ˣ) [IsOpenKer α] (hα : ∀ σ, α (C.conj σ) = (α σ)⁻¹)
  (hFull : FullTorsion K S W (2 ^ i)) {vP wP : Places K S} (hw : trPlace C.κ vP.1 = wP.1)

attribute [local instance] acoefTop acoefTop_discrete

local instance mcoefStageK (α : GKS K S →* (Acoef i)ˣ) :
    Module (StageRing i) (Mcoef K S W i α) :=
  stageCompModule i α _

local instance mcoefStageCommK (α : GKS K S →* (Acoef i)ˣ) :
    SMulCommClass (GKS K S) (StageRing i) (Mcoef K S W i α) :=
  stageComp_smulCommClass i α _

local instance mcoefStageContK (α : GKS K S →* (Acoef i)ˣ) :
    ContinuousConstSMul (StageRing i) (MinS (Set.Subset.refl S) W i α) :=
  ⟨fun _ => continuous_of_discreteTopology⟩

local instance charInvOpenK : IsOpenKer (charInv α) := isOpenKer_charInv _

omit [NeZero i] [IsOpenKer α] in
include hκh in
/-- **The Kummer coefficient maps along the conjugation** (stage-ring form):
`f_w ∘ ι_v = c · ι_w ∘ ρ̄` for one scalar `c` of the stage ring. PROVED. -/
theorem iotaS_conj : ∃ c : StageRing i, ∀ t : TorsAlg (vP.1.adicCompletion K) (localTwist W h vP.1) (2 ^ i),
    conjLocCoef C W hW i α hw
        (kummerIotaS (Set.Subset.refl S) W i sh hs hs0 α hFull vP t) =
      c • kummerIotaS (Set.Subset.refl S) W i sh hs hs0 (charInv α) hFull wP
        (locTors C hw _ _ (curveTw C W hW hκh hw) (2 ^ i) t) := by
  obtain ⟨ε, hε⟩ := exists_sign_sqrt C hκh sh hs hw
  set c0 : Acoef i := (((charInv α) (trLocS C.κ hw C.τ C.hτ S) : (Acoef i)ˣ) : Acoef i) *
    ((ε : ℤ) : Acoef i)
  refine ⟨(stageEquiv i).symm c0, fun t => ?_⟩
  change _ = (stageEquiv i ((stageEquiv i).symm c0) •
    (kummerIotaS (Set.Subset.refl S) W i sh hs hs0 (charInv α) hFull wP
      (locTors C hw _ _ (curveTw C W hW hκh hw) (2 ^ i) t) : Mcoef K S W i (charInv α)) :
    Mcoef K S W i (charInv α))
  rw [RingEquiv.apply_symm_apply]
  change (inflMap K (Set.Subset.refl S) (trLocS C.κ hw C.τ C.hτ S) •
      conjToInv C W hW (Acoef i) α (kummerIotaBase W i sh hs hs0 α hFull vP.1 t) :
      Mcoef K S W i (charInv α)) = c0 • kummerIotaBase W i sh hs hs0 (charInv α) hFull wP.1
        (locTors C hw _ _ (curveTw C W hW hκh hw) (2 ^ i) t)
  rw [ZInQ.Manuscript.RC.Wiring.StageSupport.inflMap_refl_apply]
  exact iotaBase_conj C W hW hκh sh hs hs0 hw i α hFull ε hε t

end KummerCond

/-! ### The transported Kummer cocycles (generic form) -/

section KummerGen

variable {F F' : Type} [Field F] [CharZero F] [DecidableEq F] [Field F'] [CharZero F']
  [DecidableEq F'] {B : WeierstrassCurve F} [B.IsElliptic] {B' : WeierstrassCurve F'}
  [B'.IsElliptic] {m : ℕ} [NeZero m]
  {k : Type} [CommRing k] {M M' : Type} [AddCommGroup M] [Module k M]
  [DistribMulAction (Field.absoluteGaloisGroup F) M]
  [SMulCommClass (Field.absoluteGaloisGroup F) k M] [TopologicalSpace M] [DiscreteTopology M]
  [ContinuousSMul (Field.absoluteGaloisGroup F) M]
  [AddCommGroup M'] [Module k M'] [DistribMulAction (Field.absoluteGaloisGroup F') M']
  [SMulCommClass (Field.absoluteGaloisGroup F') k M'] [TopologicalSpace M'] [DiscreteTopology M']
  [ContinuousSMul (Field.absoluteGaloisGroup F') M']
  (ι : TorsAlg F B m →+ M) (ι' : TorsAlg F' B' m →+ M')
  (hι' : ∀ (σ : Field.absoluteGaloisGroup F') (t : TorsAlg F' B' m), ι' (σ • t) = σ • ι' t)
  (φ : Field.absoluteGaloisGroup F' →ₜ* Field.absoluteGaloisGroup F) (f : M →ₗ[k] M')
  (hfc : Continuous f) (hf : ∀ (g : Field.absoluteGaloisGroup F') (x : M), f (φ g • x) = g • f x)
  (Ψ : PtAlg F B →+ PtAlg F' B') (hΨ : ∀ g (X : PtAlg F B), Ψ (φ g • X) = g • Ψ X)
  (β : B.toAffine.Point →+ B'.toAffine.Point) (hβ : ∀ P, Ψ (basePt F B P) = basePt F' B' (β P))
  (Ψt : TorsAlg F B m →+ TorsAlg F' B' m) (hΨt : ∀ t, (Ψt t : PtAlg F' B') = Ψ t)
  (c : k) (hc : ∀ t, f (ι t) = c • ι' (Ψt t))

include hι' hΨ hβ hΨt hc in
/-- **A compatible pair transports Kummer cocycles to Kummer cocycles**, up to a coboundary:
for `f ∘ ι = c · ι' ∘ Ψ` with `Ψ` equivariant along `φ` and compatible with the base points,
`f_*(κ_{a,P}) − κ'_{ac, β P} ∈ B¹` (the change of division point). PROVED. -/
theorem kummerCocycleIn_transport (a : k) (P : B.toAffine.Point) :
    (show contCochain k (Field.absoluteGaloisGroup F') M' 1 from
      ((contCochainsMap φ f hfc hf).f 1).hom (kummerCocycleIn ι a P)) -
      kummerCocycleIn ι' (a * c) (β P) ∈ contB1 k (Field.absoluteGaloisGroup F') M' := by
  have hQ : m • Ψ (divPt F B m P) = basePt F' B' (β P) := by
    rw [← map_nsmul, nsmul_divPt, hβ]
  have hT : Ψ (divPt F B m P) - divPt F' B' m (β P) ∈
      AddSubgroup.torsionBy (PtAlg F' B') (m : ℤ) := by
    rw [AddSubgroup.torsionBy.nsmul_iff, nsmul_sub, hQ, nsmul_divPt, sub_self]
  refine (mem_contB1_iff _).2 ⟨constCochain ((a * c) • ι' ⟨_, hT⟩), ?_⟩
  apply Subtype.ext
  funext g
  refine (cfun_contD_constCochain (k := k) (G := Field.absoluteGaloisGroup F') (M := M') _ g).trans ?_
  have hTors : Ψt (kummerFun F B m P (φ (g 0))) - kummerFun F' B' m (β P) (g 0) =
      g 0 • (⟨_, hT⟩ : TorsAlg F' B' m) - ⟨_, hT⟩ := by
    apply Subtype.ext
    simp only [AddSubgroup.coe_sub, hΨt, coe_kummerFun, map_sub, hΨ, coe_smul_torsAlg, smul_sub]
    abel
  change (g 0 • ((a * c) • ι' ⟨_, hT⟩) - (a * c) • ι' ⟨_, hT⟩ : M') =
    (f (a • ι (kummerFun F B m P (φ (g 0)))) - (a * c) • ι' (kummerFun F' B' m (β P) (g 0)) : M')
  rw [map_smul, hc, smul_smul, ← smul_sub, ← map_sub, hTors, map_sub, hι', smul_sub, smul_comm]

end KummerGen

section KummerCond2

open scoped Classical

variable (W : WeierstrassCurve K) [W.IsElliptic] (hW : W.map (C.κ : K →+* K) = W) {h : K}
  (hκh : C.κ h = h) (sh : KS K S) (hs : sh ^ 2 = algebraMap K (KS K S) h) (hs0 : sh ≠ 0)
  (i : ℕ) [NeZero i] (α : GKS K S →* (Acoef i)ˣ) [IsOpenKer α] (hα : ∀ σ, α (C.conj σ) = (α σ)⁻¹)
  (hFull : FullTorsion K S W (2 ^ i)) {vP wP : Places K S} (hw : trPlace C.κ vP.1 = wP.1)

attribute [local instance] acoefTop acoefTop_discrete

local instance mcoefStageK2 (α : GKS K S →* (Acoef i)ˣ) :
    Module (StageRing i) (Mcoef K S W i α) :=
  stageCompModule i α _

local instance mcoefStageCommK2 (α : GKS K S →* (Acoef i)ˣ) :
    SMulCommClass (GKS K S) (StageRing i) (Mcoef K S W i α) :=
  stageComp_smulCommClass i α _

local instance mcoefStageContK2 (α : GKS K S →* (Acoef i)ˣ) :
    ContinuousConstSMul (StageRing i) (MinS (Set.Subset.refl S) W i α) :=
  ⟨fun _ => continuous_of_discreteTopology⟩

local instance charInvOpenK2 : IsOpenKer (charInv α) := isOpenKer_charInv _

variable [(localTwist W h vP.1).IsElliptic] [(localTwist W h wP.1).IsElliptic]
  (hlw : IsLocallyQuadAt (S := S) i (charInv α) (quadChar sh hs hs0) wP.1)

omit [NeZero i] in
include hκh hlw in
/-- **The transported Kummer cocycle of `P`** is `c` times the Kummer cocycle of `ρ(P)`, up to the
coboundary of the change of division point. PROVED. -/
theorem conjLoc_kummer_sub (c : StageRing i)
    (hc : ∀ t : TorsAlg (vP.1.adicCompletion K) (localTwist W h vP.1) (2 ^ i),
      conjLocCoef C W hW i α hw (kummerIotaS (Set.Subset.refl S) W i sh hs hs0 α hFull vP t) =
        c • kummerIotaS (Set.Subset.refl S) W i sh hs hs0 (charInv α) hFull wP
          (locTors C hw _ _ (curveTw C W hW hκh hw) (2 ^ i) t))
    (a : StageRing i) (P : (localTwist W h vP.1).toAffine.Point) :
    (show contCochain (StageRing i) (Gloc K wP.1)
          (ResMod (locMap K S wP.1) (MinS (Set.Subset.refl S) W i (charInv α))) 1 from
      ((conjLoc C W hW i α hα hw).f 1).hom
        (kummerCocycleIn (kummerIotaS (Set.Subset.refl S) W i sh hs hs0 α hFull vP) a P)) -
      kummerCocycleIn (kummerIotaS (Set.Subset.refl S) W i sh hs hs0 (charInv α) hFull wP) (a * c)
        (locBase C hw _ _ (curveTw C W hW hκh hw) P) ∈
      contB1 (StageRing i) (Gloc K wP.1)
        (ResMod (locMap K S wP.1) (MinS (Set.Subset.refl S) W i (charInv α))) := by
  exact kummerCocycleIn_transport
    (kummerIotaS (Set.Subset.refl S) W i sh hs hs0 α hFull vP)
    (kummerIotaS (Set.Subset.refl S) W i sh hs hs0 (charInv α) hFull wP)
    (kummerIotaS_smul (Set.Subset.refl S) W i sh hs hs0 (charInv α) hFull wP hlw)
    ((trGloc C.κ hw).symm : Gloc K wP.1 →ₜ* Gloc K vP.1) (conjLocCoef C W hW i α hw)
    (conjLocCoef_continuous C W hW i α hw) (conjLocCoef_smul C W hW i α hα hw)
    (locPt C hw _ _ (curveTw C W hW hκh hw))
    (fun g X => (locPt_smul C hw _ _ _ _ X).trans
      (congrArg (· • locPt C hw _ _ (curveTw C W hW hκh hw) X)
        (ContinuousMulEquiv.apply_symm_apply (trGloc C.κ hw) g)))
    (locBase C hw _ _ (curveTw C W hW hκh hw)) (locPt_basePt C hw _ _ _)
    (locTors C hw _ _ (curveTw C W hW hκh hw) (2 ^ i)) (coe_locTors C hw _ _ _ (2 ^ i)) c hc a P

omit [NeZero i] in
include hκh hlw in
/-- **`conj_kummer_mem`: the transport maps the Kummer condition at `v` into the Kummer condition at
`w = κ(v)`** in degree one: `f_w(Z_v ⊔ B¹) ⊆ Z_w ⊔ B¹` (as `Q2.trSup_le`). PROVED. -/
theorem conj_kummer_mem :
    kummerZ' (StageRing i) (kummerIotaS (Set.Subset.refl S) W i sh hs hs0 α hFull vP) ⊔
        contB1 (StageRing i) (Gloc K vP.1)
          (ResMod (locMap K S vP.1) (MinS (Set.Subset.refl S) W i α)) ≤
      (kummerZ' (StageRing i) (kummerIotaS (Set.Subset.refl S) W i sh hs hs0 (charInv α) hFull wP) ⊔
        contB1 (StageRing i) (Gloc K wP.1)
          (ResMod (locMap K S wP.1) (MinS (Set.Subset.refl S) W i (charInv α)))).comap
        ((conjLoc C W hW i α hα hw).f 1).hom := by
  obtain ⟨c, hc⟩ := iotaS_conj C W hW hκh sh hs hs0 i α hFull hw
  refine sup_le ?_ ?_
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨a, P⟩, rfl⟩
    have h1 := conjLoc_kummer_sub C W hW hκh sh hs hs0 i α hα hFull hw hlw c hc a P
    have h2 := kummerCocycleIn_mem (kummerIotaS (Set.Subset.refl S) W i sh hs hs0 (charInv α) hFull wP)
      (a * c) (locBase C hw _ _ (curveTw C W hW hκh hw) P)
    have h4 : (show contCochain (StageRing i) (Gloc K wP.1)
          (ResMod (locMap K S wP.1) (MinS (Set.Subset.refl S) W i (charInv α))) 1 from
        ((conjLoc C W hW i α hα hw).f 1).hom
          (kummerCocycleIn (kummerIotaS (Set.Subset.refl S) W i sh hs hs0 α hFull vP) a P)) ∈
        kummerZ' (StageRing i)
            (kummerIotaS (Set.Subset.refl S) W i sh hs hs0 (charInv α) hFull wP) ⊔
          contB1 (StageRing i) (Gloc K wP.1)
            (ResMod (locMap K S wP.1) (MinS (Set.Subset.refl S) W i (charInv α))) :=
      (Submodule.sub_mem_iff_left _ (Submodule.mem_sup_left h2)).1 (Submodule.mem_sup_right h1)
    exact h4
  · rintro _ ⟨c0, rfl⟩
    have hc0 := congrArg (fun f => ModuleCat.Hom.hom f c0) ((conjLoc C W hW i α hα hw).comm 0 1)
    simp only [ModuleCat.hom_comp] at hc0
    have h5 : (show contCochain (StageRing i) (Gloc K wP.1)
          (ResMod (locMap K S wP.1) (MinS (Set.Subset.refl S) W i (charInv α))) 1 from
        ((conjLoc C W hW i α hα hw).f 1).hom
          (contD (StageRing i) (Gloc K vP.1)
            (ResMod (locMap K S vP.1) (MinS (Set.Subset.refl S) W i α)) 0 c0)) ∈
        contB1 (StageRing i) (Gloc K wP.1)
          (ResMod (locMap K S wP.1) (MinS (Set.Subset.refl S) W i (charInv α))) :=
      ⟨((conjLoc C W hW i α hα hw).f 0).hom c0, hc0⟩
    exact Submodule.mem_sup_right h5

variable (hlv : IsLocallyQuadAt (S := S) i α (quadChar sh hs hs0) vP.1)

omit [NeZero i] in
include hκh hlw in
/-- `f_w` preserves the terms of the Kummer conditions (as `Q2.trCondP_mem`). PROVED. -/
theorem conjCondP_mem : ∀ (n : ℕ)
    (x : contCochain (StageRing i) (Gloc K vP.1)
      (ResMod (locMap K S vP.1) (MinS (Set.Subset.refl S) W i α)) n),
    x ∈ condP (kummerZ' (StageRing i) (kummerIotaS (Set.Subset.refl S) W i sh hs hs0 α hFull vP)) n →
      ((conjLoc C W hW i α hα hw).f n).hom x ∈
        condP (kummerZ' (StageRing i)
          (kummerIotaS (Set.Subset.refl S) W i sh hs hs0 (charInv α) hFull wP)) n
  | 0, _, _ => Submodule.mem_top (R := StageRing i)
      (M := contCochain (StageRing i) (Gloc K wP.1)
        (ResMod (locMap K S wP.1) (MinS (Set.Subset.refl S) W i (charInv α))) 0)
  | 1, _, hx => conj_kummer_mem C W hW hκh sh hs hs0 i α hα hFull hw hlw hx
  | n + 2, x, hx => by
      have hx0 : x = 0 := (Submodule.mem_bot _).1 hx
      subst hx0
      exact (Submodule.mem_bot (StageRing i) (M := contCochain (StageRing i) (Gloc K wP.1)
        (ResMod (locMap K S wP.1) (MinS (Set.Subset.refl S) W i (charInv α))) (n + 2))).2
        (map_zero _)

omit [NeZero i] in
/-- **The map of Kummer conditions** `φ_{U,w}` above `2N` (as `Q2.trCondMap`). Kind: definition. -/
def conjCondMap :
    GHom (kummerConditionIn (StageRing i)
        (kummerIotaS (Set.Subset.refl S) W i sh hs hs0 α hFull vP)
        (kummerIotaS_smul (Set.Subset.refl S) W i sh hs hs0 α hFull vP hlv))
      (kummerConditionIn (StageRing i)
        (kummerIotaS (Set.Subset.refl S) W i sh hs hs0 (charInv α) hFull wP)
        (kummerIotaS_smul (Set.Subset.refl S) W i sh hs hs0 (charInv α) hFull wP hlw)) :=
  natHom ((condSubCx _ (kummerZ'_cocycle _ _
      (kummerIotaS_smul (Set.Subset.refl S) W i sh hs hs0 α hFull vP hlv))).map
    (condSubCx _ (kummerZ'_cocycle _ _
      (kummerIotaS_smul (Set.Subset.refl S) W i sh hs hs0 (charInv α) hFull wP hlw)))
    (conjLoc C W hW i α hα hw) (conjCondP_mem C W hW hκh sh hs hs0 i α hα hFull hw hlw))

omit [NeZero i] in
/-- **The inclusions of the Kummer conditions commute with `φ_U` and `φ_L` on the nose.**
PROVED (as `Q2.trCondMap_ι`). -/
theorem conjCondMap_ι (n : ℤ) (x : (kummerConditionIn (StageRing i)
        (kummerIotaS (Set.Subset.refl S) W i sh hs hs0 α hFull vP)
        (kummerIotaS_smul (Set.Subset.refl S) W i sh hs hs0 α hFull vP hlv)).X n) :
    (kummerConditionInι (StageRing i)
        (kummerIotaS (Set.Subset.refl S) W i sh hs hs0 (charInv α) hFull wP)
        (kummerIotaS_smul (Set.Subset.refl S) W i sh hs hs0 (charInv α) hFull wP hlw)).f n n rfl
        ((conjCondMap C W hW hκh sh hs hs0 i α hα hFull hw hlw hlv).f n n rfl x) =
      (natHom (conjLoc C W hW i α hα hw)).f n n rfl
        ((kummerConditionInι (StageRing i)
          (kummerIotaS (Set.Subset.refl S) W i sh hs hs0 α hFull vP)
          (kummerIotaS_smul (Set.Subset.refl S) W i sh hs hs0 α hFull vP hlv)).f n n rfl x) := by
  have h1 := natHom_comp_apply ((condSubCx _ (kummerZ'_cocycle _ _
      (kummerIotaS_smul (Set.Subset.refl S) W i sh hs hs0 α hFull vP hlv))).map
    (condSubCx _ (kummerZ'_cocycle _ _
      (kummerIotaS_smul (Set.Subset.refl S) W i sh hs hs0 (charInv α) hFull wP hlw)))
    (conjLoc C W hW i α hα hw) (conjCondP_mem C W hW hκh sh hs hs0 i α hα hFull hw hlw))
    (condSubCx _ (kummerZ'_cocycle _ _
      (kummerIotaS_smul (Set.Subset.refl S) W i sh hs hs0 (charInv α) hFull wP hlw))).ι n x
  have h2 := natHom_comp_apply (condSubCx _ (kummerZ'_cocycle _ _
      (kummerIotaS_smul (Set.Subset.refl S) W i sh hs hs0 α hFull vP hlv))).ι
    (conjLoc C W hW i α hα hw) n x
  exact h1.symm.trans ((congrArg (fun ψ => (natHom ψ).f n n rfl x)
    (SubCx.map_ι (condSubCx _ (kummerZ'_cocycle _ _
        (kummerIotaS_smul (Set.Subset.refl S) W i sh hs hs0 α hFull vP hlv)))
      (condSubCx _ (kummerZ'_cocycle _ _
        (kummerIotaS_smul (Set.Subset.refl S) W i sh hs hs0 (charInv α) hFull wP hlw)))
      (conjLoc C W hW i α hα hw) (conjCondP_mem C W hW hκh sh hs hs0 i α hα hFull hw hlw))).trans h2)

end KummerCond2

end ZInQ.Contrib.OneProof.Ms7Mx.SPW
