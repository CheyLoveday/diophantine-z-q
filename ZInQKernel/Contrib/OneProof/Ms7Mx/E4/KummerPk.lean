import ZInQKernel.Contrib.OneProof.Ms7Mx.E4.Coef
import ZInQKernel.Contrib.OneProof.RC.KummerMaps.Iota
import ZInQKernel.Contrib.RC53Assist.CentralKummer.RationalKummer

/-!
# Kummer conditions modulo `2^s` above `2N` (piece (d) of Lemma 8.8)

Manuscript `diophantine_zq.tex`, Lemma 8.8 (tex 3895–3986: "At the fixed old places the Kummer
maps and their duality homotopies are retained unchanged", tex 3937–3938; the comparison
`i : K₀ → R₀` from the ordinary rational Kummer complex, tex 3954–3962), with Lemma
`ex:arith-local-kummer` (tex 3413–3438: at `v ∣ 2N` the moving character is trivial, and the
scalar `A_i` condition is the derived coefficient extension of the Kummer condition of the actual
twist `B = E^{(h)}`, whose reduction modulo `2^a` has `B(F)/2^a B(F)` in degree one).

* `kpk_compTors_tauS`, `kpk_tauS_symm`: the identification `E(K_S)[N] ≃ E(K_{S₀})[N]` through
  `E(K̄)[N]` commutes with the comparisons into `E(K̄_v)[N]` along the fixed embedding
  `K̄ → K̄_v`; `kpk_stageTors_symm`: `stageTors ∘ j_S⁻¹ = j_{S₀ s}⁻¹` on `E(K̄_v)[2^s]` (PROVED).
* `kpk_twistPt_smul`, `kpk_twistPt_symm_smul`, `kpk_exists_twist_basePt`, `kpk_nsmul_twist_symm`,
  `kpk_twistTors_kummerFunOf`: when the quadratic character of the twist is trivial on `G_F`, the
  twist identification `B(F̄) ≃ E(F̄)` is `G_F`-equivariant, its inverse carries `E(F)` into
  `B(F)` and division points to division points, and it carries Kummer functions of division
  points to Kummer functions (PROVED).
* `kpkDiff`, `kpk_kummerFunOf_eq`: the Kummer function of any division point is that of the
  chosen one plus a coboundary (PROVED).
* `kpk_twistSign`, `kpk_isLocallyQuadAt`: at `h_x = 1` the local quadratic character is trivial,
  and above `2N` the character of `M_s` is `χ_h` on the decomposition group (PROVED).
* **`stageCoef_kummer_mem`**: at `h_x = 1` and `v ∈ S₀ s` above `2N`, the coefficient map
  `T₂E → M_s` carries the `2`-adic Kummer cocycle of every `Q ∈ E(K_v)` into the actual Kummer
  condition `kummerZ' ⊔ B¹` of `M_s` at `v` (PROVED; the instance that the local twist is
  elliptic is a binder).

Kinds: definitions and PROVED. No inputs.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E4

open NumberField IsDedekindDomain WeierstrassCurve
open scoped TensorProduct
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.KummerMaps
open ZInQ.Manuscript.RC.LambdaCoef
open ZInQ.Manuscript.RC.TwistDictionary (twistK)
open ZInQ.Manuscript.RC53Assist.CentralKummer (tateKummerCocycle tateKummerFunOf IsDivTower
  divTower isDivTower_divTower)

/-! ### The comparisons into `E(K̄_v)[N]` -/

section Embedding

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}

/-- **The point map `E(K_S) → E(K̄_v)` factors through `E(K̄)`** along the fixed embedding
`K̄ → K̄_v`. PROVED. -/
theorem kpk_compPt_eq (W : WeierstrassCurve K) (v : HeightOneSpectrum (𝓞 K))
    (P : (W.baseChange (KS K S)).toAffine.Point) :
    compPt W v P = Affine.Point.map (W' := W) (decompEmb K v) (gPt W P) :=
  (Affine.Point.map_map (inclS K S) (decompEmb K v) P).symm

variable {S₀ : Set (HeightOneSpectrum (𝓞 K))} (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ)
  [NeZero N] (hW : FullTorsion K S W N) (hW₀ : FullTorsion K S₀ W N)

/-- **`tauS` commutes with the comparisons into `E(K̄_v)[N]`**: both are point maps along the
fixed embedding `K̄ → K̄_v`. PROVED. -/
theorem kpk_compTors_tauS (v : HeightOneSpectrum (𝓞 K)) (z : TorsS K S W N) :
    compTors W N v (tauS W N hW hW₀ z) = compTors W N v z := by
  have e : gTors W N (tauS W N hW hW₀ z) = gTors W N z :=
    AddEquiv.apply_symm_apply (gTorsEquiv W N hW₀) (gTorsEquiv W N hW z)
  apply Subtype.ext
  rw [coe_compTors, coe_compTors, kpk_compPt_eq, kpk_compPt_eq, ← coe_gTors, ← coe_gTors, e]

/-- **`tauS ∘ j_S⁻¹ = j_{S₀}⁻¹`** for the comparisons `j` into `E(K̄_v)[N]`. PROVED. -/
theorem kpk_tauS_symm (v : HeightOneSpectrum (𝓞 K))
    (t : TorsAlg (v.adicCompletion K) (W.baseChange (v.adicCompletion K)) N) :
    tauS W N hW hW₀ ((compTorsEquiv W N hW v).symm t) = (compTorsEquiv W N hW₀ v).symm t := by
  apply (compTorsEquiv W N hW₀ v).injective
  rw [AddEquiv.apply_symm_apply, compTorsEquiv_apply, kpk_compTors_tauS,
    ← compTorsEquiv_apply W N hW, AddEquiv.apply_symm_apply]

end Embedding

/-! ### The twist identification with trivial quadratic character -/

section Twist

variable {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F) (h : F)
  {q : AlgebraicClosure F} (hq : q ≠ 0) (hqh : q ^ 2 = algebraMap F (AlgebraicClosure F) h)
  (hsign : ∀ σ : Field.absoluteGaloisGroup F, twistSign q σ = 1)

include hsign in
/-- **With trivial quadratic character the twist identification is `G_F`-equivariant.**
PROVED. -/
theorem kpk_twistPt_smul (σ : Field.absoluteGaloisGroup F) (P : PtAlg F (twistK W h)) :
    twistPt W h two_ne_zero hq hqh (σ • P) = σ • twistPt W h two_ne_zero hq hqh P := by
  rw [twistPt_smul, hsign σ, Units.val_one, one_smul]

include hsign in
/-- The inverse of the twist identification is then `G_F`-equivariant. PROVED. -/
theorem kpk_twistPt_symm_smul (σ : Field.absoluteGaloisGroup F) (X : PtAlg F W) :
    (twistPt W h two_ne_zero hq hqh).symm (σ • X) =
      σ • (twistPt W h two_ne_zero hq hqh).symm X := by
  apply (twistPt W h two_ne_zero hq hqh).injective
  rw [AddEquiv.apply_symm_apply, kpk_twistPt_smul W h hq hqh hsign, AddEquiv.apply_symm_apply]

variable [DecidableEq F]

include hsign in
/-- **The twist identification carries `E(F)` into `B(F)`**: the inverse image of a point of
`E(F)` is fixed by `G_F`, hence comes from `B(F)` (Galois descent). PROVED. -/
theorem kpk_exists_twist_basePt (Q : W.toAffine.Point) :
    ∃ Q' : (twistK W h).toAffine.Point,
      basePt F (twistK W h) Q' = (twistPt W h two_ne_zero hq hqh).symm (basePt F W Q) :=
  exists_basePt_of_fixed fun σ => by
    rw [← kpk_twistPt_symm_smul W h hq hqh hsign, smul_basePt]

/-- A division point of `Q ∈ E(F)` is carried to a division point of the corresponding point of
`B(F)`. PROVED. -/
theorem kpk_nsmul_twist_symm {m : ℕ} {Q : W.toAffine.Point} {R : PtAlg F W}
    (hR : m • R = basePt F W Q) {Q' : (twistK W h).toAffine.Point}
    (hQ' : basePt F (twistK W h) Q' = (twistPt W h two_ne_zero hq hqh).symm (basePt F W Q)) :
    m • (twistPt W h two_ne_zero hq hqh).symm R = basePt F (twistK W h) Q' := by
  rw [← map_nsmul, hR, hQ']

variable {m : ℕ}

include hsign in
/-- **The twist identification carries Kummer functions to Kummer functions**:
`φ_q(σ R' − R') = σ R − R` for `R' = φ_q⁻¹ R`. PROVED. -/
theorem kpk_twistTors_kummerFunOf {Q : W.toAffine.Point} {R : PtAlg F W}
    (hR : m • R = basePt F W Q) {Q' : (twistK W h).toAffine.Point}
    (hQ' : basePt F (twistK W h) Q' = (twistPt W h two_ne_zero hq hqh).symm (basePt F W Q))
    (σ : Field.absoluteGaloisGroup F) :
    twistTors W h two_ne_zero hq hqh m
        (kummerFunOf F (twistK W h) m (kpk_nsmul_twist_symm W h hq hqh hR hQ') σ) =
      kummerFunOf F W m hR σ := by
  apply Subtype.ext
  rw [coe_twistTors]
  change twistPt W h two_ne_zero hq hqh
      (σ • (twistPt W h two_ne_zero hq hqh).symm R - (twistPt W h two_ne_zero hq hqh).symm R) =
    σ • R - R
  rw [map_sub, kpk_twistPt_smul W h hq hqh hsign, AddEquiv.apply_symm_apply]

end Twist

/-! ### Kummer functions of arbitrary division points -/

section KummerDiff

variable {F : Type} [Field F] [CharZero F] [DecidableEq F] {B : WeierstrassCurve F}
  [B.IsElliptic] {m : ℕ} [NeZero m]

/-- The difference `R − Q_P ∈ B(F̄)[m]` of a division point `R` of `P ∈ B(F)` and the chosen
one. Definition. -/
def kpkDiff {P : B.toAffine.Point} {R : PtAlg F B} (hR : m • R = basePt F B P) : TorsAlg F B m :=
  ⟨R - divPt F B m P, by
    rw [AddSubgroup.torsionBy.nsmul_iff, nsmul_sub, hR, nsmul_divPt, sub_self]⟩

/-- **The Kummer function of any division point is the chosen one plus a coboundary**:
`σ R − R = (σ Q_P − Q_P) + (σ D − D)` with `D = R − Q_P`. PROVED. -/
theorem kpk_kummerFunOf_eq {P : B.toAffine.Point} {R : PtAlg F B} (hR : m • R = basePt F B P)
    (σ : Field.absoluteGaloisGroup F) :
    kummerFunOf F B m hR σ = kummerFun F B m P σ + (σ • kpkDiff hR - kpkDiff hR) := by
  apply Subtype.ext
  change σ • R - R = (σ • divPt F B m P - divPt F B m P) +
    (σ • (R - divPt F B m P) - (R - divPt F B m P))
  rw [smul_sub]
  abel

end KummerDiff

/-! ### The stage `s` above `2N` -/

section Stage

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ) {S : Set (HeightOneSpectrum (𝓞 C.K))}
  (hFull : ∀ n : ℕ, FullTorsion C.K S ((Ecurve ℓ).baseChange C.K) (2 ^ n)) (s : ℕ)

/-- **`stageTors ∘ j_S⁻¹ = j_{S₀ s}⁻¹`** on `E(K̄_v)[2^s]`, for the comparisons `j` along the
fixed embedding. PROVED. -/
theorem kpk_stageTors_symm (v : HeightOneSpectrum (𝓞 C.K))
    (t : TorsAlg (v.adicCompletion C.K)
      (((Ecurve ℓ).baseChange C.K).baseChange (v.adicCompletion C.K)) (2 ^ s)) :
    stageTors P hFull s ((compTorsEquiv ((Ecurve ℓ).baseChange C.K) (2 ^ s) (hFull s) v).symm t) =
      (compTorsEquiv ((Ecurve ℓ).baseChange C.K) (2 ^ s) ((P.full s).full s) v).symm t :=
  kpk_tauS_symm ((Ecurve ℓ).baseChange C.K) (2 ^ s) (hFull s) ((P.full s).full s) v t

omit [(Ecurve ℓ).IsElliptic] in
/-- **At `h_x = 1` the quadratic character of the local twist is trivial** (`j(√h_x) = ±1`).
PROVED. -/
theorem kpk_twistSign (hh : Fam.h x = 1) (v : HeightOneSpectrum (𝓞 C.K)) (σ : Gloc C.K v) :
    twistSign (localSqrt (P.sh s) v) σ = 1 := by
  rw [twistSign_localSqrt (P.sh s) (P.hs s) (P.hs0 s) v σ, quadChar_eq_one_of_h P s hh]

omit [(Ecurve ℓ).IsElliptic] in
/-- **Above `2N` the character of `M_s` is `χ_h` on the decomposition group** (the moving part is
trivial there). PROVED. -/
theorem kpk_isLocallyQuadAt {v : HeightOneSpectrum (𝓞 C.K)} (hv : v ∈ P.Pk) :
    IsLocallyQuadAt (S := P.S₀ s) s (P.alphaF s s) (quadChar (P.sh s) (P.hs s) (P.hs0 s)) v := by
  intro σ
  change charMul ((intUnitsTo (Acoef s)).comp (quadChar (P.sh s) (P.hs s) (P.hs0 s)))
    ((P.ψf s s).comp (P.ξ s)) (locMap C.K (P.S₀ s) v σ) = _
  rw [charMul_apply, MonoidHom.comp_apply, MonoidHom.comp_apply, P.hΨ s s v hv σ, mul_one]

end Stage

/-! ### The Kummer condition -/

section Main

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)

/-- **Kummer conditions modulo `2^s` above `2N`** (tex 3413–3438, 3937–3938, 3954–3962): at
`h_x = 1`, for `v ∈ S₀ s` above `2N` and `Q ∈ E(K_v)`, the coefficient map `c : T₂E → M_s`
carries the `2`-adic Kummer cocycle `κ_Q` into the actual Kummer condition `kummerZ' ⊔ B¹` of
`M_s` at `v`: `c ∘ κ_Q = ι_v ∘ κ_{Q'} + d⁰(ι_v D)`, for the point `Q'` of the local twist
corresponding to `Q` and the difference `D` of two division points. The instance that the local
twist is elliptic is a binder. PROVED. -/
theorem stageCoef_kummer_mem {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)}
    {D : RCData ℓ} {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
    (P : StagedPresentation C D Fam x Ψ) {S : Set (HeightOneSpectrum (𝓞 C.K))}
    (hFull : ∀ n : ℕ, FullTorsion C.K S ((Ecurve ℓ).baseChange C.K) (2 ^ n)) (s : ℕ)
    (hh : Fam.h x = 1) {v : HeightOneSpectrum (𝓞 C.K)}
    (hvPk : v ∈ P.Pk) (hv0 : v ∈ P.S₀ s) [DecidableEq (v.adicCompletion C.K)]
    [(localTwist ((Ecurve ℓ).baseChange C.K) ((Fam.h x : ℤ) : C.K) v).IsElliptic]
    (Q : (((Ecurve ℓ).baseChange C.K).baseChange (v.adicCompletion C.K)).toAffine.Point) :
    coefCochain (algebraMap ℤ_[2] (StageRing s)) (ContinuousMonoidHom.id (Gloc C.K v))
        (stageCoefLoc P hFull s v) (continuous_stageCoefLoc P hFull s v) 1
        (tateKummerCocycle ((Ecurve ℓ).baseChange C.K) hFull v Q) ∈
      kummerZ' (StageRing s) (kummerIotaS (P.hS s) ((Ecurve ℓ).baseChange C.K) s (P.sh s) (P.hs s)
          (P.hs0 s) (P.alphaF s s) ((P.full s).full s) ⟨v, P.hS s hv0⟩) ⊔
        contB1 (StageRing s) (Gloc C.K v) (ResMod (locMap C.K (P.S s) v) (famM P s s)) := by
  have hsign := kpk_twistSign P s hh v
  have hex := kpk_exists_twist_basePt _ _ (localSqrt_ne_zero (P.sh s) (P.hs0 s) v)
    (localSqrt_sq (P.sh s) (P.hs s) v) hsign Q
  have hR := (isDivTower_divTower _ _ Q).two_pow_smul s
  have hR' := kpk_nsmul_twist_symm _ _ _ _ hR hex.choose_spec
  let ι := kummerIotaS (P.hS s) ((Ecurve ℓ).baseChange C.K) s (P.sh s) (P.hs s) (P.hs0 s)
    (P.alphaF s s) ((P.full s).full s) ⟨v, P.hS s hv0⟩
  have hι : ∀ (σ : Gloc C.K v) (t : TorsAlg (v.adicCompletion C.K)
      (localTwist ((Ecurve ℓ).baseChange C.K) ((Fam.h x : ℤ) : C.K) v) (2 ^ s)),
      ι (σ • t) = σ • ι t :=
    kummerIotaS_smul (P.hS s) ((Ecurve ℓ).baseChange C.K) s (P.sh s) (P.hs s) (P.hs0 s)
      (P.alphaF s s) ((P.full s).full s) ⟨v, P.hS s hv0⟩ (kpk_isLocallyQuadAt P s hvPk)
  refine Submodule.mem_sup.2 ⟨_, kummerCocycleIn_mem ι 1 hex.choose, _,
    (mem_contB1_iff _).2 ⟨constCochain (ι (kpkDiff hR')), rfl⟩, ?_⟩
  apply Subtype.ext
  funext g
  refine Eq.trans (b := ι (kummerFunOf _ _ (2 ^ s) hR' (g 0))) ?_ ?_
  · refine Eq.trans (b := cfun (kummerCocycleIn ι 1 hex.choose) g +
      cfun (contD (StageRing s) (Gloc C.K v) _ 0 (constCochain (ι (kpkDiff hR')))) g) rfl ?_
    rw [cfun_contD_constCochain, cfun_kummerCocycleIn, one_smul, ← hι, ← map_sub ι,
      ← map_add ι, ← kpk_kummerFunOf_eq]
  · change ι (kummerFunOf _ _ (2 ^ s) hR' (g 0)) = famMk P s ((1 : Acoef s) ⊗ₜ[ℤ]
      stageTors P hFull s ((compTorsEquiv ((Ecurve ℓ).baseChange C.K) (2 ^ s) (hFull s) v).symm
        (kummerFunOf _ _ (2 ^ s) hR (g 0))))
    rw [kpk_stageTors_symm, ← kpk_twistTors_kummerFunOf _ _ _ _ hsign hR hex.choose_spec]
    rfl

end Main

end ZInQ.Contrib.OneProof.Ms7Mx.E4
