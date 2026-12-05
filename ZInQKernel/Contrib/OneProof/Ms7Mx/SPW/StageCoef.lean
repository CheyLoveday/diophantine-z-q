import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.GaloisTrace
import ZInQKernel.Contrib.CloudB3RC53.SelmerDuality.SelfInjective
import ZInQKernel.Contrib.OneProof.Ms7Mx.SPF.Pair
import ZInQKernel.Contrib.OneProof.RC.Wiring.StageSupportConvention

/-!
# The stage coefficients: Frobenius duality of `A_s` and the Poitou–Tate data (S2, lane a1-T)

Manuscript `diophantine_zq.tex`: the coefficient rings `A_s = (ℤ/2^s)[t]/t^s` (tex 2725), finite
Frobenius rings (tex 3461–3463), and `A_s(1)` (tex 2800); the global trace (tex 3750–3752,
3820–3831, 3980–3981). Counted rows: `PoitouTateH2Tail` (Milne ADT I.4.10(b)) and
`MilneGlobalDimensionTwo` (Milne ADT I.4.10(c)).

* `frobT s hs` (definition): the Frobenius form "coefficient of `t^{s−1}`" (main's `topCoord`);
  `frobAdj_bijective` (PROVED): `a ↦ (b ↦ t(a b))` is a bijection `A_s ≅ Hom(A_s, ℤ/2^s)`;
* `stageCoefPT` (definition): the Poitou–Tate data for `M = A_s(1)` (inflated along `S ⊆ S`, over
  `StageRing s`) and `N = A_s` with trivial action, from `PoitouTateH2Tail`;
* `stageCoefH3` (PROVED): `H³(G_S, A_s(1)) = 0` on cycles, from `MilneGlobalDimensionTwo`;
* `stageConeInput` (definition): the `ConeTraceInput` of the restriction to the places of any
  presentation in bijection with `S`.

Kinds: definitions and PROVED. Instances: `local` only.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW

open NumberField IsDedekindDomain Polynomial
open ZInQ.Manuscript.RC.Wiring (StageRing)
open ZInQ.Manuscript.RC.Limits (stageIdeal stageEquiv)
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.FibreDuality
open ZInQ.Contrib.CloudB3RC53.SelmerDuality (topCoord topCoord_nondegenerate)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.OneProof.Ms7Mx.E6

section Frobenius

variable (s : ℕ)

/-- The power basis `1, t, …, t^{s−1}` of `A_s` over `ℤ/2^s`. -/
def acoefPB : PowerBasis (ZMod (2 ^ s)) (Acoef s) :=
  AdjoinRoot.powerBasis' (monic_X_pow s)

theorem acoefPB_dim (hs : 0 < s) : (acoefPB s).dim = s := by
  have : Fact (1 < 2 ^ s) := ⟨Nat.one_lt_two_pow hs.ne'⟩
  unfold acoefPB
  exact natDegree_X_pow s

theorem acoefPB_dim_pos (hs : 0 < s) : 0 < (acoefPB s).dim := by
  rw [acoefPB_dim s hs]
  exact hs

theorem acoefPB_nil (hs : 0 < s) : (acoefPB s).gen ^ (acoefPB s).dim = 0 := by
  rw [acoefPB_dim s hs]
  unfold acoefPB
  change (AdjoinRoot.root (X ^ s : (ZMod (2 ^ s))[X])) ^ s = 0
  rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]

/-- **The Frobenius form** of `A_s`: the coefficient of `t^{s−1}`. -/
def frobT (hs : 0 < s) : Acoef s →ₗ[ZMod (2 ^ s)] ZMod (2 ^ s) :=
  topCoord (acoefPB s) (acoefPB_dim_pos s hs)

/-- `a ↦ (b ↦ t(a b))`. -/
def frobAdj (hs : 0 < s) : Acoef s →+ (Acoef s →+ ZMod (2 ^ s)) where
  toFun a := (frobT s hs).toAddMonoidHom.comp (AddMonoidHom.mulLeft a)
  map_zero' := by
    ext b
    simp
  map_add' a a' := by
    ext b
    simp [add_mul]

theorem frobAdj_apply (hs : 0 < s) (a b : Acoef s) : frobAdj s hs a b = frobT s hs (a * b) :=
  rfl

/-- **The Frobenius form is perfect**: `A_s ≅ Hom(A_s, ℤ/2^s)`. PROVED (nondegeneracy from main's
`topCoord_nondegenerate`, then counting against the character module). -/
theorem frobAdj_bijective (hs : 0 < s) : Function.Bijective (frobAdj s hs) := by
  have hinj : Function.Injective (frobAdj s hs) := by
    refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    refine topCoord_nondegenerate (acoefPB s) (acoefPB_dim_pos s hs) (acoefPB_nil s hs) a
      fun b => ?_
    have h := DFunLike.congr_fun ha b
    rw [frobAdj_apply s hs] at h
    change ZMod.toRatAddCircle (2 ^ s) (frobT s hs (a * b)) = 0
    rw [h, AddMonoidHom.zero_apply, map_zero]
  have : Finite (Acoef s) := acoef_finite s
  have : Finite (Acoef s →+ ZMod (2 ^ s)) :=
    Finite.of_injective _ DFunLike.coe_injective
  have hc : Nat.card (CharacterModule (Acoef s)) = Nat.card (Acoef s) :=
    TauCeti.natCard_characterModule _
  have : Finite (CharacterModule (Acoef s)) :=
    Nat.finite_of_card_ne_zero (by rw [hc]; exact Nat.card_pos.ne')
  refine hinj.bijective_of_nat_card_le ?_
  calc Nat.card (Acoef s →+ ZMod (2 ^ s)) ≤ Nat.card (CharacterModule (Acoef s)) :=
        Nat.card_le_card_of_injective (fun ψ => (ZMod.toRatAddCircle (2 ^ s)).comp ψ)
          (fun ψ ψ' h => by
            ext b
            exact ZMod.toRatAddCircle_injective _ (DFunLike.congr_fun h b))
    _ = Nat.card (Acoef s) := hc

theorem natCard_acoef (hs : 0 < s) : Nat.card (Acoef s) = 2 ^ (s * s) := by
  rw [Nat.card_congr (acoefPB s).basis.equivFun.toEquiv, Nat.card_fun, Nat.card_zmod,
    Nat.card_eq_fintype_card, Fintype.card_fin, acoefPB_dim s hs, ← pow_mul]

end Frobenius

section Coef

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  (s : ℕ) (hμ : HasRootsOfUnity K S (2 ^ s))

/-- **`A_s(1)` over `G_{K,S}`**, inflated along `S ⊆ S` (SPF's `tateD` at `S = S₀(s)`). -/
abbrev stM : Type := InflMod (Set.Subset.refl S) (Tate1 (S := S) (Acoef s) hμ)

/-- The stage ring acts through `stageEquiv` (as SPF's `tateDModule`). -/
abbrev stMModule : Module (StageRing s) (stM s hμ) :=
  Module.compHom _ (stageEquiv s).toRingHom

attribute [local instance] stMModule

/-- The Galois action commutes with the stage ring. PROVED. -/
theorem stM_smulComm : SMulCommClass (GKS K S) (StageRing s) (stM s hμ) :=
  ⟨fun g c m => smul_comm g (stageEquiv s c) m⟩

attribute [local instance] stM_smulComm

/-- The stage ring acts continuously (discrete module). PROVED. -/
theorem stM_contConstSMul : ContinuousConstSMul (StageRing s) (stM s hμ) :=
  ⟨fun _ => continuous_of_discreteTopology⟩

attribute [local instance] stM_contConstSMul

variable (K S) in
/-- **`N = A_s` with trivial action** (the dual of `A_s(1)` under the Frobenius pairing into
`μ_{2^s}`). -/
abbrev stN : Type := CharMod (Acoef s) (1 : GKS K S →* (Acoef s)ˣ)

variable (K S) in
omit [NumberField K] in
theorem stN_openKer : IsOpenKer (1 : GKS K S →* (Acoef s)ˣ) := isOpenKer_one

attribute [local instance] stN_openKer

variable (K S) in
abbrev stNModule : Module (StageRing s) (stN K S s) :=
  Module.compHom _ (stageEquiv s).toRingHom

attribute [local instance] stNModule

variable (K S) in
omit [NumberField K] in
theorem stN_smulComm : SMulCommClass (GKS K S) (StageRing s) (stN K S s) :=
  ⟨fun g c m => smul_comm g (stageEquiv s c) m⟩

attribute [local instance] stN_smulComm

variable (K S) in
omit [NumberField K] in
theorem stN_triv (g : GKS K S) (m : stN K S s) : g • m = m := by
  change (((1 : GKS K S →* (Acoef s)ˣ) g : (Acoef s)ˣ) : Acoef s) * (show Acoef s from m) = m
  rw [MonoidHom.one_apply, Units.val_one, one_mul]

/-- **The Frobenius pairing** `A_s(1) × A_s → μ_{2^s}`, `(m, b) ↦ t(m b)`. -/
def stBeta (hs : 0 < s) : stM s hμ →+ stN K S s →+ CharMod (ZMod (2 ^ s)) (cycS hμ) where
  toFun m :=
    { toFun := fun b => (show ZMod (2 ^ s) from
        frobT s hs ((show Acoef s from m) * (show Acoef s from b)))
      map_zero' := by
        change frobT s hs ((show Acoef s from m) * 0) = 0
        rw [mul_zero, map_zero]
      map_add' := fun b b' => by
        change frobT s hs ((show Acoef s from m) * ((show Acoef s from b) + (show Acoef s from b'))) =
          frobT s hs ((show Acoef s from m) * (show Acoef s from b)) +
            frobT s hs ((show Acoef s from m) * (show Acoef s from b'))
        rw [mul_add, map_add] }
  map_zero' := by
    ext b
    change frobT s hs (0 * (show Acoef s from b)) = 0
    rw [zero_mul, map_zero]
  map_add' m m' := by
    ext b
    change frobT s hs (((show Acoef s from m) + (show Acoef s from m')) * (show Acoef s from b)) =
      frobT s hs ((show Acoef s from m) * (show Acoef s from b)) +
        frobT s hs ((show Acoef s from m') * (show Acoef s from b))
    rw [add_mul, map_add]

theorem stBeta_apply (hs : 0 < s) (m : stM s hμ) (b : stN K S s) :
    (show ZMod (2 ^ s) from stBeta s hμ hs m b) =
      frobT s hs ((show Acoef s from m) * (show Acoef s from b)) :=
  rfl

/-- The Frobenius pairing is Galois-equivariant into `μ_{2^s}`. PROVED. -/
theorem stBeta_smul (hs : 0 < s) (g : GKS K S) (m : stM s hμ) (b : stN K S s) :
    stBeta s hμ hs (g • m) (g • b) = g • stBeta s hμ hs m b := by
  rw [stN_triv]
  change frobT s hs ((((cycA (Acoef s) hμ (inflMap K (Set.Subset.refl S) g)) : (Acoef s)ˣ) :
      Acoef s) * (show Acoef s from m) * (show Acoef s from b)) =
    ((cycS hμ g : (ZMod (2 ^ s))ˣ) : ZMod (2 ^ s)) *
      frobT s hs ((show Acoef s from m) * (show Acoef s from b))
  rw [ZInQ.Manuscript.RC.Wiring.StageSupport.inflMap_refl_apply, mul_assoc]
  change frobT s hs (algebraMap (ZMod (2 ^ s)) (Acoef s) ((cycS hμ g : (ZMod (2 ^ s))ˣ) :
      ZMod (2 ^ s)) * _) = _
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

/-- The Frobenius pairing is balanced over the stage ring. PROVED. -/
theorem stBeta_balanced (hs : 0 < s) (r : StageRing s) (m : stM s hμ) (b : stN K S s) :
    stBeta s hμ hs (r • m) b = stBeta s hμ hs m (r • b) := by
  change frobT s hs ((stageEquiv s r) * (show Acoef s from m) * (show Acoef s from b)) =
    frobT s hs ((show Acoef s from m) * ((stageEquiv s r) * (show Acoef s from b)))
  rw [mul_assoc, mul_left_comm]

variable (K S) in
/-- `H⁰(G_S, A_s) ≅ A_s` (trivial action). -/
abbrev stH0 : ↑((natCx (contCochains (StageRing s) (GKS K S) (stN K S s))).toCC.homology 0) ≃ₗ[StageRing s]
    stN K S s :=
  h0Equiv (stN_triv K S s)

/-- **`Ψ : A_s ≅ Hom(H⁰(G_S, A_s), ℤ/2^s)`**, `a ↦ (y ↦ t(a · y))`, through `stageEquiv`. -/
def stPsi (hs : 0 < s) :
    StageRing s →+ (contH (StageRing s) (GKS K S) (stN K S s) 0 →+ ZMod (2 ^ s)) where
  toFun a := (frobAdj s hs (stageEquiv s a)).comp (stH0 K S s).toLinearMap.toAddMonoidHom
  map_zero' := by
    ext y
    simp only [map_zero]
    rfl
  map_add' a a' := by
    ext y
    simp only [map_add]
    rfl

omit [NumberField K] in
theorem stPsi_apply (hs : 0 < s) (a : StageRing s) (y : contH (StageRing s) (GKS K S) (stN K S s) 0) :
    stPsi s hs a y = frobAdj s hs (stageEquiv s a) (stH0 K S s y) :=
  rfl

omit [NumberField K] in
theorem stPsi_bijective (hs : 0 < s) : Function.Bijective (stPsi (K := K) (S := S) s hs) := by
  refine ⟨fun a a' h => ?_, fun φ => ?_⟩
  · apply (stageEquiv s).injective
    apply (frobAdj_bijective s hs).1
    ext b
    have := DFunLike.congr_fun h ((stH0 K S s).symm b)
    rw [stPsi_apply, stPsi_apply] at this
    have hb' : (stH0 K S s) ((stH0 K S s).symm b) = b := LinearEquiv.apply_symm_apply _ b
    exact (congrArg (frobAdj s hs (stageEquiv s a)) hb'.symm).trans
      (this.trans (congrArg (frobAdj s hs (stageEquiv s a')) hb'))
  · obtain ⟨b, hb⟩ := (frobAdj_bijective s hs).2
      (φ.comp (stH0 K S s).symm.toLinearMap.toAddMonoidHom)
    refine ⟨(stageEquiv s).symm b, ?_⟩
    ext y
    rw [stPsi_apply, RingEquiv.apply_symm_apply, hb]
    exact congrArg φ ((stH0 K S s).symm_apply_apply y)

omit [NumberField K] in
theorem stPsi_smul (hs : 0 < s) (r a : StageRing s)
    (y : contH (StageRing s) (GKS K S) (stN K S s) 0) :
    stPsi s hs (r * a) y = stPsi s hs a (r • y) := by
  rw [stPsi_apply, stPsi_apply, map_mul (stageEquiv s), LinearEquiv.map_smul]
  change frobT s hs (stageEquiv s r * stageEquiv s a * (show Acoef s from stH0 K S s y)) =
    frobT s hs (stageEquiv s a * (stageEquiv s r * (show Acoef s from stH0 K S s y)))
  rw [mul_assoc, mul_left_comm]

/-- The bijectivity hypotheses of the Poitou–Tate row for the Frobenius pairing. PROVED. -/
theorem stBeta_bij_left (hs : 0 < s) :
    Function.Bijective (fun m : stM s hμ =>
      (CharMod.equiv (ZMod (2 ^ s)) (cycS hμ)).toAddEquiv.toAddMonoidHom.comp
        (stBeta s hμ hs m)) :=
  frobAdj_bijective s hs

theorem stBeta_bij_right (hs : 0 < s) :
    Function.Bijective (fun b : stN K S s =>
      (CharMod.equiv (ZMod (2 ^ s)) (cycS hμ)).toAddEquiv.toAddMonoidHom.comp
        ((stBeta s hμ hs).flip b)) := by
  have e : (fun b : stN K S s =>
      (CharMod.equiv (ZMod (2 ^ s)) (cycS hμ)).toAddEquiv.toAddMonoidHom.comp
        ((stBeta s hμ hs).flip b)) = fun b => frobAdj s hs b := by
    funext b
    ext m
    exact congrArg (frobT s hs) (mul_comm _ _)
  rw [e]
  exact frobAdj_bijective s hs

variable [HasTwoPowerRoots K S]

variable (K S) in
/-- **The Poitou–Tate data for the stage coefficients** (definition): `PoitouTateH2Tail` at
`n = s`, `R = StageRing s`, `M = A_s(1)`, `N = A_s` (trivial action), `T = μ_{2^s}`, with the
Frobenius pairing, and `Ψ = stPsi`. -/
def stageCoefPT (hPT : PoitouTateH2Tail) (hK : IsTotallyComplex K) (hS : S.Finite)
    (h2 : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S) (hs : 0 < s) :
    PTLam K S (fun v : Places K S => v.1) (StageRing s) (stM s hμ) (stN K S s) s :=
  have H := hPT K hK S hS h2 s (StageRing s) (stM s hμ) (stN K S s)
    (CharMod (ZMod (2 ^ s)) (cycS hμ)) (acoef_finite s) (acoef_finite s)
    (CharMod.equiv (ZMod (2 ^ s)) (cycS hμ)).toAddEquiv
    (fun g a => by
      rw [toZModPow_cyc2 s hμ g]
      rfl)
    (stBeta s hμ hs) (stBeta_smul s hμ hs) (stBeta_balanced s hμ hs)
    (stBeta_bij_left s hμ hs) (stBeta_bij_right s hμ hs)
  { lam := H.choose
    hsmul := H.choose_spec.2.1
    hexact := H.choose_spec.2.2.1
    hsurj := H.choose_spec.2.2.2
    Ψ := stPsi s hs
    hΨ := stPsi_bijective s hs
    hΨsmul := stPsi_smul s hs }

omit [HasTwoPowerRoots K S] in
/-- **`H³(G_S, A_s(1)) = 0` on cycles**, from `MilneGlobalDimensionTwo`. PROVED. -/
theorem stageCoefH3 (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (hK : IsTotallyComplex K) (hS : S.Finite)
    (h2 : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S) (hs : 0 < s)
    (a : (globalCx (StageRing s) (GKS K S) (stM s hμ)).X 3)
    (ha : (globalCx (StageRing s) (GKS K S) (stM s hμ)).d 3 4 rfl a = 0) :
    ∃ b : (globalCx (StageRing s) (GKS K S) (stM s hμ)).X 2,
      (globalCx (StageRing s) (GKS K S) (stM s hμ)).d 2 3 rfl b = a := by
  have hcard : ∀ v : HeightOneSpectrum (𝓞 K),
      ((Nat.card (stM s hμ) : ℕ) : 𝓞 K) ∈ v.asIdeal → v ∈ S := by
    intro v hv
    have e : Nat.card (stM s hμ) = 2 ^ (s * s) := natCard_acoef s hs
    rw [e, Nat.cast_pow, Nat.cast_ofNat] at hv
    exact h2 v (v.isPrime.mem_of_pow_mem _ hv)
  exact exists_coboundary_of_int
    (hGD K hK S hS (stM s hμ) (acoef_finite s) hcard 3 (by norm_num)) a ha

variable (K S) in
/-- **The cone trace input for the stage coefficients** (definition), for the places of any
presentation in bijection with the places of `S` (`presPrime` for `presGv` / `presLoc`). -/
def stageConeInput (hPT : PoitouTateH2Tail)
    (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (hK : IsTotallyComplex K) (hS : S.Finite)
    (h2 : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S) (hs : 0 < s)
    {ι : Type} (pr : ι → HeightOneSpectrum (𝓞 K)) (hmem : ∀ w, pr w ∈ S)
    (hb : Function.Bijective (fun w => (⟨pr w, hmem w⟩ : Places K S))) :
    ConeTraceInput (resSS K S pr (StageRing s) (stM s hμ)) :=
  haveI : Finite (Places K S) := hS.to_subtype
  haveI : Finite ι := Finite.of_injective _ hb.1
  ((stageCoefPT K S s hμ hPT hK hS h2 hs).reindex hmem hb).coneTraceInput
    (stageCoefH3 s hμ hGD hK hS h2 hs)

end Coef

end ZInQ.Contrib.OneProof.Ms7Mx.SPW
