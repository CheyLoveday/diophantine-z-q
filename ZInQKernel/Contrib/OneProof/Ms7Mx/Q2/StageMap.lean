import ZInQKernel.Contrib.OneProof.Ms7Mx.Q2.InflLift
import ZInQKernel.Contrib.OneProof.Ms7Mx.Q2.KummerRow

/-!
# Q2′, part 12: the stage maps `ιₛ` (piece D)

Lemma 8.8 (M: tex 3470–3499, 5315–5324). The stage comparison
`ιₛ : Rz s ⊗_{ℤ₂} C_K → Rz s ⊗_{A_s} C_∅` is inflation from `G_{K,S}` to `G_{K,S₀(s)}`, the twist
dictionary on coefficients, the unchanged (Kummer) conditions above `2N`, the change Kummer → full
at the other old places and the full conditions at the new places. Read in the fibre `t = 0`
(`residualSelmerHom`), it is the tree's support comparison `supportMap` of a `SupportChangeData`.

* `inflMap_refl_eq` (PROVED): inflation along `S₀ ⊆ S₀` is the identity.
* `thetaG` (definition), `thetaG_smul`, `thetaG_smulA`, `thetaG_continuous` (PROVED): the global
  coefficient map `T → Rz s ⊗_{A_s} M_s`, `x ↦ 1 ⊗ (1 ⊗ j_E⁻¹ φ_q j_W x_s)`, `G_{K,S₀}`-equivariant
  through inflation once the constant coefficient of `α` is `χ_h`, and `ℤ₂`-semilinear.
* `globG` (definition): the global component `Rz s ⊗ C^•(G_{K,S}, T) → C^•(G_{K,S₀}, Rz s ⊗ M_s)`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.Q2

open NumberField IsDedekindDomain TensorProduct
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx GHom)
open ZInQ.Manuscript.RC.SelmerComplex (GKS Gloc locMap inflMap Places locMap_compat ResMod natCx
  contCochains)
open ZInQ.Manuscript.RC.CoefModules (KS TorsS CoefMod quadChar intUnitsTo FullTorsion Mcoef MinS
  galS)
open ZInQ.Manuscript.RC.TwistDictionary (twistK)
open ZInQ.Manuscript.RC.LambdaCoef (TateS projLev continuous_projLev Lev resN TateS.pt_padicSmul)
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Manuscript.RC.Wiring (StageRing stageCompModule)
open ZInQ.Manuscript.RC.KummerMaps (acoefConst)
open ZInQ.Manuscript.RC.BaseZeroLimit (twoAdicStage)
open ZInQ.Contrib.OneProof.MsHeegnerStages (Rz fib0)
open ZInQ.Contrib.RC53Assist.ResidualFiniteness (BCoef bcTmul)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (gcxBaseChange)
open ZInQ.Contrib.CloudB3RC53.RankCounts (resAbs resAbs_apply_coe)
open ZInQ.Contrib.CloudB3E2.NormCochain (liftAbs resAbs_liftAbs inflMap_apply_of_resAbs)

/-! ### Inflation along `S₀ ⊆ S₀` -/

/-- **Inflation along `S₀ ⊆ S₀` is the identity.** PROVED. -/
theorem inflMap_refl_eq {K : Type} [Field K] [NumberField K] {S₀ : Set (HeightOneSpectrum (𝓞 K))}
    (g : GKS K S₀) : inflMap K (Set.Subset.refl S₀) g = g := by
  obtain ⟨σ, hσ⟩ : ∃ σ, resAbs K S₀ σ = g := ⟨liftAbs g, resAbs_liftAbs g⟩
  have e : galS K S₀ (inflMap K (Set.Subset.refl S₀) g) = galS K S₀ g := by
    refine AlgEquiv.ext fun y => Subtype.ext ?_
    rw [inflMap_apply_of_resAbs (Set.Subset.refl S₀) g σ hσ y, ← hσ]
    exact (resAbs_apply_coe K S₀ σ y).symm
  exact e

/-- In `Rz s = ℤ₂/2^s` a `2`-adic integer is its residue modulo `2^s`. PROVED. -/
theorem algebraMap_rz (s : ℕ) (c : ℤ_[2]) :
    algebraMap ℤ_[2] (Rz s) c = ((resN s c : ℕ) : Rz s) := by
  have h1 : c - ((resN s c : ℕ) : ℤ_[2]) ∈ RingHom.ker (PadicInt.toZModPow (p := 2) s) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, resN, ZMod.natCast_zmod_val, sub_self]
  rw [← twoAdicStage_eq_ker] at h1
  change Ideal.Quotient.mk (twoAdicStage s) c = _
  rw [← map_natCast (Ideal.Quotient.mk (twoAdicStage s)), Ideal.Quotient.eq]
  exact h1

/-! ### The global coefficient map -/

section Coef

variable {K : Type} [Field K] [NumberField K] {S S₀ : Set (HeightOneSpectrum (𝓞 K))}
  (hS : S ⊆ S₀) (E : WeierstrassCurve K) [E.IsElliptic] (h : K) [(twistK E h).IsElliptic]
  (hFullW : ∀ n : ℕ, FullTorsion K S (twistK E h) (2 ^ n)) (s : ℕ)
  (hFullE : FullTorsion K S₀ E (2 ^ s)) (sh : KS K S₀)
  (hsh : sh ^ 2 = algebraMap K (KS K S₀) h) (hsh0 : sh ≠ 0) (α : GKS K S₀ →* (Acoef s)ˣ)
  (v₀ : HeightOneSpectrum (𝓞 K))

attribute [local instance] fibAlgebra stageCompModule
  ZInQ.Manuscript.RC.Wiring.stageComp_smulCommClass

/-- `Rz s ⊗ M_s` with `G_{K,S₀}` acting through `G_{K,S₀} → G_{K,S₀}` (`MinS` along `S₀ ⊆ S₀`, the
coefficients of the stage complex). Definition (the identity map). -/
def bcResCast : BCoef (StageRing s) (Rz s) (Mcoef K S₀ E s α) →+
    BCoef (StageRing s) (Rz s) (MinS (Set.Subset.refl S₀) E s α) :=
  AddMonoidHom.id _

omit [E.IsElliptic] in
theorem bcResCast_smul (g : GKS K S₀) (z : BCoef (StageRing s) (Rz s) (Mcoef K S₀ E s α)) :
    g • bcResCast E s α z = bcResCast E s α (inflMap K (Set.Subset.refl S₀) g • z) :=
  rfl

/-- **The global coefficient map** `θ : T → Rz s ⊗_{A_s} M_s`,
`x ↦ 1 ⊗ (1 ⊗ j_E⁻¹ φ_q j_W x_s)` (`dictAt` read in the fibre `t = 0`). Definition. -/
def thetaG : TateS K S (twistK E h) →+
    BCoef (StageRing s) (Rz s) (MinS (Set.Subset.refl S₀) E s α) :=
  (bcResCast E s α).comp
    ((fibreCoef s α (quadChar sh hsh hsh0) (TorsS K S₀ E ((2 ^ s : ℕ) : ℤ))).comp
      (dictAt E h hFullW s hFullE sh hsh hsh0 v₀))

theorem thetaG_apply (x : TateS K S (twistK E h)) :
    thetaG E h hFullW s hFullE sh hsh hsh0 α v₀ x =
      bcResCast E s α (fibreCoef s α (quadChar sh hsh hsh0) (TorsS K S₀ E ((2 ^ s : ℕ) : ℤ))
        (dictAt E h hFullW s hFullE sh hsh hsh0 v₀ x)) :=
  rfl

include hS in
/-- **`θ` is `G_{K,S₀}`-equivariant** (through inflation on the Tate module) once the constant
coefficient of `α` is `χ_h`. PROVED. -/
theorem thetaG_smul (hs : s ≠ 0) (hα : ∀ g, acoefConst s hs (α g) = ((quadChar sh hsh hsh0 g :
      ℤˣ) : ℤ)) (g : GKS K S₀) (x : TateS K S (twistK E h)) :
    thetaG E h hFullW s hFullE sh hsh hsh0 α v₀ (inflMap K hS g • x) =
      g • thetaG E h hFullW s hFullE sh hsh hsh0 α v₀ x := by
  rw [thetaG_apply,
    (twistDictionaryRow_proved E h hFullW s hFullE sh hsh hsh0 hS {v₀}).2 v₀ rfl g x,
    fibreCoef_smul s α (quadChar sh hsh hsh0) _ hs hα g, thetaG_apply, bcResCast_smul,
    inflMap_refl_eq]

/-- **`θ` is `ℤ₂`-semilinear** for `ℤ₂ → Rz s`. PROVED. -/
theorem thetaG_smulA (c : ℤ_[2]) (x : TateS K S (twistK E h)) :
    thetaG E h hFullW s hFullE sh hsh hsh0 α v₀ (c • x) =
      algebraMap ℤ_[2] (Rz s) c • thetaG E h hFullW s hFullE sh hsh hsh0 α v₀ x := by
  have hp : projLev s (c • x) = resN s c • projLev s x := by
    apply Subtype.ext
    exact TateS.pt_padicSmul c x s
  have hd : dictAt E h hFullW s hFullE sh hsh hsh0 v₀ (c • x) =
      resN s c • dictAt E h hFullW s hFullE sh hsh hsh0 v₀ x := by
    rw [dictAt_apply, dictAt_apply, ← map_nsmul]
    congr 1
    simp only [dictPt, hp, map_nsmul]
  rw [algebraMap_rz, Nat.cast_smul_eq_nsmul, thetaG_apply, thetaG_apply, hd, map_nsmul, map_nsmul]

/-- **`θ` is continuous** (it factors through the discrete level `T/2^s`). PROVED. -/
theorem thetaG_continuous : Continuous (thetaG E h hFullW s hFullE sh hsh hsh0 α v₀) := by
  let _ := ZInQ.Manuscript.RC.LambdaCoef.levTop K S (twistK E h) s
  have : DiscreteTopology (Lev K S (twistK E h) s) := ⟨rfl⟩
  exact (continuous_of_discreteTopology (f := fun y : Lev K S (twistK E h) s =>
    bcResCast E s α (fibreCoef s α (quadChar sh hsh hsh0) (TorsS K S₀ E ((2 ^ s : ℕ) : ℤ))
      (ZInQ.Manuscript.RC.KummerMaps.oneTmul (ZMod (2 ^ s)) (chiZ s sh hsh hsh0)
        (TorsS K S₀ E ((2 ^ s : ℕ) : ℤ))
        ((ZInQ.Manuscript.RC.KummerMaps.compTorsEquiv E (2 ^ s) hFullE v₀).symm
          (ZInQ.Manuscript.RC.KummerMaps.twistTors (E.baseChange (v₀.adicCompletion K))
            (algebraMap K (v₀.adicCompletion K) h) two_ne_zero
            (ZInQ.Manuscript.RC.KummerMaps.localSqrt_ne_zero sh hsh0 v₀)
            (ZInQ.Manuscript.RC.KummerMaps.localSqrt_sq sh hsh v₀) (2 ^ s)
            (torsCast (ZInQ.Manuscript.RC.KummerMaps.localTwist_eq_baseChange E h v₀).symm (2 ^ s)
              (ZInQ.Manuscript.RC.KummerMaps.compTorsEquiv (twistK E h) (2 ^ s) (hFullW s) v₀
                y)))))))).comp (continuous_projLev s)

variable [TopologicalSpace (Acoef s)] [DiscreteTopology (Acoef s)]
  [ZInQ.Manuscript.RC.CoefModules.IsOpenKer α]

include hS in
/-- **The global component of the stage map**:
`Rz s ⊗_{ℤ₂} C^•(G_{K,S}, T) → C^•(G_{K,S₀}, Rz s ⊗ M_s)`, `b ⊗ f ↦ b • (θ ∘ f ∘ inflⁿ)`.
Definition. -/
def globG (hs : s ≠ 0) (hα : ∀ g, acoefConst s hs (α g) = ((quadChar sh hsh hsh0 g : ℤˣ) : ℤ)) :
    GHom (gcxBaseChange (Rz s) (natCx (contCochains ℤ_[2] (GKS K S) (TateS K S (twistK E h)))))
      (natCx (contCochains (Rz s) (GKS K S₀)
        (BCoef (StageRing s) (Rz s) (MinS (Set.Subset.refl S₀) E s α)))) :=
  inflLiftHom (inflMap K hS) (thetaG E h hFullW s hFullE sh hsh hsh0 α v₀)
    (thetaG_continuous E h hFullW s hFullE sh hsh hsh0 α v₀)
    (thetaG_smulA E h hFullW s hFullE sh hsh hsh0 α v₀)
    (thetaG_smul hS E h hFullW s hFullE sh hsh hsh0 α v₀ hs hα)

/-! ### The local components at the old places -/

omit [TopologicalSpace (Acoef s)] [DiscreteTopology (Acoef s)]
  [ZInQ.Manuscript.RC.CoefModules.IsOpenKer α] in
include hS in
/-- **The local coefficient map is `G_{K_v}`-equivariant** at an old place `v ∈ S`, the
decomposition group acting through `locMap` for `S` and for `S₀`. PROVED. -/
theorem thetaG_smul_loc (hs : s ≠ 0)
    (hα : ∀ g, acoefConst s hs (α g) = ((quadChar sh hsh hsh0 g : ℤˣ) : ℤ))
    (v : HeightOneSpectrum (𝓞 K)) (σ : Gloc K v) (x : TateS K S (twistK E h)) :
    thetaG E h hFullW s hFullE sh hsh hsh0 α v₀ (locMap K S v σ • x) =
      locMap K S₀ v σ • thetaG E h hFullW s hFullE sh hsh hsh0 α v₀ x := by
  rw [← locMap_compat K hS v σ]
  exact thetaG_smul hS E h hFullW s hFullE sh hsh hsh0 α v₀ hs hα (locMap K S₀ v σ) x

/-- The local coefficient map at an old place `v ∈ S`: `θ` between the local modules (`G_{K_v}`
acting through `locMap`). Definition. -/
def thetaL (v : HeightOneSpectrum (𝓞 K)) : ResMod (locMap K S v) (TateS K S (twistK E h)) →+
    ResMod (locMap K S₀ v) (BCoef (StageRing s) (Rz s) (MinS (Set.Subset.refl S₀) E s α)) :=
  thetaG E h hFullW s hFullE sh hsh hsh0 α v₀

omit [TopologicalSpace (Acoef s)] [DiscreteTopology (Acoef s)]
  [ZInQ.Manuscript.RC.CoefModules.IsOpenKer α] in
theorem thetaL_continuous (v : HeightOneSpectrum (𝓞 K)) :
    Continuous (thetaL E h hFullW s hFullE sh hsh hsh0 α v₀ v) :=
  thetaG_continuous E h hFullW s hFullE sh hsh hsh0 α v₀

include hS in
/-- **The local component of the stage map at an old place `v ∈ S`**:
`Rz s ⊗_{ℤ₂} C^•(G_{K_v}, T) → C^•(G_{K_v}, Rz s ⊗ M_s)`, `b ⊗ f ↦ b • (θ ∘ f)`. Definition. -/
def lamOld (hs : s ≠ 0) (hα : ∀ g, acoefConst s hs (α g) = ((quadChar sh hsh hsh0 g : ℤˣ) : ℤ))
    (v : HeightOneSpectrum (𝓞 K)) :
    GHom (gcxBaseChange (Rz s) (natCx (contCochains ℤ_[2] (Gloc K v)
        (ResMod (locMap K S v) (TateS K S (twistK E h))))))
      (natCx (contCochains (Rz s) (Gloc K v) (ResMod (locMap K S₀ v)
        (BCoef (StageRing s) (Rz s) (MinS (Set.Subset.refl S₀) E s α))))) :=
  inflLiftHom (ContinuousMonoidHom.id (Gloc K v)) (thetaL E h hFullW s hFullE sh hsh hsh0 α v₀ v)
    (thetaL_continuous E h hFullW s hFullE sh hsh hsh0 α v₀ v)
    (thetaG_smulA E h hFullW s hFullE sh hsh hsh0 α v₀)
    (thetaG_smul_loc hS E h hFullW s hFullE sh hsh hsh0 α v₀ hs hα v)

omit [TopologicalSpace (Acoef s)] [DiscreteTopology (Acoef s)] in
include hS in
/-- **Restriction to an old place commutes with the global component**:
`res_v (θ ∘ f ∘ inflⁿ) = θ ∘ res_v f` (`locMap_compat`). PROVED. -/
theorem res_inflAdd (w : HeightOneSpectrum (𝓞 K)) (n : ℕ)
    (f : (contCochains ℤ_[2] (GKS K S) (TateS K S (twistK E h))).X n) :
    ((ZInQ.Manuscript.RC.SelmerComplex.resCochains (k := Rz s) (locMap K S₀ w)).f n).hom
        (inflAdd (inflMap K hS) (thetaG E h hFullW s hFullE sh hsh hsh0 α v₀)
          (thetaG_continuous E h hFullW s hFullE sh hsh hsh0 α v₀) n f) =
      inflAdd (ContinuousMonoidHom.id (Gloc K w)) (thetaL E h hFullW s hFullE sh hsh hsh0 α v₀ w)
        (thetaL_continuous E h hFullW s hFullE sh hsh hsh0 α v₀ w) n
        (((ZInQ.Manuscript.RC.SelmerComplex.resCochains (k := ℤ_[2]) (locMap K S w)).f n).hom
          f) := by
  apply Subtype.ext
  funext x
  exact congrArg (thetaG E h hFullW s hFullE sh hsh hsh0 α v₀)
    (congrArg (ZInQ.Manuscript.RC.CoefModules.cfun
      ((ZInQ.Manuscript.RC.SelmerComplex.contSubCx ℤ_[2] (GKS K S)
        (TateS K S (twistK E h))).el f)) (funext fun i => locMap_compat K hS w (x i)))

end Coef

/-! ### The comparison of Selmer data in the fibre `t = 0` -/

/-- The projection of a product of complexes onto a factor. Definition. -/
def piProjG {k : Type} [CommRing k] {ι : Type} (A : ι → GCx k) (v : ι) :
    GHom (ZInQ.Manuscript.RC.SelmerComplex.piCx A) (A v) where
  f i j h := by
    subst h
    exact LinearMap.proj v
  comm i i₁ j j₁ hij h₁ h₂ hj x := by
    subst hij hj
    rfl

section KumLoc

open ZInQ.Manuscript.RC53Assist.CentralKummer (tateKummerSelData tateKummerConditionι)
open ZInQ.Contrib.CloudB3RC53.SelmerDuality (ghomComp)
open ZInQ.Contrib.RC53Assist.ResidualFiniteness (ghomBaseChange)

variable {K : Type} [Field K] [NumberField K] {S S₀ : Set (HeightOneSpectrum (𝓞 K))}
  (E : WeierstrassCurve K) (h : K) [(twistK E h).IsElliptic]
  (hFullW : ∀ n : ℕ, FullTorsion K S (twistK E h) (2 ^ n)) (s : ℕ)

open scoped Classical in
/-- The Kummer conditions of `C_K` into the local cochains at an old place `v ∈ S`, after base
change. Definition. -/
def kumToLoc (w : Places K S₀) (hw : w.1 ∈ S) :
    GHom (gcxBaseChange (Rz s) ((tateKummerSelData S (twistK E h) hFullW).U))
      (gcxBaseChange (Rz s) (natCx (contCochains ℤ_[2] (Gloc K w.1)
        (ResMod (locMap K S w.1) (TateS K S (twistK E h)))))) :=
  ghomComp (ghomBaseChange (Rz s) (piProjG _ (⟨w.1, hw⟩ : Places K S)))
    (ghomBaseChange (Rz s) (tateKummerConditionι (twistK E h) hFullW w.1))

end KumLoc

/-- Transport of a map into a base change along an equality of complexes (the `U`-complexes of two
equal local conditions). Definition. -/
def gcxTr {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {U U' : GCx A} (e : U = U')
    {X : GCx B} (F : GHom X (gcxBaseChange B U')) : GHom X (gcxBaseChange B U) :=
  e ▸ F

/-- The transported map read through the condition maps. PROVED. -/
theorem gcxTr_f {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {U U' L : GCx A}
    (i : GHom U L) (i' : GHom U' L) (e : U = U') (hi : HEq i i') {X : GCx B}
    (F : GHom X (gcxBaseChange B U')) (n : ℤ) (x : X.X n) :
    (ZInQ.Contrib.RC53Assist.ResidualFiniteness.ghomBaseChange B i).f n n rfl
        ((gcxTr e F).f n n rfl x) =
      (ZInQ.Contrib.RC53Assist.ResidualFiniteness.ghomBaseChange B i').f n n rfl
        (F.f n n rfl x) := by
  subst e
  cases eq_of_heq hi
  rfl

/-- The base change of the identity. PROVED. -/
theorem ghomBaseChange_idGHom_apply {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (C : GCx A) (n : ℤ) (x : (gcxBaseChange B C).X n) :
    (ZInQ.Contrib.RC53Assist.ResidualFiniteness.ghomBaseChange B
      (ZInQ.Contrib.CloudB3RC53.SelmerDuality.idGHom C)).f n n rfl x = x := by
  change (LinearMap.id : C.X n →ₗ[A] C.X n).baseChange B x = x
  rw [LinearMap.baseChange_id]
  rfl

section Support

open ZInQ.Manuscript.RC.SelmerComplex (localCx piCx piLift selData natHom resCochains)
open ZInQ.Contrib.CloudB3RC53.SelmerDuality (SupportChangeData supportMap zeroGHom idGHom
  ghomComp)
open ZInQ.Contrib.RC53Assist.ResidualFiniteness (residualConditions residualSelmerHom
  residualSelmerHom_bijective localBaseChangeHom ghomBaseChange selDataBaseChange
  selBaseChangeHom natCochainsBaseChangeHomOf_bijective)
open ZInQ.Manuscript.RC.CoefModules (CondAt fullAt kummerAt IsOpenKer)
open ZInQ.Contrib.CloudB3E2.NormCochain (alphaStage alphaShap stageCondsK condK PsiTrivialAt2N
  isLocallyQuadAt_stage)
open ZInQ.Manuscript.RC.KummerMaps (kummerIotaS kummerIotaS_smul isElliptic_localTwist
  ne_zero_of_sqrt localTwist)
open ZInQ.Manuscript.RC53Assist.CentralKummer (tateKummerSelData tateKummerCondition
  tateKummerConditionι)
open ZInQ.Manuscript.RC.Wiring (presGv presLoc presCondS genuineUq genuineLq)

variable {K : Type} [Field K] [NumberField K] {S S₀ : Set (HeightOneSpectrum (𝓞 K))}
  (hS : S ⊆ S₀) (E : WeierstrassCurve K) [E.IsElliptic] (s : ℕ) [NeZero s] (sh : KS K S₀)
  {h : K} (hsh : sh ^ 2 = algebraMap K (KS K S₀) h) (hsh0 : sh ≠ 0)
  (hFullE : FullTorsion K S₀ E (2 ^ s)) [TopologicalSpace (Acoef s)] [DiscreteTopology (Acoef s)]
  {Δ : Type} [CommGroup Δ] [Finite Δ] (π : GKS K S₀ →* Δ) (ψ : Δ →* (Acoef s)ˣ)
  [IsOpenKer (alphaShap sh hsh hsh0 π)] [IsOpenKer (alphaStage s sh hsh hsh0 π ψ)]
  (P : Set (HeightOneSpectrum (𝓞 K))) (hΨ : PsiTrivialAt2N s π ψ P)
  [(twistK E h).IsElliptic] (hFullW : ∀ n : ℕ, FullTorsion K S (twistK E h) (2 ^ n))
  (v₀ : HeightOneSpectrum (𝓞 K)) [TopologicalSpace (StageRing s)] [DiscreteTopology (StageRing s)]
  (hα : ∀ g, acoefConst s (NeZero.ne s) (alphaStage s sh hsh hsh0 π ψ g) =
    ((quadChar sh hsh hsh0 g : ℤˣ) : ℤ))

section CondEq

attribute [local instance] ZInQ.Contrib.CloudB3E2.NormCochain.stageIsoA
  ZInQ.Contrib.CloudB3E2.NormCochain.mcoefModuleK

omit [(twistK E h).IsElliptic] in
open scoped Classical in
/-- `condK` above `P` is the Kummer condition. PROVED. -/
theorem condK_eq_kum (w : Places K S₀) (hP : w.1 ∈ P) :
    condK (Set.Subset.refl S₀) E s sh hsh hsh0 hFullE π ψ P hΨ (StageRing s) w =
      haveI := isElliptic_localTwist E (ne_zero_of_sqrt sh hsh hsh0) w.1
      kummerAt ⟨w.1, (Set.Subset.refl S₀) w.2⟩ (localTwist E h w.1) (2 ^ s)
        (kummerIotaS (Set.Subset.refl S₀) E s sh hsh hsh0 (alphaStage s sh hsh hsh0 π ψ) hFullE
          ⟨w.1, (Set.Subset.refl S₀) w.2⟩)
        (kummerIotaS_smul (Set.Subset.refl S₀) E s sh hsh hsh0 (alphaStage s sh hsh hsh0 π ψ)
          hFullE ⟨w.1, (Set.Subset.refl S₀) w.2⟩
          (isLocallyQuadAt_stage s sh hsh hsh0 π ψ hΨ w.1 hP)) := by
  unfold condK
  exact dite_eq_left hP

omit [(twistK E h).IsElliptic] in
open scoped Classical in
/-- `condK` off `P` is the full condition. PROVED. -/
theorem condK_eq_full (w : Places K S₀) (hP : w.1 ∉ P) :
    condK (Set.Subset.refl S₀) E s sh hsh hsh0 hFullE π ψ P hΨ (StageRing s) w =
      fullAt K S₀ (StageRing s) (MinS (Set.Subset.refl S₀) E s (alphaStage s sh hsh hsh0 π ψ))
        ⟨w.1, (Set.Subset.refl S₀) w.2⟩ := by
  unfold condK
  exact dite_eq_right hP

omit [(twistK E h).IsElliptic] in
theorem condK_eq_full_U (w : Places K S₀) (hP : w.1 ∉ P) :
    (condK (Set.Subset.refl S₀) E s sh hsh hsh0 hFullE π ψ P hΨ (StageRing s) w).U =
      (fullAt K S₀ (StageRing s) (MinS (Set.Subset.refl S₀) E s (alphaStage s sh hsh hsh0 π ψ))
        ⟨w.1, (Set.Subset.refl S₀) w.2⟩).U := by
  rw [condK_eq_full E s sh hsh hsh0 hFullE π ψ P hΨ w hP]

omit [(twistK E h).IsElliptic] in
theorem condK_eq_full_i (w : Places K S₀) (hP : w.1 ∉ P) :
    HEq (condK (Set.Subset.refl S₀) E s sh hsh hsh0 hFullE π ψ P hΨ (StageRing s) w).i
      (fullAt K S₀ (StageRing s) (MinS (Set.Subset.refl S₀) E s (alphaStage s sh hsh hsh0 π ψ))
        ⟨w.1, (Set.Subset.refl S₀) w.2⟩).i := by
  rw [condK_eq_full E s sh hsh hsh0 hFullE π ψ P hΨ w hP]

omit [(twistK E h).IsElliptic] in
open scoped Classical in
theorem condK_eq_kum_U (w : Places K S₀) (hP : w.1 ∈ P) :
    (condK (Set.Subset.refl S₀) E s sh hsh hsh0 hFullE π ψ P hΨ (StageRing s) w).U =
      (haveI := isElliptic_localTwist E (ne_zero_of_sqrt sh hsh hsh0) w.1
      kummerAt ⟨w.1, (Set.Subset.refl S₀) w.2⟩ (localTwist E h w.1) (2 ^ s)
        (kummerIotaS (Set.Subset.refl S₀) E s sh hsh hsh0 (alphaStage s sh hsh hsh0 π ψ) hFullE
          ⟨w.1, (Set.Subset.refl S₀) w.2⟩)
        (kummerIotaS_smul (Set.Subset.refl S₀) E s sh hsh hsh0 (alphaStage s sh hsh hsh0 π ψ)
          hFullE ⟨w.1, (Set.Subset.refl S₀) w.2⟩
          (isLocallyQuadAt_stage s sh hsh hsh0 π ψ hΨ w.1 hP))).U := by
  rw [condK_eq_kum E s sh hsh hsh0 hFullE π ψ P hΨ w hP]

omit [(twistK E h).IsElliptic] in
open scoped Classical in
theorem condK_eq_kum_i (w : Places K S₀) (hP : w.1 ∈ P) :
    HEq (condK (Set.Subset.refl S₀) E s sh hsh hsh0 hFullE π ψ P hΨ (StageRing s) w).i
      (haveI := isElliptic_localTwist E (ne_zero_of_sqrt sh hsh hsh0) w.1
      kummerAt (k := StageRing s) ⟨w.1, (Set.Subset.refl S₀) w.2⟩ (localTwist E h w.1) (2 ^ s)
        (kummerIotaS (Set.Subset.refl S₀) E s sh hsh hsh0 (alphaStage s sh hsh hsh0 π ψ) hFullE
          ⟨w.1, (Set.Subset.refl S₀) w.2⟩)
        (kummerIotaS_smul (Set.Subset.refl S₀) E s sh hsh hsh0 (alphaStage s sh hsh hsh0 π ψ)
          hFullE ⟨w.1, (Set.Subset.refl S₀) w.2⟩
          (isLocallyQuadAt_stage s sh hsh hsh0 π ψ hΨ w.1 hP))).i := by
  rw [condK_eq_kum E s sh hsh hsh0 hFullE π ψ P hΨ w hP]

end CondEq

attribute [local instance] fibAlgebra stageCompModule
  ZInQ.Manuscript.RC.Wiring.stageComp_smulCommClass ZInQ.Contrib.CloudB3E2.NormCochain.stageIsoA

/-- The stage local conditions at the old places of `S₀`: Kummer above `P`, full elsewhere.
Definition. -/
abbrev condsS : ZInQ.Manuscript.RC.SelmerComplex.LocalConditions (StageRing s) (GKS K S₀)
    (fun v : Places K S₀ => Gloc K v.1) (fun v => locMap K S₀ v.1)
    (MinS (Set.Subset.refl S₀) E s (alphaStage s sh hsh hsh0 π ψ)) :=
  stageCondsK (Set.Subset.refl S₀) E s sh hsh hsh0 hFullE π ψ P hΨ (StageRing s)

variable (place : Empty × Bool → Places K S₀)
  (X : (j : Empty × Bool) → TopRep.{0} (StageRing s)
    (ZInQ.Contrib.CloudB3RC53.RankCounts.GUr K (place j).1))
  (EU : ∀ j, ZInQ.Manuscript.RC.Limits.SplitInclusion
    (genuineUq K S₀ (StageRing s) (place j) (X j))
    (genuineLq K S₀ (StageRing s) (MinS (Set.Subset.refl S₀) E s (alphaStage s sh hsh hsh0 π ψ))
      (place j)))

/-- The stage local conditions in the presentation format (no chain places). Definition. -/
abbrev stConds : ZInQ.Manuscript.RC.SelmerComplex.LocalConditions (StageRing s) (GKS K S₀)
    (presGv K S₀ S₀ place) (presLoc K S₀ S₀ place)
    (MinS (Set.Subset.refl S₀) E s (alphaStage s sh hsh hsh0 π ψ)) :=
  presCondS K S₀ S₀ (StageRing s) _ (condsS E s sh hsh hsh0 hFullE π ψ P hΨ) place X EU ∅

/-- **The stage Selmer data read in the fibre `t = 0`**: coefficients `Rz s ⊗_{A_s} M_s`, the
residual conditions. Definition. -/
abbrev resData :=
  selData (Rz s) (GKS K S₀) (presGv K S₀ S₀ place) (presLoc K S₀ S₀ place)
    (BCoef (StageRing s) (Rz s) (MinS (Set.Subset.refl S₀) E s (alphaStage s sh hsh hsh0 π ψ)))
    (residualConditions (StageRing s) (Rz s) (GKS K S₀) (presGv K S₀ S₀ place)
      (presLoc K S₀ S₀ place) _ (stConds E s sh hsh hsh0 hFullE π ψ P hΨ place X EU))

include hα in
/-- The global component with source `Rz s ⊗ G` of the Kummer Selmer data. Definition. -/
abbrev gS : GHom (gcxBaseChange (Rz s) (tateKummerSelData S (twistK E h) hFullW).G)
    (natCx (contCochains (Rz s) (GKS K S₀)
      (BCoef (StageRing s) (Rz s)
        (MinS (Set.Subset.refl S₀) E s (alphaStage s sh hsh hsh0 π ψ))))) :=
  globG hS E h hFullW s hFullE sh hsh hsh0 (alphaStage s sh hsh hsh0 π ψ) v₀ (NeZero.ne s) hα

open scoped Classical in
/-- **The local component at an old place above `P` (row R-K's `μ_v`)** read in the stage
condition `condK`. Definition. -/
def muKum (w : Places K S₀) (hw : w.1 ∈ S) (hP : w.1 ∈ P) :
    GHom (gcxBaseChange (Rz s) ((tateKummerSelData S (twistK E h) hFullW).U))
      (gcxBaseChange (Rz s) ((stConds E s sh hsh hsh0 hFullE π ψ P hΨ place X EU).U (.inl w))) :=
  haveI := isElliptic_localTwist E (ne_zero_of_sqrt sh hsh hsh0) w.1
  ghomComp (ghomBaseChange (Rz s) (piProjG _ (⟨w.1, hw⟩ : Places K S)))
    (gcxTr (condK_eq_kum_U E s sh hsh hsh0 hFullE π ψ P hΨ w hP)
      (muV E s sh hsh hsh0 hFullE π ψ hFullW w (isLocallyQuadAt_stage s sh hsh hsh0 π ψ hΨ w.1 hP)))

include hα in
/-- The local cochains of `C_K` into the full stage condition at an old place `w ∉ P`,
`b ⊗ f ↦ b • (θ ∘ f)` read back through `Rz ⊗ C(G_w, M_s) ≅ C(G_w, Rz ⊗ M_s)`. Definition. -/
def fulLoc (w : Places K S₀) (hP : w.1 ∉ P) :
    GHom (gcxBaseChange (Rz s) (natCx (contCochains ℤ_[2] (Gloc K w.1)
        (ResMod (locMap K S w.1) (TateS K S (twistK E h))))))
      (gcxBaseChange (Rz s) ((stConds E s sh hsh hsh0 hFullE π ψ P hΨ place X EU).U (.inl w))) :=
  gcxTr (condK_eq_full_U E s sh hsh hsh0 hFullE π ψ P hΨ w hP)
    (ghomComp (lamOld hS E h hFullW s hFullE sh hsh hsh0 (alphaStage s sh hsh hsh0 π ψ) v₀
        (NeZero.ne s) hα w.1)
      (ghomInv (localBaseChangeHom (StageRing s) (Rz s) (GKS K S₀)
          (fun v : Places K S₀ => Gloc K v.1) (fun v => locMap K S₀ v.1)
          (MinS (Set.Subset.refl S₀) E s (alphaStage s sh hsh hsh0 π ψ)) w)
        (fun n => natCochainsBaseChangeHomOf_bijective (StageRing s) (Rz s) (Gloc K w.1)
          (ResMod (locMap K S₀ w.1) (MinS (Set.Subset.refl S₀) E s
            (alphaStage s sh hsh hsh0 π ψ))) _ _ n)))

include hα in
/-- **The new local component at a new place `w ∉ S`** (the full stage condition): the local
restriction of the global component, read back through `Rz ⊗ C(G_w, M_s) ≅ C(G_w, Rz ⊗ M_s)`.
Definition. -/
def rNew (hPS : P ⊆ S) (w : Places K S₀) (hw : w.1 ∉ S) :
    GHom (gcxBaseChange (Rz s) ((tateKummerSelData S (twistK E h) hFullW).G))
      (gcxBaseChange (Rz s) ((stConds E s sh hsh hsh0 hFullE π ψ P hΨ place X EU).U (.inl w))) :=
  gcxTr (condK_eq_full_U E s sh hsh hsh0 hFullE π ψ P hΨ w
      (show w.1 ∉ P from fun hP => hw (hPS hP)))
    (ghomComp (ghomComp (globG hS E h hFullW s hFullE sh hsh hsh0 (alphaStage s sh hsh hsh0 π ψ)
        v₀ (NeZero.ne s) hα) (natHom (resCochains (locMap K S₀ w.1))))
      (ghomInv (localBaseChangeHom (StageRing s) (Rz s) (GKS K S₀)
          (fun v : Places K S₀ => Gloc K v.1) (fun v => locMap K S₀ v.1)
          (MinS (Set.Subset.refl S₀) E s (alphaStage s sh hsh hsh0 π ψ)) w)
        (fun n => natCochainsBaseChangeHomOf_bijective (StageRing s) (Rz s) (Gloc K w.1)
          (ResMod (locMap K S₀ w.1) (MinS (Set.Subset.refl S₀) E s
            (alphaStage s sh hsh hsh0 π ψ))) _ _ n)))

open scoped Classical in
include hα in
/-- The local components `λ_w` (old places: `θ ∘ −`; new places: `0`). Definition. -/
def lamComp : (w : Places K S₀ ⊕ (Empty × Bool)) →
    GHom (gcxBaseChange (Rz s) (tateKummerSelData S (twistK E h) hFullW).L)
      (localCx (Rz s) (GKS K S₀) (presGv K S₀ S₀ place) (presLoc K S₀ S₀ place)
        (BCoef (StageRing s) (Rz s) (MinS (Set.Subset.refl S₀) E s (alphaStage s sh hsh hsh0 π ψ)))
        w)
  | .inl w₀ =>
    if hw : w₀.1 ∈ S then
      ghomComp (ghomBaseChange (Rz s) (piProjG _ (⟨w₀.1, hw⟩ : Places K S)))
        (lamOld hS E h hFullW s hFullE sh hsh hsh0 (alphaStage s sh hsh hsh0 π ψ) v₀
          (NeZero.ne s) hα w₀.1)
    else zeroGHom _ _
  | .inr j => j.1.elim

open scoped Classical in
include hα in
/-- The condition components `μ_w` (Kummer above `P`: row R-K's map; other old places: the
Kummer condition into the full one; new places: `0`). Definition. -/
def muComp : (w : Places K S₀ ⊕ (Empty × Bool)) →
    GHom (gcxBaseChange (Rz s) (tateKummerSelData S (twistK E h) hFullW).U)
      (gcxBaseChange (Rz s) ((stConds E s sh hsh hsh0 hFullE π ψ P hΨ place X EU).U w))
  | .inl w₀ =>
    if hw : w₀.1 ∈ S then
      if hP : w₀.1 ∈ P then muKum E s sh hsh hsh0 hFullE π ψ P hΨ hFullW place X EU w₀ hw hP
      else ghomComp (kumToLoc E h hFullW s w₀ hw)
        (fulLoc hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU w₀ hP)
    else zeroGHom _ _
  | .inr j => j.1.elim

open scoped Classical in
include hα in
/-- The new components `r_w` (new places: local restriction of the global component; old
places: `0`). Definition. -/
def rComp (hPS : P ⊆ S) : (w : Places K S₀ ⊕ (Empty × Bool)) →
    GHom (gcxBaseChange (Rz s) (tateKummerSelData S (twistK E h) hFullW).G)
      (gcxBaseChange (Rz s) ((stConds E s sh hsh hsh0 hFullE π ψ P hΨ place X EU).U w))
  | .inl w₀ =>
    if hw : w₀.1 ∈ S then zeroGHom _ _
    else rNew hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU hPS w₀ hw
  | .inr j => j.1.elim

end Support

end ZInQ.Contrib.OneProof.Ms7Mx.Q2
