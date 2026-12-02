import ZInQKernel.Contrib.OneProof.Ms7Mx.Q2.RSup

/-!
# Q2′, part 20: the coefficient transport `T_θ` (piece CP4b2)

Lemma 8.8 (M: tex 3470–3499). After the genuine support change `S ⊆ S₀` with coefficients
`E_W(K_S)[2^s]` (`RSup.lean`), the coefficient map `θ̄ : E_W(K_S)[2^s] ≅ Rz s ⊗_{A_s} M_s`
(`TateFacts.lean`) carries the new Selmer data to the stage data `resData` of `StageMap.lean`, with
the old places `v ∈ S` and the new places `q ∈ S₀ − S` reindexed as the places of `S₀`.

* `thetaCoefGHom`, `reIdx`, `thetaLoc`, `thetaSelG`, `thetaSelL`, `reU`, `thetaSrc`, `thetaSel`
  (definitions): `c ↦ f ∘ c` on continuous cochains; the reindexing by the old and the new places;
  `θ̄ ∘ −` at a place, globally and on the local complexes; the reindexed stage conditions; the
  source Selmer data; the transport `T_θ : selCx thetaSrc → selCx (resData …)`.
* `thetaRes_smul`, `thetaLoc_apply`, `thetaSelL_old`, `thetaSelL_new`, `reU_old`, `reU_new`,
  `thetaSel_hres`, the `…_bijective` lemmas and **`thetaSel_bound`** (PROVED): `θ̄` is equivariant
  through inflation (`thetaG_smul`, `projLev_surjective`), the components, the compatibility with
  restriction, bijectivity in every degree, and `T_θ` is a cohomology isomorphism.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.Q2

open NumberField IsDedekindDomain
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx GHom SelData selCx)
open ZInQ.Manuscript.RC.SelmerComplex (GKS Gloc locMap inflMap Places NewPlaces ResMod natCx natHom
  contCochains contCochain contCochainsMap contSubCx resCochains asFun localCx galoisSupportDataUr
  GaloisLocalConditions prodCx prodMapG piCx piLift piMap)
open ZInQ.Contrib.CloudB3RC53.SelmerDuality (SupportChangeData supportMap zeroGHom ghomComp)
open ZInQ.Manuscript.RC.CoefModules (KS FullTorsion MinS quadChar IsOpenKer)
open ZInQ.Manuscript.RC.TwistDictionary (twistK)
open ZInQ.Manuscript.RC.LambdaCoef (Lev levTop continuousSMul_lev projLev)
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Manuscript.RC.Wiring (StageRing stageCompModule presGv presLoc)
open ZInQ.Manuscript.RC.KummerMaps (acoefConst)
open ZInQ.Contrib.OneProof.MsHeegnerStages (Rz)
open ZInQ.Contrib.RC53Assist.ResidualFiniteness (BCoef residualConditions)
open ZInQ.Contrib.CloudB3E2.NormCochain (alphaStage alphaShap PsiTrivialAt2N)

/-! ### Coefficient change on continuous cochains -/

section Coef

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [Module k M] [DistribMulAction G M] [SMulCommClass G k M]
  [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul k M] [ContinuousSMul G M]
  {N : Type} [AddCommGroup N] [Module k N] [DistribMulAction G N] [SMulCommClass G k N]
  [TopologicalSpace N] [ContinuousAdd N] [ContinuousConstSMul k N] [ContinuousSMul G N]
  (f : M →ₗ[k] N) (hfc : Continuous f) (hf : ∀ (g : G) (m : M), f (g • m) = g • f m)

/-- **The coefficient change** `c ↦ f ∘ c` on continuous cochains, extended by zero.
Definition. -/
def thetaCoefGHom : GHom (natCx (contCochains k G M)) (natCx (contCochains k G N)) :=
  natHom (contCochainsMap (ContinuousMonoidHom.id G) f hfc hf)

/-- The values of the coefficient change. PROVED. -/
theorem thetaCoefGHom_apply (n : ℕ) (c : (contCochains k G M).X n) (x : Fin n → G) :
    asFun k G N ((contSubCx k G N).el ((thetaCoefGHom f hfc hf).f n n rfl c) :
      contCochain k G N n) x = f (asFun k G M ((contSubCx k G M).el c : contCochain k G M n) x) :=
  rfl

/-- **The coefficient change of a bijection onto a discrete module is bijective in every
degree.** PROVED. -/
theorem thetaCoefGHom_bijective [DiscreteTopology N] (hb : Function.Bijective f) (n : ℤ) :
    Function.Bijective ((thetaCoefGHom f hfc hf).f n n rfl) := by
  match n with
  | Int.ofNat m =>
    refine ⟨fun c c' hc => Subtype.ext ?_, fun d => ?_⟩
    · show asFun k G M c.1 = asFun k G M c'.1
      funext x
      apply hb.1
      exact (thetaCoefGHom_apply f hfc hf m c x).symm.trans
        ((congrArg (fun e : contCochain k G N m => asFun k G N e.1 x) hc).trans
          (thetaCoefGHom_apply f hfc hf m c' x))
    · refine ⟨⟨fun x => Function.surjInv hb.2 (asFun k G N d.1 x),
        show Continuous (fun x => Function.surjInv hb.2 (asFun k G N d.1 x)) from
          (continuous_of_discreteTopology (f := Function.surjInv hb.2)).comp d.2⟩, Subtype.ext ?_⟩
      show asFun k G N _ = asFun k G N d.1
      funext x
      exact Function.surjInv_eq hb.2 (asFun k G N d.1 x)
  | Int.negSucc m =>
    exact ⟨fun _ _ _ => Subsingleton.elim (α := PUnit) _ _,
      fun _ => ⟨PUnit.unit, Subsingleton.elim (α := PUnit) _ _⟩⟩

end Coef

/-! ### Products of complexes -/

section Prod

variable {k : Type} [CommRing k]

/-- The first projection of a product of complexes. Definition. -/
def thetaFstG (A B : GCx k) : GHom (prodCx A B) A where
  f i j h := by subst h; exact LinearMap.fst k _ _
  comm _ _ _ _ hij _ _ hj _ := by subst hij hj; rfl

/-- The second projection of a product of complexes. Definition. -/
def thetaSndG (A B : GCx k) : GHom (prodCx A B) B where
  f i j h := by subst h; exact LinearMap.snd k _ _
  comm _ _ _ _ hij _ _ hj _ := by subst hij hj; rfl

theorem thetaPiMap_bijective {ι : Type} {A B : ι → GCx k} (F : ∀ v, GHom (A v) (B v))
    (hF : ∀ v n, Function.Bijective ((F v).f n n rfl)) (n : ℤ) :
    Function.Bijective ((piMap F).f n n rfl) :=
  ⟨fun _ _ hxy => funext fun v => (hF v n).1 (congrFun hxy v), fun z =>
    ⟨fun v => Function.surjInv (hF v n).2 (z v), funext fun v => Function.surjInv_eq _ (z v)⟩⟩

theorem thetaProdMapG_bijective {A A' B B' : GCx k} (F : GHom A A') (F' : GHom B B')
    (hF : ∀ n, Function.Bijective (F.f n n rfl)) (hF' : ∀ n, Function.Bijective (F'.f n n rfl))
    (n : ℤ) : Function.Bijective ((prodMapG F F').f n n rfl) :=
  (hF n).prodMap (hF' n)

end Prod

/-! ### Reindexing by the old and the new places -/

section Reindex

variable {K : Type} [Field K] {S S₀ : Set (HeightOneSpectrum (𝓞 K))} (hS : S ⊆ S₀)
  {k : Type} [CommRing k] (C : Places K S₀ ⊕ (Empty × Bool) → GCx k)

/-- The family over the old places `v ∈ S` and the new places `q ∈ S₀ − S`. Definition. -/
abbrev reSrc : GCx k :=
  prodCx (piCx fun v : Places K S => C (.inl ⟨v.1, hS v.2⟩))
    (piCx fun q : NewPlaces K S S₀ => C (.inl ⟨q.1, q.2.1⟩))

open scoped Classical in
/-- The components of the reindexing. Definition. -/
def reIdxW : (w : Places K S₀ ⊕ (Empty × Bool)) → GHom (reSrc hS C) (C w)
  | .inl w₀ =>
    if hw : w₀.1 ∈ S then ghomComp (thetaFstG _ _) (piProjG _ (⟨w₀.1, hw⟩ : Places K S))
    else ghomComp (thetaSndG _ _) (piProjG _ (⟨w₀.1, w₀.2, hw⟩ : NewPlaces K S S₀))
  | .inr j => j.1.elim

/-- **The reindexing** by the old and the new places. Definition. -/
def reIdx : GHom (reSrc hS C) (piCx C) :=
  piLift (reIdxW hS C)

theorem reIdx_old (n : ℤ) (y : (reSrc hS C).X n) (w : Places K S₀) (hw : w.1 ∈ S) :
    ((reIdx hS C).f n n rfl y) (.inl w) = y.1 ⟨w.1, hw⟩ := by
  change (reIdxW hS C (.inl w)).f n n rfl y = _
  rw [reIdxW, dite_eq_left hw]
  rfl

theorem reIdx_new (n : ℤ) (y : (reSrc hS C).X n) (w : Places K S₀) (hw : w.1 ∉ S) :
    ((reIdx hS C).f n n rfl y) (.inl w) = y.2 ⟨w.1, w.2, hw⟩ := by
  change (reIdxW hS C (.inl w)).f n n rfl y = _
  rw [reIdxW, dite_eq_right hw]
  rfl

/-- **The reindexing is bijective in every degree.** PROVED. -/
theorem reIdx_bijective (n : ℤ) : Function.Bijective ((reIdx hS C).f n n rfl) := by
  refine ⟨fun y y' hy => Prod.ext (funext fun v => ?_) (funext fun q => ?_), fun z => ?_⟩
  · have e := congrFun hy (.inl ⟨v.1, hS v.2⟩)
    rwa [reIdx_old hS C n y _ v.2, reIdx_old hS C n y' _ v.2] at e
  · have e := congrFun hy (.inl ⟨q.1, q.2.1⟩)
    rwa [reIdx_new hS C n y _ q.2.2, reIdx_new hS C n y' _ q.2.2] at e
  · refine ⟨(fun v => z (.inl ⟨v.1, hS v.2⟩), fun q => z (.inl ⟨q.1, q.2.1⟩)), funext fun w => ?_⟩
    rcases w with w₀ | j
    · by_cases hw : w₀.1 ∈ S
      · exact reIdx_old hS C n _ w₀ hw
      · exact reIdx_new hS C n _ w₀ hw
    · exact j.1.elim

end Reindex

/-- In `Rz s` a residue is the cast of its value in `ℤ/2^s`. PROVED. -/
theorem thetaRz_cast_val (s : ℕ) (c : Rz s) : (((rzEquiv s c).val : ℕ) : Rz s) = c :=
  (rzEquiv s).injective (by rw [map_natCast, ZMod.natCast_zmod_val])

/-! ### The coefficient map `θ̄` on the coefficients of the support change -/

section Theta

open ZInQ.Manuscript.RC.Wiring (genuineUq genuineLq)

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

attribute [local instance] fibAlgebra stageCompModule
  ZInQ.Manuscript.RC.Wiring.stageComp_smulCommClass ZInQ.Contrib.CloudB3E2.NormCochain.stageIsoA
attribute [local instance] levTop continuousSMul_lev levRz levRz_smulCommClass

/-- The stage coefficients in the fibre `t = 0`, `Rz s ⊗_{A_s} M_s`. Definition. -/
abbrev thetaMs : Type :=
  BCoef (StageRing s) (Rz s) (MinS (Set.Subset.refl S₀) E s (alphaStage s sh hsh hsh0 π ψ))

/-- **`θ̄` on the coefficients of the support change** (`G_{K,S₀}` acting through inflation), an
`Rz s`-linear map. Definition. -/
def thetaRes : ResMod (inflMap K hS) (Lev K S (twistK E h) s) →ₗ[Rz s]
    thetaMs E s sh hsh hsh0 π ψ where
  toFun := thetaBar E h hFullW s hFullE sh hsh hsh0 (alphaStage s sh hsh hsh0 π ψ) v₀
  map_add' := map_add _
  map_smul' c y := by
    change thetaBar E h hFullW s hFullE sh hsh hsh0 (alphaStage s sh hsh hsh0 π ψ) v₀
      (c • (show Lev K S (twistK E h) s from y)) = c • thetaBar E h hFullW s hFullE sh hsh hsh0
        (alphaStage s sh hsh hsh0 π ψ) v₀ y
    rw [levRz_smul, map_nsmul, ← Nat.cast_smul_eq_nsmul (Rz s), thetaRz_cast_val]

omit [NeZero s] [TopologicalSpace (Acoef s)] [DiscreteTopology (Acoef s)] [Finite Δ]
  [IsOpenKer (alphaShap sh hsh hsh0 π)] [IsOpenKer (alphaStage s sh hsh hsh0 π ψ)]
  [TopologicalSpace (StageRing s)] [DiscreteTopology (StageRing s)] in
theorem thetaRes_continuous :
    Continuous (thetaRes hS E s sh hsh hsh0 hFullE π ψ hFullW v₀) :=
  continuous_of_discreteTopology

omit [TopologicalSpace (Acoef s)] [DiscreteTopology (Acoef s)] [Finite Δ]
  [IsOpenKer (alphaShap sh hsh hsh0 π)] [IsOpenKer (alphaStage s sh hsh hsh0 π ψ)]
  [TopologicalSpace (StageRing s)] [DiscreteTopology (StageRing s)] in
include hα in
/-- **`θ̄` is `G_{K,S₀}`-equivariant** through inflation (`thetaG_smul` on lifts to the Tate
module). PROVED. -/
theorem thetaRes_smul (g : GKS K S₀) (y : ResMod (inflMap K hS) (Lev K S (twistK E h) s)) :
    thetaRes hS E s sh hsh hsh0 hFullE π ψ hFullW v₀ (g • y) =
      g • thetaRes hS E s sh hsh hsh0 hFullE π ψ hFullW v₀ y := by
  obtain ⟨x, rfl⟩ := projLev_surjective hFullW s (show Lev K S (twistK E h) s from y)
  exact thetaG_smul hS E h hFullW s hFullE sh hsh hsh0 (alphaStage s sh hsh hsh0 π ψ) v₀
    (NeZero.ne s) hα g x

/-- `θ̄` at a place, between the modules restricted to the decomposition group. Definition. -/
def thetaLocL (v : HeightOneSpectrum (𝓞 K)) :
    ResMod (locMap K S₀ v) (ResMod (inflMap K hS) (Lev K S (twistK E h) s)) →ₗ[Rz s]
      ResMod (locMap K S₀ v) (thetaMs E s sh hsh hsh0 π ψ) :=
  thetaRes hS E s sh hsh hsh0 hFullE π ψ hFullW v₀

include hα in
/-- **The cochain map of `θ̄` at a place `w` of `S₀`**, `c ↦ θ̄ ∘ c`. Definition. -/
def thetaLoc (w : Places K S₀) :
    GHom (natCx (contCochains (Rz s) (Gloc K w.1)
        (ResMod (locMap K S₀ w.1) (ResMod (inflMap K hS) (Lev K S (twistK E h) s)))))
      (natCx (contCochains (Rz s) (Gloc K w.1)
        (ResMod (locMap K S₀ w.1) (thetaMs E s sh hsh hsh0 π ψ)))) :=
  thetaCoefGHom (thetaLocL hS E s sh hsh hsh0 hFullE π ψ hFullW v₀ w.1)
    (thetaRes_continuous hS E s sh hsh hsh0 hFullE π ψ hFullW v₀)
    (fun σ m => thetaRes_smul hS E s sh hsh hsh0 hFullE π ψ hFullW v₀ hα (locMap K S₀ w.1 σ) m)

omit [TopologicalSpace (Acoef s)] [DiscreteTopology (Acoef s)] [Finite Δ]
  [IsOpenKer (alphaShap sh hsh hsh0 π)] [TopologicalSpace (StageRing s)]
  [DiscreteTopology (StageRing s)] in
/-- **`θ̄ ∘ −` is bijective in every degree** (`thetaBar_bijective`). PROVED. -/
theorem thetaLoc_bijective (w : Places K S₀) (n : ℤ) :
    Function.Bijective ((thetaLoc hS E s sh hsh hsh0 hFullE π ψ hFullW v₀ hα w).f n n rfl) :=
  thetaCoefGHom_bijective _ _ _
    (thetaBar_bijective E h hFullW s hFullE sh hsh hsh0 _ v₀ (NeZero.ne s)) n

omit [TopologicalSpace (Acoef s)] [DiscreteTopology (Acoef s)] [Finite Δ]
  [IsOpenKer (alphaShap sh hsh hsh0 π)] [TopologicalSpace (StageRing s)]
  [DiscreteTopology (StageRing s)] in
/-- The values of `θ̄ ∘ −` are the values of `θ̄`. PROVED. -/
theorem thetaLoc_apply (w : Places K S₀) (n : ℕ) (c : (contCochains (Rz s) (Gloc K w.1)
      (ResMod (locMap K S₀ w.1) (ResMod (inflMap K hS) (Lev K S (twistK E h) s)))).X n)
    (x : Fin n → Gloc K w.1) :
    asFun (Rz s) (Gloc K w.1) (ResMod (locMap K S₀ w.1) (thetaMs E s sh hsh hsh0 π ψ))
        ((contSubCx (Rz s) (Gloc K w.1) (ResMod (locMap K S₀ w.1) (thetaMs E s sh hsh hsh0 π ψ))).el
          ((thetaLoc hS E s sh hsh hsh0 hFullE π ψ hFullW v₀ hα w).f n n rfl c) :
            contCochain (Rz s) (Gloc K w.1) (ResMod (locMap K S₀ w.1)
              (thetaMs E s sh hsh hsh0 π ψ)) n) x =
      thetaBar E h hFullW s hFullE sh hsh hsh0 (alphaStage s sh hsh hsh0 π ψ) v₀
        (asFun (Rz s) (Gloc K w.1)
          (ResMod (locMap K S₀ w.1) (ResMod (inflMap K hS) (Lev K S (twistK E h) s)))
          ((contSubCx (Rz s) (Gloc K w.1)
            (ResMod (locMap K S₀ w.1) (ResMod (inflMap K hS) (Lev K S (twistK E h) s)))).el c :
              contCochain (Rz s) (Gloc K w.1)
                (ResMod (locMap K S₀ w.1) (ResMod (inflMap K hS) (Lev K S (twistK E h) s))) n) x) :=
  rfl

include hα in
/-- The global cochain map `c ↦ θ̄ ∘ c`. Definition. -/
def thetaGlob : GHom (natCx (contCochains (Rz s) (GKS K S₀)
      (ResMod (inflMap K hS) (Lev K S (twistK E h) s))))
    (natCx (contCochains (Rz s) (GKS K S₀) (thetaMs E s sh hsh hsh0 π ψ))) :=
  thetaCoefGHom (thetaRes hS E s sh hsh hsh0 hFullE π ψ hFullW v₀)
    (thetaRes_continuous hS E s sh hsh hsh0 hFullE π ψ hFullW v₀)
    (thetaRes_smul hS E s sh hsh hsh0 hFullE π ψ hFullW v₀ hα)

omit [TopologicalSpace (Acoef s)] [DiscreteTopology (Acoef s)] [Finite Δ]
  [IsOpenKer (alphaShap sh hsh hsh0 π)] [TopologicalSpace (StageRing s)]
  [DiscreteTopology (StageRing s)] in
/-- **Restriction to a place commutes with `θ̄ ∘ −`.** PROVED. -/
theorem thetaGlob_res (w : Places K S₀) (i : ℤ) (a : (natCx (contCochains (Rz s) (GKS K S₀)
      (ResMod (inflMap K hS) (Lev K S (twistK E h) s)))).X i) :
    (natHom (resCochains (k := Rz s) (M := thetaMs E s sh hsh hsh0 π ψ) (locMap K S₀ w.1))).f i
        i rfl ((thetaGlob hS E s sh hsh hsh0 hFullE π ψ hFullW v₀ hα).f i i rfl a) =
      (thetaLoc hS E s sh hsh hsh0 hFullE π ψ hFullW v₀ hα w).f i i rfl
        ((natHom (resCochains (k := Rz s) (M := ResMod (inflMap K hS) (Lev K S (twistK E h) s))
          (locMap K S₀ w.1))).f i i rfl a) := by
  match i, a with
  | Int.ofNat _, _ => rfl
  | Int.negSucc _, _ => exact Subsingleton.elim (α := PUnit) _ _

variable (place : Empty × Bool → Places K S₀)
  (X : (j : Empty × Bool) → TopRep.{0} (StageRing s)
    (ZInQ.Contrib.CloudB3RC53.RankCounts.GUr K (place j).1))
  (EU : ∀ j, ZInQ.Manuscript.RC.Limits.SplitInclusion
    (genuineUq K S₀ (StageRing s) (place j) (X j))
    (genuineLq K S₀ (StageRing s) (MinS (Set.Subset.refl S₀) E s (alphaStage s sh hsh hsh0 π ψ))
      (place j)))
  (ΔL : GaloisLocalConditions K S (Rz s) (Lev K S (twistK E h) s))

/-- The new Selmer data of the support change `S ⊆ S₀` with coefficients `E_W(K_S)[2^s]`.
Definition. -/
abbrev thetaDp : SelData (Rz s) :=
  (galoisSupportDataUr K hS (Rz s) (Lev K S (twistK E h) s) ΔL).Dp

include hα in
/-- **The global transport** `c ↦ θ̄ ∘ c`. Definition. -/
def thetaSelG : GHom (thetaDp hS E s ΔL).G (resData E s sh hsh hsh0 hFullE π ψ P hΨ place X EU).G :=
  thetaGlob hS E s sh hsh hsh0 hFullE π ψ hFullW v₀ hα

theorem thetaSelG_bijective (n : ℤ) : Function.Bijective
    ((thetaSelG hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU ΔL).f n n rfl) :=
  thetaCoefGHom_bijective _ _ _
    (thetaBar_bijective E h hFullW s hFullE sh hsh hsh0 _ v₀ (NeZero.ne s)) n

include hα in
/-- **The local transport**: `θ̄ ∘ −` at the old and the new places, reindexed to the places of
`S₀`. Definition. -/
def thetaSelL : GHom (thetaDp hS E s ΔL).L (resData E s sh hsh hsh0 hFullE π ψ P hΨ place X EU).L :=
  ghomComp (prodMapG
      (piMap fun v : Places K S =>
        thetaLoc hS E s sh hsh hsh0 hFullE π ψ hFullW v₀ hα ⟨v.1, hS v.2⟩)
      (piMap fun q : NewPlaces K S S₀ =>
        thetaLoc hS E s sh hsh hsh0 hFullE π ψ hFullW v₀ hα ⟨q.1, q.2.1⟩))
    (reIdx hS (localCx (Rz s) (GKS K S₀) (presGv K S₀ S₀ place) (presLoc K S₀ S₀ place)
      (thetaMs E s sh hsh hsh0 π ψ)))

/-- The local transport at an old place. PROVED. -/
theorem thetaSelL_old (w : Places K S₀) (hw : w.1 ∈ S) (n : ℤ) (x : (thetaDp hS E s ΔL).L.X n) :
    ((thetaSelL hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU ΔL).f n n rfl x)
        (.inl w) =
      (thetaLoc hS E s sh hsh hsh0 hFullE π ψ hFullW v₀ hα w).f n n rfl (x.1 ⟨w.1, hw⟩) :=
  reIdx_old hS _ n _ w hw

/-- The local transport at a new place. PROVED. -/
theorem thetaSelL_new (w : Places K S₀) (hw : w.1 ∉ S) (n : ℤ) (x : (thetaDp hS E s ΔL).L.X n) :
    ((thetaSelL hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU ΔL).f n n rfl x)
        (.inl w) =
      (thetaLoc hS E s sh hsh hsh0 hFullE π ψ hFullW v₀ hα w).f n n rfl (x.2 ⟨w.1, w.2, hw⟩) :=
  reIdx_new hS _ n _ w hw

/-- **The local transport is bijective in every degree.** PROVED. -/
theorem thetaSelL_bijective (n : ℤ) : Function.Bijective
    ((thetaSelL hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU ΔL).f n n rfl) :=
  (reIdx_bijective hS _ n).comp (thetaProdMapG_bijective _ _
    (thetaPiMap_bijective _ fun _ =>
      thetaLoc_bijective hS E s sh hsh hsh0 hFullE π ψ hFullW v₀ hα _)
    (thetaPiMap_bijective _ fun _ =>
      thetaLoc_bijective hS E s sh hsh hsh0 hFullE π ψ hFullW v₀ hα _)
    n)

/-- **The transport commutes with restriction**: `res ∘ θ̄ = θ̄ ∘ res`. PROVED. -/
theorem thetaSel_hres (i j : ℤ) (hij : i = j) (a : (thetaDp hS E s ΔL).G.X i) :
    (resData E s sh hsh hsh0 hFullE π ψ P hΨ place X EU).res.f i j hij
        ((thetaSelG hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU ΔL).f i i rfl a) =
      (thetaSelL hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU ΔL).f j j rfl
        ((thetaDp hS E s ΔL).res.f i j hij a) := by
  subst hij
  funext w
  rcases w with w₀ | j
  · by_cases hw : w₀.1 ∈ S
    · exact (thetaGlob_res hS E s sh hsh hsh0 hFullE π ψ hFullW v₀ hα w₀ i a).trans
        (thetaSelL_old hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU ΔL w₀ hw i
          ((thetaDp hS E s ΔL).res.f i i rfl a)).symm
    · exact (thetaGlob_res hS E s sh hsh hsh0 hFullE π ψ hFullW v₀ hα w₀ i a).trans
        (thetaSelL_new hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU ΔL w₀ hw i
          ((thetaDp hS E s ΔL).res.f i i rfl a)).symm
  · exact j.1.elim

/-- The stage conditions, reindexed by the old and the new places. Definition. -/
abbrev thetaU : GCx (Rz s) :=
  reSrc hS (residualConditions (StageRing s) (Rz s) (GKS K S₀) (presGv K S₀ S₀ place)
    (presLoc K S₀ S₀ place) _ (stConds E s sh hsh hsh0 hFullE π ψ P hΨ place X EU)).U

/-- **The reindexing of the stage conditions.** Definition. -/
def reU : GHom (thetaU hS E s sh hsh hsh0 hFullE π ψ P hΨ place X EU)
    (resData E s sh hsh hsh0 hFullE π ψ P hΨ place X EU).U :=
  reIdx hS _

omit [(twistK E h).IsElliptic] in
theorem reU_old (n : ℤ) (y : (thetaU hS E s sh hsh hsh0 hFullE π ψ P hΨ place X EU).X n)
    (w : Places K S₀) (hw : w.1 ∈ S) :
    ((reU hS E s sh hsh hsh0 hFullE π ψ P hΨ place X EU).f n n rfl y) (.inl w) = y.1 ⟨w.1, hw⟩ :=
  reIdx_old hS _ n y w hw

omit [(twistK E h).IsElliptic] in
theorem reU_new (n : ℤ) (y : (thetaU hS E s sh hsh hsh0 hFullE π ψ P hΨ place X EU).X n)
    (w : Places K S₀) (hw : w.1 ∉ S) :
    ((reU hS E s sh hsh hsh0 hFullE π ψ P hΨ place X EU).f n n rfl y) (.inl w) =
      y.2 ⟨w.1, w.2, hw⟩ :=
  reIdx_new hS _ n y w hw

omit [(twistK E h).IsElliptic] in
theorem reU_bijective (n : ℤ) :
    Function.Bijective ((reU hS E s sh hsh hsh0 hFullE π ψ P hΨ place X EU).f n n rfl) :=
  reIdx_bijective hS _ n

/-- **The Selmer data of the transport source**: the global and the local complexes and the
restriction of the support change, the reindexed stage conditions, and the condition map read
back through the local transport. Definition. -/
def thetaSrc : SelData (Rz s) :=
  ⟨(thetaDp hS E s ΔL).G, thetaU hS E s sh hsh hsh0 hFullE π ψ P hΨ place X EU,
    (thetaDp hS E s ΔL).L, (thetaDp hS E s ΔL).res,
    ghomComp (ghomComp (reU hS E s sh hsh hsh0 hFullE π ψ P hΨ place X EU)
      (resData E s sh hsh hsh0 hFullE π ψ P hΨ place X EU).ι)
      (ghomInv (thetaSelL hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU ΔL)
        (thetaSelL_bijective hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU ΔL))⟩

/-- **The transport as support-change data**: `g = θ̄ ∘ −`, `λ` the local transport, `μ` the
reindexing of the conditions, `r = 0`. Definition. -/
def thetaSelData : SupportChangeData (Rz s) where
  D := thetaSrc hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU ΔL
  Dp := resData E s sh hsh hsh0 hFullE π ψ P hΨ place X EU
  g := thetaSelG hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU ΔL
  lam := thetaSelL hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU ΔL
  mu := reU hS E s sh hsh hsh0 hFullE π ψ P hΨ place X EU
  r := zeroGHom _ _
  hres i j hij a := by
    refine (thetaSel_hres hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU ΔL i j hij
      a).trans ?_
    exact (add_zero _).symm.trans (congrArg (_ + ·) (map_zero _).symm)
  hι i j hij u := by
    subst hij
    exact (ghomInv_apply (thetaSelL hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU ΔL)
      (thetaSelL_bijective hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU ΔL) i _).symm

/-- **The transport `T_θ`** `selCx thetaSrc → selCx (resData …)`,
`(a, u, x) ↦ (θ̄ ∘ a, reindex u, θ̄ ∘ x)`. Definition. -/
def thetaSel : GHom (selCx (thetaSrc hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU ΔL))
    (selCx (resData E s sh hsh hsh0 hFullE π ψ P hΨ place X EU)) :=
  supportMap (thetaSelData hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU ΔL)

/-- The components of `T_θ`. PROVED. -/
theorem thetaSel_apply (n : ℤ) (a : (thetaDp hS E s ΔL).G.X n)
    (u : (thetaU hS E s sh hsh hsh0 hFullE π ψ P hΨ place X EU).X n)
    (x : (thetaDp hS E s ΔL).L.X (n - 1)) :
    (thetaSel hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU ΔL).f n n rfl
        ((a, u, x) : (selCx (thetaSrc hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU
          ΔL)).X n) =
      ((thetaSelG hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU ΔL).f n n rfl a,
        (reU hS E s sh hsh hsh0 hFullE π ψ P hΨ place X EU).f n n rfl u,
        (thetaSelL hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU ΔL).f (n - 1)
          (n - 1) rfl x) := by
  show ((thetaSelG hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU ΔL).f n n rfl a,
      (reU hS E s sh hsh hsh0 hFullE π ψ P hΨ place X EU).f n n rfl u + 0,
      (thetaSelL hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU ΔL).f (n - 1) (n - 1)
        rfl x) = _
  rw [add_zero]

/-- **`T_θ` is bijective in every degree.** PROVED. -/
theorem thetaSel_bijective (n : ℤ) : Function.Bijective
    ((thetaSel hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU ΔL).f n n rfl) := by
  have hG := thetaSelG_bijective hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU ΔL n
  have hU := reU_bijective hS E s sh hsh hsh0 hFullE π ψ P hΨ place X EU n
  have hL := thetaSelL_bijective hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU ΔL
    (n - 1)
  refine ⟨fun c c' hc => ?_, fun c => ?_⟩
  · obtain ⟨a, u, x⟩ := c
    obtain ⟨a', u', x'⟩ := c'
    rw [thetaSel_apply hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU ΔL n a u x,
      thetaSel_apply hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU ΔL n a' u' x']
      at hc
    obtain ⟨e1, e23⟩ := Prod.mk.inj hc
    obtain ⟨e2, e3⟩ := Prod.mk.inj e23
    exact Prod.ext (hG.1 e1) (Prod.ext (hU.1 e2) (hL.1 e3))
  · obtain ⟨b, v, y⟩ := c
    obtain ⟨a, rfl⟩ := hG.2 b
    obtain ⟨u, rfl⟩ := hU.2 v
    obtain ⟨x, rfl⟩ := hL.2 y
    exact ⟨(a, u, x),
      thetaSel_apply hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU ΔL n a u x⟩

/-- **`T_θ` is a cohomology isomorphism.** PROVED. -/
theorem thetaSel_bound :
    GHomBound (thetaSel hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU ΔL) 1 :=
  ghomBound_of_bijective _ (thetaSel_bijective hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα
    place X EU ΔL)

end Theta

end ZInQ.Contrib.OneProof.Ms7Mx.Q2
