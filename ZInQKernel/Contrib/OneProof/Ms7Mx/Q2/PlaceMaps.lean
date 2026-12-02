import ZInQKernel.Contrib.OneProof.Ms7Mx.Q2.ConeOps
import ZInQKernel.Contrib.OneProof.Ms7Mx.Q2.BcIso

/-!
# Q2′, part 23: the condition maps of the stage comparison (piece CP4b2)

Lemma 8.8 (M: tex 3470–3530, 5315–5335). After the support change of the Selmer complex of
`E(K_S)[2^s]` from `S` to `S₀ = S₀(s)` (row R-sup), the local conditions are changed place by
place into the stage conditions read in the fibre `t = 0`:

* above `P` (old places above `2N`): the base-changed Kummer condition into the stage Kummer
  condition, row R-K's map `μ_v` (`muV`);
* at the other old places `v ∈ S ∖ P`: the base-changed Kummer condition into the full condition,
  through `red_v` (`kumBC`), the identification of the local module over `G_{K,S₀}`, the twist
  dictionary `θ̄` on local cochains and `Rz ⊗ C(G_v, M_s) ≅ C(G_v, Rz ⊗ M_s)`;
* at the new places `q ∈ S₀ ∖ S`: the unramified condition into the full condition, through the
  same identifications.

The twist dictionary on local cochains (`θL`, the per-place map `thetaLoc` of the coefficient
transport T_θ) enters as a parameter with its two properties (bijective, values `θ̄ ∘ f`).

* `natHom_bijective_of_inv`, `ghomInv_bijective` (PROVED): bijectivity of the
  identifications.
* `isoFull` (definition), `isoFull_bijective` (PROVED): the full condition at `w ∉ P` read on
  `C(G_w, E(K_S)[2^s])`.
* `fOld`, `fNew`, `fCond` (definitions): the condition maps.
* **`coneBound_fCond`** (PROVED): from rows R-K (above `P`), R-h (at `S ∖ P`) and the
  unramified-to-full bounds at the new places, the cone of `fCond` is killed by a common `μ`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.Q2

open NumberField IsDedekindDomain CategoryTheory
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx GHom SelData selCx)
open ZInQ.Contrib.CloudB3RC53.SelmerDuality (ghomComp)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (gcxBaseChange)
open ZInQ.Contrib.RC53Assist.ResidualFiniteness (BCoef residualConditions localBaseChangeHom
  natCochainsBaseChangeHomOf_bijective)
open ZInQ.Manuscript.RC.SelmerComplex (GKS Gloc locMap inflMap locMap_compat Places NewPlaces
  ResMod natCx contCochains contCochainsMap piCx piMap prodCx prodMapG natHom oldPairMap urCond
  urRes urFactor urFactor_spec)
open ZInQ.Manuscript.RC.CoefModules (KS FullTorsion MinS IsOpenKer quadChar)
open ZInQ.Manuscript.RC.TwistDictionary (twistK)
open ZInQ.Manuscript.RC.LambdaCoef (Lev levTop continuousSMul_lev)
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Manuscript.RC.Wiring (StageRing presGv presLoc stageCompModule)
open ZInQ.Manuscript.RC.KummerMaps (acoefConst isElliptic_localTwist ne_zero_of_sqrt)
open ZInQ.Contrib.OneProof.MsHeegnerStages (Rz)
open ZInQ.Contrib.CloudB3E2.NormCochain (alphaStage alphaShap PsiTrivialAt2N
  isLocallyQuadAt_stage)

/-! ### Bijectivity of the identifications -/

section Bij

variable {k : Type} [CommRing k]

/-- A cochain map with a two-sided inverse is bijective in every degree. PROVED. -/
theorem natHom_bijective_of_inv {A B : CochainComplex (ModuleCat.{0} k) ℕ} (F : A ⟶ B)
    (G : B ⟶ A) (h1 : F ≫ G = 𝟙 A) (h2 : G ≫ F = 𝟙 B) :
    ∀ i : ℤ, Function.Bijective ((natHom F).f i i rfl)
  | Int.ofNat n => by
    have e1 : ∀ x, (G.f n).hom ((F.f n).hom x) = x := fun x => by
      rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, h1]
      rfl
    have e2 : ∀ y, (F.f n).hom ((G.f n).hom y) = y := fun y => by
      rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, h2]
      rfl
    exact ⟨Function.LeftInverse.injective e1, Function.RightInverse.surjective e2⟩
  | Int.negSucc m => by
    refine ⟨fun x y _ => ?_, fun y => ⟨y, ?_⟩⟩
    · exact Subsingleton.elim (α := PUnit) x y
    · exact Subsingleton.elim (α := PUnit) _ _

/-- The inverse of a degreewise bijective chain map is degreewise bijective. PROVED. -/
theorem ghomInv_bijective {C D : GCx k} (f : GHom C D)
    (hf : ∀ n, Function.Bijective (f.f n n rfl)) (n : ℤ) :
    Function.Bijective ((ghomInv f hf).f n n rfl) := by
  have e : ∀ y, (ghomInv f hf).f n n rfl (f.f n n rfl y) = y := fun y =>
    (hf n).1 (ghomInv_apply f hf n _)
  exact ⟨fun x y hxy => by rw [← ghomInv_apply f hf n x, hxy, ghomInv_apply f hf n y],
    fun y => ⟨f.f n n rfl y, e y⟩⟩

/-- A composite of degreewise bijective chain maps is degreewise bijective. PROVED. -/
theorem ghomComp_bijective {A B C : GCx k} (F : GHom A B) (G : GHom B C)
    (hF : ∀ n, Function.Bijective (F.f n n rfl)) (hG : ∀ n, Function.Bijective (G.f n n rfl))
    (n : ℤ) : Function.Bijective ((ghomComp F G).f n n rfl) :=
  (hG n).comp (hF n)

/-- Cone bounds of a case split. PROVED. -/
theorem coneBound_dite {A B : GCx k} {p : Prop} [Decidable p] {f : p → GHom A B}
    {g : ¬p → GHom A B} {μ : k} (hf : ∀ hp, ConeBound (f hp) μ)
    (hg : ∀ hp, ConeBound (g hp) μ) : ConeBound (dite p f g) μ := by
  by_cases hp : p
  · rw [dite_eq_left hp]
    exact hf hp
  · rw [dite_eq_right hp]
    exact hg hp

end Bij

/-! ### The condition maps -/

section Maps

variable {K : Type} [Field K] [NumberField K] {S S₀ : Set (HeightOneSpectrum (𝓞 K))}
  (hS : S ⊆ S₀) (E : WeierstrassCurve K) [E.IsElliptic] (s : ℕ) [NeZero s] (sh : KS K S₀)
  {h : K} (hsh : sh ^ 2 = algebraMap K (KS K S₀) h) (hsh0 : sh ≠ 0)
  (hFullE : FullTorsion K S₀ E (2 ^ s)) [TopologicalSpace (Acoef s)] [DiscreteTopology (Acoef s)]
  {Δ : Type} [CommGroup Δ] [Finite Δ] (π : GKS K S₀ →* Δ) (ψ : Δ →* (Acoef s)ˣ)
  [IsOpenKer (alphaShap sh hsh hsh0 π)] [IsOpenKer (alphaStage s sh hsh hsh0 π ψ)]
  (P : Set (HeightOneSpectrum (𝓞 K))) (hΨ : PsiTrivialAt2N s π ψ P)
  [(twistK E h).IsElliptic] (hFullW : ∀ n : ℕ, FullTorsion K S (twistK E h) (2 ^ n))
  [TopologicalSpace (StageRing s)] [DiscreteTopology (StageRing s)]

attribute [local instance] fibAlgebra stageCompModule
  ZInQ.Manuscript.RC.Wiring.stageComp_smulCommClass ZInQ.Contrib.CloudB3E2.NormCochain.stageIsoA
attribute [local instance] levTop continuousSMul_lev levRz levRz_smulCommClass

variable (place : Empty × Bool → Places K S₀)
  (X : (j : Empty × Bool) → TopRep.{0} (StageRing s)
    (ZInQ.Contrib.CloudB3RC53.RankCounts.GUr K (place j).1))
  (EU : ∀ j, ZInQ.Manuscript.RC.Limits.SplitInclusion
    (ZInQ.Manuscript.RC.Wiring.genuineUq K S₀ (StageRing s) (place j) (X j))
    (ZInQ.Manuscript.RC.Wiring.genuineLq K S₀ (StageRing s)
      (MinS (Set.Subset.refl S₀) E s (alphaStage s sh hsh hsh0 π ψ)) (place j)))

/- The twist dictionary on the local cochains at `w`, `f ↦ θ̄ ∘ f`, between the module
`E^{(h)}(K_S)[2^s]` (read over `G_{K,S₀}` by inflation) and the stage coefficients: a parameter
`θL` (the per-place map of the coefficient transport T_θ), degreewise bijective. -/
variable (θL : ∀ w : Places K S₀, GHom (natCx (contCochains (Rz s) (Gloc K w.1)
      (ResMod (locMap K S₀ w.1) (ResMod (inflMap K hS) (Lev K S (twistK E h) s)))))
    (natCx (contCochains (Rz s) (Gloc K w.1) (ResMod (locMap K S₀ w.1)
      (BCoef (StageRing s) (Rz s) (MinS (Set.Subset.refl S₀) E s
        (alphaStage s sh hsh hsh0 π ψ)))))))
  (hθLb : ∀ w n, Function.Bijective ((θL w).f n n rfl))

open scoped Classical in
/-- **The full condition at `w ∉ P` read on `C(G_w, E^{(h)}(K_S)[2^s])`**: `θ̄ ∘ −`, then
`C(G_w, Rz ⊗ M_s) ≅ Rz ⊗ C(G_w, M_s)`, then the stage condition `condK = full`. Definition. -/
def isoFull (w : Places K S₀) (hP : w.1 ∉ P) :
    GHom (natCx (contCochains (Rz s) (Gloc K w.1) (ResMod (locMap K S₀ w.1)
        (ResMod (inflMap K hS) (Lev K S (twistK E h) s)))))
      (gcxBaseChange (Rz s) ((stConds E s sh hsh hsh0 hFullE π ψ P hΨ place X EU).U (.inl w))) :=
  gcxTr (condK_eq_full_U E s sh hsh hsh0 hFullE π ψ P hΨ w hP)
    (ghomComp (θL w)
      (ghomInv (localBaseChangeHom (StageRing s) (Rz s) (GKS K S₀)
          (fun v : Places K S₀ => Gloc K v.1) (fun v => locMap K S₀ v.1)
          (MinS (Set.Subset.refl S₀) E s (alphaStage s sh hsh hsh0 π ψ)) w)
        (fun n => natCochainsBaseChangeHomOf_bijective (StageRing s) (Rz s) (Gloc K w.1)
          (ResMod (locMap K S₀ w.1) (MinS (Set.Subset.refl S₀) E s
            (alphaStage s sh hsh hsh0 π ψ))) _ _ n)))

omit [(twistK E h).IsElliptic] in
include hθLb in
/-- The full-condition identification is bijective in every degree. PROVED. -/
theorem isoFull_bijective (w : Places K S₀) (hP : w.1 ∉ P) (n : ℤ) :
    Function.Bijective
      ((isoFull hS E s sh hsh hsh0 hFullE π ψ P hΨ place X EU θL w hP).f n n rfl) := by
  unfold isoFull
  exact gcxTr_bijective _ _
    (ghomComp_bijective _ _ (hθLb w) (ghomInv_bijective _ _)) n

/-- **The Kummer condition at an old place, read over `G_{K,S₀}`**: `red_v ∘ (Rz ⊗ i_v)`, then
the module `E^{(h)}(K_S)[2^s]` over the decomposition group through `G_{K,S₀} → G_{K,S}` (the
identity on cochains). Definition. -/
def kumOld (v : Places K S) :
    GHom ((kumBC (twistK E h) hFullW s).U v)
      (natCx (contCochains (Rz s) (Gloc K v.1) (ResMod (locMap K S₀ v.1)
        (ResMod (inflMap K hS) (Lev K S (twistK E h) s))))) :=
  ghomComp ((kumBC (twistK E h) hFullW s).i v)
    (natHom (oldPairMap (k := Rz s) (infl := inflMap K hS)
      (Gv := fun v : Places K S => Gloc K v.1) (loc := fun v => locMap K S v.1)
      (loc' := fun v => locMap K S₀ v.1) (M := Lev K S (twistK E h) s)
      (fun v g => locMap_compat K hS v.1 g) v))

/-- **The unramified condition at a new place `q`**: inflation along `G_q → G_q/I_q` into the
local cochains of `E^{(h)}(K_S)[2^s]` (read over `G_{K,S₀}`). Definition. -/
def urInfl (q : NewPlaces K S S₀) :
    GHom (natCx (contCochains (Rz s) (ZInQ.Contrib.CloudB3RC53.RankCounts.GUr K q.1)
        (ResMod (urFactor K q) (Lev K S (twistK E h) s))))
      (natCx (contCochains (Rz s) (Gloc K q.1) (ResMod (locMap K S₀ q.1)
        (ResMod (inflMap K hS) (Lev K S (twistK E h) s))))) :=
  natHom (urCond (k := Rz s) (infl := inflMap K hS)
    (Gq := fun q : NewPlaces K S S₀ => Gloc K q.1) (locq := fun q => locMap K S₀ q.1)
    (Gur := fun q : NewPlaces K S S₀ => ZInQ.Contrib.CloudB3RC53.RankCounts.GUr K q.1)
    (π := fun q => urRes K q.1) (ψ := fun q => urFactor K q) (M := Lev K S (twistK E h) s)
    (fun q g => (locMap_compat K hS q.1 g).trans (urFactor_spec K q g)) q)

open scoped Classical in
/-- **The condition map at an old place `v ∈ S`**: row R-K's `μ_v` above `P`; elsewhere the
Kummer condition into the full condition. Definition. -/
def fOld (v : Places K S) :
    GHom ((kumBC (twistK E h) hFullW s).U v)
      ((residualConditions (StageRing s) (Rz s) (GKS K S₀) (presGv K S₀ S₀ place)
        (presLoc K S₀ S₀ place) _ (stConds E s sh hsh hsh0 hFullE π ψ P hΨ place X EU)).U
          (.inl ⟨v.1, hS v.2⟩)) :=
  if hP : v.1 ∈ P then
    haveI := isElliptic_localTwist E (ne_zero_of_sqrt sh hsh hsh0) v.1
    gcxTr (condK_eq_kum_U E s sh hsh hsh0 hFullE π ψ P hΨ ⟨v.1, hS v.2⟩ hP)
      (muV E s sh hsh hsh0 hFullE π ψ hFullW ⟨v.1, hS v.2⟩
        (isLocallyQuadAt_stage s sh hsh hsh0 π ψ hΨ v.1 hP))
  else
    ghomComp (kumOld hS E s hFullW v)
      (isoFull hS E s sh hsh hsh0 hFullE π ψ P hΨ place X EU θL ⟨v.1, hS v.2⟩ hP)

/-- **The condition map at a new place `q ∈ S₀ ∖ S`**: the unramified condition into the full
condition. Definition. -/
def fNew (hPS : P ⊆ S) (q : NewPlaces K S S₀) :
    GHom (natCx (contCochains (Rz s) (ZInQ.Contrib.CloudB3RC53.RankCounts.GUr K q.1)
        (ResMod (urFactor K q) (Lev K S (twistK E h) s))))
      ((residualConditions (StageRing s) (Rz s) (GKS K S₀) (presGv K S₀ S₀ place)
        (presLoc K S₀ S₀ place) _ (stConds E s sh hsh hsh0 hFullE π ψ P hΨ place X EU)).U
          (.inl ⟨q.1, q.2.1⟩)) :=
  ghomComp (urInfl hS E s q)
    (isoFull hS E s sh hsh hsh0 hFullE π ψ P hΨ place X EU θL ⟨q.1, q.2.1⟩
      (fun hP => q.2.2 (hPS hP)))

/-- **The condition map** of the comparison: old places, then new places. Definition. -/
def fCond (hPS : P ⊆ S) :
    GHom (prodCx (piCx (kumBC (twistK E h) hFullW s).U)
        (piCx fun q : NewPlaces K S S₀ => natCx (contCochains (Rz s)
          (ZInQ.Contrib.CloudB3RC53.RankCounts.GUr K q.1)
          (ResMod (urFactor K q) (Lev K S (twistK E h) s)))))
      (prodCx (piCx fun v : Places K S => (residualConditions (StageRing s) (Rz s) (GKS K S₀)
          (presGv K S₀ S₀ place) (presLoc K S₀ S₀ place) _
          (stConds E s sh hsh hsh0 hFullE π ψ P hΨ place X EU)).U (.inl ⟨v.1, hS v.2⟩))
        (piCx fun q : NewPlaces K S S₀ => (residualConditions (StageRing s) (Rz s) (GKS K S₀)
          (presGv K S₀ S₀ place) (presLoc K S₀ S₀ place) _
          (stConds E s sh hsh hsh0 hFullE π ψ P hΨ place X EU)).U (.inl ⟨q.1, q.2.1⟩))) :=
  prodMapG (piMap (fOld hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW place X EU θL))
    (piMap (fNew hS E s sh hsh hsh0 hFullE π ψ P hΨ place X EU θL hPS))

open scoped Classical in
include hθLb in
/-- **The cone of the condition map is killed by `μ`**, from row R-K above `P` (bound `1`),
row R-h at `S ∖ P` and the unramified-to-full bounds at the new places (all at most `μ`).
PROVED. -/
theorem coneBound_fCond (hPS : P ⊆ S) (μ : Rz s)
    (hRK : ∀ (v : Places K S) (hP : v.1 ∈ P),
      haveI := isElliptic_localTwist E (ne_zero_of_sqrt sh hsh hsh0) v.1
      GHomBound (muV E s sh hsh hsh0 hFullE π ψ hFullW ⟨v.1, hS v.2⟩
        (isLocallyQuadAt_stage s sh hsh hsh0 π ψ hΨ v.1 hP)) 1)
    (hRh : ∀ v : Places K S, v.1 ∉ P → ConeBound (kumOld hS E s hFullW v) μ)
    (hRm : ∀ q : NewPlaces K S S₀, ConeBound (urInfl hS E s (h := h) q) μ) :
    ConeBound (fCond hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW place X EU θL hPS) μ := by
  refine coneBound_prodMapG (coneBound_piMap _ fun v => ?_) (coneBound_piMap _ fun q => ?_)
  · unfold fOld
    refine coneBound_dite (fun hP => ?_) (fun hP => ?_)
    · exact coneBound_gcxTr _ _ ((ConeBound.one_of_bound_one (hRK v hP)).of_dvd (one_dvd μ))
    · exact (hRh v hP).comp_bij_right _
        (isoFull_bijective hS E s sh hsh hsh0 hFullE π ψ P hΨ place X EU θL hθLb _ hP)
  · exact (hRm q).comp_bij_right _
      (isoFull_bijective hS E s sh hsh hsh0 hFullE π ψ P hΨ place X EU θL hθLb _ _)

end Maps

end ZInQ.Contrib.OneProof.Ms7Mx.Q2
