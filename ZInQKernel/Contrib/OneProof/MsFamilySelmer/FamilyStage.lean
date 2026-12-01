import ZInQKernel.Contrib.OneProof.MsFamilySelmer.FamilyModule
import ZInQKernel.Contrib.OneProof.MsFamilySelmer.FamilyUnramified

/-!
# The family support complexes at one stage and their sign specialisations

Manuscript `diophantine_zq.tex`: tex 2720–2741 ("For a fixed binary group `G`, use `A_i[G]` and
the universal quadratic character"), Definition `ex:arith-data` (tex 2744–2758: one real sign and
common local squareclasses at `2N`, so the universal varying quadratic character is trivial at
`2N`), tex 2789–2794 (`R_i = A_i[G]`, `α_i = χ_0 ε Ψ_i`), tex 3430–3440 ("every sign character
evaluates the universal character `ε` trivially on `G_{K_v}` ... The `A_i[G]` Kummer condition and
its null-homotopy are consequently derived scalar extensions of the fixed local data"),
tex 3455–3498 (support comparisons, unramified conditions at the chain places).

For a staged presentation `P` at an address `x`, a stage `s` and a FAMILY CHARACTER
`αG : G_{K,S₀ s} → (A_s[G])^×` (a parameter, with open kernel), with

* `SpecHyp P s αG`: the sign evaluation at `x` takes `αG` to the address character `χ_{h_x} Ψ_s`;
* `Loc2NHyp P s αG`: on the decomposition groups above `2N` (the Kummer places `P.Pk`), `αG` is the
  scalar character `χ_{h_x} Ψ_s` pushed into `A_s[G]` (the text's `ε|_{G_{K_v}} = 1`, tex 3434–3436),

this file builds over the family stage ring `R[G] = (StageRing s)[G]`:

* `famCondsG`: the family old local conditions — at a Kummer place the scalar extension
  `R[G] ⊗_R U_v` of the address condition with its comparison map `kappaHom` into the family local
  cochains (tex 3430–3440), the full (relaxed) condition at the other old places;
* `famXG`, `famEUG`: the family unramified representations at the chain places and the splits of
  their genuine inflations (`exists_genuineSplitsS` at the self-injective ring `R[G]`; the
  injectivity of `R[G]` over itself is an instance hypothesis);
* **`famCxG P s αG T`**: the family support complexes `suppCxS` over `R[G]`;
* **`famSpec P s αG hspec hloc T`**: the specialisation chain map `famCxG T → stagedCx P s T`,
  semilinear along `signEval (sgnChar x) : R[G] → R` (a map of `R[G]`-complexes into the address
  complex restricted along the sign evaluation): `signEval ⊗ id` on the global and local cochains,
  `r ⊗ u ↦ signEval(r) u` on the scalar-extended Kummer conditions, and `signEval ⊗ id` on the
  unramified complexes. PROVED a chain map (`GSHom`).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.MsFamilySelmer

open NumberField IsDedekindDomain TensorProduct CategoryTheory
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Central ZInQ.Manuscript.RC.Wiring
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CommonCoordinate
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.LambdaCoef
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Manuscript.RC.Determinant (SignGroup sgnChar signEval_single)
open ZInQ.Contrib.CloudB3RC53.Duality (baseChangeAct baseChangeAct_tmul)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.UnramifiedComplex
  ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Contrib.CloudB3RC53.SelmerDuality (idGHom)
open ZInQ.Manuscript.RC.Limits (SplitInclusion)
open ZInQ.Contrib.CloudB3E2.NormCochain (stageCondsK condK)

open scoped PowerSeries.WithPiTopology

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

/-! ### Generic helpers -/

/-- Composition of relation-indexed chain maps. Kind: definition. -/
def ghomComp {k : Type} [CommRing k] {X Y Z : GCx k} (g : GHom Y Z) (f : GHom X Y) :
    GHom X Z where
  f i j h := (g.f j j rfl).comp (f.f i j h)
  comm i i₁ j j₁ hij h₁ h₂ hj x := by
    change g.f j₁ j₁ rfl (f.f i₁ j₁ hj (X.d i i₁ h₁ x)) = Z.d j j₁ h₂ (g.f j j rfl (f.f i j hij x))
    rw [f.comm i i₁ j j₁ hij h₁ h₂ hj x, g.comm j j₁ j j₁ rfl h₂ h₂ rfl]

theorem ghomComp_f {k : Type} [CommRing k] {X Y Z : GCx k} (g : GHom Y Z) (f : GHom X Y)
    (n : ℤ) (x : X.X n) : (ghomComp g f).f n n rfl x = g.f n n rfl (f.f n n rfl x) := rfl

/-- The coefficientwise scalar inclusion `A_s ⊗_ℤ T → A_s[G] ⊗_ℤ T`. Kind: definition. -/
def iotaT {s b : ℕ} (T : Type) [AddCommGroup T] : Acoef s ⊗[ℤ] T →ₗ[ℤ] FamRingA s b ⊗[ℤ] T :=
  LinearMap.rTensor T (algebraMap (Acoef s) (FamRingA s b)).toAddMonoidHom.toIntLinearMap

theorem iotaT_tmul {s b : ℕ} (T : Type) [AddCommGroup T] (a : Acoef s) (t : T) :
    iotaT (b := b) T (a ⊗ₜ t) = algebraMap (Acoef s) (FamRingA s b) a ⊗ₜ t := rfl

theorem iotaT_smul {s b : ℕ} (T : Type) [AddCommGroup T] (a : Acoef s) (m : Acoef s ⊗[ℤ] T) :
    iotaT (b := b) T (a • m) = algebraMap (Acoef s) (FamRingA s b) a • iotaT T m := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | tmul c t =>
    rw [TensorProduct.smul_tmul', iotaT_tmul, iotaT_tmul, smul_eq_mul, map_mul,
      TensorProduct.smul_tmul', smul_eq_mul]
  | add m m' hm hm' => rw [smul_add, map_add, hm, hm', map_add, smul_add]

theorem iotaT_baseChange {s b : ℕ} (T : Type) [AddCommGroup T] {G : Type} [Group G]
    [DistribMulAction G T] (g : G) (m : Acoef s ⊗[ℤ] T) :
    iotaT (b := b) T (baseChangeAct (Acoef s) T g m) =
      baseChangeAct (FamRingA s b) T g (iotaT T m) := by
  induction m using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a t => rw [baseChangeAct_tmul, iotaT_tmul, iotaT_tmul, baseChangeAct_tmul]
  | add m m' hm hm' => rw [map_add, map_add, hm, hm', map_add, map_add]

theorem specT_iotaT {s b : ℕ} (T : Type) [AddCommGroup T] (χ : SignGroup b →* ℤˣ)
    (m : Acoef s ⊗[ℤ] T) : specT T χ (iotaT (b := b) T m) = m := by
  induction m using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a t => rw [iotaT_tmul, specT_tmul, signEval_algebraMap]
  | add m m' hm hm' => rw [map_add, map_add, hm, hm']

theorem famRingEquiv_algebraMap (s b : ℕ) (r : StageRing s) :
    famRingEquiv s b (algebraMap (StageRing s) (FamRing s b) r) =
      algebraMap (Acoef s) (FamRingA s b) (Limits.stageEquiv s r) := by
  rw [MonoidAlgebra.coe_algebraMap, MonoidAlgebra.coe_algebraMap]
  exact famRingEquiv_single s b 1 _

/-- **The sign evaluation of the stage ring at an address** `signEval (sgnChar x) :
(StageRing s)[G] → StageRing s` (tex 2789–2794). Kind: definition. -/
abbrev sgnEv {b : ℕ} (x : Addr b) (s : ℕ) :
    @AlgHom (StageRing s) (FamRing s b) (StageRing s) _
      (@CommSemiring.toSemiring _ (@CommRing.toCommSemiring _ MonoidAlgebra.commRing)) _ _ _ :=
  Determinant.signEval (O := StageRing s) (sgnChar x)

/-! ### The data of the family at a stage -/

section Family

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ) (s : ℕ) (αG : GKS C.K (P.S₀ s) →* (FamRingA s Fam.b)ˣ)

/-- **The triviality of the family character's sign part above `2N`** (tex 2753–2755,
3432–3436): on the decomposition groups at the Kummer places `P.Pk` (the places above `2N`) the
family character is the scalar character `χ_{h_x} Ψ_s` pushed into `A_s[G]` (the text's
`ε|_{G_{K_v}} = 1`; the shape of the universal-character construction's `famChar_eq_scalar`).
Kind: definition (Prop). -/
def Loc2NHyp : Prop :=
  ∀ v : Places C.K (P.S₀ s), v.1 ∈ P.Pk → ∀ g : Gloc C.K v.1,
    αG (locMap C.K (P.S₀ s) v.1 g) =
      Units.map (algebraMap (Acoef s) (FamRingA s Fam.b)).toMonoidHom
        (P.alphaF s s (locMap C.K (P.S₀ s) v.1 g))

/-- The specialisation commutes with `G_{K,S₀ s}` on the uninflated modules. Kind: PROVED. -/
theorem specT_act (hspec : SpecHyp P s αG) (τ : GKS C.K (P.S₀ s))
    (m : FamRingA s Fam.b ⊗[ℤ] TorsS C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K) ((2 ^ s : ℕ) : ℤ)) :
    specT _ (sgnChar x) (CoefMod.act (FamRingA s Fam.b) αG _ τ m) =
      CoefMod.act (Acoef s) (P.alphaF s s) _ τ (specT _ (sgnChar x) m) := by
  have hτ : Determinant.signEval (O := Acoef s) (sgnChar x)
      ((αG τ : (FamRingA s Fam.b)ˣ) : FamRingA s Fam.b) =
      ((P.alphaF s s τ : (Acoef s)ˣ) : Acoef s) := by
    rw [← hspec τ]; rfl
  change specT _ (sgnChar x) (((αG τ : (FamRingA s Fam.b)ˣ) : FamRingA s Fam.b) •
      baseChangeAct (FamRingA s Fam.b) _ τ m) =
    ((P.alphaF s s τ : (Acoef s)ˣ) : Acoef s) • baseChangeAct (Acoef s) _ τ (specT _ (sgnChar x) m)
  rw [specT_smul, specT_baseChange, hτ]

/-- **The specialisation on a restricted module** `ResMod ψ`, as a semilinear map
(the identity on the underlying map `specM`). Kind: definition. -/
def specRes {H : Type} [Group H] [TopologicalSpace H] (ψ : H →ₜ* GKS C.K (P.S s)) :
    ResMod ψ (famMG P s αG) →ₛₗ[(sgnEv x s).toRingHom] ResMod ψ (famM P s s) where
  toFun m := specM P s αG m
  map_add' m m' := map_add (specM P s αG) m m'
  map_smul' r m := LinearMap.map_smulₛₗ (specM P s αG) r m

theorem specRes_smul (hspec : SpecHyp P s αG) {H : Type} [Group H] [TopologicalSpace H]
    (ψ : H →ₜ* GKS C.K (P.S s)) (g : H) (m : ResMod ψ (famMG P s αG)) :
    specRes P s αG ψ (g • m) = g • specRes P s αG ψ m :=
  specM_smul_galois P s αG hspec (ψ g) m

/-- **The scalar inclusion `famM P s s → famMG`** (`a ⊗ t ↦ a ⊗ t`, `A_s ⊂ A_s[G]`), semilinear
along `R → R[G]`. Kind: definition. -/
def kumIota {H : Type} [Group H] [TopologicalSpace H] (ψ : H →ₜ* GKS C.K (P.S s)) :
    ResMod ψ (famM P s s) →ₛₗ[algebraMap (StageRing s) (FamRing s Fam.b)]
      ResMod ψ (famMG P s αG) where
  toFun m := iotaT (b := Fam.b) _ m
  map_add' m m' := map_add _ m m'
  map_smul' r m := by
    change iotaT (b := Fam.b) _ (Limits.stageEquiv s r •
        (show Acoef s ⊗[ℤ] TorsS C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K) ((2 ^ s : ℕ) : ℤ) from m)) =
      famRingEquiv s Fam.b (algebraMap (StageRing s) (FamRing s Fam.b) r) • iotaT (b := Fam.b) _ m
    rw [iotaT_smul, famRingEquiv_algebraMap]

theorem specRes_kumIota {H : Type} [Group H] [TopologicalSpace H] (ψ : H →ₜ* GKS C.K (P.S s))
    (m : ResMod ψ (famM P s s)) : specRes P s αG ψ (kumIota P s αG ψ m) = m :=
  specT_iotaT _ (sgnChar x) m

/-- The scalar inclusion is equivariant for a decomposition group above `2N` (`Loc2NHyp`).
Kind: PROVED. -/
theorem kumIota_smul (hloc : Loc2NHyp P s αG) (v : Places C.K (P.S₀ s)) (hv : v.1 ∈ P.Pk)
    (g : Gloc C.K v.1) (m : ResMod (locMap C.K (P.S s) v.1) (famM P s s)) :
    kumIota P s αG (locMap C.K (P.S s) v.1) (g • m) =
      g • kumIota P s αG (locMap C.K (P.S s) v.1) m := by
  set τ := inflMap C.K (P.hS s) (locMap C.K (P.S s) v.1 g)
  have hτ' : τ = locMap C.K (P.S₀ s) v.1 g := locMap_compat C.K (P.hS s) v.1 g
  have hτ : ((αG τ : (FamRingA s Fam.b)ˣ) : FamRingA s Fam.b) =
      algebraMap (Acoef s) (FamRingA s Fam.b) ((P.alphaF s s τ : (Acoef s)ˣ) : Acoef s) := by
    rw [hτ', hloc v hv g]; rfl
  change iotaT (b := Fam.b) _ (((P.alphaF s s τ : (Acoef s)ˣ) : Acoef s) •
      baseChangeAct (Acoef s) _ τ (show Acoef s ⊗[ℤ] TorsS C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K)
        ((2 ^ s : ℕ) : ℤ) from m)) =
    ((αG τ : (FamRingA s Fam.b)ˣ) : FamRingA s Fam.b) • baseChangeAct (FamRingA s Fam.b) _ τ
      (iotaT (b := Fam.b) _ m)
  rw [iotaT_smul, iotaT_baseChange, hτ]

/-! ### The family old local conditions -/

variable [IsOpenKer αG]

/-- **The family Kummer condition at a place above `2N`** (tex 3430–3440): the scalar extension
`R[G] ⊗_R U_v` of the address condition `famConds P s s` at `v`, mapped to the family local
cochains by `kappaHom` (the comparison `R[G] ⊗_R C^•(G_v, M) → C^•(G_v, R[G] ⊗ M)`) after the
scalar extension of the address map `U_v → C^•(G_v, M)`. Kind: definition. -/
abbrev bcCond (hloc : Loc2NHyp P s αG) (v : Places C.K (P.S₀ s)) (hv : v.1 ∈ P.Pk) :
    CondAt C.K (P.S s) (FamRing s Fam.b) (famMG P s αG) ⟨v.1, P.hS s v.2⟩ :=
  ⟨bcCx (B := FamRing s Fam.b) ((famConds P s s).U v),
    ghomComp (kappaHom (kumIota P s αG (locMap C.K (P.S s) v.1)) (kumIota_smul P s αG hloc v hv))
      (bcHom ((famConds P s s).i v))⟩

open scoped Classical in
/-- **The family old condition at `v ∈ S₀ s`** (tex 2743–2760, 3430–3440): the scalar extension of
the address condition at the Kummer places, the full (relaxed) condition elsewhere.
Kind: definition. -/
def famCondAt (hloc : Loc2NHyp P s αG) (v : Places C.K (P.S₀ s)) :
    CondAt C.K (P.S s) (FamRing s Fam.b) (famMG P s αG) ⟨v.1, P.hS s v.2⟩ :=
  if hv : v.1 ∈ P.Pk then bcCond P s αG hloc v hv
  else fullAt C.K (P.S s) (FamRing s Fam.b) (famMG P s αG) ⟨v.1, P.hS s v.2⟩

/-- **The family old local conditions** over `R[G]` (tex 2743–2760, 3430–3440).
Kind: definition. -/
def famCondsG (hloc : Loc2NHyp P s αG) :
    LocalConditions (FamRing s Fam.b) (GKS C.K (P.S s))
      (fun v : Places C.K (P.S₀ s) => Gloc C.K v.1) (fun v => locMap C.K (P.S s) v.1)
      (famMG P s αG) where
  U v := (famCondAt P s αG hloc v).U
  i v := (famCondAt P s αG hloc v).i

omit [IsOpenKer αG] in
/-- **The address conditions are full away from the Kummer places** (tex 2743–2760): at
`v ∉ P.Pk` the condition of `famConds P s s` is `fullAt` (at the zero stage all conditions are
relaxed). Kind: PROVED. -/
theorem famConds_full (v : Places C.K (P.S₀ s)) (hv : v.1 ∉ P.Pk) :
    (⟨(famConds P s s).U v, (famConds P s s).i v⟩ :
      CondAt C.K (P.S s) (StageRing s) (famM P s s) ⟨v.1, P.hS s v.2⟩) =
      fullAt C.K (P.S s) (StageRing s) (famM P s s) ⟨v.1, P.hS s v.2⟩ := by
  cases s with
  | zero => rfl
  | succ s' =>
    simp only [famConds, stageCondsK, condK]
    rw [dif_neg hv]

/-- **The local cochain specialisation at a place**: `signEval ⊗ id` on the continuous cochains of
the decomposition group (tex 3426–3440). Kind: definition. -/
abbrev specLoc (hspec : SpecHyp P s αG) (w : Places C.K (P.S s)) :
    GSHom (sgnEv x s).toRingHom
      (locAt C.K (P.S s) (FamRing s Fam.b) (famMG P s αG) w)
      (locAt C.K (P.S s) (StageRing s) (famM P s s) w) :=
  natSHom (B := FamRing s Fam.b) (A := StageRing s) (G := Gloc C.K w.1)
    (M := ResMod (locMap C.K (P.S s) w.1) (famMG P s αG))
    (N := ResMod (locMap C.K (P.S s) w.1) (famM P s s)) (sgnEv x s).toRingHom
    (specRes P s αG (locMap C.K (P.S s) w.1)) (specRes_smul P s αG hspec (locMap C.K (P.S s) w.1))

/-- The specialisation at a full place, for a condition equal to `fullAt`. Kind: definition. -/
def fullSpec (hspec : SpecHyp P s αG) (w : Places C.K (P.S s))
    (c : CondAt C.K (P.S s) (StageRing s) (famM P s s) w)
    (hc : c = fullAt C.K (P.S s) (StageRing s) (famM P s s) w) :
    Σ' F : GSHom (sgnEv x s).toRingHom
        (fullAt C.K (P.S s) (FamRing s Fam.b) (famMG P s αG) w).U c.U,
      ∀ n x, (specLoc P s αG hspec w).f n
          ((fullAt C.K (P.S s) (FamRing s Fam.b) (famMG P s αG) w).i.f n n rfl x) =
        c.i.f n n rfl (F.f n x) := by
  subst hc
  exact ⟨specLoc P s αG hspec w, fun _ _ => rfl⟩

/-- Transport of a specialisation along an equality of family conditions. Kind: definition. -/
def transportSpec (hspec : SpecHyp P s αG) (w : Places C.K (P.S s))
    (c c' : CondAt C.K (P.S s) (FamRing s Fam.b) (famMG P s αG) w) (h : c = c')
    (U' : GCx (StageRing s)) (i' : GHom U' (locAt C.K (P.S s) (StageRing s) (famM P s s) w))
    (F : Σ' F : GSHom (sgnEv x s).toRingHom c'.U U',
      ∀ n x, (specLoc P s αG hspec w).f n (c'.i.f n n rfl x) = i'.f n n rfl (F.f n x)) :
    Σ' F : GSHom (sgnEv x s).toRingHom c.U U',
      ∀ n x, (specLoc P s αG hspec w).f n (c.i.f n n rfl x) = i'.f n n rfl (F.f n x) := by
  subst h
  exact F

/-- The specialisation of a scalar-extended Kummer condition (tex 3430–3440). Kind: definition
(with its PROVED compatibility). -/
def bcSpecPack (hspec : SpecHyp P s αG) (hloc : Loc2NHyp P s αG) (v : Places C.K (P.S₀ s))
    (hv : v.1 ∈ P.Pk) :
    Σ' F : GSHom (sgnEv x s).toRingHom (bcCond P s αG hloc v hv).U ((famConds P s s).U v),
      ∀ n x, (specLoc P s αG hspec ⟨v.1, P.hS s v.2⟩).f n
          ((bcCond P s αG hloc v hv).i.f n n rfl x) = ((famConds P s s).i v).f n n rfl (F.f n x) :=
  ⟨bcSpec (B := FamRing s Fam.b) (sgnEv x s) ((famConds P s s).U v), fun n y => by
    have h1 := kappa_spec (A := StageRing s) (B := FamRing s Fam.b) (G := Gloc C.K v.1)
      (M₀ := ResMod (locMap C.K (P.S s) v.1) (famM P s s))
      (M := ResMod (locMap C.K (P.S s) v.1) (famMG P s αG))
      (kumIota P s αG (locMap C.K (P.S s) v.1)) (sgnEv x s)
      (specRes P s αG (locMap C.K (P.S s) v.1)) (specRes_kumIota P s αG _) n
      ((bcHom ((famConds P s s).i v)).f n n rfl y)
    have h2 := bcSpec_bcHom (B := FamRing s Fam.b) (sgnEv x s) ((famConds P s s).i v) n y
    exact h1.trans h2⟩

/-- The specialisation of the old condition at a Kummer place. Kind: definition. -/
def oldSpecPos (hspec : SpecHyp P s αG) (hloc : Loc2NHyp P s αG) (v : Places C.K (P.S₀ s))
    (hv : v.1 ∈ P.Pk) :
    Σ' F : GSHom (sgnEv x s).toRingHom (famCondAt P s αG hloc v).U ((famConds P s s).U v),
      ∀ n x, (specLoc P s αG hspec ⟨v.1, P.hS s v.2⟩).f n
          ((famCondAt P s αG hloc v).i.f n n rfl x) = ((famConds P s s).i v).f n n rfl (F.f n x) :=
  transportSpec P s αG hspec ⟨v.1, P.hS s v.2⟩ _ _ (dif_pos hv) _ _
    (bcSpecPack P s αG hspec hloc v hv)

/-- The specialisation of the old condition at a full place. Kind: definition. -/
def oldSpecNeg (hspec : SpecHyp P s αG) (hloc : Loc2NHyp P s αG) (v : Places C.K (P.S₀ s))
    (hv : v.1 ∉ P.Pk) :
    Σ' F : GSHom (sgnEv x s).toRingHom (famCondAt P s αG hloc v).U ((famConds P s s).U v),
      ∀ n x, (specLoc P s αG hspec ⟨v.1, P.hS s v.2⟩).f n
          ((famCondAt P s αG hloc v).i.f n n rfl x) = ((famConds P s s).i v).f n n rfl (F.f n x) :=
  transportSpec P s αG hspec ⟨v.1, P.hS s v.2⟩ _ _ (dif_neg hv) _ _
    (fullSpec P s αG hspec ⟨v.1, P.hS s v.2⟩ ⟨(famConds P s s).U v, (famConds P s s).i v⟩
      (famConds_full P s v hv))

open scoped Classical in
/-- **The specialisation of the old conditions** (tex 3430–3440): `r ⊗ u ↦ signEval(r) u` on the
scalar-extended Kummer conditions, the cochain specialisation at the full places; compatible with
the maps to the local cochains. Kind: definition (with its PROVED compatibility). -/
def oldSpec (hspec : SpecHyp P s αG) (hloc : Loc2NHyp P s αG) (v : Places C.K (P.S₀ s)) :
    Σ' F : GSHom (sgnEv x s).toRingHom (famCondAt P s αG hloc v).U ((famConds P s s).U v),
      ∀ n x, (specLoc P s αG hspec ⟨v.1, P.hS s v.2⟩).f n
          ((famCondAt P s αG hloc v).i.f n n rfl x) = ((famConds P s s).i v).f n n rfl (F.f n x) :=
  if hv : v.1 ∈ P.Pk then oldSpecPos P s αG hspec hloc v hv
  else oldSpecNeg P s αG hspec hloc v hv

/-! ### The family unramified representations and splits -/

/-- **The family unramified representations at the chain places** (tex 3470–3498): the family
module `(E[2^s] ⊗ A_s[G])(αG)` as a representation of `Gal(K_w^{ur}/K_w)` (lane E2's `urRep` over
`R[G]`). Kind: definition. -/
abbrev famXG (j : P.ι × Bool) :=
  urChainRep (k := FamRing s Fam.b) (P.place s) (P.hwp s) (FamMcoef C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K) s Fam.b αG) j

instance famXG_continuousSMul (j : P.ι × Bool) :
    ContinuousSMul (GUr C.K (P.place s j).1) (famXG P s αG j).V :=
  urRep_continuousSMul (FamRing s Fam.b)
    (FamMcoef C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K) s Fam.b αG)
    (newPlace (P.place s j) (P.hwp s j))

instance famXG_free (j : P.ι × Bool) : Module.Free (FamRing s Fam.b) (famXG P s αG j).V :=
  haveI := famMcoef_free αG (scalarBasisA P s)
  inferInstanceAs (Module.Free (FamRing s Fam.b)
    (FamMcoef C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K) s Fam.b αG))

/-- The splits of the family genuine inflations exist at the self-injective ring `R[G]`
(tex 3470–3487; `exists_genuineSplitsS`). Kind: PROVED. -/
theorem famEUG_exists [Module.Injective (FamRing s Fam.b) (FamRing s Fam.b)] :
    ∃ EU : ∀ j, SplitInclusion
        (genuineUq C.K (P.S s) (FamRing s Fam.b) (P.place s j) (famXG P s αG j))
        (genuineLq C.K (P.S s) (FamRing s Fam.b) (famMG P s αG) (P.place s j)),
      ∀ j, (EU j).i = genuineιq C.K (P.S s) (FamRing s Fam.b) (famMG P s αG) (P.place s j)
        (famXG P s αG j)
        (urId (P.hS s) (FamRing s Fam.b)
          (FamMcoef C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K) s Fam.b αG)
          (newPlace (P.place s j) (P.hwp s j)))
        (urId_compat (P.hS s) (FamRing s Fam.b)
          (FamMcoef C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K) s Fam.b αG) (P.place s j)
          (P.hwp s j)) := by
  refine exists_genuineSplitsS C.K (P.S s) (FamRing s Fam.b) (famMG P s αG) (P.place s)
    (famXG P s αG) _ _ ?_
  intro j a b h
  exact h

/-- **The splits of the family genuine inflations** (tex 3470–3487). Kind: definition. -/
def famEUG [Module.Injective (FamRing s Fam.b) (FamRing s Fam.b)] (j : P.ι × Bool) :
    SplitInclusion (genuineUq C.K (P.S s) (FamRing s Fam.b) (P.place s j) (famXG P s αG j))
      (genuineLq C.K (P.S s) (FamRing s Fam.b) (famMG P s αG) (P.place s j)) :=
  Classical.choose (famEUG_exists P s αG) j

theorem famEUG_i [Module.Injective (FamRing s Fam.b) (FamRing s Fam.b)] (j : P.ι × Bool) :
    (famEUG P s αG j).i = genuineιq C.K (P.S s) (FamRing s Fam.b) (famMG P s αG) (P.place s j)
        (famXG P s αG j)
        (urId (P.hS s) (FamRing s Fam.b)
          (FamMcoef C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K) s Fam.b αG)
          (newPlace (P.place s j) (P.hwp s j)))
        (urId_compat (P.hS s) (FamRing s Fam.b)
          (FamMcoef C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K) s Fam.b αG) (P.place s j)
          (P.hwp s j)) :=
  Classical.choose_spec (famEUG_exists P s αG) j

/-! ### The family support complexes -/

variable [∀ s, DecidableEq (Places C.K (P.S₀ s))]

/-- **The family support complexes of the stage `s`** over `R[G] = (StageRing s)[G]`
(tex 2789–2794, 3430–3440, 3470–3498, 4142–4194): `suppCxS` on the family module, the family old
conditions, the family unramified representations and splits. Kind: definition. -/
abbrev famCxG [Module.Injective (FamRing s Fam.b) (FamRing s Fam.b)] (hloc : Loc2NHyp P s αG)
    (T : Finset P.ι) : GCx (FamRing s Fam.b) :=
  suppCxS C.K (P.S₀ s) (P.S s) (FamRing s Fam.b) (famMG P s αG) (famCondsG P s αG hloc)
    (P.place s) (famXG P s αG) (famEUG P s αG) T

/-- **The family switches** (tex 4142–4194). Kind: definition. -/
abbrev famSwG [Module.Injective (FamRing s Fam.b) (FamRing s Fam.b)] (hloc : Loc2NHyp P s αG)
    (T : Finset P.ι) (p : P.ι) :
    SplitInclusion (famCxG P s αG hloc T) (famCxG P s αG hloc (insert p T)) :=
  suppSwitchS C.K (P.S₀ s) (P.S s) (FamRing s Fam.b) (famMG P s αG) (famCondsG P s αG hloc)
    (P.place s) (famXG P s αG) (famEUG P s αG) T p

/-! ### The specialisation chain map -/

/-- The specialisation of the family unramified representations (the underlying `specM`),
semilinear. Kind: definition. -/
def specX (j : P.ι × Bool) :
    (famXG P s αG j).V →ₛₗ[(sgnEv x s).toRingHom] (famX P s s j).V where
  toFun m := specT (s := s) _ (sgnChar x) m
  map_add' m m' := map_add _ m m'
  map_smul' r m := LinearMap.map_smulₛₗ (specM P s αG) r m

theorem specX_smul (hspec : SpecHyp P s αG) (j : P.ι × Bool) (h : GUr C.K (P.place s j).1)
    (m : (famXG P s αG j).V) : specX P s αG j (h • m) = h • specX P s αG j m :=
  specT_act P s αG hspec (urFactor C.K (newPlace (P.place s j) (P.hwp s j)) h) m

/-- **The specialisation of the conditions at a chain place** (tex 3470–3498): the cochain
specialisation for the full condition, `urSHom` for the unramified condition; compatible with the
maps to the local cochains. Kind: definition (with its PROVED compatibility). -/
def newSpec [Module.Injective (FamRing s Fam.b) (FamRing s Fam.b)] (hspec : SpecHyp P s αG)
    (j : P.ι × Bool) : (c : Bool) →
    Σ' F : GSHom (sgnEv x s).toRingHom
        (condCxS C.K (P.S s) (FamRing s Fam.b) (famMG P s αG) (P.place s) (famXG P s αG) j c)
        (condCxS C.K (P.S s) (StageRing s) (famM P s s) (P.place s) (famX P s s) j c),
      ∀ n x, (specLoc P s αG hspec (P.place s j)).f n
          ((condιS C.K (P.S s) (FamRing s Fam.b) (famMG P s αG) (P.place s) (famXG P s αG)
            (famEUG P s αG) j c).f n n rfl x) =
        (condιS C.K (P.S s) (StageRing s) (famM P s s) (P.place s) (famX P s s) (famEU P s s) j
          c).f n n rfl (F.f n x)
  | true => ⟨specLoc P s αG hspec (P.place s j), fun _ _ => rfl⟩
  | false => ⟨urSHom (eUr C.K (P.place s j).1) (famXG P s αG j) (famX P s s j) (specX P s αG j)
      (specX_smul P s αG hspec j), fun n y => by
        change (specLoc P s αG hspec (P.place s j)).f n ((famEUG P s αG j).i.f n n rfl y) =
          (famEU P s s j).i.f n n rfl _
        rw [famEUG_i, famEU_i]
        exact urSHom_urToLocal (eUr C.K (P.place s j).1) (famXG P s αG j) (famX P s s j)
          (specX P s αG j) (specX_smul P s αG hspec j) (resUr C.K (P.place s j).1)
          (specRes P s αG (locMap C.K (P.S s) (P.place s j).1)) _ _ _ _ (fun _ => rfl) n y⟩

/-- **The specialisation commutes with the restrictions to the decomposition groups** (tex 3426–3440,
(4.3)). Kind: PROVED. -/
theorem resCompat (v : Places C.K (P.S₀ s) ⊕ (P.ι × Bool)) :
    ∀ (n : ℤ) (y : natX (contCochains (FamRing s Fam.b) (GKS C.K (P.S s)) (famMG P s αG)) n),
      natSemi (sgnEv x s).toRingHom (specRes P s αG (presLoc C.K (P.S₀ s) (P.S s) (P.place s) v)) n
          ((natHom (resCochains (k := FamRing s Fam.b) (M := famMG P s αG)
            (presLoc C.K (P.S₀ s) (P.S s) (P.place s) v))).f n n rfl y) =
        (natHom (resCochains (k := StageRing s) (M := famM P s s)
            (presLoc C.K (P.S₀ s) (P.S s) (P.place s) v))).f n n rfl
          (natSemi (sgnEv x s).toRingHom (specM P s αG) n y)
  | Int.ofNat _, _ => Subtype.ext (funext fun _ => rfl)
  | Int.negSucc _, _ => rfl

/-- **The specialisation chain map** `famCxG T → stagedCx P s T` (tex 2789–2794, 3426–3440,
3470–3498), semilinear along `signEval (sgnChar x) : (StageRing s)[G] → StageRing s`: the cochain
specialisations `signEval ⊗ id` on the global and local complexes, `oldSpec` on the old conditions,
`newSpec` at the chain places. PROVED a chain map. Kind: definition. -/
def famSpec [Module.Injective (FamRing s Fam.b) (FamRing s Fam.b)] (hspec : SpecHyp P s αG)
    (hloc : Loc2NHyp P s αG) (T : Finset P.ι) :
    GSHom (sgnEv x s).toRingHom (famCxG P s αG hloc T) (stagedCx P s T) :=
  GSHom.sel
    (natSHom (B := FamRing s Fam.b) (A := StageRing s) (G := GKS C.K (P.S s))
      (M := famMG P s αG) (N := famM P s s) (sgnEv x s).toRingHom (specM P s αG)
      (specM_smul_galois P s αG hspec))
    (GSHom.pi fun v => match v with
      | .inl v₀ => (oldSpec P s αG hspec hloc v₀).1
      | .inr j => (newSpec P s αG hspec j (decide (j.1 ∈ T))).1)
    (GSHom.pi fun v => natSHom (B := FamRing s Fam.b) (A := StageRing s)
      (G := presGv C.K (P.S₀ s) (P.S s) (P.place s) v)
      (M := ResMod (presLoc C.K (P.S₀ s) (P.S s) (P.place s) v) (famMG P s αG))
      (N := ResMod (presLoc C.K (P.S₀ s) (P.S s) (P.place s) v) (famM P s s)) (sgnEv x s).toRingHom
      (specRes P s αG (presLoc C.K (P.S₀ s) (P.S s) (P.place s) v))
      (specRes_smul P s αG hspec (presLoc C.K (P.S₀ s) (P.S s) (P.place s) v)))
    (fun n y => funext fun v => by
      exact resCompat P s αG v n y)
    (fun n y => funext fun v => match v with
      | .inl v₀ => by exact (oldSpec P s αG hspec hloc v₀).2 n (y (.inl v₀))
      | .inr j => by exact (newSpec P s αG hspec j (decide (j.1 ∈ T))).2 n (y (.inr j)))

end Family

end ZInQ.Manuscript.RC.MsFamilySelmer
