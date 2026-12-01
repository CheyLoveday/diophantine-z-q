import ZInQKernel.Contrib.OneProof.Ms7Mx.E4.Local

/-!
# The old local conditions of a stage (pieces (b) and (d) of Lemma 8.8)

Manuscript `diophantine_zq.tex`, Lemma 8.8 (tex 3933–3938: "At the fixed old places the Kummer
maps and their duality homotopies are retained unchanged"), with the finite-level Kummer
conditions (tex 3413–3438, 2754–2756) and the comparison (5.7c) (tex 5315–5324).

At an old place `w`, the target condition of a stage is a Kummer condition (at the places above
`2N`) or the full condition (at the other old places). It is selected by a `dite` on `w ∈ P_K`.

* `CondMapTo`: a map modulo `t` into a target condition `c`, compatible modulo `t` with a given
  map of the local complexes.
* `KappaTo`: a correction into `c`, with the restriction congruence.
* `CondMapTo.dite` / `KappaTo.dite`: move these along the `dite`.
* `CondMapTo.full` / `KappaTo.full`: the full condition.
* `CondMapTo.kummer`: a Kummer condition (`kummerAt`), from an equivariant coefficient map carrying
  `Z ⊔ B¹` into `Z' ⊔ B¹'`.

Kinds: definitions and PROVED. No inputs.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E4

open NumberField IsDedekindDomain WeierstrassCurve
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules

/-! ### Maps into a target condition -/

section Generic

variable {K : Type} [Field K] [NumberField K] {S' : Set (HeightOneSpectrum (𝓞 K))}
  {k : Type} [CommRing k] {M : Type} [AddCommGroup M] [Module k M]
  [DistribMulAction (GKS K S') M] [SMulCommClass (GKS K S') k M] [TopologicalSpace M]
  [ContinuousAdd M] [ContinuousConstSMul k M] [ContinuousSMul (GKS K S') M]
  {A : Type} [CommRing A] (σ : A →+* k) (t : k) {w : Places K S'}

/-- **A map modulo `t` from a source condition `isrc : X → L` into a target condition `c`**,
compatible modulo `t` with a given map `φ_L` of the local complexes:
`c.i ∘ F ≡ φ_L ∘ isrc` modulo `t`. Definition (data). -/
structure CondMapTo {X L : GCx A} (isrc : GHom X L) (φL : ModTHom σ t L (locAt K S' k M w))
    (c : CondAt K S' k M w) where
  /-- the map of the conditions -/
  F : ModTHom σ t X c.U
  /-- the compatibility with the inclusions modulo `t` -/
  hι : ∀ (i : ℤ) (u : X.X i), ∃ y, c.i.f i i rfl (F.f i u) - φL.f i (isrc.f i i rfl u) = t • y

/-- **A correction modulo `t` into a target condition `c`** for a given map `r` into the local
complex: `r ≡ c.i ∘ F` modulo `t`. Definition (data). -/
structure KappaTo {G : GCx A} (r : ModTHom σ t G (locAt K S' k M w)) (c : CondAt K S' k M w) where
  /-- the correction -/
  F : ModTHom σ t G c.U
  /-- the restriction congruence -/
  hres : ∀ (i : ℤ) (a : G.X i), ∃ y, r.f i a - c.i.f i i rfl (F.f i a) = t • y

variable {σ t}

/-- Transport along an equality of target conditions. Definition. -/
def CondMapTo.ofEq {X L : GCx A} {isrc : GHom X L} {φL : ModTHom σ t L (locAt K S' k M w)}
    {c c' : CondAt K S' k M w} (h : c = c') (m : CondMapTo σ t isrc φL c) :
    CondMapTo σ t isrc φL c' :=
  h ▸ m

/-- Transport along an equality of target conditions. Definition. -/
def KappaTo.ofEq {G : GCx A} {r : ModTHom σ t G (locAt K S' k M w)} {c c' : CondAt K S' k M w}
    (h : c = c') (m : KappaTo σ t r c) : KappaTo σ t r c' :=
  h ▸ m

/-- **A map into a condition chosen by a `dite`**, from maps into both branches. Definition. -/
def CondMapTo.dite {X L : GCx A} {isrc : GHom X L} {φL : ModTHom σ t L (locAt K S' k M w)}
    {p : Prop} [Decidable p] {a : p → CondAt K S' k M w} {b : ¬p → CondAt K S' k M w}
    (ha : ∀ h, CondMapTo σ t isrc φL (a h)) (hb : ∀ h, CondMapTo σ t isrc φL (b h)) :
    CondMapTo σ t isrc φL (dite p a b) :=
  if h : p then (ha h).ofEq (dite_eq_left h).symm else (hb h).ofEq (dite_eq_right h).symm

/-- **A correction into a condition chosen by a `dite`**, from corrections into both branches.
Definition. -/
def KappaTo.dite {G : GCx A} {r : ModTHom σ t G (locAt K S' k M w)} {p : Prop} [Decidable p]
    {a : p → CondAt K S' k M w} {b : ¬p → CondAt K S' k M w} (ha : ∀ h, KappaTo σ t r (a h))
    (hb : ∀ h, KappaTo σ t r (b h)) : KappaTo σ t r (dite p a b) :=
  if h : p then (ha h).ofEq (dite_eq_left h).symm else (hb h).ofEq (dite_eq_right h).symm

/-- **Into the full condition**: `φ_L ∘ isrc` itself (exactly compatible). Definition. -/
def CondMapTo.full {X L : GCx A} (isrc : GHom X L) (φL : ModTHom σ t L (locAt K S' k M w)) :
    CondMapTo σ t isrc φL (fullAt K S' k M w) where
  F := φL.precomp isrc
  hι _ _ := ⟨0, by rw [smul_zero, sub_eq_zero]; rfl⟩

/-- **The correction into the full condition**: `r` itself (exactly). Definition. -/
def KappaTo.full {G : GCx A} (r : ModTHom σ t G (locAt K S' k M w)) :
    KappaTo σ t r (fullAt K S' k M w) where
  F := r
  hres _ _ := ⟨0, by rw [smul_zero, sub_eq_zero]; rfl⟩

end Generic

/-! ### Into a Kummer condition -/

section Kummer

variable {K : Type} [Field K] [NumberField K] {S' : Set (HeightOneSpectrum (𝓞 K))}
  {k : Type} [CommRing k] {M : Type} [AddCommGroup M] [Module k M]
  [DistribMulAction (GKS K S') M] [SMulCommClass (GKS K S') k M] [TopologicalSpace M]
  [DiscreteTopology M] [ContinuousAdd M] [ContinuousConstSMul k M] [ContinuousSMul (GKS K S') M]
  {A : Type} [CommRing A] (σ : A →+* k) (t : k) {w : Places K S'}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {Msrc : Type} [AddCommGroup Msrc] [Module A Msrc] [DistribMulAction G Msrc]
  [SMulCommClass G A Msrc] [TopologicalSpace Msrc] [ContinuousAdd Msrc]
  [ContinuousConstSMul A Msrc] [ContinuousSMul G Msrc]
  (φ : Gloc K w.1 →ₜ* G) (c : Msrc →ₛₗ[σ] ResMod (locMap K S' w.1) M) (hc : Continuous c)
  (hdef : ∀ (h : Gloc K w.1) (m : Msrc), ∃ y, h • c m - c (φ h • m) = t • y)
  (Z : Submodule A (contCochain A G Msrc 1)) (hZ : ∀ z ∈ Z, contD A G Msrc 1 z = 0)

/-- **Into a Kummer condition** `kummerAt w B m ι' hι'` (tex 3413–3438): the restriction of an
equivariant coefficient map carrying `Z ⊔ B¹` into `kummerZ' ι' ⊔ B¹'`, exactly compatible with the
inclusions. Definition (compatibility PROVED). -/
def CondMapTo.kummer {_ : DecidableEq (w.1.adicCompletion K)}
    (B : WeierstrassCurve (w.1.adicCompletion K)) {_ : B.IsElliptic} (m : ℕ) {_ : NeZero m}
    (ι' : TorsAlg (w.1.adicCompletion K) B m →+ ResMod (locMap K S' w.1) M)
    (hι' : ∀ (g : Gloc K w.1) (x : TorsAlg (w.1.adicCompletion K) B m), ι' (g • x) = g • ι' x)
    (hequiv : ∀ (h : Gloc K w.1) (y : Msrc), h • c y = c (φ h • y))
    (hmem : ∀ z ∈ Z ⊔ contB1 A G Msrc, coefCochain σ φ c hc 1 z ∈
      kummerZ' k ι' ⊔ contB1 k (Gloc K w.1) (ResMod (locMap K S' w.1) M)) :
    CondMapTo σ t (cocycleConditionι Z hZ) (coefModT σ φ c hc hdef) (kummerAt w B m ι' hι') where
  F := condModT σ φ c hc Z hZ (kummerZ' k ι') (kummerZ'_cocycle k ι' hι') t hequiv hmem
  hι i u := ⟨0, by
    rw [smul_zero, sub_eq_zero]
    exact condModT_ι σ φ c hc Z hZ (kummerZ' k ι') (kummerZ'_cocycle k ι' hι') t hequiv hmem hdef
      i u⟩

end Kummer

/-! ### The old conditions of a stage -/

section Stage

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC53Assist.CentralKummer
  (tateKummerConditionι tateKummerZ tateKummerZ_cocycle tateKummerCocycle)
open ZInQ.Contrib.CloudB3E2.NormCochain (condK stageIsoA)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Manuscript.RC.LambdaCoef (TateS)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ)

open scoped PowerSeries.WithPiTopology in
/-- **The old condition of the stage \`n + 1\` at \`v₀ ∈ S₀\`** (tex 2743–2760), read off
\`famConds\`: the Kummer condition at the places above \`2N\`, the full condition otherwise.
Definition. -/
def famCond (n : ℕ) (v₀ : Places C.K (P.S₀ (n + 1))) :
    CondAt C.K (P.S (n + 1)) (StageRing (n + 1)) (famM P (n + 1) (n + 1))
      ⟨v₀.1, P.hS (n + 1) v₀.2⟩ :=
  letI := acoefTop (n + 1)
  haveI := acoefTop_discrete (n + 1)
  letI := stageIsoA (n + 1)
  condK (P.hS (n + 1)) ((Ecurve ℓ).baseChange C.K) (n + 1) (P.sh (n + 1)) (P.hs (n + 1))
    (P.hs0 (n + 1)) (ZInQ.Manuscript.RC.LambdaCoef.HasFullTwoTorsion.full (n + 1)) (P.ξ (n + 1))
    (P.ψf (n + 1) (n + 1)) P.Pk
    (P.hΨ (n + 1) (n + 1)) (StageRing (n + 1)) v₀

theorem famConds_U (n : ℕ) (v₀ : Places C.K (P.S₀ (n + 1))) :
    (famConds P (n + 1) (n + 1)).U v₀ = (famCond P n v₀).U :=
  rfl

theorem famConds_i (n : ℕ) (v₀ : Places C.K (P.S₀ (n + 1))) :
    (famConds P (n + 1) (n + 1)).i v₀ = (famCond P n v₀).i :=
  rfl

variable {S : Set (HeightOneSpectrum (𝓞 C.K))}
  (hFull : ∀ n : ℕ, FullTorsion C.K S ((Ecurve ℓ).baseChange C.K) (2 ^ n)) (n : ℕ)
  (hh : Fam.h x = 1) (hSs : S ⊆ P.S (n + 1))

/-- The input of piece (d) at the stage \`n + 1\`: the coefficient map carries the \`2\`-adic Kummer
cocycles at the places above \`2N\` into the finite-level Kummer condition. -/
abbrev KummerPkInput : Prop :=
  ∀ (v₀ : Places C.K (P.S₀ (n + 1))) (_ : v₀.1 ∈ P.Pk) [DecidableEq (v₀.1.adicCompletion C.K)]
    (Q : (((Ecurve ℓ).baseChange C.K).baseChange (v₀.1.adicCompletion C.K)).toAffine.Point),
    coefCochain (algebraMap ℤ_[2] (StageRing (n + 1))) (ContinuousMonoidHom.id (Gloc C.K v₀.1))
        (stageCoefLoc P hFull (n + 1) v₀.1) (continuous_stageCoefLoc P hFull (n + 1) v₀.1) 1
        (tateKummerCocycle ((Ecurve ℓ).baseChange C.K) hFull v₀.1 Q) ∈
      haveI := ZInQ.Manuscript.RC.KummerMaps.isElliptic_localTwist ((Ecurve ℓ).baseChange C.K)
        (ZInQ.Manuscript.RC.KummerMaps.ne_zero_of_sqrt (P.sh (n + 1)) (P.hs (n + 1)) (P.hs0 (n + 1)))
        v₀.1
      kummerZ' (StageRing (n + 1)) (ZInQ.Manuscript.RC.KummerMaps.kummerIotaS (P.hS (n + 1))
          ((Ecurve ℓ).baseChange C.K) (n + 1) (P.sh (n + 1)) (P.hs (n + 1)) (P.hs0 (n + 1))
          (P.alphaF (n + 1) (n + 1)) ((P.full (n + 1)).full (n + 1)) ⟨v₀.1, P.hS (n + 1) v₀.2⟩) ⊔
        contB1 (StageRing (n + 1)) (Gloc C.K v₀.1)
          (ResMod (locMap C.K (P.S (n + 1)) v₀.1) (famM P (n + 1) (n + 1)))

open scoped Classical in
/-- **The map of the old conditions at \`v₀ ∈ S ∩ S₀\`** (tex 3933–3938): into the Kummer condition
above \`2N\` (the coefficient map is equivariant there) and into the full condition elsewhere.
Definition. -/
def oldCondMap (hkum : KummerPkInput P hFull n) (v₀ : Places C.K (P.S₀ (n + 1))) :
    CondMapTo (w := ⟨v₀.1, P.hS (n + 1) v₀.2⟩) (algebraMap ℤ_[2] (StageRing (n + 1)))
      (stageMk (n + 1) PowerSeries.X) (tateKummerConditionι ((Ecurve ℓ).baseChange C.K) hFull v₀.1)
      (coefModTLoc P hFull (n + 1) hh hSs v₀.1) (famCond P n v₀) :=
  CondMapTo.dite (w := ⟨v₀.1, P.hS (n + 1) v₀.2⟩)
    (fun hP => CondMapTo.kummer (w := ⟨v₀.1, P.hS (n + 1) v₀.2⟩) _ _ (ContinuousMonoidHom.id _) (stageCoefLoc P hFull (n + 1) v₀.1)
      (continuous_stageCoefLoc P hFull (n + 1) v₀.1) (stageCoefLoc_defect P hFull (n + 1) hh hSs v₀.1)
      (tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull v₀.1)
      (tateKummerZ_cocycle ((Ecurve ℓ).baseChange C.K) hFull v₀.1) _ _ _ _
      (stageCoefLoc_smul_Pk P hFull (n + 1) hh hSs hP)
      (coefCochain_span_sup_mem (algebraMap ℤ_[2] (StageRing (n + 1)))
        (ContinuousMonoidHom.id (Gloc C.K v₀.1)) (stageCoefLoc P hFull (n + 1) v₀.1)
        (continuous_stageCoefLoc P hFull (n + 1) v₀.1) _
        (stageCoefLoc_smul_Pk P hFull (n + 1) hh hSs hP) _
        (by
          rintro _ ⟨Q, rfl⟩
          exact hkum v₀ hP Q)))
    (fun _ => CondMapTo.full (w := ⟨v₀.1, P.hS (n + 1) v₀.2⟩) _ _)

/-- The map into the local complex at \`v₀\` to be corrected: the coefficient map on the global
cochains followed by the target's restriction at \`v₀\`. Definition. -/
def oldRes (v₀ : Places C.K (P.S₀ (n + 1))) :
    ModTHom (algebraMap ℤ_[2] (StageRing (n + 1))) (stageMk (n + 1) PowerSeries.X)
      (natCx (contCochains ℤ_[2] (GKS C.K S) (TateS C.K S ((Ecurve ℓ).baseChange C.K))))
      (locAt C.K (P.S (n + 1)) (StageRing (n + 1)) (famM P (n + 1) (n + 1))
        ⟨v₀.1, P.hS (n + 1) v₀.2⟩) :=
  (coefModTGlob P hFull (n + 1) hh hSs).postcomp
    (natHom (resCochains (k := StageRing (n + 1)) (M := famM P (n + 1) (n + 1))
      (locMap C.K (P.S (n + 1)) v₀.1)))

open scoped Classical in
/-- **The correction at an old place outside \`S\`** (tex 5315–5324): there the target condition is
full (the places above \`2N\` lie in \`S\`), and the correction is the restriction of the inflated
cochain. Definition. -/
def oldKappa (hPk : P.Pk ⊆ S) (v₀ : Places C.K (P.S₀ (n + 1))) (h : v₀.1 ∉ S) :
    KappaTo (w := ⟨v₀.1, P.hS (n + 1) v₀.2⟩) (algebraMap ℤ_[2] (StageRing (n + 1)))
      (stageMk (n + 1) PowerSeries.X) (oldRes P hFull n hh hSs v₀) (famCond P n v₀) :=
  KappaTo.dite (w := ⟨v₀.1, P.hS (n + 1) v₀.2⟩) (fun hP => absurd (hPk hP) h)
    (fun _ => KappaTo.full (w := ⟨v₀.1, P.hS (n + 1) v₀.2⟩) _)

end Stage

end ZInQ.Contrib.OneProof.Ms7Mx.E4
