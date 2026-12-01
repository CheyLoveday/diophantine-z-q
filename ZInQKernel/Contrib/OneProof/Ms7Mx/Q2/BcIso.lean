import ZInQKernel.Contrib.OneProof.Ms7Mx.Q2.RSup
import ZInQKernel.Contrib.OneProof.Ms7Mx.Q2.Cone

/-!
# Q2′, part 21: `C_K ⊗ ℤ/2^s` as a Selmer complex of `E(K_S)[2^s]` (piece CP4b2)

Lemma 8.8 (M: tex 5315–5335, 3483). The source of the stage comparison is `C_K ⊗ ℤ/2^s`. Base
change identifies it, degreewise and compatibly with the differentials, with the Selmer complex of
the `ℤ₂/2^s`-module `E(K_S)[2^s]` over the same support, with the base-changed Kummer conditions
(`levBC_bijective`, `levBC_bijective_loc`, finite products).

* `natLiftHom_bijective` (PROVED): a lifted chain map with bijective levels is bijective.
* `piBC` (definition), `piBC_bijective` (PROVED): `B ⊗ ∏ A_v ≅ ∏ (B ⊗ A_v)` for finitely many
  `v`.
* `gRed`, `lRed` (definitions): `b ⊗ f ↦ b • (pr_s ∘ f)` on global and local cochains.
* `condBC` (definition): the base-changed Kummer conditions as Galois local conditions on
  `E(K_S)[2^s]`.
* `bcSCD` (definition), **`bcIso`** (definition), **`bcIso_bound`** (PROVED): the comparison
  `(C_K) ⊗ ℤ/2^s → C_f(G_{K,S}, E(K_S)[2^s]; condBC)` is degreewise bijective, hence bounded by `1`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.Q2

open scoped TensorProduct
open NumberField IsDedekindDomain
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx GHom SelData selCx)
open ZInQ.Contrib.CloudB3RC53.SelmerDuality (ghomComp SupportChangeData supportMap zeroGHom)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (gcxBaseChange)
open ZInQ.Contrib.RC53Assist.ResidualFiniteness (ghomBaseChange selDataBaseChange
  selBaseChangeHom selBaseChangeHom_bijective)
open ZInQ.Manuscript.RC.SelmerComplex (GKS Gloc locMap Places ResMod natCx natX contCochains
  piCx piLift piMap galoisSelData GaloisLocalConditions resCochains natHom localCx)
open ZInQ.Manuscript.RC.LambdaCoef (TateS Lev projLev continuous_projLev levTop
  continuousSMul_lev)
open ZInQ.Manuscript.RC.CoefModules (FullTorsion)
open ZInQ.Manuscript.RC53Assist.CentralKummer (tateKummerSelData tateKummerCondition
  tateKummerConditionι)
open ZInQ.Contrib.OneProof.MsHeegnerStages (Rz)

/-! ### Generic facts -/

section Generic

variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]

/-- Every element of `B ⊗ P` vanishes when `P` is a subsingleton. PROVED. -/
theorem tmul_subsingleton_eq_zero {P : Type} [AddCommGroup P] [Module R P] [Subsingleton P]
    (z : B ⊗[R] P) : z = 0 := by
  induction z using TensorProduct.inductionOn with
  | tmul b p => rw [Subsingleton.elim p 0, TensorProduct.tmul_zero]
  | add x y hx hy => rw [hx, hy, add_zero]

/-- **A lifted chain map with bijective levels is bijective in every degree.** PROVED. -/
theorem natLiftHom_bijective {K : CochainComplex (ModuleCat.{0} R) ℕ}
    {L : CochainComplex (ModuleCat.{0} B) ℕ} (ψ : ∀ n : ℕ, K.X n →+ L.X n)
    (hψa : ∀ (n : ℕ) (a : R) (x : K.X n), ψ n (a • x) = algebraMap R B a • ψ n x)
    (hψd : ∀ (n : ℕ) (x : K.X n),
      ψ (n + 1) ((K.d n (n + 1)).hom x) = (L.d n (n + 1)).hom (ψ n x))
    (hb : ∀ n : ℕ, Function.Bijective (natLiftF ψ hψa n)) :
    ∀ i : ℤ, Function.Bijective ((natLiftHom ψ hψa hψd).f i i rfl)
  | Int.ofNat n => hb n
  | Int.negSucc m => by
    have : Subsingleton ((natCx K).X (Int.negSucc m)) := inferInstanceAs (Subsingleton PUnit)
    have : Subsingleton ((natCx L).X (Int.negSucc m)) := inferInstanceAs (Subsingleton PUnit)
    refine ⟨fun x y _ => ?_, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
    exact (tmul_subsingleton_eq_zero (B := B) (P := (natCx K).X (Int.negSucc m)) x).trans
      (tmul_subsingleton_eq_zero (P := (natCx K).X (Int.negSucc m)) y).symm

/-- **`B ⊗ ∏ A_v → ∏ (B ⊗ A_v)`**, the base changes of the projections. Definition. -/
def piBC (B : Type) [CommRing B] [Algebra R B] {ι : Type} (A : ι → GCx R) :
    GHom (gcxBaseChange B (piCx A)) (piCx fun v => gcxBaseChange B (A v)) :=
  piLift fun v => ghomBaseChange B (piProjG A v)

/-- **`B ⊗ ∏ A_v ≅ ∏ (B ⊗ A_v)`** for finitely many `v`. PROVED. -/
theorem piBC_bijective {ι : Type} [Fintype ι] [DecidableEq ι] (A : ι → GCx R) (n : ℤ) :
    Function.Bijective ((piBC B A).f n n rfl) := by
  have e : ∀ z, (piBC B A).f n n rfl z =
      TensorProduct.piRight R B B (fun v => (A v).X n) z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul b x =>
      funext v
      rfl
    | add x y hx hy =>
      exact (map_add ((piBC B A).f n n rfl) x y).trans ((congrArg₂ (· + ·) hx hy).trans
        (map_add (TensorProduct.piRight R B B (fun v => (A v).X n)) x y).symm)
  rw [show ⇑((piBC B A).f n n rfl) = ⇑(TensorProduct.piRight R B B (fun v => (A v).X n)) from
    funext e]
  exact (TensorProduct.piRight R B B _).bijective

end Generic

/-! ### Reduction of the coefficients modulo `2^s` -/

section Red

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  (W : WeierstrassCurve K) [W.IsElliptic] (hFull : ∀ n : ℕ, FullTorsion K S W (2 ^ n))
  (s : ℕ) [NeZero s]

attribute [local instance] levTop continuousSMul_lev levRz levRz_smulCommClass
  tateS_continuousConstSMul resMod_tateS_continuousAdd

/-- **The global reduction** `Rz s ⊗ C^•(G_{K,S}, T) → C^•(G_{K,S}, E(K_S)[2^s])`,
`b ⊗ f ↦ b • (pr_s ∘ f)`. Definition. -/
def gRed : GHom (gcxBaseChange (Rz s) (natCx (contCochains ℤ_[2] (GKS K S) (TateS K S W))))
    (natCx (contCochains (Rz s) (GKS K S) (Lev K S W s))) :=
  inflLiftHom (ContinuousMonoidHom.id (GKS K S)) (projLev s) (continuous_projLev s)
    (projLev_smulA s) (fun g x => ZInQ.Manuscript.RC.LambdaCoef.projLev_smul s g x)

/-- **The local reduction** at `v`, `b ⊗ f ↦ b • (pr_s ∘ f)`. Definition. -/
def lRed (v : HeightOneSpectrum (𝓞 K)) :
    GHom (gcxBaseChange (Rz s) (natCx (contCochains ℤ_[2] (Gloc K v)
        (ResMod (locMap K S v) (TateS K S W)))))
      (natCx (contCochains (Rz s) (Gloc K v) (ResMod (locMap K S v) (Lev K S W s)))) :=
  inflLiftHom (ContinuousMonoidHom.id (Gloc K v)) (projLevLoc s v) (continuous_projLevLoc s v)
    (projLevLoc_smulA s v)
    (fun g x => ZInQ.Manuscript.RC.LambdaCoef.projLev_smul s (locMap K S v g) x)

include hFull in
omit [W.IsElliptic] [NeZero s] in
/-- The global reduction is bijective in every degree. PROVED. -/
theorem gRed_bijective (n : ℤ) : Function.Bijective ((gRed (S := S) W s).f n n rfl) := by
  unfold gRed inflLiftHom
  exact natLiftHom_bijective _ _ _ (levBC_bijective s hFull) n

include hFull in
omit [W.IsElliptic] [NeZero s] in
/-- The local reductions are bijective in every degree. PROVED. -/
theorem lRed_bijective (v : HeightOneSpectrum (𝓞 K)) (n : ℤ) :
    Function.Bijective ((lRed (S := S) W s v).f n n rfl) := by
  unfold lRed inflLiftHom
  exact natLiftHom_bijective _ _ _ (levBC_bijective_loc s hFull v) n

omit [W.IsElliptic] [NeZero s] in
/-- Restriction commutes with the reductions. PROVED. -/
theorem res_inflAdd_red (v : HeightOneSpectrum (𝓞 K)) (n : ℕ)
    (f : (contCochains ℤ_[2] (GKS K S) (TateS K S W)).X n) :
    ((resCochains (k := Rz s) (locMap K S v)).f n).hom
        (inflAdd (ContinuousMonoidHom.id (GKS K S)) (projLev (K := K) (S := S) (W := W) s)
          (continuous_projLev s) n f) =
      inflAdd (ContinuousMonoidHom.id (Gloc K v)) (projLevLoc (K := K) (S := S) (W := W) s v)
        (continuous_projLevLoc s v) n
        (((resCochains (k := ℤ_[2]) (locMap K S v)).f n).hom f) := by
  apply Subtype.ext
  funext x
  exact congrArg (projLev (K := K) (S := S) (W := W) s)
    (congrArg (ZInQ.Manuscript.RC.CoefModules.cfun
      ((ZInQ.Manuscript.RC.SelmerComplex.contSubCx ℤ_[2] (GKS K S) (TateS K S W)).el f)) rfl)

end Red

/-! ### Bijective support comparisons -/

section SupportBij

variable {R : Type} [CommRing R]

/-- The zero chain map vanishes. PROVED. -/
theorem zeroGHom_apply' {A B : GCx R} (n : ℤ) (x : A.X n) :
    (zeroGHom A B).f n n rfl x = 0 :=
  rfl

/-- A support comparison with `r = 0` and bijective `g`, `μ`, `λ` is bijective in every degree.
PROVED. -/
theorem supportMap_bijective_of (T : SupportChangeData R) (hr : ∀ n x, T.r.f n n rfl x = 0)
    (hg : ∀ n, Function.Bijective (T.g.f n n rfl))
    (hmu : ∀ n, Function.Bijective (T.mu.f n n rfl))
    (hlam : ∀ n, Function.Bijective (T.lam.f n n rfl)) (n : ℤ) :
    Function.Bijective ((supportMap T).f n n rfl) := by
  have e : ⇑((supportMap T).f n n rfl) = Prod.map (T.g.f n n rfl)
      (Prod.map (T.mu.f n n rfl) (T.lam.f (n - 1) (n - 1) rfl)) := by
    funext c
    obtain ⟨a, u, x⟩ := c
    change (T.g.f n n rfl a, T.mu.f n n rfl u + T.r.f n n rfl a,
      T.lam.f (n - 1) (n - 1) rfl x) = _
    rw [hr, add_zero]
    rfl
  rw [e]
  exact (hg n).prodMap ((hmu n).prodMap (hlam (n - 1)))

/-- `piMap` of degreewise bijective maps is degreewise bijective. PROVED. -/
theorem piMap_bijective {ι : Type} {A B : ι → GCx R} (F : ∀ v, GHom (A v) (B v))
    (hF : ∀ v n, Function.Bijective ((F v).f n n rfl)) (n : ℤ) :
    Function.Bijective ((piMap F).f n n rfl) := by
  refine ⟨fun x y hxy => ?_, fun y => ?_⟩
  · funext v
    exact (hF v n).1 (congrFun hxy v)
  · refine ⟨fun v => ((hF v n).2 (y v)).choose, ?_⟩
    funext v
    exact ((hF v n).2 (y v)).choose_spec

end SupportBij

/-! ### The base-changed Kummer conditions and the comparison -/

section Cmp

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  (W : WeierstrassCurve K) [W.IsElliptic] (hFull : ∀ n : ℕ, FullTorsion K S W (2 ^ n))
  (s : ℕ)

attribute [local instance] levTop continuousSMul_lev levRz levRz_smulCommClass
  tateS_continuousConstSMul resMod_tateS_continuousAdd

open scoped Classical

/-- **The base-changed Kummer conditions** on `E(K_S)[2^s]`: `U_v = Rz s ⊗ U_v^{Kum}`, with
`i_v = red_v ∘ (Rz s ⊗ i_v^{Kum})`. Definition. -/
def kumBC : GaloisLocalConditions K S (Rz s) (Lev K S W s) where
  U v := gcxBaseChange (Rz s) (tateKummerCondition W hFull v.1)
  i v := ghomComp (ghomBaseChange (Rz s) (tateKummerConditionι W hFull v.1))
    (lRed (S := S) W s v.1)

/-- **Restriction against the reductions**, in degree `n`:
`res_v ∘ gRed = red_v ∘ proj_v ∘ (Rz s ⊗ res)`. PROVED. -/
theorem hres_red_main (v : Places K S) (n : ℕ)
    (a : (gcxBaseChange (Rz s) (tateKummerSelData S W hFull).G).X n) :
    (natHom (resCochains (k := Rz s) (locMap K S v.1))).f n n rfl
        ((gRed (S := S) W s).f n n rfl a) =
      (lRed (S := S) W s v.1).f n n rfl
        ((ghomBaseChange (Rz s) (piProjG _ v)).f n n rfl
          ((ghomBaseChange (Rz s) (tateKummerSelData S W hFull).res).f n n rfl a)) := by
  let F₁ := ((natHom (resCochains (k := Rz s) (locMap K S v.1))).f n n rfl).comp
      ((gRed (S := S) W s).f n n rfl)
  let F₂ := ((lRed (S := S) W s v.1).f n n rfl).comp
      (((ghomBaseChange (Rz s) (piProjG _ v)).f n n rfl).comp
        ((ghomBaseChange (Rz s) (tateKummerSelData S W hFull).res).f n n rfl))
  have key : ∀ y, F₁ y = F₂ y := by
    intro y
    induction y using TensorProduct.inductionOn with
    | add x y hx hy =>
      exact (F₁.map_add x y).trans ((congrArg₂ (· + ·) hx hy).trans (F₂.map_add x y).symm)
    | tmul b f =>
      have e1 : (gRed (S := S) W s).f n n rfl (b ⊗ₜ[ℤ_[2]] f) =
          b • inflAdd (ContinuousMonoidHom.id (GKS K S)) (projLev (K := K) (S := S) (W := W) s)
            (continuous_projLev s) n f :=
        inflLiftHom_tmul _ _ _ _ _ n b f
      have e2 : F₂ (b ⊗ₜ[ℤ_[2]] f) =
          b • inflAdd (ContinuousMonoidHom.id (Gloc K v.1))
            (projLevLoc (K := K) (S := S) (W := W) s v.1) (continuous_projLevLoc s v.1) n
            (((resCochains (k := ℤ_[2]) (locMap K S v.1)).f n).hom f) :=
        inflLiftHom_tmul (ContinuousMonoidHom.id (Gloc K v.1))
          (projLevLoc (K := K) (S := S) (W := W) s v.1) (continuous_projLevLoc s v.1)
          (projLevLoc_smulA s v.1)
          (fun g x => ZInQ.Manuscript.RC.LambdaCoef.projLev_smul s (locMap K S v.1 g) x) n b _
      change (natHom (resCochains (k := Rz s) (locMap K S v.1))).f n n rfl
          ((gRed (S := S) W s).f n n rfl (b ⊗ₜ[ℤ_[2]] f)) = F₂ (b ⊗ₜ[ℤ_[2]] f)
      rw [e1, e2]
      exact (LinearMap.map_smul _ b _).trans (congrArg (b • ·) (res_inflAdd_red W s v.1 n f))
  exact key a

/-- The Kummer conditions read at a place: `proj_v ∘ ι = ι_v ∘ proj_v`, through `red_v`.
PROVED. -/
theorem hι_red_main (v : Places K S) (i : ℤ)
    (u : (gcxBaseChange (Rz s) (tateKummerSelData S W hFull).U).X i) :
    (lRed (S := S) W s v.1).f i i rfl
        ((ghomBaseChange (Rz s) (tateKummerConditionι W hFull v.1)).f i i rfl
          ((ghomBaseChange (Rz s) (piProjG
            (ZInQ.Manuscript.RC53Assist.CentralKummer.tateKummerLocalConditions S W hFull).U
              v)).f i i rfl u)) =
      (lRed (S := S) W s v.1).f i i rfl
        ((ghomBaseChange (Rz s) (piProjG (localCx ℤ_[2] (GKS K S) (fun v : Places K S => Gloc K v.1)
            (fun v => locMap K S v.1) (TateS K S W)) v)).f i i rfl
          ((ghomBaseChange (Rz s) (tateKummerSelData S W hFull).ι).f i i rfl u)) :=
  congrArg ((lRed (S := S) W s v.1).f i i rfl) (ghomBaseChange_comm
    (piProjG (ZInQ.Manuscript.RC53Assist.CentralKummer.tateKummerLocalConditions S W hFull).U v)
    (tateKummerConditionι W hFull v.1) (tateKummerSelData S W hFull).ι
    (piProjG (localCx ℤ_[2] (GKS K S) (fun v : Places K S => Gloc K v.1)
      (fun v => locMap K S v.1) (TateS K S W)) v) i (fun _ => rfl) u)

/-- **The comparison data** `C_K ⊗ Rz s → C_f(G_{K,S}, E(K_S)[2^s]; kumBC)`: `g = gRed`,
`λ = (red_v)_v ∘ piBC`, `μ = piBC`, `r = 0`. Definition. -/
def bcSCD : SupportChangeData (Rz s) where
  D := selDataBaseChange (Rz s) (tateKummerSelData S W hFull)
  Dp := galoisSelData K S (Rz s) (Lev K S W s) (kumBC W hFull s)
  g := gRed (S := S) W s
  lam := ghomComp (piBC (Rz s) _) (piMap fun v : Places K S => lRed (S := S) W s v.1)
  mu := piBC (Rz s) _
  r := zeroGHom _ _
  hres := by
    intro i j h a
    subst h
    rw [zeroGHom_apply', map_zero, add_zero]
    funext v
    rcases i with n | m
    · exact hres_red_main W hFull s v n a
    · rfl
  hι := by
    intro i j h u
    subst h
    funext v
    exact hι_red_main W hFull s v i u

/-- **`C_K ⊗ Rz s → C_f(G_{K,S}, E(K_S)[2^s]; kumBC)`**: base change of the Selmer complex
followed by the reduction of the data. Definition. -/
def bcIso : GHom (gcxBaseChange (Rz s) (selCx (tateKummerSelData S W hFull)))
    (selCx (galoisSelData K S (Rz s) (Lev K S W s) (kumBC W hFull s))) :=
  ghomComp (selBaseChangeHom (Rz s) (tateKummerSelData S W hFull)) (supportMap (bcSCD W hFull s))

open scoped Classical in
/-- **The comparison is bijective in every degree**, hence bounded by `1` (finitely many places).
PROVED. -/
theorem bcIso_bound [Fintype (Places K S)] :
    GHomBound (bcIso W hFull s) 1 := by
  refine ghomBound_of_bijective _ fun n => ?_
  have h1 := selBaseChangeHom_bijective (Rz s) (tateKummerSelData S W hFull) n
  have hl : ∀ m, Function.Bijective ((bcSCD W hFull s).lam.f m m rfl) := by
    intro m
    have a1 := piBC_bijective (B := Rz s)
      (localCx ℤ_[2] (GKS K S) (fun v : Places K S => Gloc K v.1) (fun v => locMap K S v.1)
        (TateS K S W)) m
    have a2 := piMap_bijective (fun v : Places K S => lRed (S := S) W s v.1)
      (fun v m => lRed_bijective W hFull s v.1 m) m
    exact a2.comp a1
  have h2 : Function.Bijective ((supportMap (bcSCD W hFull s)).f n n rfl) :=
    supportMap_bijective_of _ (fun n x => zeroGHom_apply' n x) (gRed_bijective W hFull s)
      (fun m => piBC_bijective _ m) hl n
  exact h2.comp h1

end Cmp

end ZInQ.Contrib.OneProof.Ms7Mx.Q2
