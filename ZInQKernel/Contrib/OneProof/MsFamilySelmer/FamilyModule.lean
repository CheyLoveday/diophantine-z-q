import ZInQKernel.Contrib.OneProof.RC.Wiring.CommonCoordinate19Staged

/-!
# The family coefficient module at one finite stage and its sign specialisations

Manuscript `diophantine_zq.tex`, Section `sec:arithmetic`: tex 2720–2741 (`A_i = (ℤ/2^i)[t]/t^i`,
`M_i = (T₂E ⊗ A_i)(χ_h Ψ_i)`; "For a fixed binary group `G`, use `A_i[G]` and the universal
quadratic character"), Definition `ex:arith-data` (tex 2744–2758) and tex 2789–2794 (`R_i = A_i[G]`
in the binary construction, `α_i = χ_0 ε Ψ_i` with `ε : G_K → G` the universal quadratic
character).

At a stage `s`, for the binary group `G = SignGroup b` and a FAMILY CHARACTER
`αG : G_{K,S₀} → (A_s[G])^×` (a parameter: it is not constructed here), this file builds

* `FamRing s b = (StageRing s)[G]` and `FamRingA s b = A_s[G]`, the ring isomorphism
  `famRingEquiv s b` (the stage isomorphism `stageEquiv s` on coefficients), the discrete topology
  on `FamRing s b`, and the naturality `stageEquiv_signEval` of the sign evaluations;
* the family coefficient module `FamMcoef K S₀ W s b αG = (E[2^s] ⊗ A_s[G])(αG)` (lane RC's generic
  `CoefMod` at the ring `A_s[G]`) and its inflation `FamMinS hS W s b αG` to `G_{K,S}`, as modules
  over `FamRing s b` through `famRingEquiv`; the Galois action commutes with the ring, the module is
  discrete, finite, and has a rank-two basis `famBasis` (from a rank-two basis of the scalar module,
  by scalar extension along `A_s → A_s[G]`);
* the specialisation `specM` at a sign character `x`: the coefficientwise `Determinant.signEval (sgnChar x) ⊗ id`
  from the family module to the address module `famM P s s` of a staged presentation, semilinear
  along `Determinant.signEval (sgnChar x)`, PROVED Galois-equivariant from the specialisation hypothesis
  `hspec` (`specM_smul_galois`), surjective (`specM_surjective`), with kernel the ideal
  `ker (Determinant.signEval (sgnChar x))` times the family module (`specM_eq_zero_iff`).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.MsFamilySelmer

open NumberField IsDedekindDomain TensorProduct
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Central ZInQ.Manuscript.RC.Wiring
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CommonCoordinate
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.LambdaCoef
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Manuscript.RC.Determinant (SignGroup sgnChar signEval_single)
open ZInQ.Contrib.CloudB3RC53.Duality (baseChangeAct baseChangeAct_tmul)

/-! ### The family coefficient rings -/

section Rings

/-- **The family stage ring `(StageRing s)[G]`** for the binary group `G = SignGroup b`
(tex 2722–2723, 2789). Kind: definition. -/
abbrev FamRing (s b : ℕ) : Type := MonoidAlgebra (StageRing s) (SignGroup b)

/-- **The family coefficient ring `A_s[G]`** (tex 2722–2723, 2789). Kind: definition. -/
abbrev FamRingA (s b : ℕ) : Type := MonoidAlgebra (Acoef s) (SignGroup b)

/-- **The stage isomorphism on coefficients**: `(StageRing s)[G] ≃ A_s[G]`, `stageEquiv s`
coefficientwise. Kind: definition. -/
def famRingEquiv (s b : ℕ) : FamRing s b ≃+* FamRingA s b :=
  MonoidAlgebra.mapRingEquiv (SignGroup b) (Limits.stageEquiv s)

theorem famRingEquiv_single (s b : ℕ) (g : SignGroup b) (r : StageRing s) :
    famRingEquiv s b (MonoidAlgebra.single g r) =
      MonoidAlgebra.single g (Limits.stageEquiv s r) :=
  MonoidAlgebra.mapRingEquiv_single _ r g

/-- **The discrete topology on the family stage ring** (the stage rings are finite discrete;
tex 4391–4400). Kind: definition. -/
instance famRingTop (s b : ℕ) : TopologicalSpace (FamRing s b) := ⊥

instance famRing_discrete (s b : ℕ) : DiscreteTopology (FamRing s b) := ⟨rfl⟩

/-- The family coefficient ring is finite. Kind: PROVED. -/
instance famRingA_finite (s b : ℕ) : Finite (FamRingA s b) := by
  have : Module.Finite (Acoef s) (FamRingA s b) :=
    Module.Finite.of_basis (MonoidAlgebra.basis (SignGroup b) (Acoef s))
  exact Module.finite_of_finite (Acoef s)

/-- **The sign evaluations are natural in the coefficients**: `stageEquiv (Determinant.signEval x r) =
Determinant.signEval x (famRingEquiv r)`. Kind: PROVED. -/
theorem stageEquiv_signEval {s b : ℕ} (χ : SignGroup b →* ℤˣ) (r : FamRing s b) :
    Limits.stageEquiv s (Determinant.signEval χ r) = Determinant.signEval χ (famRingEquiv s b r) := by
  have h : (Limits.stageEquiv s).toRingHom.comp (Determinant.signEval (O := StageRing s) χ).toRingHom =
      (Determinant.signEval (O := Acoef s) χ).toRingHom.comp (famRingEquiv s b).toRingHom := by
    refine MonoidAlgebra.ringHom_ext (fun c => ?_) (fun g => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, RingEquiv.toRingHom_eq_coe]
      rw [famRingEquiv_single, signEval_single, signEval_single, map_mul, map_intCast]
    · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, RingEquiv.toRingHom_eq_coe]
      rw [famRingEquiv_single, signEval_single, signEval_single, map_mul, map_intCast, map_one]
  exact congrArg (fun f : FamRing s b →+* Acoef s => f r) h

/-- The sign evaluation fixes the scalars: `Determinant.signEval x (algebraMap a) = a`. Kind: PROVED. -/
theorem signEval_algebraMap {O G : Type} [CommRing O] [CommMonoid G] (χ : G →* ℤˣ) (a : O) :
    Determinant.signEval χ (algebraMap O (MonoidAlgebra O G) a) = a :=
  (Determinant.signEval χ).commutes a

end Rings

/-! ### The family coefficient module -/

section Module

variable (K : Type) [Field K] [NumberField K] (S₀ : Set (HeightOneSpectrum (𝓞 K)))
  (W : WeierstrassCurve K) (s b : ℕ) (αG : GKS K S₀ →* (FamRingA s b)ˣ)

/-- **The family coefficient module `(E[2^s] ⊗ A_s[G])(αG)`** over `G_{K,S₀}` (tex 2722–2727,
2789–2794): lane RC's `CoefMod` at the ring `A_s[G]` and the family character `αG`.
Kind: definition. -/
abbrev FamMcoef : Type := CoefMod (FamRingA s b) αG (TorsS K S₀ W ((2 ^ s : ℕ) : ℤ))

/-- **The family module over `(StageRing s)[G]`** through `famRingEquiv s b` (tex 2789).
Kind: definition. -/
instance famMcoefModule : Module (FamRing s b) (FamMcoef K S₀ W s b αG) :=
  Module.compHom _ (famRingEquiv s b).toRingHom

theorem famMcoef_smul_def (r : FamRing s b) (m : FamMcoef K S₀ W s b αG) :
    r • m = (famRingEquiv s b r) • m := rfl

/-- The Galois action commutes with `(StageRing s)[G]` (tex 2722–2727). Kind: PROVED. -/
instance famMcoefSMulComm : SMulCommClass (GKS K S₀) (FamRing s b) (FamMcoef K S₀ W s b αG) :=
  ⟨fun g r m => by
    rw [famMcoef_smul_def, famMcoef_smul_def]
    exact smul_comm g (famRingEquiv s b r) m⟩

/-- The family module is finite (for `W` elliptic). Kind: PROVED. -/
instance famMcoef_finite [W.IsElliptic] : Finite (FamMcoef K S₀ W s b αG) := by
  have : Finite (TorsS K S₀ W ((2 ^ s : ℕ) : ℤ)) :=
    finite_torsS (by exact_mod_cast (pow_ne_zero s two_ne_zero : (2 : ℕ) ^ s ≠ 0))
  exact inferInstanceAs (Finite (CoefMod (FamRingA s b) αG (TorsS K S₀ W ((2 ^ s : ℕ) : ℤ))))

/-- The family module is discrete for `(StageRing s)[G]`. Kind: PROVED. -/
instance famMcoefContinuousConstSMul :
    ContinuousConstSMul (FamRing s b) (FamMcoef K S₀ W s b αG) :=
  ⟨fun _ => continuous_of_discreteTopology⟩

/-- The family module is a discrete `G_{K,S₀}`-module when `αG` has open kernel
(the generic `CoefMod` instance). Kind: PROVED. -/
example [IsOpenKer αG] : ContinuousSMul (GKS K S₀) (FamMcoef K S₀ W s b αG) := inferInstance

variable {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S₀ ⊆ S)

/-- **The family module inflated to `G_{K,S}`** (tex 3455–3463), as lane E2's `MinS` for the
scalar modules. Kind: definition. -/
abbrev FamMinS : Type := InflMod hS (FamMcoef K S₀ W s b αG)

instance famMinS_finite [W.IsElliptic] : Finite (FamMinS K S₀ W s b αG hS) :=
  inferInstanceAs (Finite (FamMcoef K S₀ W s b αG))

end Module

/-! ### The rank-two basis -/

section Basis

variable {K : Type} [Field K] [NumberField K] {S₀ : Set (HeightOneSpectrum (𝓞 K))}
  {W : WeierstrassCurve K} {s b : ℕ} (αG : GKS K S₀ →* (FamRingA s b)ˣ)

/-- `A_s[G] ⊗_{A_s} (A_s ⊗_ℤ T) ≃ A_s[G] ⊗_ℤ T` over `A_s[G]` (cancellation of the base change).
Kind: definition. -/
def famCancel (T : Type) [AddCommGroup T] :
    FamRingA s b ⊗[Acoef s] (Acoef s ⊗[ℤ] T) ≃ₗ[FamRingA s b] FamRingA s b ⊗[ℤ] T :=
  TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ (Acoef s) (FamRingA s b)
    (FamRingA s b) T

/-- **The rank-two basis of the family module over `A_s[G]`**, from a rank-two `A_s`-basis of
the scalar module `A_s ⊗_ℤ E[2^s]` by scalar extension along `A_s → A_s[G]` (tex 2722–2727,
2836–2838). Kind: definition. -/
def famBasisA (bA : Module.Basis (Fin 2) (Acoef s) (Acoef s ⊗[ℤ] TorsS K S₀ W ((2 ^ s : ℕ) : ℤ))) :
    Module.Basis (Fin 2) (FamRingA s b) (FamMcoef K S₀ W s b αG) :=
  ((Algebra.TensorProduct.basis (FamRingA s b) bA).map (famCancel _)).map
    (CoefMod.equiv (FamRingA s b) αG _)

/-- **The rank-two basis of the family module over `(StageRing s)[G]`** (tex 2722–2727, 2789,
2836–2838). Kind: definition. -/
def famBasis (bA : Module.Basis (Fin 2) (Acoef s) (Acoef s ⊗[ℤ] TorsS K S₀ W ((2 ^ s : ℕ) : ℤ))) :
    Module.Basis (Fin 2) (FamRing s b) (FamMcoef K S₀ W s b αG) :=
  (famBasisA αG bA).mapCoeffs (famRingEquiv s b).symm (fun c x => by
    rw [famMcoef_smul_def, RingEquiv.apply_symm_apply])

/-- The family module is free over `(StageRing s)[G]`, given a rank-two scalar basis
(tex 2722–2727). Kind: PROVED. -/
theorem famMcoef_free
    (bA : Module.Basis (Fin 2) (Acoef s) (Acoef s ⊗[ℤ] TorsS K S₀ W ((2 ^ s : ℕ) : ℤ))) :
    Module.Free (FamRing s b) (FamMcoef K S₀ W s b αG) :=
  Module.Free.of_basis (famBasis αG bA)

/-- **The `A_s`-basis of the scalar module of a staged presentation**: lane RC32's `mcoefBasis`
read over `A_s` through `stageEquiv s` (tex 2724–2727, 2836–2838). Kind: definition. -/
def scalarBasisA {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
    {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
    (P : StagedPresentation C D Fam x Ψ) (s : ℕ) :
    Module.Basis (Fin 2) (Acoef s)
      (Acoef s ⊗[ℤ] TorsS C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K) ((2 ^ s : ℕ) : ℤ)) :=
  (P.mcoefBasis s s).mapCoeffs (Limits.stageEquiv s) (fun _ _ => rfl)

end Basis

/-! ### The specialisation at a sign character -/

section Specialisation

variable {K : Type} [Field K] [NumberField K] {S₀ : Set (HeightOneSpectrum (𝓞 K))}
  {W : WeierstrassCurve K} {s b : ℕ} (T : Type) [AddCommGroup T]

/-- The coefficientwise sign evaluation `A_s[G] ⊗_ℤ T → A_s ⊗_ℤ T`, `Determinant.signEval χ ⊗ id`.
Kind: definition. -/
def specT (χ : SignGroup b →* ℤˣ) : FamRingA s b ⊗[ℤ] T →ₗ[ℤ] Acoef s ⊗[ℤ] T :=
  LinearMap.rTensor T (Determinant.signEval (O := Acoef s) χ).toRingHom.toAddMonoidHom.toIntLinearMap

theorem specT_tmul (χ : SignGroup b →* ℤˣ) (a : FamRingA s b) (t : T) :
    specT (s := s) T χ (a ⊗ₜ t) = Determinant.signEval χ a ⊗ₜ t := rfl

theorem specT_smul (χ : SignGroup b →* ℤˣ) (a : FamRingA s b) (m : FamRingA s b ⊗[ℤ] T) :
    specT T χ (a • m) = Determinant.signEval χ a • specT T χ m := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | tmul c t =>
    rw [TensorProduct.smul_tmul', specT_tmul, specT_tmul, smul_eq_mul, map_mul,
      TensorProduct.smul_tmul', smul_eq_mul]
  | add m m' hm hm' => rw [smul_add, map_add, hm, hm', map_add, smul_add]

theorem specT_baseChange (χ : SignGroup b →* ℤˣ) {G : Type} [Group G] [DistribMulAction G T]
    (g : G) (m : FamRingA s b ⊗[ℤ] T) :
    specT T χ (baseChangeAct (FamRingA s b) T g m) = baseChangeAct (Acoef s) T g (specT T χ m) := by
  induction m using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a t => rw [baseChangeAct_tmul, specT_tmul, specT_tmul, baseChangeAct_tmul]
  | add m m' hm hm' => rw [map_add, map_add, hm, hm', map_add, map_add]

theorem specT_surjective (χ : SignGroup b →* ℤˣ) : Function.Surjective (specT (s := s) T χ) :=
  LinearMap.rTensor_surjective T (g := (Determinant.signEval (O := Acoef s) χ).toRingHom.toAddMonoidHom.toIntLinearMap)
    (fun a => ⟨algebraMap (Acoef s) (FamRingA s b) a, signEval_algebraMap χ a⟩)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ)

/-- **The family module of the presentation's stage `s`**: `FamMinS` over the support `S₀ s`
inflated to `G_{K, S s}` for a family character `αG` over `G_{K,S₀ s}` (tex 2722–2727, 2789,
3455–3463). Kind: definition. -/
abbrev famMG (s : ℕ) (αG : GKS C.K (P.S₀ s) →* (FamRingA s Fam.b)ˣ) : Type :=
  FamMinS C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K) s Fam.b αG (P.hS s)

/-- **The specialisation hypothesis at the address**: the family character specialises to the
address character `χ_{h_x} Ψ_s` under the sign evaluation at `x` (tex 2789–2794; the shape of the
universal-character construction's `signEval_famChar_staged`). Kind: definition (Prop). -/
def SpecHyp (s : ℕ) (αG : GKS C.K (P.S₀ s) →* (FamRingA s Fam.b)ˣ) : Prop :=
  ∀ σ, Units.map (Determinant.signEval (O := Acoef s) (sgnChar x)).toMonoidHom (αG σ) = P.alphaF s s σ

/-- **The specialisation `famMG → famM P s s` at the address `x`** (tex 2789–2794, 3430–3440):
`Determinant.signEval (sgnChar x) ⊗ id` on `A_s[G] ⊗_ℤ E[2^s]`, semilinear along the sign evaluation of the
stage ring. Kind: definition. -/
def specM (s : ℕ) (αG : GKS C.K (P.S₀ s) →* (FamRingA s Fam.b)ˣ) :
    famMG P s αG →ₛₗ[(Determinant.signEval (O := StageRing s) (sgnChar x)).toRingHom] famM P s s where
  toFun m := specT (s := s) _ (sgnChar x) m
  map_add' m m' := map_add _ m m'
  map_smul' r m := by
    change specT _ (sgnChar x) (famRingEquiv s Fam.b r •
        (show FamRingA s Fam.b ⊗[ℤ] TorsS C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K)
          ((2 ^ s : ℕ) : ℤ) from m)) =
      Limits.stageEquiv s (Determinant.signEval (sgnChar x) r) • specT _ (sgnChar x) m
    rw [specT_smul, stageEquiv_signEval]

theorem specM_apply (s : ℕ) (αG : GKS C.K (P.S₀ s) →* (FamRingA s Fam.b)ˣ) (m : famMG P s αG) :
    specM P s αG m = specT (s := s) _ (sgnChar x) m := rfl

/-- **The specialisation is Galois-equivariant** (tex 2789–2794): from `SpecHyp`, as
`Determinant.signEval (αG σ · a) = α_x(σ) · Determinant.signEval a`. Kind: PROVED. -/
theorem specM_smul_galois (s : ℕ) (αG : GKS C.K (P.S₀ s) →* (FamRingA s Fam.b)ˣ)
    (hspec : SpecHyp P s αG) (σ : GKS C.K (P.S s)) (m : famMG P s αG) :
    specM P s αG (σ • m) = σ • specM P s αG m := by
  change specT _ (sgnChar x) (CoefMod.act (FamRingA s Fam.b) αG _ (inflMap C.K (P.hS s) σ) m) =
    CoefMod.act (Acoef s) (P.alphaF s s) _ (inflMap C.K (P.hS s) σ) (specT _ (sgnChar x) m)
  set τ := inflMap C.K (P.hS s) σ
  have hτ : Determinant.signEval (O := Acoef s) (sgnChar x) ((αG τ : (FamRingA s Fam.b)ˣ) : FamRingA s Fam.b) =
      ((P.alphaF s s τ : (Acoef s)ˣ) : Acoef s) := by
    rw [← hspec τ]; rfl
  change specT _ (sgnChar x) (((αG τ : (FamRingA s Fam.b)ˣ) : FamRingA s Fam.b) •
      baseChangeAct (FamRingA s Fam.b) _ τ (show FamRingA s Fam.b ⊗[ℤ] TorsS C.K (P.S₀ s)
        ((Ecurve ℓ).baseChange C.K) ((2 ^ s : ℕ) : ℤ) from m)) =
    ((P.alphaF s s τ : (Acoef s)ˣ) : Acoef s) • baseChangeAct (Acoef s) _ τ (specT _ (sgnChar x) m)
  rw [specT_smul, specT_baseChange, hτ]

/-- **The specialisation is surjective** (tex 3430–3440). Kind: PROVED. -/
theorem specM_surjective (s : ℕ) (αG : GKS C.K (P.S₀ s) →* (FamRingA s Fam.b)ˣ) :
    Function.Surjective (specM P s αG) :=
  specT_surjective _ (sgnChar x)

/-- **The kernel of the specialisation is `ker (Determinant.signEval (sgnChar x))` times the family module**
(tex 3430–3440): exactness of `− ⊗_ℤ E[2^s]` on `ker → A_s[G] → A_s` (the sign evaluation is
split surjective). Kind: PROVED. -/
theorem specM_eq_zero_iff (s : ℕ) (αG : GKS C.K (P.S₀ s) →* (FamRingA s Fam.b)ˣ)
    (m : famMG P s αG) :
    specM P s αG m = 0 ↔
      m ∈ (RingHom.ker (Determinant.signEval (O := StageRing s) (sgnChar x)).toRingHom) •
        (⊤ : Submodule (FamRing s Fam.b) (famMG P s αG)) := by
  set T := TorsS C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K) ((2 ^ s : ℕ) : ℤ)
  set g := (Determinant.signEval (O := Acoef s) (G := SignGroup Fam.b) (sgnChar x)).toRingHom.toAddMonoidHom.toIntLinearMap
  set I := RingHom.ker (Determinant.signEval (O := StageRing s) (sgnChar x)).toRingHom
  constructor
  · intro hm
    have hex : Function.Exact (LinearMap.ker g).subtype g := LinearMap.exact_subtype_ker_map g
    have hsurj : Function.Surjective g :=
      fun a => ⟨algebraMap (Acoef s) (FamRingA s Fam.b) a, signEval_algebraMap _ a⟩
    obtain ⟨y, rfl⟩ := ((rTensor_exact T hex hsurj) m).mp hm
    clear hm
    induction y using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | tmul i t =>
      have hi : Determinant.signEval (O := Acoef s) (sgnChar x) (i : FamRingA s Fam.b) = 0 := i.2
      set r := (famRingEquiv s Fam.b).symm (i : FamRingA s Fam.b)
      have hr : r ∈ I := by
        change Determinant.signEval (O := StageRing s) (sgnChar x) r = 0
        apply (Limits.stageEquiv s).injective
        rw [stageEquiv_signEval, RingEquiv.apply_symm_apply, hi, map_zero]
      have : LinearMap.rTensor T (LinearMap.ker g).subtype (i ⊗ₜ t) =
          r • (show famMG P s αG from (1 : FamRingA s Fam.b) ⊗ₜ[ℤ] t) := by
        rw [LinearMap.rTensor_tmul]
        change (i : FamRingA s Fam.b) ⊗ₜ t =
          famRingEquiv s Fam.b r • ((1 : FamRingA s Fam.b) ⊗ₜ[ℤ] t)
        rw [RingEquiv.apply_symm_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [this]
      exact Submodule.smul_mem_smul hr Submodule.mem_top
    | add y y' hy hy' => rw [map_add]; exact Submodule.add_mem _ hy hy'
  · intro hm
    refine Submodule.smul_induction_on hm (fun r hr n _ => ?_) (fun a a' ha ha' => ?_)
    · rw [LinearMap.map_smulₛₗ]
      have : (Determinant.signEval (O := StageRing s) (sgnChar x)).toRingHom r = 0 := hr
      rw [this]
      exact zero_smul (StageRing s) (specM P s αG n)
    · rw [map_add, ha, ha', add_zero]

end Specialisation

end ZInQ.Manuscript.RC.MsFamilySelmer
