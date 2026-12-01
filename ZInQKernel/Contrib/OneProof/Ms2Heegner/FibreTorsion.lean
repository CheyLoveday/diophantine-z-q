import ZInQKernel.Contrib.CloudB3E2Norm.H20PresClassOf
import ZInQKernel.Contrib.OneProof.MsHeegnerStages.Fibre0

/-!
# The fibre `t = 0` of the coefficient module `(T₂E ⊗ A_i)(α)` and of the ambient module

Manuscript `diophantine_zq.tex`: the coefficient module `M_i = (T₂E ⊗ A_i)(χ_h Ψ_i)`
(tex 2724–2727), `A_i = (ℤ/2^i)[t]/t^i` (tex 2725), the fibre `t = 0` of the finite stage
(tex 3912–3916), and the coefficient map `v ⊗ [δ] ↦ θ(δ) v` of (H20) (tex 3203–3215).

At `t = 0` the stage ring becomes `A_i/(t) = ℤ/2^i` and `M_i ⊗ A_i/(t) = E[2^i]`; when the
character reduces to `1` modulo `t` (the moving character `(1 + t)^ξ` always does, and `χ_h` is
trivial when `h = 1`) the Galois action on the fibre is the Galois action on `E[2^i]`.

* `c0 i : A_i → ℤ/2^i` (constant coefficient), `nu i : ℤ₂/2^i → ℤ/2^i`, **`nu_fib0`**:
  the fibre map `t ↦ 0` of the stage ring read through `A_s ≅ Λ/(2^s, t^s)`;
* `vsmul`: `c ↦ c.val • X` on a point killed by `2^i` (an additive map of `ℤ/2^i`);
* **`fibT`**: `M_i → E[2^i]`, `a ⊗ v ↦ c0(a) v` (the fibre of the coefficient module), with
  `fibT_tmul`, `fibT_smul` (coefficients act through `c0`), **`fibT_galois`** (equivariant for
  `g` with `c0(α g) = 1`);
* `epsA ψ : ℤ[Δ] → ℤ`, `[δ] ↦ c0(ψ δ)` (lifted), and **`ambFib`**: `ℤ[Δ] ⊗ E(K_{S₁}) → E(K_{S₁})`,
  `a ⊗ P ↦ epsA(a) P`, the fibre of the ambient module of points; **`ambFib_iota`**: on the image
  of the coefficient module it is `fibT` after the push (H20).

Kinds: definitions and PROVED.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace ZInQ.Contrib.OneProof.Ms2Heegner

open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Contrib.CloudB3E2.NormCochain
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Manuscript.RC.BaseZeroLimit (twoAdicStage)
open NumberField IsDedekindDomain TensorProduct

/-! ### The constant coefficient -/

/-- **The constant coefficient `A_i → ℤ/2^i`** (`t ↦ 0`; tex 2725). Kind: definition. -/
def c0 (i : ℕ) [NeZero i] : Acoef i →+* ZMod (2 ^ i) :=
  Ideal.Quotient.lift _ Polynomial.constantCoeff (fun a ha => by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    have hi : (0 : ℕ) < i := Nat.pos_of_ne_zero (NeZero.ne i)
    simp [Polynomial.constantCoeff_apply, hi.ne])

theorem c0_mk (i : ℕ) [NeZero i] (p : Polynomial (ZMod (2 ^ i))) :
    c0 i (Ideal.Quotient.mk _ p) = Polynomial.constantCoeff p :=
  Ideal.Quotient.lift_mk _ _ _

/-- **The reduction `ℤ₂/2^i → ℤ/2^i`**. Kind: definition. -/
def nu (i : ℕ) : ℤ_[2] ⧸ twoAdicStage i →+* ZMod (2 ^ i) :=
  Ideal.Quotient.lift _ (PadicInt.toZModPow i) (fun a ha => by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow]
    simpa [twoAdicStage] using ha)

theorem nu_mk (i : ℕ) (a : ℤ_[2]) :
    nu i (Ideal.Quotient.mk _ a) = PadicInt.toZModPow i a :=
  Ideal.Quotient.lift_mk _ _ _

/-- **The fibre `t = 0` of the stage ring is the constant coefficient** (tex 2725, 3912–3916):
`nu (fib0 a) = c0 (stageEquiv a)`. Kind: PROVED. -/
theorem nu_fib0 (i : ℕ) [NeZero i] (a : ZInQ.Manuscript.RC.Wiring.StageRing i) :
    nu i (ZInQ.Contrib.OneProof.MsHeegnerStages.fib0 i a) =
      c0 i (ZInQ.Manuscript.RC.Limits.stageEquiv i a) := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [show Ideal.Quotient.mk (ZInQ.Manuscript.RC.Limits.stageIdeal i) f =
      ZInQ.Manuscript.RC.Wiring.stageMk i f from rfl,
    ZInQ.Contrib.OneProof.MsHeegnerStages.fib0_stageMk, nu_mk]
  change _ = c0 i (Ideal.Quotient.mk _ (PowerSeries.trunc i
    (PowerSeries.map (PadicInt.toZModPow i) f)))
  rw [c0_mk, Polynomial.constantCoeff_apply, PowerSeries.coeff_trunc]
  simp only [Nat.pos_of_ne_zero (NeZero.ne i), ↓reduceIte, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-! ### `ℤ/2^i` acting on a point killed by `2^i` -/

section VSmul

variable {P : Type} [AddCommGroup P]

theorem nsmul_mod_of_torsion {n : ℕ} {X : P} (hX : n • X = 0) (k : ℕ) :
    (k % n) • X = k • X := by
  conv_rhs => rw [← Nat.mod_add_div k n]
  rw [add_nsmul, mul_nsmul, hX, nsmul_zero, add_zero]

/-- **`c ↦ c.val • X`** for `X` killed by `2^i`. Kind: definition. -/
def vsmul (i : ℕ) [NeZero i] (X : P) (hX : (2 ^ i : ℕ) • X = 0) : ZMod (2 ^ i) →+ P where
  toFun c := c.val • X
  map_zero' := by rw [ZMod.val_zero, zero_nsmul]
  map_add' a b := by
    rw [ZMod.val_add, nsmul_mod_of_torsion hX, add_nsmul]

theorem vsmul_apply (i : ℕ) [NeZero i] (X : P) (hX : (2 ^ i : ℕ) • X = 0) (c : ZMod (2 ^ i)) :
    vsmul i X hX c = c.val • X := rfl

theorem val_mul_nsmul (i : ℕ) [NeZero i] {X : P} (hX : (2 ^ i : ℕ) • X = 0) (a b : ZMod (2 ^ i)) :
    (a * b).val • X = a.val • b.val • X := by
  rw [ZMod.val_mul, nsmul_mod_of_torsion hX, mul_nsmul']

theorem val_one_nsmul (i : ℕ) [NeZero i] (X : P) : (1 : ZMod (2 ^ i)).val • X = X := by
  have : Fact (1 < 2 ^ i) := ⟨Nat.one_lt_two_pow (NeZero.ne i)⟩
  rw [ZMod.val_one, one_nsmul]

end VSmul

/-! ### The fibre of the coefficient module -/

section Coef

variable {K : Type} [Field K] [NumberField K] {S₀ : Set (HeightOneSpectrum (𝓞 K))}
  (W : WeierstrassCurve K) (i : ℕ) [NeZero i] (α : GKS K S₀ →* (Acoef i)ˣ)

omit [NumberField K] [NeZero i] in
theorem tors_kill (t : TorsT S₀ W i) : (2 ^ i : ℕ) • t = 0 :=
  Subtype.ext (AddSubgroup.torsionBy.nsmul_iff.1 t.2)

/-- The biadditive map `(a, v) ↦ c0(a).val • v`. Kind: definition. -/
def fibTT : Acoef i →+ TorsT S₀ W i →+ TorsT S₀ W i where
  toFun a := smulAddHom ℕ (TorsT S₀ W i) (c0 i a).val
  map_zero' := by
    ext t
    simp
  map_add' a b := AddMonoidHom.ext fun t => by
    simp only [AddMonoidHom.add_apply, smulAddHom_apply]
    rw [map_add]
    exact (vsmul i t (tors_kill W i t)).map_add _ _

/-- **The fibre `t = 0` of the coefficient module** `M_i = (A_i ⊗ E[2^i])(α) → E[2^i]`,
`a ⊗ v ↦ c0(a) v` (tex 2724–2727, 3912–3916). Kind: definition. -/
def fibT : Mcoef K S₀ W i α →+ TorsT S₀ W i :=
  (TensorProduct.liftAddHom (fibTT W i) (fun r a t => by
    rw [map_zsmul, AddMonoidHom.zsmul_apply, map_zsmul])).comp
    (CoefMod.equiv (Acoef i) α (TorsT S₀ W i)).symm.toLinearMap.toAddMonoidHom

theorem fibT_tmul (a : Acoef i) (t : TorsT S₀ W i) :
    fibT W i α (CoefMod.equiv (Acoef i) α (TorsT S₀ W i) (a ⊗ₜ t)) = (c0 i a).val • t := by
  unfold fibT
  rw [AddMonoidHom.comp_apply]
  erw [LinearEquiv.symm_apply_apply]
  rw [TensorProduct.liftAddHom_tmul]
  rfl

/-- **Coefficients act on the fibre through the constant coefficient**. Kind: PROVED. -/
theorem fibT_smul (a : Acoef i) (m : Mcoef K S₀ W i α) :
    fibT W i α (a • m) = (c0 i a).val • fibT W i α m := by
  obtain ⟨x, rfl⟩ := (CoefMod.equiv (Acoef i) α (TorsT S₀ W i)).surjective m
  rw [← LinearEquiv.map_smul]
  induction x using TensorProduct.inductionOn with
  | tmul b t =>
    rw [TensorProduct.smul_tmul', fibT_tmul, fibT_tmul, smul_eq_mul, map_mul,
      val_mul_nsmul i (tors_kill W i t)]
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, map_add, map_add, nsmul_add]

/-- **The fibre is Galois-equivariant where the character reduces to `1`** (tex 3912–3916):
`fibT (g • m) = g • fibT m` if `c0 (α g) = 1`. Kind: PROVED. -/
theorem fibT_galois (g : GKS K S₀) (hg : c0 i (α g : Acoef i) = 1) (m : Mcoef K S₀ W i α) :
    fibT W i α (g • m) = g • fibT W i α m := by
  obtain ⟨x, rfl⟩ := (CoefMod.equiv (Acoef i) α (TorsT S₀ W i)).surjective m
  induction x using TensorProduct.inductionOn with
  | tmul a t =>
    rw [CoefMod.smul_tmul, fibT_tmul, fibT_tmul, map_mul, hg, one_mul]
    exact ((DistribSMul.toAddMonoidHom (TorsT S₀ W i) g).map_nsmul _ t).symm
  | add x y hx hy => rw [map_add, smul_add, map_add, hx, hy, map_add, smul_add]

end Coef

/-! ### The fibre of the ambient module of points -/

section Amb

variable {K : Type} [Field K] [NumberField K] {S S₀ S₁ : Set (HeightOneSpectrum (𝓞 K))}
  (W : WeierstrassCurve K) (i : ℕ) [NeZero i] {Δ : Type} [CommGroup Δ] (ψ : Δ →* (Acoef i)ˣ)

/-- **`ℤ[Δ] → ℤ`, `[δ] ↦ c0(ψ δ)`** (lifted through `val`). Kind: definition. -/
def epsA : MonoidAlgebra ℤ Δ →+ ℤ :=
  MonoidAlgebra.liftNC (AddMonoidHom.id ℤ) fun δ => ((c0 i (ψ δ : Acoef i)).val : ℤ)

theorem epsA_single (δ : Δ) (n : ℤ) :
    epsA i ψ (MonoidAlgebra.single δ n) = n * ((c0 i (ψ δ : Acoef i)).val : ℤ) :=
  MonoidAlgebra.liftNC_single _ _ _ _

theorem epsA_one : epsA i ψ 1 = ((c0 i (1 : Acoef i)).val : ℤ) := by
  rw [MonoidAlgebra.one_def, epsA_single, map_one, Units.val_one, one_mul]

/-- **`epsA` is unchanged by a group element whose character value reduces to `1`**.
Kind: PROVED. -/
theorem epsA_of_mul (δ₀ : Δ) (h0 : c0 i (ψ δ₀ : Acoef i) = 1) (a : MonoidAlgebra ℤ Δ) :
    epsA i ψ (MonoidAlgebra.of ℤ Δ δ₀ * a) = epsA i ψ a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => rw [mul_zero]
  | add x y hx hy => rw [mul_add, map_add, map_add, hx, hy]
  | single δ n =>
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, one_mul, epsA_single,
      epsA_single, map_mul, Units.val_mul, map_mul, h0, one_mul]

/-- **The fibre of the ambient module** `ℤ[Δ] ⊗ E(K_{S₁}) → E(K_{S₁})`, `a ⊗ P ↦ epsA(a) P`.
Kind: definition. -/
def ambFib : ambU₀ S₁ W Δ →+ PtS K S₁ W :=
  (TensorProduct.liftAddHom ((smulAddHom ℤ (PtS K S₁ W)).comp (epsA i ψ)) (fun r a P => by
    rw [map_zsmul, AddMonoidHom.zsmul_apply, map_zsmul])).comp
    (CoefMod.equiv (MonoidAlgebra ℤ Δ) 1 (PtS K S₁ W)).symm.toLinearMap.toAddMonoidHom

theorem ambFib_tmul (a : MonoidAlgebra ℤ Δ) (P : PtS K S₁ W) :
    ambFib W i ψ (CoefMod.equiv (MonoidAlgebra ℤ Δ) 1 (PtS K S₁ W) (a ⊗ₜ P)) =
      epsA i ψ a • P := by
  unfold ambFib
  rw [AddMonoidHom.comp_apply]
  erw [LinearEquiv.symm_apply_apply]
  rw [TensorProduct.liftAddHom_tmul]
  rfl

omit [NumberField K] in
/-- **`c0 ∘ φ` and `epsA` agree on a point killed by `2^i`** (`φ = h20RingHom ψ`). Kind: PROVED. -/
theorem val_c0_h20_nsmul {Pt : Type} [AddCommGroup Pt] {X : Pt} (hX : (2 ^ i : ℕ) • X = 0)
    (a : MonoidAlgebra ℤ Δ) : (c0 i (h20RingHom ψ a)).val • X = epsA i ψ a • X := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero, ZMod.val_zero, zero_nsmul, map_zero, zero_zsmul]
  | add x y hx hy =>
    rw [map_add, map_add, ← vsmul_apply i X hX, map_add, vsmul_apply, vsmul_apply, hx, hy,
      map_add, add_zsmul]
  | single δ n =>
    have hφ : h20RingHom ψ (MonoidAlgebra.single δ n) = n • (ψ δ : Acoef i) := by
      simp [h20RingHom, MonoidAlgebra.lift_single]
    rw [hφ, map_zsmul, ← vsmul_apply i X hX, map_zsmul, vsmul_apply, epsA_single, mul_zsmul,
      natCast_zsmul]

end Amb

/-! ### The fibre of the Shapiro-level class -/

section Shap

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass groupRingTop ptSAction

variable {K : Type} [Field K] [NumberField K] {S S₀ S₁ : Set (HeightOneSpectrum (𝓞 K))}
  (hS : S₀ ⊆ S) (h01 : S₀ ⊆ S₁) (h1 : S₁ ⊆ S) (W : WeierstrassCurve K) [W.IsElliptic] (i : ℕ)
  [NeZero i] (s : KS K S₀) {h : K} (hs : s ^ 2 = algebraMap K (KS K S₀) h) (hs0 : s ≠ 0)
  [TopologicalSpace (Acoef i)] [DiscreteTopology (Acoef i)]
  {Δ : Type} [CommGroup Δ] [Finite Δ] (π : GKS K S₀ →* Δ) (ψ : Δ →* (Acoef i)ˣ)

/-- **(H20) at `t = 0`**: the push followed by the fibre is the ambient fibre on the image of
`ι = 1 ⊗ incl` (tex 3203–3215, 3912–3916). Kind: PROVED. -/
theorem ambFib_iota (m : shapMod₀ W i s hs hs0 π) :
    torsInclS h01 W i (fibT W i (alphaStage i s hs hs0 π ψ) (shapPush₀ W i s hs hs0 π ψ m)) =
      ambFib W i ψ (iotaS₀ h01 W i s hs hs0 π m) := by
  induction (show MonoidAlgebra ℤ Δ ⊗[ℤ] TorsT S₀ W i from m) using TensorProduct.inductionOn with
  | tmul a t =>
    rw [shapPush₀_tmul]
    erw [fibT_tmul]
    change _ = ambFib W i ψ (CoefMod.equiv (MonoidAlgebra ℤ Δ) (1 : GKS K S₁ →* (MonoidAlgebra ℤ Δ)ˣ) (PtS K S₁ W)
      (a ⊗ₜ torsInclS h01 W i t))
    rw [ambFib_tmul, map_nsmul]
    exact val_c0_h20_nsmul i ψ (by rw [← map_nsmul, tors_kill, map_zero]) a
  | add x y hx hy =>
    change torsInclS h01 W i (fibT W i _ (shapPush₀ W i s hs hs0 π ψ
        ((show shapMod₀ W i s hs hs0 π from x) + (show shapMod₀ W i s hs hs0 π from y)))) =
      ambFib W i ψ (iotaS₀ h01 W i s hs hs0 π
        ((show shapMod₀ W i s hs hs0 π from x) + (show shapMod₀ W i s hs hs0 π from y)))
    rw [map_add, map_add, map_add, map_add, map_add, hx, hy]

omit [W.IsElliptic] in
/-- **The ambient fibre is Galois-equivariant**: `ambFib (ρ(g) x) = g • ambFib x`.
Kind: PROVED. -/
theorem ambFib_rho (g : GKS K S) (x : ambU h1 W Δ) :
    ambFib W i ψ (ambRhoU h1 W Δ g x) = inflMap K h1 g • ambFib W i ψ x := by
  induction (show MonoidAlgebra ℤ Δ ⊗[ℤ] PtS K S₁ W from x) using TensorProduct.inductionOn with
  | tmul a P =>
    change ambFib W i ψ (inflMap K h1 g • (CoefMod.equiv (MonoidAlgebra ℤ Δ)
      (1 : GKS K S₁ →* (MonoidAlgebra ℤ Δ)ˣ) (PtS K S₁ W) (a ⊗ₜ P))) =
      inflMap K h1 g • ambFib W i ψ (CoefMod.equiv (MonoidAlgebra ℤ Δ)
      (1 : GKS K S₁ →* (MonoidAlgebra ℤ Δ)ˣ) (PtS K S₁ W) (a ⊗ₜ P))
    rw [CoefMod.smul_tmul, ambFib_tmul, ambFib_tmul, MonoidHom.one_apply, Units.val_one, one_mul]
    exact ((DistribSMul.toAddMonoidHom (PtS K S₁ W) (inflMap K h1 g)).map_zsmul _ P).symm
  | add x y hx hy =>
    change ambFib W i ψ (ambRhoU h1 W Δ g ((show ambU h1 W Δ from x) + (show ambU h1 W Δ from y))) =
      inflMap K h1 g • ambFib W i ψ ((show ambU h1 W Δ from x) + (show ambU h1 W Δ from y))
    rw [map_add]
    erw [map_add, map_add]
    rw [hx, hy, smul_add]

omit [W.IsElliptic] in
/-- The ambient fibre is unchanged by `[δ₀]` with `c0(ψ δ₀) = 1`. Kind: PROVED. -/
theorem ambFib_of_smul (δ₀ : Δ) (h0 : c0 i (ψ δ₀ : Acoef i) = 1) (x : ambU₀ S₁ W Δ) :
    ambFib W i ψ (MonoidAlgebra.of ℤ Δ δ₀ • x) = ambFib W i ψ x := by
  obtain ⟨y, rfl⟩ := (CoefMod.equiv (MonoidAlgebra ℤ Δ) (1 : GKS K S₁ →* (MonoidAlgebra ℤ Δ)ˣ) (PtS K S₁ W)).surjective x
  rw [← LinearEquiv.map_smul]
  induction y using TensorProduct.inductionOn with
  | tmul a P => rw [TensorProduct.smul_tmul', ambFib_tmul, ambFib_tmul, smul_eq_mul,
      epsA_of_mul i ψ δ₀ h0]
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, map_add, map_add]

omit [W.IsElliptic] in
/-- **The ambient fibre intertwines the twisted action `R = θ ρ` with the Galois action** when
every value of `θ` is some `[δ₀]` with `c0(ψ δ₀) = 1` (tex 3912–3916). Kind: PROVED. -/
theorem ambFib_R (H : Subgroup (GKS K S)) [H.Normal]
    (θ : GKS K S ⧸ H →* (MonoidAlgebra ℤ Δ)ˣ)
    (hθ : ∀ x, ∃ δ₀, (θ x : MonoidAlgebra ℤ Δ) = MonoidAlgebra.of ℤ Δ δ₀ ∧
      c0 i (ψ δ₀ : Acoef i) = 1)
    (g : GKS K S) (x : ambU h1 W Δ) :
    ambFib W i ψ (ZInQ.Contrib.CloudB3RC53.HeegnerCohomology.TwistedTransfer.R H
      (ambRhoU h1 W Δ) θ g x) = inflMap K h1 g • ambFib W i ψ x := by
  obtain ⟨δ₀, hδ, h0⟩ := hθ (g : GKS K S ⧸ H)
  change ambFib W i ψ ((θ (g : GKS K S ⧸ H) : MonoidAlgebra ℤ Δ) • ambRhoU h1 W Δ g x) = _
  rw [hδ]
  erw [ambFib_of_smul W i ψ δ₀ h0]
  exact ambFib_rho h1 W i ψ g x

end Shap

/-! ### The fibre of the class of an actual point: the Kummer cocycle of the trace -/

section Actual

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass groupRingTop ptSAction

open ZInQ.Contrib.CloudB3RC53.HeegnerCohomology.TwistedTransfer

variable {K : Type} [Field K] [NumberField K] {S S₀ S₁ : Set (HeightOneSpectrum (𝓞 K))}
  {hS : S₀ ⊆ S} {h01 : S₀ ⊆ S₁} {h1 : S₁ ⊆ S} {W : WeierstrassCurve K} [W.IsElliptic] {i : ℕ}
  [NeZero i] {s : KS K S₀} {h : K} {hs : s ^ 2 = algebraMap K (KS K S₀) h} {hs0 : s ≠ 0}
  {hFull : FullTorsion K S₀ W (2 ^ i)}
  [TopologicalSpace (Acoef i)] [DiscreteTopology (Acoef i)]
  {Δ : Type} [CommGroup Δ] [Finite Δ] {π : GKS K S₀ →* Δ} [IsOpenKer (alphaShap s hs hs0 π)]
  {P : Set (HeightOneSpectrum (𝓞 K))} {ι : Type} {place : ι × Bool → Places K S}

/-- **The weighted division point** `W' = ∑_δ r_δ Q₀` of an actual point, `Q₀` the fibre of its
division point (tex 3203–3215). Kind: definition. -/
def actualFibW (ψ : Δ →* (Acoef i)ˣ) {Tp : Finset ι}
    (A : ActualPoint hS h01 h1 W i s hs hs0 hFull π P place Tp) : PtS K S₁ W :=
  ∑ δ, inflMap K h1 (A.r δ) • ambFib W i ψ A.Q

/-- **The fibre `t = 0` of the Shapiro-level class of an actual point is the Kummer cocycle of
the weighted division point** (tex 3203–3215, 3293–3295, 3912–3916): if every value of the
character `χ_h [π]` (hence of the transfer character `θ`) is some `[δ₀]` with `c0(ψ δ₀) = 1`
(i.e. `θ` reduces to `1` at `t = 0`), then `fibre(ι⁻¹ 𝒯_θ κ(Q))(g) = g W' − W'`, `W' = ∑_δ r_δ Q₀`: at `t = 0` the twisted
transfer of the Kummer cocycle of `Q` is the Kummer cocycle of the corestricted point.
Kind: PROVED. -/
theorem actual_ambFib_shapClass (ψ : Δ →* (Acoef i)ˣ) {Tp : Finset ι}
    (A : ActualPoint hS h01 h1 W i s hs hs0 hFull π P place Tp)
    (hα : ∀ g, ∃ δ₀, (alphaInfl hS s hs hs0 π g : MonoidAlgebra ℤ Δ) =
      MonoidAlgebra.of ℤ Δ δ₀ ∧ c0 i (ψ δ₀ : Acoef i) = 1)
    (g : Fin 1 → GKS K S) :
    ambFib W i ψ (ambIotaS hS h01 h1 W i s hs hs0 π
        (ZInQ.Contrib.CloudB3E2.NormCochain.gval A.shapClass g)) =
      inflMap K h1 (g 0) • actualFibW ψ A - actualFibW ψ A := by
  have hθ : ∀ x, ∃ δ₀, (thetaH hS s hs hs0 π A.H A.hH x : MonoidAlgebra ℤ Δ) =
      MonoidAlgebra.of ℤ Δ δ₀ ∧ c0 i (ψ δ₀ : Acoef i) = 1 := by
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    exact hα g
  rw [A.shapClass_spec g]
  have hk := (kummer_weighted_sum A.H A.r A.hr (ambRhoU h1 W Δ)
    (thetaH hS s hs hs0 π A.H A.hH) ((2 ^ i : ℕ) : ℤ) A.y A.Q A.hQ).2 g
  unfold kummerCochain
  rw [hk]
  erw [map_sub, ambFib_R h1 W i ψ A.H _ hθ, map_sum]
  have hs : ∑ δ, ambFib W i ψ (R A.H (ambRhoU h1 W Δ) (thetaH hS s hs hs0 π A.H A.hH) (A.r δ) A.Q) =
      actualFibW ψ A :=
    Finset.sum_congr rfl fun δ _ => ambFib_R h1 W i ψ A.H _ hθ (A.r δ) A.Q
  rw [hs]

/-- **The trace of the fibre of the point**, `∑_δ r_δ y₀` over the transversal of
`G_{K,S}/H` (for the actual Heegner point of conductor `d`, `H = G_{H_d}`: the trace
`Tr_{H_d/K}` of the realized Heegner point). Kind: definition. -/
def actualTrace (ψ : Δ →* (Acoef i)ˣ) {Tp : Finset ι}
    (A : ActualPoint hS h01 h1 W i s hs hs0 hFull π P place Tp) : PtS K S₁ W :=
  ∑ δ, inflMap K h1 (A.r δ) • ambFib W i ψ A.y

/-- **`2^i W' = ∑_δ r_δ y₀`**: the weighted division point divides the trace of the fibre of
the point. Kind: PROVED. -/
theorem actualFibW_nsmul (ψ : Δ →* (Acoef i)ˣ) {Tp : Finset ι}
    (A : ActualPoint hS h01 h1 W i s hs hs0 hFull π P place Tp) :
    ((2 ^ i : ℕ) : ℤ) • actualFibW ψ A = actualTrace ψ A := by
  rw [actualFibW, actualTrace, Finset.smul_sum, ← A.hQ]
  refine Finset.sum_congr rfl fun δ _ => ?_
  have e : ambFib W i ψ (((2 ^ i : ℕ) : ℤ) • A.Q) = ((2 ^ i : ℕ) : ℤ) • ambFib W i ψ A.Q :=
    map_zsmul (ambFib W i ψ) _ A.Q
  rw [e]
  exact ((DistribSMul.toAddMonoidHom (PtS K S₁ W) (inflMap K h1 (A.r δ))).map_zsmul _ _).symm

section Push

attribute [local instance] mcoefModuleK

/-- **The fibre `t = 0` of the global class `g_x = push(shapClass)` of an actual point**
(tex 3203–3215, 3912–3916): `fib(g_x(g)) = g W' − W'`. Kind: PROVED. -/
theorem actual_fibT_gx (ψ : Δ →* (Acoef i)ˣ) [IsOpenKer (alphaStage i s hs hs0 π ψ)]
    (k : Type) [CommRing k] [TopologicalSpace k] [DiscreteTopology k] [StageIsoA k i]
    {Tp : Finset ι} (A : ActualPoint hS h01 h1 W i s hs hs0 hFull π P place Tp)
    (hα : ∀ g, ∃ δ₀, (alphaInfl hS s hs hs0 π g : MonoidAlgebra ℤ Δ) =
      MonoidAlgebra.of ℤ Δ δ₀ ∧ c0 i (ψ δ₀ : Acoef i) = 1)
    (g : Fin 1 → GKS K S) :
    torsInclS h01 W i (fibT W i (alphaStage i s hs hs0 π ψ)
      (ZInQ.Contrib.CloudB3E2.NormCochain.gval (A := k) (G := GKS K S)
        (M := MinS hS W i (alphaStage i s hs hs0 π ψ))
        (gx hS h01 h1 W i s hs hs0 hFull π ψ P k place A) g)) =
      inflMap K h1 (g 0) • actualFibW ψ A - actualFibW ψ A := by
  have h2 := actual_ambFib_shapClass ψ A hα g
  refine Eq.trans ?_ h2
  exact ambFib_iota h01 W i s hs hs0 π ψ _

end Push

end Actual

end ZInQ.Contrib.OneProof.Ms2Heegner
