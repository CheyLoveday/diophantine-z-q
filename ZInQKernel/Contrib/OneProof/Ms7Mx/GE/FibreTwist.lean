import ZInQKernel.Contrib.OneProof.Ms2Heegner.FibreTorsion

/-!
# G-E, E4.5 (A): the fibre `t = 0` of an actual class for a character `χ_h ≠ 1`

Manuscript `diophantine_zq.tex`, tex 3203–3215 (the transfer of the Kummer cocycle), 3289–3295
(twisted sums), 3912–3916 (the fibre `t = 0`, `m_i = a_{r_i} − 2χ_h(r_i)`).

Main's `Ms2Heegner.FibreTorsion` treats a transfer character `θ` that reduces to `1` at `t = 0`
(`h_x = 1`). For `h_x ≠ 1` the character `θ = χ_h[Ψ]` reduces at `t = 0` to the sign `χ_h(g) = ±1`.
Here every value of `θ` is `χ(g) [δ₀]` with `c0(ψ δ₀) = 1`; then:

* `epsA_zsmul_of_mul`, `ambFib_of_smul_units` (PROVED): the ambient fibre multiplies by `χ(g)`;
* **`ambFib_Rχ`** (PROVED): `ambFib (R_θ(g) x) = χ(g) · g · ambFib x`;
* **`actualFibWχ`** (definition): `W'^χ = Σ_δ χ(r_δ) r_δ Q₀`; `actualTraceχ` (definition):
  `Σ_δ χ(r_δ) r_δ y₀`; **`actualFibWχ_nsmul`** (PROVED): `2^i W'^χ = Σ_δ χ(r_δ) r_δ y₀`;
* **`actual_ambFib_shapClassχ`**, **`actual_fibT_gxχ`** (PROVED): the fibre `t = 0` of the
  Shapiro-level class, and of the global class `g_x`, of an actual point is the `χ`-twisted
  Kummer cocycle `g ↦ χ(g) g W'^χ − W'^χ` (from main's `kummer_weighted_sum`, general in `θ`).

At `χ = 1` these are main's `ambFib_R`, `actualFibW`, `actual_ambFib_shapClass` and
`actual_fibT_gx`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.GE

open ZInQ.Contrib.OneProof.Ms2Heegner
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Contrib.CloudB3E2.NormCochain
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open NumberField IsDedekindDomain TensorProduct

/-! ### The ambient fibre and a sign -/

section Amb

variable {K : Type} [Field K] [NumberField K] {S₁ : Set (HeightOneSpectrum (𝓞 K))}
  (W : WeierstrassCurve K) (i : ℕ) [NeZero i] [TopologicalSpace (Acoef i)]
  [DiscreteTopology (Acoef i)] {Δ : Type} [CommGroup Δ] [Finite Δ] (ψ : Δ →* (Acoef i)ˣ)

omit [TopologicalSpace (Acoef i)] [DiscreteTopology (Acoef i)] [Finite Δ] in
/-- `epsA` of `ε · [δ₀] · a` is `ε · epsA a` when `c0(ψ δ₀) = 1` (PROVED). -/
theorem epsA_zsmul_of_mul (ε : ℤ) (δ₀ : Δ) (h0 : c0 i (ψ δ₀ : Acoef i) = 1)
    (a : MonoidAlgebra ℤ Δ) :
    epsA i ψ ((ε • MonoidAlgebra.of ℤ Δ δ₀) * a) = ε * epsA i ψ a := by
  rw [smul_mul_assoc, map_zsmul, epsA_of_mul i ψ δ₀ h0, smul_eq_mul]

/-- **The ambient fibre of `(ε [δ₀]) • x` is `ε •` the fibre of `x`** (PROVED). -/
theorem ambFib_of_smul_units (ε : ℤ) (δ₀ : Δ) (h0 : c0 i (ψ δ₀ : Acoef i) = 1)
    (x : ambU₀ S₁ W Δ) :
    ambFib W i ψ ((ε • MonoidAlgebra.of ℤ Δ δ₀) • x) = ε • ambFib W i ψ x := by
  rw [smul_assoc, map_zsmul, ambFib_of_smul W i ψ δ₀ h0]

end Amb

/-! ### The twisted action on the fibre -/

section Shap

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass groupRingTop ptSAction

open ZInQ.Contrib.CloudB3RC53.HeegnerCohomology.TwistedTransfer

variable {K : Type} [Field K] [NumberField K] {S S₁ : Set (HeightOneSpectrum (𝓞 K))}
  (h1 : S₁ ⊆ S) (W : WeierstrassCurve K) (i : ℕ) [NeZero i] [TopologicalSpace (Acoef i)]
  [DiscreteTopology (Acoef i)] {Δ : Type} [CommGroup Δ] [Finite Δ]
  (ψ : Δ →* (Acoef i)ˣ)

/-- **The ambient fibre intertwines the twisted action `R_θ` with `χ(g) · g`** when every value
`θ(g)` is `χ(g) [δ₀]` with `c0(ψ δ₀) = 1` (PROVED; tex 3912–3916). -/
theorem ambFib_Rχ (H : Subgroup (GKS K S)) [H.Normal]
    (θ : GKS K S ⧸ H →* (MonoidAlgebra ℤ Δ)ˣ) (χ : GKS K S →* ℤˣ)
    (hθ : ∀ g : GKS K S, ∃ δ₀, (θ (g : GKS K S ⧸ H) : MonoidAlgebra ℤ Δ) =
      ((χ g : ℤˣ) : ℤ) • MonoidAlgebra.of ℤ Δ δ₀ ∧ c0 i (ψ δ₀ : Acoef i) = 1)
    (g : GKS K S) (x : ambU h1 W Δ) :
    ambFib W i ψ (R H (ambRhoU h1 W Δ) θ g x) =
      ((χ g : ℤˣ) : ℤ) • (inflMap K h1 g • ambFib W i ψ x) := by
  obtain ⟨δ₀, hδ, h0⟩ := hθ g
  change ambFib W i ψ ((θ (g : GKS K S ⧸ H) : MonoidAlgebra ℤ Δ) • ambRhoU h1 W Δ g x) = _
  rw [hδ]
  erw [ambFib_of_smul_units W i ψ _ δ₀ h0]
  rw [ambFib_rho h1 W i ψ g x]

end Shap

/-! ### The fibre of the class of an actual point -/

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

/-- **The `χ`-weighted division point** `W'^χ = Σ_δ χ(r_δ) r_δ Q₀` of an actual point
(definition). -/
def actualFibWχ (ψ : Δ →* (Acoef i)ˣ) (χ : GKS K S →* ℤˣ) {Tp : Finset ι}
    (A : ActualPoint hS h01 h1 W i s hs hs0 hFull π P place Tp) : PtS K S₁ W :=
  ∑ δ, ((χ (A.r δ) : ℤˣ) : ℤ) • (inflMap K h1 (A.r δ) • ambFib W i ψ A.Q)

/-- **The `χ`-weighted trace of the fibre of the point**, `Σ_δ χ(r_δ) r_δ y₀` (definition). -/
def actualTraceχ (ψ : Δ →* (Acoef i)ˣ) (χ : GKS K S →* ℤˣ) {Tp : Finset ι}
    (A : ActualPoint hS h01 h1 W i s hs hs0 hFull π P place Tp) : PtS K S₁ W :=
  ∑ δ, ((χ (A.r δ) : ℤˣ) : ℤ) • (inflMap K h1 (A.r δ) • ambFib W i ψ A.y)

omit [TopologicalSpace (Acoef i)] [DiscreteTopology (Acoef i)] [Finite Δ]
  [IsOpenKer (alphaShap s hs hs0 π)] in
/-- **`2^i W'^χ = Σ_δ χ(r_δ) r_δ y₀`** (PROVED). -/
theorem actualFibWχ_nsmul (ψ : Δ →* (Acoef i)ˣ) (χ : GKS K S →* ℤˣ) {Tp : Finset ι}
    (A : ActualPoint hS h01 h1 W i s hs hs0 hFull π P place Tp) :
    ((2 ^ i : ℕ) : ℤ) • actualFibWχ ψ χ A = actualTraceχ ψ χ A := by
  rw [actualFibWχ, actualTraceχ, Finset.smul_sum, ← A.hQ]
  refine Finset.sum_congr rfl fun δ _ => ?_
  have e : ambFib W i ψ (((2 ^ i : ℕ) : ℤ) • A.Q) = ((2 ^ i : ℕ) : ℤ) • ambFib W i ψ A.Q :=
    map_zsmul (ambFib W i ψ) _ A.Q
  rw [e, smul_comm]
  congr 1
  exact ((DistribSMul.toAddMonoidHom (PtS K S₁ W) (inflMap K h1 (A.r δ))).map_zsmul _ _).symm

/-- **The fibre `t = 0` of the Shapiro-level class of an actual point is the `χ`-twisted Kummer
cocycle of `W'^χ`** (PROVED; tex 3203–3215, 3289–3295, 3912–3916): if every value of
`χ_h[π]` is `χ(g) [δ₀]` with `c0(ψ δ₀) = 1`, then
`fibre(ι⁻¹ 𝒯_θ κ(Q))(g) = χ(g) g W'^χ − W'^χ`. -/
theorem actual_ambFib_shapClassχ (ψ : Δ →* (Acoef i)ˣ) (χ : GKS K S →* ℤˣ) {Tp : Finset ι}
    (A : ActualPoint hS h01 h1 W i s hs hs0 hFull π P place Tp)
    (hα : ∀ g, ∃ δ₀, (alphaInfl hS s hs hs0 π g : MonoidAlgebra ℤ Δ) =
      ((χ g : ℤˣ) : ℤ) • MonoidAlgebra.of ℤ Δ δ₀ ∧ c0 i (ψ δ₀ : Acoef i) = 1)
    (g : Fin 1 → GKS K S) :
    ambFib W i ψ (ambIotaS hS h01 h1 W i s hs hs0 π
        (ZInQ.Contrib.CloudB3E2.NormCochain.gval A.shapClass g)) =
      ((χ (g 0) : ℤˣ) : ℤ) • (inflMap K h1 (g 0) • actualFibWχ ψ χ A) - actualFibWχ ψ χ A := by
  have hθ : ∀ g : GKS K S, ∃ δ₀,
      (thetaH hS s hs hs0 π A.H A.hH (g : GKS K S ⧸ A.H) : MonoidAlgebra ℤ Δ) =
      ((χ g : ℤˣ) : ℤ) • MonoidAlgebra.of ℤ Δ δ₀ ∧ c0 i (ψ δ₀ : Acoef i) = 1 :=
    fun g => hα g
  rw [A.shapClass_spec g]
  have hk := (kummer_weighted_sum A.H A.r A.hr (ambRhoU h1 W Δ)
    (thetaH hS s hs hs0 π A.H A.hH) ((2 ^ i : ℕ) : ℤ) A.y A.Q A.hQ).2 g
  unfold kummerCochain
  rw [hk]
  erw [map_sub, ambFib_Rχ h1 W i ψ A.H _ χ hθ, map_sum]
  have hs : ∑ δ, ambFib W i ψ (R A.H (ambRhoU h1 W Δ) (thetaH hS s hs hs0 π A.H A.hH) (A.r δ) A.Q) =
      actualFibWχ ψ χ A :=
    Finset.sum_congr rfl fun δ _ => ambFib_Rχ h1 W i ψ A.H _ χ hθ (A.r δ) A.Q
  rw [hs]

section Push

attribute [local instance] mcoefModuleK

/-- **The fibre `t = 0` of the global class `g_x` of an actual point for `χ_h ≠ 1`**
(PROVED; tex 3203–3215, 3912–3916): `fib(g_x(g)) = χ(g) g W'^χ − W'^χ`. -/
theorem actual_fibT_gxχ (ψ : Δ →* (Acoef i)ˣ) (χ : GKS K S →* ℤˣ)
    [IsOpenKer (alphaStage i s hs hs0 π ψ)]
    (k : Type) [CommRing k] [TopologicalSpace k] [DiscreteTopology k] [StageIsoA k i]
    {Tp : Finset ι} (A : ActualPoint hS h01 h1 W i s hs hs0 hFull π P place Tp)
    (hα : ∀ g, ∃ δ₀, (alphaInfl hS s hs hs0 π g : MonoidAlgebra ℤ Δ) =
      ((χ g : ℤˣ) : ℤ) • MonoidAlgebra.of ℤ Δ δ₀ ∧ c0 i (ψ δ₀ : Acoef i) = 1)
    (g : Fin 1 → GKS K S) :
    torsInclS h01 W i (fibT W i (alphaStage i s hs hs0 π ψ)
      (ZInQ.Contrib.CloudB3E2.NormCochain.gval (A := k) (G := GKS K S)
        (M := MinS hS W i (alphaStage i s hs hs0 π ψ))
        (gx hS h01 h1 W i s hs hs0 hFull π ψ P k place A) g)) =
      ((χ (g 0) : ℤˣ) : ℤ) • (inflMap K h1 (g 0) • actualFibWχ ψ χ A) - actualFibWχ ψ χ A := by
  have h2 := actual_ambFib_shapClassχ ψ χ A hα g
  refine Eq.trans ?_ h2
  exact ambFib_iota h01 W i s hs hs0 π ψ _

end Push

end Actual

end ZInQ.Contrib.OneProof.Ms7Mx.GE
