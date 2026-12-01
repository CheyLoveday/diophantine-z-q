import ZInQKernel.Contrib.OneProof.Ms7Mx.Q2.PlaceMaps

/-!
# Q2′, part 24: the moving rows (piece CP4b2)

Lemma 8.8 (M: tex 3500–3515, 3686–3691, 5315–5334). At a new place `q ∈ S₀ ∖ S` (a place above a
moving prime `r`, outside `S`, so `q ∤ 2` and `T = T₂E^{(h)}` is unramified at `q`), replacing the
unramified condition by the full one adds the singular complex
`Q_q = [T → T, Φ_q − N(q)]` in degrees one and two (tex 5315–5323, the tame model (4.4), tex
3471–3481).

* `frobT` (definition): the arithmetic Frobenius `Φ_q` at `q` on `T₂E^{(h)}`, the action of the
  tree's Frobenius element `urFrobElt` of `G_{K,S}` at `q`.
* **`RmovRow`** (ROW R-mov; LEAF reading step, tex 5315–5334): the cone of the unramified-to-full
  condition map `urInfl q` on `E^{(h)}(K_S)[2^s]` is killed by the image of `det(Φ_q − N(q))` in
  `ℤ/2^s` (the adjugate identity on `Q_q`).
* **`FrobDetRow`** (ROW, printed identity tex 5326–5329): `det(Φ_q − N(q)) = N(q)·det(1 − Φ_q)`,
  recorded as `= u·det(1 − Φ_q)` with `u` a unit of `ℤ₂` (`N(q) = r` is odd).
* **`MovingTraceBound`** (named M ROW, tex 3509–3510 with 3686–3691; discharged by the
  manuscript-row program): `v₂ det(1 − Φ_q | T) ≤ c_E` at every new place, stated as
  `det(1 − Φ_q) ∣ 2^{c_E}` in `ℤ₂`. With `T₂E^{(h)} ≅ T₂E(χ_h)` this is
  `v₂ det(1 ∓ Fr_r | T₂E) ≤ c_E`
  according as `χ_h(r) = ±1`, the det form `v₂ det(1 ± Fr_r) ≤ c_E` of the manuscript. Full rational
  `2`-torsion forces `c_E ≥ 2` (`4 ∣ r + 1 ∓ a_r`).
* `coneBound_urInfl_of_rows` (PROVED): the three rows give the cone bound `2^{c_E}`.

Kinds: definitions, ROWS (hypotheses, not proved here) and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.Q2

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex (GKS Places NewPlaces)
open ZInQ.Manuscript.RC.LambdaCoef (TateS)
open ZInQ.Manuscript.RC.CoefModules (KS FullTorsion MinS IsOpenKer)
open ZInQ.Manuscript.RC.TwistDictionary (twistK)
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Manuscript.RC.Wiring (StageRing urFrobElt)
open ZInQ.Contrib.OneProof.MsHeegnerStages (Rz)

section Frob

variable {K : Type} [Field K] [NumberField K] {S S₀ : Set (HeightOneSpectrum (𝓞 K))}
  (W : WeierstrassCurve K)

/-- **The arithmetic Frobenius `Φ_q` on `T₂W`** at a new place `q ∉ S` (the action of the
Frobenius element of `G_{K,S}` at `q`). Definition. -/
def frobT (q : NewPlaces K S S₀) : TateS K S W →ₗ[ℤ_[2]] TateS K S W where
  toFun x := urFrobElt K q • x
  map_add' x y := smul_add _ x y
  map_smul' c x := smul_comm (urFrobElt K q) c x

/-- The absolute norm `N(q)` of a place, in `ℤ₂`. Definition. -/
def normZ₂ (q : NewPlaces K S S₀) : ℤ_[2] :=
  (Ideal.absNorm q.1.asIdeal : ℤ_[2])

/-- **ROW (printed identity, tex 5326–5329)**: `det(Φ_q − N(q)) = N(q)·det(1 − Φ_q)` with
`N(q)` a `2`-adic unit, at every new place. -/
def FrobDetRow : Prop :=
  ∀ q : NewPlaces K S S₀, ∃ u : ℤ_[2]ˣ,
    LinearMap.det (frobT W q - normZ₂ q • (1 : TateS K S W →ₗ[ℤ_[2]] TateS K S W)) =
      u * LinearMap.det (1 - frobT W q)

/-- **`MovingTraceBound` (named M row, det form; tex 3509–3510, 3686–3691)**: at every new place
`q ∈ S₀ ∖ S`, `v₂ det(1 − Φ_q | T₂W) ≤ c_E`, i.e. `det(1 − Φ_q) ∣ 2^{c_E}` in `ℤ₂`. -/
def MovingTraceBound (c_E : ℕ) : Prop :=
  ∀ q : NewPlaces K S S₀, LinearMap.det (1 - frobT (S₀ := S₀) W q) ∣ (2 : ℤ_[2]) ^ c_E

end Frob

section Rows

variable {K : Type} [Field K] [NumberField K] {S S₀ : Set (HeightOneSpectrum (𝓞 K))}
  (hS : S ⊆ S₀) (E : WeierstrassCurve K) (s : ℕ) {h : K}

attribute [local instance] ZInQ.Manuscript.RC.LambdaCoef.levTop
  ZInQ.Manuscript.RC.LambdaCoef.continuousSMul_lev levRz levRz_smulCommClass

/-- **ROW R-mov (tex 5315–5334)**: at every new place `q`, the cone of the unramified-to-full map
`urInfl q` on `E^{(h)}(K_S)[2^s]` is killed by the image of `det(Φ_q − N(q) | T₂E^{(h)})`. -/
def RmovRow : Prop :=
  ∀ q : NewPlaces K S S₀, ConeBound (urInfl hS E s (h := h) q)
    (algebraMap ℤ_[2] (Rz s) (LinearMap.det (frobT (twistK E h) q -
      normZ₂ q • (1 : TateS K S (twistK E h) →ₗ[ℤ_[2]] TateS K S (twistK E h)))))

/-- **The moving rows give the cone bound `2^{c_E}`** at every new place. PROVED. -/
theorem coneBound_urInfl_of_rows (c_E : ℕ) (hR : RmovRow hS E s (h := h))
    (hD : FrobDetRow (S := S) (S₀ := S₀) (twistK E h))
    (hM : MovingTraceBound (S := S) (S₀ := S₀) (twistK E h) c_E)
    (q : NewPlaces K S S₀) :
    ConeBound (urInfl hS E s (h := h) q) ((2 : Rz s) ^ c_E) := by
  obtain ⟨u, hu⟩ := hD q
  obtain ⟨e, he⟩ := hM q
  refine (hR q).of_dvd ⟨algebraMap ℤ_[2] (Rz s) (↑u⁻¹ * e), ?_⟩
  rw [← map_mul, hu, mul_mul_mul_comm, Units.mul_inv, one_mul, ← he, map_pow, map_ofNat]

end Rows

end ZInQ.Contrib.OneProof.Ms7Mx.Q2
