import ZInQKernel.Contrib.OneProof.Ms7Mx.E6.Base

/-!
# Satisfiability of the narrowed duality and central inputs

The narrowed inputs of `E6BaseN` are checked against the old ones and for inhabitants at the
fixed datum `ℓ = 11` where the tree allows:

* `H3DualAt`: implied by the old `ConjDualityAt` (`h3DualAt_of_conjDualityAt`), so no stronger;
  its setting (no real place, `S₀ s` finite and containing the places over `2`) holds at every
  consumed instance (`h3DualAt_setting`);
  inhabited at the stage `s = 0` for every presentation at `ℓ = 11` (`h3DualAt_zero_eleven`);
  `H3InjDual` holds whenever the degree-three cochains vanish (`h3InjDual_of_subsingleton`), so
  the predicate is not empty;
* the central inputs `comp` and `facts`: together exactly as strong as the old `central`
  (`centralComparisonPre_iff`); every old base gives a narrowed one with the same derived package
  (`E6Base.toN_Q`). No Lean inhabitant at `ℓ = 11`: both are manuscript inputs, as before.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E6

open NumberField IsDedekindDomain
open ZInQ.Manuscript.MsEq35
open ZInQ.Manuscript.RC.Wiring (WData)
open ZInQ.Manuscript.RC.Wiring.Eq35Leaf (RingInstance)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.CloudB3RC53 (Ecurve)

/-- **`H3InjDual` holds when the degree-three cochains vanish.** Kind: PROVED. -/
theorem h3InjDual_of_subsingleton {R : Type*} [CommRing R] (C C' : GCx R)
    [Subsingleton (C.X 3)] (ψ : C.X 3 →ₗ[R] Module.Dual R (C'.X 0)) : H3InjDual C C' ψ :=
  fun _ _ _ _ => ⟨0, Subsingleton.elim _ _⟩

/-- **The narrowed duality at `ℓ = 11`, stage `0`.** Kind: PROVED. -/
theorem h3DualAt_zero_eleven [(Ecurve 11).IsElliptic] {h k : ℤ} (P : RIPresentation 11 h k) :
    H3DualAt P 0 :=
  h3DualAt_zero P

/-- **The narrowed duality is no stronger than the old one, at `ℓ = 11`.** Kind: PROVED. -/
theorem h3DualAt_of_conjDualityAt_eleven [(Ecurve 11).IsElliptic] {h k : ℤ}
    (P : RIPresentation 11 h k) (s : ℕ) (hD : Ms7E6.ConjDualityAt P s) : H3DualAt P s :=
  h3DualAt_of_conjDualityAt P s hD

/-- **The setting of `H3DualAt` holds at every consumed instance**: the field of the retained
data of a ring instance has no real place, and its support at every stage is finite and contains
the places over `2`. Kind: PROVED. -/
theorem h3DualAt_setting {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}
    (hN : ZInQ.Contrib.CloudB3RC53.CST.newformLevel (Ecurve ℓ) ≠ 0) (r : RingInstance W)
    (D : ZInQ.Contrib.OneProof.Ms3Eq35.RetainedInstanceDataT W r) (s : ℕ) :
    (∀ w : InfinitePlace D.P.K, w.IsComplex) ∧
      (∀ v : HeightOneSpectrum (𝓞 D.P.K), (2 : 𝓞 D.P.K) ∈ v.asIdeal → v ∈ D.P.S₀ s) ∧
      (D.P.S₀ s).Finite :=
  ⟨isComplex_of_neg _ (ringInstance_k_neg r), two_mem_S₀_of_supportText _ D.hS s,
    S₀_finite_of_supportText _ hN (ZInQ.Contrib.OneProof.Ms7Final.SweepA.ringInstance_h_ne_zero r)
      D.hS s⟩

end ZInQ.Contrib.OneProof.Ms7Mx.E6
