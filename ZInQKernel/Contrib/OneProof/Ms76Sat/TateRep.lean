import ZInQKernel.Contrib.OneProof.Ms72Final.Intertwining

/-!
# The Tate-representation intertwining is proved

`Ms72Final.TateRepIntertwining` asks, for every `E/ℚ` with `Δ ≠ 0`, a `ℤ₂`-linear isomorphism
`e : TateMod E 2 ≃ T₂(E(ℚ̄))` with `e ∘ tateRep E 2 h = T₂(h) ∘ e`. The Tate module `TateMod E 2`
is the Tate module of the points of `E` over `ℚ̄ = AlgebraicClosure ℚ`, and `tateRep E 2 h` is
the coordinatewise action of `h` on the points of every level; so `e` is the identity.

* **`tateRepIntertwining_proved`** (PROVED).

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms76Sat

open WeierstrassCurve WeierstrassCurve.Affine TauCeti

/-- **The Tate-representation intertwining** (PROVED): `e := LinearEquiv.refl`. -/
theorem tateRepIntertwining_proved : ZInQ.Contrib.OneProof.Ms72Final.TateRepIntertwining := by
  intro E _
  refine ⟨LinearEquiv.refl _ _, fun h x => ?_⟩
  rfl

end ZInQ.Contrib.OneProof.Ms76Sat
