import ZInQKernel.Contrib.CloudB3RC53.PairedFunctional.SelmerPairing

/-!
# Route B, step 1: killing `H³` of a Selmer cone from two reductions

For Selmer data `D = (G, U, L, res, ι)` the cone `selCx D` has terms `G^n × U^n × L^{n-1}` and
differential `(g, u, l) ↦ (dg, du, res g − ι u − dl)`. If every global `3`-cocycle is a coboundary
(`hG`) and the "local" part of every `3`-cocycle is killed by `t` up to a global `2`-cocycle
(`hL`), then `t` kills `H³(selCx D)`.

* **`selCone_killed`** (PROVED).

Kind: PROVED.
-/

namespace ZInQ.Contrib.OneProof.Ms7Mx.E6

open ZInQ.Contrib.CloudB3RC53.PairedFunctional

variable {S : Type} [CommRing S]

/-- **`t` kills the third cohomology of a Selmer cone** from the vanishing of global `H³` and
the local reduction. Kind: PROVED. -/
theorem selCone_killed (D : SelData S) (t : S)
    (hG : ∀ g : D.G.X 3, D.G.d 3 4 rfl g = 0 → ∃ g', D.G.d 2 3 rfl g' = g)
    (hL : ∀ (u : D.U.X 3) (l : D.L.X 2), D.U.d 3 4 rfl u = 0 →
      D.ι.f 3 3 rfl u + D.L.d 2 3 rfl l = 0 →
      ∃ (a : D.G.X 2) (b : D.U.X 2) (c : D.L.X 1), D.G.d 2 3 rfl a = 0 ∧
        D.U.d 2 3 rfl b = t • u ∧ D.res.f 2 2 rfl a - D.ι.f 2 2 rfl b - D.L.d 1 2 rfl c = t • l)
    (x : (selCx D).X 3) (hx : (selCx D).d 3 4 rfl x = 0) :
    ∃ w, t • x = (selCx D).d 2 3 rfl w := by
  obtain ⟨g, u, l⟩ := x
  have hx' : selD D 3 4 rfl (g, u, l) = 0 := hx
  have h1 : D.G.d 3 4 rfl g = 0 := congrArg Prod.fst hx'
  have h2 : D.U.d 3 4 rfl u = 0 := congrArg (fun p => p.2.1) hx'
  have h3 : D.res.f 3 3 rfl g - D.ι.f 3 3 rfl u - D.L.d 2 3 rfl l = 0 :=
    congrArg (fun p => p.2.2) hx'
  let l₂ : D.L.X 2 := l
  have h3' : D.res.f 3 3 rfl g - D.ι.f 3 3 rfl u - D.L.d 2 3 rfl l₂ = 0 := h3
  obtain ⟨g', hg'⟩ := hG g h1
  have hcomm : D.res.f 3 3 rfl (D.G.d 2 3 rfl g') = D.L.d 2 3 rfl (D.res.f 2 2 rfl g') :=
    D.res.comm 2 3 2 3 rfl rfl rfl rfl g'
  have hrel : D.ι.f 3 3 rfl u + D.L.d 2 3 rfl (l₂ - D.res.f 2 2 rfl g') = 0 := by
    rw [map_sub, ← hcomm, hg']
    rw [sub_sub, sub_eq_zero] at h3'
    rw [h3']
    abel
  obtain ⟨a, b, c, ha, hb, hc⟩ := hL u (l₂ - D.res.f 2 2 rfl g') h2 hrel
  refine ⟨((t • g' + a : D.G.X 2), b, c), ?_⟩
  show (t • g, t • u, t • l) = selD D 2 3 rfl (t • g' + a, b, c)
  have e1 : D.G.d 2 3 rfl (t • g' + a) = t • g := by
    rw [map_add, map_smul, hg', ha, add_zero]
  have e3 : D.res.f 2 2 rfl (t • g' + a) - D.ι.f 2 2 rfl b - D.L.d 1 2 rfl c = t • l₂ := by
    rw [map_add, map_smul, add_sub_assoc, add_sub_assoc, hc, smul_sub]
    abel
  exact Prod.ext e1.symm (Prod.ext hb.symm e3.symm)

end ZInQ.Contrib.OneProof.Ms7Mx.E6
