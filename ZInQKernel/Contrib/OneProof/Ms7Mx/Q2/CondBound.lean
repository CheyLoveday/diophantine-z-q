import ZInQKernel.Contrib.OneProof.Ms7Mx.Q2.Transfers

/-!
# Q2′, part 18: change of local conditions with bounded quotient (piece CP4b1)

Lemma 8.8 (M: tex 5315–5353, 3501–3530). The stage comparison changes local conditions at three
kinds of places (Kummer to full away from the support of the stage, unramified to full at the new
places, the Kummer fibre at the old places). Each change `f : U' → U` is degreewise injective
with a quotient `U / f(U')` whose cohomology is killed by a scalar; the comparison of Selmer
complexes is then bounded by the same scalar on cohomology.

* `CondQuotBound` (definition): the cohomology of `U / f(U')` is killed by `μ`, elementwise.
* **`changeMap_bound`** (PROVED): if `f` is degreewise injective and `CondQuotBound f μ`, the
  comparison `changeMap D f : C(U') → C(U)`, `(a, u', x) ↦ (a, f u', x)`, is bounded by `μ` on
  cohomology.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.Q2

open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx GHom SelData selCx)
open ZInQ.Contrib.CloudB3RC53.SelmerDuality (ghomComp restrictData changeMap ghom_reindex)

variable {R : Type} [CommRing R]

/-- **The cohomology of `U / f(U')` is killed by `μ`**, elementwise: an element of `U` whose
differential lies in `f(U')` lies in `f(U')` up to a boundary after multiplication by `μ`.
Definition. -/
def CondQuotBound {U' U : GCx R} (f : GHom U' U) (μ : R) : Prop :=
  ∀ (i j : ℤ) (h : i + 1 = j) (u : U.X j),
    (∃ v : U'.X (j + 1), U.d j (j + 1) rfl u = f.f (j + 1) (j + 1) rfl v) →
      ∃ (w : U'.X j) (q : U.X i), μ • u = f.f j j rfl w + U.d i j h q

/-- **A change of local conditions with bounded quotient is bounded on cohomology.** PROVED. -/
theorem changeMap_bound (D : SelData R) {U' : GCx R} (f : GHom U' D.U)
    (hf : ∀ n, Function.Injective (f.f n n rfl)) {μ : R} (hQ : CondQuotBound f μ) :
    GHomBound (changeMap D f) μ := by
  refine ⟨fun i j h c hc hb => ?_, fun i j h c hc => ?_⟩
  · subst h
    change D.G.X (i + 1) × U'.X (i + 1) × D.L.X (i + 1 - 1) at c
    obtain ⟨a, u, x⟩ := c
    obtain ⟨⟨b, u₁, y⟩, hb⟩ := hb
    have hb1 : a = D.G.d i (i + 1) rfl b := congrArg Prod.fst hb
    have hb2 : f.f (i + 1) (i + 1) rfl u = D.U.d i (i + 1) rfl u₁ :=
      congrArg (fun c => c.2.1) hb
    have hb3 : x = D.res.f i (i + 1 - 1) (by omega) b - D.ι.f i (i + 1 - 1) (by omega) u₁ -
        D.L.d (i - 1) (i + 1 - 1) (by omega) y := congrArg (fun c => c.2.2) hb
    obtain ⟨w, q, hwq⟩ := hQ (i - 1) i (by omega) u₁ ⟨u, hb2.symm⟩
    have hdw : U'.d i (i + 1) rfl w = μ • u := by
      apply hf (i + 1)
      rw [map_smul, ghom_comm f i (i + 1) rfl w, hb2]
      have e := congrArg (D.U.d i (i + 1) rfl) hwq
      rw [map_smul, map_add, D.U.d_d, add_zero] at e
      exact e.symm
    have hι : D.ι.f i (i + 1 - 1) (by omega) (f.f i i rfl w) +
        D.ι.f i (i + 1 - 1) (by omega) (D.U.d (i - 1) i (by omega) q) =
          μ • D.ι.f i (i + 1 - 1) (by omega) u₁ := by
      rw [← map_add, ← hwq, map_smul]
    refine ⟨(μ • b, w, μ • y + D.ι.f (i - 1) (i - 1) rfl q), Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · change D.G.d i (i + 1) rfl (μ • b) = μ • a
      rw [map_smul, hb1]
    · exact hdw
    · change D.res.f i (i + 1 - 1) (by omega) (μ • b) -
          D.ι.f (i + 1 - 1) (i + 1 - 1) rfl (f.f i (i + 1 - 1) (by omega) w) -
          D.L.d (i - 1) (i + 1 - 1) (by omega) (μ • y + D.ι.f (i - 1) (i - 1) rfl q) = μ • x
      rw [ghom_reindex f D.ι i (i + 1 - 1) (by omega) w, map_add, map_smul, map_smul,
        ← D.ι.comm (i - 1) i (i - 1) (i + 1 - 1) rfl (by omega) (by omega) (by omega) q,
        eq_sub_of_add_eq hι, hb3, smul_sub, smul_sub]
      abel
  · subst h
    obtain ⟨a, u, x⟩ := c
    have hc1 : D.G.d (i + 1) (i + 1 + 1) rfl a = 0 := congrArg Prod.fst hc
    have hc2 : D.U.d (i + 1) (i + 1 + 1) rfl u = 0 := congrArg (fun c => c.2.1) hc
    have hc3 : D.res.f (i + 1) (i + 1 + 1 - 1) (by omega) a -
        D.ι.f (i + 1) (i + 1 + 1 - 1) (by omega) u -
        D.L.d (i + 1 - 1) (i + 1 + 1 - 1) (by omega) x = 0 := congrArg (fun c => c.2.2) hc
    obtain ⟨w, q, hwq⟩ := hQ i (i + 1) rfl u ⟨0, by rw [hc2, map_zero]⟩
    have hdw : U'.d (i + 1) (i + 1 + 1) rfl w = 0 := by
      apply hf (i + 1 + 1)
      rw [map_zero, ghom_comm f (i + 1) (i + 1 + 1) rfl w]
      have e := congrArg (D.U.d (i + 1) (i + 1 + 1) rfl) hwq
      rw [map_smul, hc2, smul_zero, map_add, D.U.d_d, add_zero] at e
      exact e.symm
    have hι : D.ι.f (i + 1) (i + 1 + 1 - 1) (by omega) (f.f (i + 1) (i + 1) rfl w) +
        D.ι.f (i + 1) (i + 1 + 1 - 1) (by omega) (D.U.d i (i + 1) rfl q) =
          μ • D.ι.f (i + 1) (i + 1 + 1 - 1) (by omega) u := by
      rw [← map_add, ← hwq, map_smul]
    have h3 := congrArg (μ • ·) hc3
    simp only [smul_sub, smul_zero] at h3
    refine ⟨(μ • a, w, μ • x + D.ι.f i (i + 1 - 1) (by omega) q), (0, q, 0),
      Prod.ext ?_ (Prod.ext ?_ ?_), Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · change D.G.d (i + 1) (i + 1 + 1) rfl (μ • a) = 0
      rw [map_smul, hc1, smul_zero]
    · exact hdw
    · change D.res.f (i + 1) (i + 1 + 1 - 1) (by omega) (μ • a) -
          D.ι.f (i + 1 + 1 - 1) (i + 1 + 1 - 1) rfl (f.f (i + 1) (i + 1 + 1 - 1) (by omega) w) -
          D.L.d (i + 1 - 1) (i + 1 + 1 - 1) (by omega)
            (μ • x + D.ι.f i (i + 1 - 1) (by omega) q) = 0
      rw [ghom_reindex f D.ι (i + 1) (i + 1 + 1 - 1) (by omega) w, map_add, map_smul, map_smul,
        ← D.ι.comm i (i + 1) (i + 1 - 1) (i + 1 + 1 - 1) (by omega) rfl (by omega) (by omega) q,
        eq_sub_of_add_eq hι, ← h3]
      abel
    · change μ • a + D.G.d i (i + 1) rfl 0 = μ • a
      rw [map_zero, add_zero]
    · change f.f (i + 1) (i + 1) rfl w + D.U.d i (i + 1) rfl q = μ • u
      exact hwq.symm
    · change μ • x + D.ι.f i (i + 1 - 1) (by omega) q +
          (D.res.f i (i + 1 - 1) (by omega) 0 - D.ι.f i (i + 1 - 1) (by omega) q -
            D.L.d (i - 1) (i + 1 - 1) (by omega) 0) = μ • x
      rw [map_zero, map_zero]
      abel

end ZInQ.Contrib.OneProof.Ms7Mx.Q2
