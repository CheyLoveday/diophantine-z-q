import ZInQKernel.Contrib.RC53Assist.IntegralDuality.NekovarIntegralGlobal

/-!
# Cocycles and coboundaries of a cone

For `f : E → E_L`, the complex `Cone(f)[-1]` has terms `E^n × E_L^{n-1}` and differential
`d(e, z) = (d e, f e − d z)`. A pair `(e, z)` is a cocycle exactly when `d e = 0` and
`f e = d z`, and the coboundaries are the pairs `(d e', f e' − d z')`.
-/

namespace ZInQ.Contrib.OneProof.Ms7Mx.R17.ConeCoc

open ZInQ.Contrib.CloudB3RC53.PairedFunctional

universe u

variable {S : Type u} [CommRing S] {E EL : GCx S} (f : GHom E EL)

theorem coneCx_d_apply (i j : ℤ) (h : i + 1 = j) (e : E.X i) (z : EL.X (i - 1)) :
    (coneCx f).d i j h ((e, z) : coneT f i) =
      ((E.d i j h e, f.f i (j - 1) (by omega) e - EL.d (i - 1) (j - 1) (by omega) z) :
        coneT f j) :=
  rfl

/-- **Cone cocycles.** -/
theorem cone_coc_iff (n : ℤ) (e : E.X n) (z : EL.X (n - 1)) :
    (coneCx f).d n (n + 1) rfl ((e, z) : coneT f n) = 0 ↔
      E.d n (n + 1) rfl e = 0 ∧ f.f n (n + 1 - 1) (by omega) e = EL.d (n - 1) (n + 1 - 1) (by omega) z := by
  rw [coneCx_d_apply]
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h, sub_eq_zero.mp (congrArg Prod.snd h)⟩
  · rintro ⟨h1, h2⟩
    exact Prod.ext h1 (sub_eq_zero.mpr h2)

/-- **Cone coboundaries.** -/
theorem cone_cob_iff (n : ℤ) (e : E.X n) (z : EL.X (n - 1)) :
    (∃ c : (coneCx f).X (n - 1), (coneCx f).d (n - 1) n (sub_add_cancel n 1) c =
        ((e, z) : coneT f n)) ↔
      ∃ (e' : E.X (n - 1)) (z' : EL.X (n - 1 - 1)),
        E.d (n - 1) n (sub_add_cancel n 1) e' = e ∧
          f.f (n - 1) (n - 1) (by omega) e' - EL.d (n - 1 - 1) (n - 1) (by omega) z' = z := by
  constructor
  · rintro ⟨⟨e', z'⟩, h⟩
    rw [coneCx_d_apply] at h
    exact ⟨e', z', congrArg Prod.fst h, congrArg Prod.snd h⟩
  · rintro ⟨e', z', h1, h2⟩
    refine ⟨((e', z') : coneT f (n - 1)), ?_⟩
    rw [coneCx_d_apply]
    exact Prod.ext h1 h2

end ZInQ.Contrib.OneProof.Ms7Mx.R17.ConeCoc
