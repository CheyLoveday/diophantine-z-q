import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Operators
import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.QSeries

/-!
# The operators `U_p − c V_p` and their iterates (manuscript tex 9497–9548)

"For a finite set `U`, put `B_U = 2^{−n_U} ∏_{p ∈ U}(U_p − η(p) V_p) g` … These are operations on
the actual form `g` … Consequently both terms of `U_p − η(p) V_p` have level exponent at most one
at `p` and character `ψ(p/·)`. Iteration introduces no higher exponent at previously added
primes."

* `Wt32.top p c f = U_p f − c V_p f = U_{p²}(V_p f) − c V_p f`, of level `4Np` and character
  `ψ (p/·)` (`Wt32.V`, `Wt32.uSq`), with coefficients `topC p c b` (`n ↦ b(pn) − c b(n/p)`).
* `exists_topIter`: the iterate over a list of primes, of level `4N ∏ p` and character
  `u ↦ ψ(u) ∏ (p/u)` on the units.

PROVED here.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3HalfWeight

open UpperHalfPlane

/-- The coefficients of `U_p − c V_p`. -/
def topC (p : ℕ) (c : ℂ) (b : ℕ → ℂ) (n : ℕ) : ℂ := b (p * n) - c * degenC b p n

/-- The coefficients of `∏_{p ∈ L}(U_p − χ(p) V_p)` (the head of the list acts last). -/
def topIter (χ : ℕ → ℂ) : List ℕ → (ℕ → ℂ) → ℕ → ℂ
  | [], b => b
  | p :: L, b => topC p (χ p) (topIter χ L b)

variable {N : ℕ} {ψ : DirichletCharacter ℂ (4 * N)}

/-- **`U_p − c V_p`** on `Wt32`. -/
def Wt32.top (p : ℕ) [NeZero p] (c : ℂ) (f : Wt32 N ψ) :
    Wt32 (N * p) (DirichletCharacter.changeLevel (lvl_left N p) ψ *
      DirichletCharacter.changeLevel (lvl_right N p) (jacChar p)) :=
  ((f.V p).uSq p (dvd_mul_left p N)).add ((f.V p).smul (-c))

theorem Wt32.top_hasQSeries (p : ℕ) [NeZero p] (c : ℂ) (f : Wt32 N ψ) {b : ℕ → ℂ}
    (hf : HasQSeries f.toFun b) : HasQSeries (f.top p c).toFun (topC p c b) := by
  have h1 : HasQSeries (uOp p f.toFun) (fun n => b (p * n)) := hf.uOp p
  have h2 : HasQSeries ((-c) • vOp p f.toFun) ((-c) • degenC b p) := (hf.vOp p).smul (-c)
  have h3 := h1.add h2
  have e : topC p c b = (fun n => b (p * n)) + (-c) • degenC b p := by
    funext n; simp [topC, sub_eq_add_neg]
  rw [e]
  exact h3

theorem jac_val_congr (q : ℕ) (x y : ℕ) (hx : Odd x) (hy : Odd y) (h : x % (4 * q) = y % (4 * q)) :
    jacobiSym q x = jacobiSym q y := by
  rw [jacobiSym.mod_right (q : ℤ) hx, jacobiSym.mod_right (q : ℤ) hy]
  simp only [Int.natAbs_natCast]
  rw [h]

theorem val_cast_mod {n d : ℕ} [NeZero n] (x : ZMod n) :
    ((x.cast : ZMod d)).val = x.val % d := by
  rw [ZMod.cast_eq_val, ZMod.val_natCast]

theorem unit_val_odd {n : ℕ} (u : (ZMod (4 * n))ˣ) : Odd (u : ZMod (4 * n)).val :=
  jac_unit_odd _ u.isUnit

/-- The character value of an iterate: the product of the Jacobi symbols. -/
def jacProd (L : List ℕ) (x : ℕ) : ℂ := (L.map fun p : ℕ => ((jacobiSym (p : ℤ) x : ℤ) : ℂ)).prod

theorem jacProd_congr (L : List ℕ) (M : ℕ) (hL : ∀ p ∈ L, p ∣ M) (x y : ℕ) (hx : Odd x)
    (hy : Odd y) (h : x % (4 * M) = y % (4 * M)) : jacProd L x = jacProd L y := by
  unfold jacProd
  congr 1
  apply List.map_congr_left
  intro p hp
  have hd : 4 * p ∣ 4 * M := Nat.mul_dvd_mul_left 4 (hL p hp)
  rw [jac_val_congr p x y hx hy]
  rw [← Nat.mod_mod_of_dvd x hd, ← Nat.mod_mod_of_dvd y hd, h]

/-- **The iterate `∏_{p ∈ L}(U_p − χ(p) V_p) f`.** -/
theorem exists_topIter [NeZero N] (f : Wt32 N ψ) {b : ℕ → ℂ} (hf : HasQSeries f.toFun b)
    (χ : ℕ → ℂ) (L : List ℕ) (hL : ∀ p ∈ L, p ≠ 0) :
    ∃ (N' : ℕ) (_ : NeZero N') (ψ' : DirichletCharacter ℂ (4 * N')) (F : Wt32 N' ψ'),
      HasQSeries F.toFun (topIter χ L b) ∧ N' = N * L.prod ∧
      ∀ u : (ZMod (4 * N'))ˣ, ψ' u = ψ ((u : ZMod (4 * N')).cast) *
        jacProd L (u : ZMod (4 * N')).val := by
  induction L with
  | nil =>
    refine ⟨N, inferInstance, ψ, f, hf, by simp, fun u => ?_⟩
    simp only [jacProd, List.map_nil, List.prod_nil, mul_one]
    rw [ZMod.cast_id]
  | cons p L ih =>
    obtain ⟨N', hN', ψ', F, hF, hN'eq, hψ'⟩ := ih (fun q hq => hL q (List.mem_cons_of_mem p hq))
    have hp0 : p ≠ 0 := hL p (List.mem_cons_self)
    have : NeZero p := ⟨hp0⟩
    have : NeZero (N' * p) := ⟨Nat.mul_ne_zero (NeZero.ne N') hp0⟩
    refine ⟨N' * p, inferInstance, _, F.top p (χ p), F.top_hasQSeries p (χ p) hF, ?_, ?_⟩
    · rw [hN'eq, List.prod_cons]; ring
    · intro u
      have h4 : 4 * N ∣ 4 * N' := by
        rw [hN'eq]; exact Nat.mul_dvd_mul_left 4 (dvd_mul_right N _)
      rw [MulChar.mul_apply, DirichletCharacter.changeLevel_eq_cast_of_dvd,
        DirichletCharacter.changeLevel_eq_cast_of_dvd]
      set x : ZMod (4 * (N' * p)) := (u : ZMod (4 * (N' * p))) with hx
      have hux : IsUnit (x.cast : ZMod (4 * N')) :=
        (Units.map (ZMod.castHom (lvl_left N' p) (ZMod (4 * N'))).toMonoidHom u).isUnit
      have e1 := hψ' hux.unit
      simp only [IsUnit.unit_spec] at e1
      rw [e1]
      have hcc : ((x.cast : ZMod (4 * N')).cast : ZMod (4 * N)) = (x.cast : ZMod (4 * N)) := by
        rw [ZMod.cast_eq_val (x.cast : ZMod (4 * N')), val_cast_mod, ZMod.cast_eq_val x,
          ZMod.natCast_eq_natCast_iff']
        exact Nat.mod_mod_of_dvd _ h4
      rw [hcc]
      have hxo : Odd x.val := unit_val_odd u
      have hco : Odd (x.cast : ZMod (4 * N')).val := by
        have := unit_val_odd hux.unit
        simpa using this
      have hJ : jacProd L (x.cast : ZMod (4 * N')).val = jacProd L x.val := by
        apply jacProd_congr L N'
        · intro q hq; rw [hN'eq]
          exact Dvd.dvd.mul_left (List.dvd_prod hq) N
        · exact hco
        · exact hxo
        · rw [val_cast_mod]; exact Nat.mod_mod _ _
      have hjp : jacChar p (x.cast : ZMod (4 * p)) = ((jacobiSym p x.val : ℤ) : ℂ) := by
        have hu : IsUnit (x.cast : ZMod (4 * p)) :=
          (Units.map (ZMod.castHom (lvl_right N' p) (ZMod (4 * p))).toMonoidHom u).isUnit
        rw [jacChar_of_isUnit p _ hu, val_cast_mod]
        rw [jac_val_congr p (x.val % (4 * p)) x.val ?_ hxo (Nat.mod_mod _ _)]
        have hd : 2 ∣ 4 * p := ⟨2 * p, by ring⟩
        rw [Nat.odd_iff, Nat.mod_mod_of_dvd _ hd, ← Nat.odd_iff]; exact hxo
      rw [hJ, hjp]
      simp only [jacProd, List.map_cons, List.prod_cons]
      ring

end ZInQ.Contrib.OneProof.Ms3HalfWeight
