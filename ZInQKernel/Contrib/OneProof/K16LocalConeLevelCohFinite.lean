import ZInQKernel.Contrib.OneProof.K16LocalConeLevelCoh

/-!
# K16 local cones at finite level: finiteness, `2^k`-torsion levels, concrete kernels

Complements to `K16LocalConeLevelCoh`, in the same setting (`D` profinite, `I` normal, `N`
with trivial `I`-action, `P` a finite free `ℤ`-module with a `D ⧸ I`-action, inflated).

* `finite_tensor_of_free`: `A ⊗_ℤ B` is finite for `A` finite and `B` finite free.
* `levelCoh_finite_of_W`: `W(N ⊗ P)` is finite as soon as `W(N) = subgroupCoh I 1 N` is
  (no Frobenius hypothesis; this is the form fed by a finiteness theorem for `W(N)`).
* `levelCoh_finite`: under `HasTwoAdicFrobenius`, `W(N ⊗ P)` is finite when `N` is.
* `isTwoPrimary_of_two_pow`, `exists_qinv`: a module killed by `2^k` is 2-primary, and an odd
  `q` has `qinv` with `qinv * q` acting as the identity.
* `levelKerIsoKer`, `levelCokerIsoQuot`: the kernel and cokernel of `Φ - 1` on `W(N ⊗ P)` as
  the concrete subgroup `ker((qinv • Fr_N) ⊗ s - 1)` and quotient `N ⊗ P / im(…)`.
* `levelCoh_twoPow`: the bundled finite-level statement for `N` killed by `2^k` and odd `q`.
-/

universe u

noncomputable section

namespace ZInQ.Contrib.K16LocalCone

open CategoryTheory Limits TensorProduct ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.HochschildSerre ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.ProcyclicCohomology
  ZInQ.Contrib.TwistedCoefficients ZInQ.Contrib.TwoAdicCohomology

section Algebra

/-- `A ⊗_ℤ B` is finite for `A` finite and `B` finite free over `ℤ`. -/
theorem finite_tensor_of_free (A B : Type u) [AddCommGroup A] [AddCommGroup B] [Finite A]
    [Module.Free ℤ B] [Module.Finite ℤ B] : Finite (A ⊗[ℤ] B) := by
  classical
  let b := Module.Free.chooseBasis ℤ B
  exact Finite.of_equiv _ ((TensorProduct.congr (LinearEquiv.refl ℤ A) b.equivFun).trans
    (TensorProduct.piScalarRight ℤ ℤ A (Module.Free.ChooseBasisIndex ℤ B))).symm.toEquiv

/-- A group killed by `2^k` is 2-primary. -/
theorem isTwoPrimary_of_two_pow {A : Type u} [AddCommGroup A] (k : ℕ)
    (hk : ∀ a : A, 2 ^ k • a = 0) : IsTwoPrimary A :=
  fun a => ⟨k, hk a⟩

/-- An odd `q` is invertible modulo `2^k`: there is `qinv` with `qinv * q` acting as the
identity on every group killed by `2^k`. -/
theorem exists_qinv {A : Type u} [AddCommGroup A] (k : ℕ) (hk : ∀ a : A, 2 ^ k • a = 0)
    {q : ℕ} (hq : Odd q) : ∃ qinv : ℕ, ∀ a : A, (qinv * q) • a = a := by
  have hcop : Nat.Coprime q (2 ^ k) :=
    Nat.Coprime.pow_right k (Nat.coprime_two_right.mpr hq)
  have hnz : NeZero (2 ^ k) := ⟨pow_ne_zero k two_ne_zero⟩
  let u : (ZMod (2 ^ k))ˣ := ZMod.unitOfCoprime q hcop
  refine ⟨((u⁻¹ : (ZMod (2 ^ k))ˣ) : ZMod (2 ^ k)).val, fun a => ?_⟩
  have hcast : (((((u⁻¹ : (ZMod (2 ^ k))ˣ) : ZMod (2 ^ k)).val * q : ℕ)) : ZMod (2 ^ k)) =
      ((1 : ℕ) : ZMod (2 ^ k)) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_one]
    exact Units.inv_mul u
  rw [ZMod.natCast_eq_natCast_iff'] at hcast
  rw [← Nat.div_add_mod (((u⁻¹ : (ZMod (2 ^ k))ˣ) : ZMod (2 ^ k)).val * q) (2 ^ k), hcast,
    add_smul, mul_smul, hk, zero_add]
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · subst h0
    have ha : a = 0 := by simpa using hk a
    rw [ha, smul_zero]
  · rw [Nat.one_mod_eq_one.mpr (Nat.one_lt_two_pow_iff.mpr hpos.ne').ne', one_smul]

end Algebra

section Abstract

variable {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  [TotallyDisconnectedSpace D] [T2Space D] (I : Subgroup D) [I.Normal]
  (P : DiscMod (D ⧸ I)) [Module.Free ℤ P.obj.V] [Module.Finite ℤ P.obj.V]

omit [CompactSpace D] [TotallyDisconnectedSpace D] [T2Space D] in
/-- **Finiteness from `W(N)`**: if `W(N) = subgroupCoh I 1 N` is finite, so is
`W(N ⊗ P) ≅ W(N) ⊗ P`. Holds for any topological group `D`. -/
theorem levelCoh_finite_of_W (N : DiscMod D) [Finite (subgroupCoh I 1 N).obj.V] :
    Finite (subgroupCoh I 1 (levelTwist I P N)).obj.V := by
  have hfin : Finite ((forgetV (D ⧸ I)).obj (tensObj (subgroupCoh I 1 N) P)) :=
    finite_tensor_of_free (subgroupCoh I 1 N).obj.V P.obj.V
  exact @Finite.of_equiv _ _ hfin
    ((forgetV (D ⧸ I)).mapIso (subgroupCohTensIsoN I P 1 N)).addCommGroupIsoToAddEquiv.symm.toEquiv

/-- **Finiteness from `N`**: under `HasTwoAdicFrobenius`, `W(N ⊗ P) ≃+ N ⊗ P` is finite when
`N` is. -/
theorem levelCoh_finite {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    (N : DiscMod D) (htriv : ∀ (g : I) (m : N.obj.V), g • m = m) (hN : IsTwoPrimary N.obj.V)
    [Finite N.obj.V] : Finite (subgroupCoh I 1 (levelTwist I P N)).obj.V := by
  have hfin : Finite (N.obj.V ⊗[ℤ] P.obj.V) := finite_tensor_of_free N.obj.V P.obj.V
  exact @Finite.of_equiv _ _ hfin (levelCohEquiv I P hq N htriv hN).symm.toEquiv

/-- `ker(Φ - 1 | W(N ⊗ P))` as the concrete subgroup `ker((qinv • Fr_N) ⊗ s - 1)` of
`N ⊗ P`. -/
def levelKerIsoKer {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F) (N : DiscMod D)
    (htriv : ∀ (g : I) (m : N.obj.V), g • m = m) (hN : IsTwoPrimary N.obj.V)
    (Φ : D) (q qinv : ℕ)
    (htame : ∀ U : Subgroup I, IsOpen (U : Set I) → F⁻¹ * conjInv I Φ F ^ q ∈ N' ⊔ U)
    (hqinv : ∀ n : N.obj.V, (qinv * q) • n = n) :
    kernel ((frobSub (D ⧸ I) (Φ : D ⧸ I)).app (subgroupCoh I 1 (levelTwist I P N))) ≅
      AddCommGrpCat.of (levelFrob I P N Φ qinv - AddMonoidHom.id _).ker :=
  levelKerIso I P hq N htriv hN Φ q qinv htame hqinv ≪≫ AddCommGrpCat.kernelIsoKer _

/-- `coker(Φ - 1 | W(N ⊗ P))` as the concrete quotient `N ⊗ P / im((qinv • Fr_N) ⊗ s - 1)`. -/
def levelCokerIsoQuot {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F) (N : DiscMod D)
    (htriv : ∀ (g : I) (m : N.obj.V), g • m = m) (hN : IsTwoPrimary N.obj.V)
    (Φ : D) (q qinv : ℕ)
    (htame : ∀ U : Subgroup I, IsOpen (U : Set I) → F⁻¹ * conjInv I Φ F ^ q ∈ N' ⊔ U)
    (hqinv : ∀ n : N.obj.V, (qinv * q) • n = n) :
    cokernel ((frobSub (D ⧸ I) (Φ : D ⧸ I)).app (subgroupCoh I 1 (levelTwist I P N))) ≅
      AddCommGrpCat.of ((N.obj.V ⊗[ℤ] P.obj.V) ⧸
        (levelFrob I P N Φ qinv - AddMonoidHom.id _).range) :=
  levelCokerIso I P hq N htriv hN Φ q qinv htame hqinv ≪≫ AddCommGrpCat.cokernelIsoQuotient _

/-- **Bundled finite-level statement** for `N` killed by `2^k` with trivial `I`-action and
`q` odd: there are `qinv` and `e : W(N ⊗ P) ≃+ N ⊗ P` with `e(Φ · x) = ((qinv • Fr_N) ⊗ s)(e x)`,
and the kernel and cokernel of `Φ - 1` on `W(N ⊗ P)` are those of `(qinv • Fr_N) ⊗ s - 1`. -/
theorem levelCoh_twoPow {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    (N : DiscMod D) (htriv : ∀ (g : I) (m : N.obj.V), g • m = m) (k : ℕ)
    (hk : ∀ n : N.obj.V, 2 ^ k • n = 0) (Φ : D) (q : ℕ) (hqodd : Odd q)
    (htame : ∀ U : Subgroup I, IsOpen (U : Set I) → F⁻¹ * conjInv I Φ F ^ q ∈ N' ⊔ U) :
    ∃ qinv : ℕ, (∀ n : N.obj.V, (qinv * q) • n = n) ∧
      ∃ e : (subgroupCoh I 1 (levelTwist I P N)).obj.V ≃+ N.obj.V ⊗[ℤ] P.obj.V,
        (∀ x, e (((subgroupCoh I 1 (levelTwist I P N)).obj.ρ (Φ : D ⧸ I)).asHom.hom x) =
          TensorProduct.map (qinv • rhoL N.obj Φ) (rhoL P.obj (Φ : D ⧸ I)) (e x)) ∧
        Nonempty (kernel ((frobSub (D ⧸ I) (Φ : D ⧸ I)).app
            (subgroupCoh I 1 (levelTwist I P N))) ≅
          AddCommGrpCat.of (levelFrob I P N Φ qinv - AddMonoidHom.id _).ker) ∧
        Nonempty (cokernel ((frobSub (D ⧸ I) (Φ : D ⧸ I)).app
            (subgroupCoh I 1 (levelTwist I P N))) ≅
          AddCommGrpCat.of ((N.obj.V ⊗[ℤ] P.obj.V) ⧸
            (levelFrob I P N Φ qinv - AddMonoidHom.id _).range)) := by
  obtain ⟨qinv, hqinv⟩ := exists_qinv k hk hqodd
  have hN := isTwoPrimary_of_two_pow k hk
  exact ⟨qinv, hqinv, levelCohEquiv I P hq N htriv hN,
    levelCohEquiv_frob_inv I P hq N htriv hN Φ q qinv htame hqinv,
    ⟨levelKerIsoKer I P hq N htriv hN Φ q qinv htame hqinv⟩,
    ⟨levelCokerIsoQuot I P hq N htriv hN Φ q qinv htame hqinv⟩⟩

end Abstract

end ZInQ.Contrib.K16LocalCone
