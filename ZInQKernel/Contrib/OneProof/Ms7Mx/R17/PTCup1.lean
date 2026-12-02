import ZInQKernel.Contrib.OneProof.Ms7Mx.R17.PTSha1

/-!
# The cup-one homotopy in degrees `(2, 1)`

For a `2`-cochain `x` and a `1`-cochain `x'`, `h(g₀, g₁) = β(x(g₀, g₁), x'(g₀ g₁))`. When both are
cocycles, `∂h = x ∪ x' − x' ∪ x` (the second cup taken with the flipped pairing). Locally, when
`x' = ∂y'`, on the nose `h = x ∪ y' − y' ∪ x`. This is the correction that converts the global
cup `x ∪ x'` into the printed order `x' ∪ x` of NSW p. 488.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R17.PTCup1

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.OneProof.Ms7Mx.R17.NSWPT ZInQ.Contrib.OneProof.Ms7Mx.R17.PTBasic

section Fun

variable {G : Type} [Group G]

theorem fin3_c0 (g : Fin 3 → G) : Fin.contractNth 0 (· * ·) g = ![g 0 * g 1, g 2] := by
  funext i; fin_cases i <;> rfl
theorem fin3_c1 (g : Fin 3 → G) : Fin.contractNth 1 (· * ·) g = ![g 0, g 1 * g 2] := by
  funext i; fin_cases i <;> rfl
theorem fin3_c2 (g : Fin 3 → G) : Fin.contractNth 2 (· * ·) g = ![g 0, g 1] := by
  funext i; fin_cases i <;> rfl
theorem fin3_s {G' : Type} (g : Fin 3 → G') : (fun i : Fin 2 => g i.succ) = ![g 1, g 2] := by
  funext i; fin_cases i <;> rfl
theorem fin2_c0 (h : Fin 2 → G) : Fin.contractNth 0 (· * ·) h = ![h 0 * h 1] := by
  funext i; fin_cases i; rfl
theorem fin2_c1 (h : Fin 2 → G) : Fin.contractNth 1 (· * ·) h = ![h 0] := by
  funext i; fin_cases i; rfl
theorem fin2_s {G' : Type} (h : Fin 2 → G') : (fun i : Fin 1 => h i.succ) = ![h 1] := by
  funext i; fin_cases i; rfl
theorem fin2_eta {G' : Type} (h : Fin 2 → G') : h = ![h 0, h 1] := by
  funext i; fin_cases i <;> rfl

end Fun

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  {A A' T : Type}
  [AddCommGroup A] [Module (ZMod 2) A] [DistribMulAction (GKS K S) A]
  [SMulCommClass (GKS K S) (ZMod 2) A] [TopologicalSpace A] [ContinuousAdd A]
  [ContinuousConstSMul (ZMod 2) A] [ContinuousSMul (GKS K S) A]
  [AddCommGroup A'] [Module (ZMod 2) A'] [DistribMulAction (GKS K S) A']
  [SMulCommClass (GKS K S) (ZMod 2) A'] [TopologicalSpace A'] [ContinuousAdd A']
  [ContinuousConstSMul (ZMod 2) A'] [ContinuousSMul (GKS K S) A']
  [AddCommGroup T] [Module (ZMod 2) T] [DistribMulAction (GKS K S) T]
  [SMulCommClass (GKS K S) (ZMod 2) T] [TopologicalSpace T]
  [ContinuousAdd T] [ContinuousConstSMul (ZMod 2) T] [ContinuousSMul (GKS K S) T]
  (β : A →ₗ[ZMod 2] A' →ₗ[ZMod 2] T)
  (hβ : ∀ (g : GKS K S) (a : A) (b : A'), β (g • a) (g • b) = g • β a b)
  (hβc : Continuous fun x : A × A' => β x.1 x.2)

/-- The global cup-one cochain `h(g₀, g₁) = β(x(g₀, g₁), x'(g₀ g₁))`. -/
def cup1 (x : (gl K S A).X 2) (x' : (gl K S A').X 1) : (gl K S T).X 2 :=
  (⟨fun g => β (cFun (x : (contCochains (ZMod 2) (GKS K S) A).X 2) g)
      (cFun (x' : (contCochains (ZMod 2) (GKS K S) A').X 1) (fun _ => g 0 * g 1)),
    hβc.comp (Continuous.prodMk ((contSubCx (ZMod 2) (GKS K S) A).el x).2
      ((((contSubCx (ZMod 2) (GKS K S) A').el x').2).comp
        (continuous_pi fun _ => ((continuous_apply 0).mul (continuous_apply 1)))))⟩ :
    contCochain (ZMod 2) (GKS K S) T 2)

omit [NumberField K] in
theorem cFun_cup1 (x : (gl K S A).X 2) (x' : (gl K S A').X 1) (g : Fin 2 → GKS K S) :
    cFun ((cup1 β hβc x x' : (gl K S T).X 2) : (contCochains (ZMod 2) (GKS K S) T).X 2) g =
      β (cFun (x : (contCochains (ZMod 2) (GKS K S) A).X 2) g)
        (cFun (x' : (contCochains (ZMod 2) (GKS K S) A').X 1) (fun _ => g 0 * g 1)) :=
  rfl

omit [NumberField K] in
/-- The cocycle relation in degree two. -/
theorem coc2_rel {M : Type} [AddCommGroup M] [Module (ZMod 2) M] [DistribMulAction (GKS K S) M]
    [SMulCommClass (GKS K S) (ZMod 2) M] [TopologicalSpace M] [ContinuousAdd M]
    [ContinuousConstSMul (ZMod 2) M] [ContinuousSMul (GKS K S) M]
    (x : (gl K S M).X 2) (hx : IsCoc _ 2 x) (g : Fin 3 → GKS K S) :
    g 0 • cFun (x : (contCochains (ZMod 2) (GKS K S) M).X 2) ![g 1, g 2] -
      cFun (x : (contCochains (ZMod 2) (GKS K S) M).X 2) ![g 0 * g 1, g 2] +
      cFun (x : (contCochains (ZMod 2) (GKS K S) M).X 2) ![g 0, g 1 * g 2] -
      cFun (x : (contCochains (ZMod 2) (GKS K S) M).X 2) ![g 0, g 1] = 0 := by
  have hx' : ((contCochains (ZMod 2) (GKS K S) M).d 2 3).hom x = 0 := hx
  have h1 := contCochains_d_apply 2 x g
  rw [hx'] at h1
  rw [Fin.sum_univ_three, fin3_s, fin3_c0, fin3_c1, fin3_c2] at h1
  have h0 : asFun (ZMod 2) (GKS K S) M (((contSubCx (ZMod 2) (GKS K S) M).el
      (0 : (contCochains (ZMod 2) (GKS K S) M).X 3) : contCochain (ZMod 2) (GKS K S) M 3)) g = 0 :=
    rfl
  rw [h0] at h1
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_add, pow_one, neg_smul, one_smul,
    show (1 : ℕ) + 1 = 2 from rfl, show (2 : ℕ) + 1 = 3 from rfl, neg_one_sq, Odd.neg_one_pow
      (show Odd 3 by decide)] at h1
  refine Eq.trans ?_ h1.symm
  abel

omit [NumberField K] in
/-- The cocycle relation in degree one. -/
theorem coc1_rel {M : Type} [AddCommGroup M] [Module (ZMod 2) M] [DistribMulAction (GKS K S) M]
    [SMulCommClass (GKS K S) (ZMod 2) M] [TopologicalSpace M] [ContinuousAdd M]
    [ContinuousConstSMul (ZMod 2) M] [ContinuousSMul (GKS K S) M]
    (x : (gl K S M).X 1) (hx : IsCoc _ 1 x) (h : Fin 2 → GKS K S) :
    h 0 • cFun (x : (contCochains (ZMod 2) (GKS K S) M).X 1) ![h 1] -
      cFun (x : (contCochains (ZMod 2) (GKS K S) M).X 1) ![h 0 * h 1] +
      cFun (x : (contCochains (ZMod 2) (GKS K S) M).X 1) ![h 0] = 0 := by
  have hx' : ((contCochains (ZMod 2) (GKS K S) M).d 1 2).hom x = 0 := hx
  have h1 := contCochains_d_apply 1 x h
  rw [hx'] at h1
  rw [Fin.sum_univ_two, fin2_s, fin2_c0, fin2_c1] at h1
  have h0 : asFun (ZMod 2) (GKS K S) M (((contSubCx (ZMod 2) (GKS K S) M).el
      (0 : (contCochains (ZMod 2) (GKS K S) M).X 2) : contCochain (ZMod 2) (GKS K S) M 2)) h = 0 :=
    rfl
  rw [h0] at h1
  simp only [Fin.val_zero, Fin.val_one, zero_add, pow_one, neg_smul, one_smul,
    show (1 : ℕ) + 1 = 2 from rfl, neg_one_sq] at h1
  refine Eq.trans ?_ h1.symm
  abel

theorem fin1_const {G' : Type} (c : G') : (fun _ : Fin 1 => c) = ![c] := by
  funext i; fin_cases i; rfl

omit [NumberField K] in
/-- **The coboundary of the cup-one cochain**: `∂h = x ∪ x' − x' ∪ x`. -/
theorem d_cup1 (x : (gl K S A).X 2) (hx : IsCoc _ 2 x) (x' : (gl K S A').X 1)
    (hx' : IsCoc _ 1 x') :
    (gl K S T).d 2 3 rfl (cup1 β hβc x x') =
      (globalPair (ZMod 2) (GKS K S) β hβ hβc).P 2 1 3 rfl x x' -
        (globalPair (ZMod 2) (GKS K S) β.flip (fun g b a => hβ g a b)
          (hβc.comp continuous_swap)).P 1 2 3 rfl x' x := by
  apply cochain_ext
  intro g
  set X := cFun (x : (contCochains (ZMod 2) (GKS K S) A).X 2) with hX
  set X' := cFun (x' : (contCochains (ZMod 2) (GKS K S) A').X 1) with hX'
  have hL : cFun (((gl K S T).d 2 3 rfl (cup1 β hβc x x') : (gl K S T).X 3) :
        (contCochains (ZMod 2) (GKS K S) T).X 3) g =
      g 0 • β (X ![g 1, g 2]) (X' ![g 1 * g 2]) - β (X ![g 0 * g 1, g 2]) (X' ![g 0 * g 1 * g 2]) +
        β (X ![g 0, g 1 * g 2]) (X' ![g 0 * (g 1 * g 2)]) - β (X ![g 0, g 1]) (X' ![g 0 * g 1]) := by
    have h1 := contCochains_d_apply 2 (cup1 β hβc x x' : (contCochains (ZMod 2) (GKS K S) T).X 2) g
    refine h1.trans ?_
    rw [Fin.sum_univ_three, fin3_s, fin3_c0, fin3_c1, fin3_c2]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_add, pow_one, neg_smul, one_smul,
      show (1 : ℕ) + 1 = 2 from rfl, show (2 : ℕ) + 1 = 3 from rfl, neg_one_sq,
      Odd.neg_one_pow (show Odd 3 by decide)]
    change g 0 • β (X ![g 1, g 2]) (X' (fun _ => ![g 1, g 2] 0 * ![g 1, g 2] 1)) +
      (-β (X ![g 0 * g 1, g 2]) (X' (fun _ => ![g 0 * g 1, g 2] 0 * ![g 0 * g 1, g 2] 1)) +
        β (X ![g 0, g 1 * g 2]) (X' (fun _ => ![g 0, g 1 * g 2] 0 * ![g 0, g 1 * g 2] 1)) +
        -β (X ![g 0, g 1]) (X' (fun _ => ![g 0, g 1] 0 * ![g 0, g 1] 1))) = _
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, fin1_const]
    abel
  have hR1 : cFun (((globalPair (ZMod 2) (GKS K S) β hβ hβc).P 2 1 3 rfl x x' : (gl K S T).X 3) :
        (contCochains (ZMod 2) (GKS K S) T).X 3) g = β (X ![g 0, g 1]) ((g 0 * g 1) • X' ![g 2]) := by
    refine (cFun_globalPair β hβ hβc 2 1 3 rfl x x' g).trans ?_
    rw [cupFun_apply]
    have e1 : (fun i : Fin 2 => g (Fin.castLE (show 2 ≤ 3 by omega) i)) = ![g 0, g 1] := by
      funext i; fin_cases i <;> rfl
    have e2 : (fun j : Fin 1 => g ⟨2 + j.1, by have h := j.2; show 2 + j.1 < 3; omega⟩) = ![g 2] := by
      funext i; fin_cases i; rfl
    have e3 : headProd 2 3 (by omega) g = g 0 * g 1 := by
      simp [headProd, Fin.partialProd]
    rw [e1, e2, e3]
  have hR2 : cFun (((globalPair (ZMod 2) (GKS K S) β.flip (fun g b a => hβ g a b)
          (hβc.comp continuous_swap)).P 1 2 3 rfl x' x : (gl K S T).X 3) :
        (contCochains (ZMod 2) (GKS K S) T).X 3) g = β (g 0 • X ![g 1, g 2]) (X' ![g 0]) := by
    refine (cFun_globalPair β.flip (fun g b a => hβ g a b) (hβc.comp continuous_swap)
      1 2 3 rfl x' x g).trans ?_
    rw [cupFun_apply]
    have e1 : (fun i : Fin 1 => g (Fin.castLE (show 1 ≤ 3 by omega) i)) = ![g 0] := by
      funext i; fin_cases i; rfl
    have e2 : (fun j : Fin 2 => g ⟨1 + j.1, by have h := j.2; show 1 + j.1 < 3; omega⟩) = ![g 1, g 2] := by
      funext i; fin_cases i <;> rfl
    have e3 : headProd 1 3 (by omega) g = g 0 := by
      simp [headProd, Fin.partialProd]
    rw [e1, e2, e3]
    rfl
  change _ = cFun (((globalPair (ZMod 2) (GKS K S) β hβ hβc).P 2 1 3 rfl x x' : (gl K S T).X 3) :
        (contCochains (ZMod 2) (GKS K S) T).X 3) g -
      cFun (((globalPair (ZMod 2) (GKS K S) β.flip (fun g b a => hβ g a b)
          (hβc.comp continuous_swap)).P 1 2 3 rfl x' x : (gl K S T).X 3) :
        (contCochains (ZMod 2) (GKS K S) T).X 3) g
  rw [hL, hR1, hR2]
  -- the cocycle relations
  have rx := coc2_rel x hx g
  have ry1 := coc1_rel x' hx' ![g 1, g 2]
  have ry2 := coc1_rel x' hx' ![g 0, g 1 * g 2]
  have ry3 := coc1_rel x' hx' ![g 0, g 1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ry1 ry2 ry3
  rw [← hX] at rx
  rw [← hX'] at ry1 ry2 ry3
  have ex : X ![g 0, g 1 * g 2] = X ![g 0, g 1] + X ![g 0 * g 1, g 2] - g 0 • X ![g 1, g 2] := by
    rw [← sub_eq_zero, ← rx]; abel
  have ey1 : X' ![g 1 * g 2] = X' ![g 1] + g 1 • X' ![g 2] := by
    rw [eq_comm, ← sub_eq_zero, ← ry1]; abel
  have ey2 : X' ![g 0 * (g 1 * g 2)] = X' ![g 0] + g 0 • X' ![g 1 * g 2] := by
    rw [eq_comm, ← sub_eq_zero, ← ry2]; abel
  have ey3 : X' ![g 0 * g 1] = X' ![g 0] + g 0 • X' ![g 1] := by
    rw [eq_comm, ← sub_eq_zero, ← ry3]; abel
  rw [← hβ, mul_assoc (g 0) (g 1) (g 2), ex, ey2, ey3, ey1]
  simp only [smul_add, smul_smul, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  abel

/-- **The local cup-one cochain on the nose**: if `res x' = ∂y'`, then
`res h = res x ∪ y' − y' ∪ res x`. -/
theorem res_cup1 (x : (gl K S A).X 2) (x' : (gl K S A').X 1) (y' : (lo K S A').X 0)
    (hy' : (lo K S A').d 0 1 rfl y' = (rs K S A').f 1 1 rfl x') :
    (rs K S T).f 2 2 rfl (cup1 β hβc x x') =
      (localSumPair (ZMod 2) (GKS K S) (fun v : Places K S => Gloc K v.1)
        (fun v => locMap K S v.1) β hβ hβc).P 2 0 2 rfl ((rs K S A).f 2 2 rfl x) y' -
      (localSumPair (ZMod 2) (GKS K S) (fun v : Places K S => Gloc K v.1)
        (fun v => locMap K S v.1) β.flip (fun g b a => hβ g a b)
        (hβc.comp continuous_swap)).P 0 2 2 rfl y' ((rs K S A).f 2 2 rfl x) := by
  funext v
  apply cochain_ext
  intro g
  set X := cFun (x : (contCochains (ZMod 2) (GKS K S) A).X 2) with hX
  set X' := cFun (x' : (contCochains (ZMod 2) (GKS K S) A').X 1) with hX'
  set Y := cFun ((y' v : (lc K S A' v).X 0) :
    (contCochains (ZMod 2) (Gloc K v.1) (ResMod (locMap K S v.1) A')).X 0) with hY
  -- the value of `x'` at `g₀ g₁` through `∂y'`
  have hd : (X' (fun _ => locMap K S v.1 (g 0) * locMap K S v.1 (g 1)) :
      ResMod (locMap K S v.1) A') = (g 0 * g 1) • Y Fin.elim0 - Y Fin.elim0 := by
    have h1 := congrArg (fun f => cFun ((f v : (lc K S A' v).X 1) :
      (contCochains (ZMod 2) (Gloc K v.1) (ResMod (locMap K S v.1) A')).X 1) ![g 0 * g 1]) hy'
    have h2 := contCochains_d_apply 0 (y' v) ![g 0 * g 1]
    have h1' := h1.trans (cFun_res 1 x' v ![g 0 * g 1])
    have e : (fun i : Fin 1 => locMap K S v.1 (![g 0 * g 1] i)) =
        (fun _ => locMap K S v.1 (g 0) * locMap K S v.1 (g 1)) := by
      funext i; fin_cases i; exact map_mul _ _ _
    rw [e] at h1'
    refine h1'.symm.trans ?_
    refine h2.trans ?_
    rw [Fin.sum_univ_one]
    have e0 : ∀ f : Fin 0 → Gloc K v.1, Y f = Y Fin.elim0 :=
      fun f => congrArg Y (Subsingleton.elim _ _)
    simp only [Fin.val_zero, zero_add, pow_one, neg_smul, one_smul, Matrix.cons_val_zero]
    rw [sub_eq_add_neg]
    exact congrArg₂ (fun a b => (g 0 * g 1) • a + -b) (e0 _) (e0 _)
  -- the three sides
  have hL : cFun (((rs K S T).f 2 2 rfl (cup1 β hβc x x') v : (lc K S T v).X 2) :
      (contCochains (ZMod 2) (Gloc K v.1) (ResMod (locMap K S v.1) T)).X 2) g =
      β (X (fun i => locMap K S v.1 (g i)))
        (X' (fun _ => locMap K S v.1 (g 0) * locMap K S v.1 (g 1))) := by
    exact (cFun_res 2 _ v g).trans (cFun_cup1 β hβc x x' _)
  rw [hL, hd]
  change _ = cFun (((localSumPair (ZMod 2) (GKS K S) (fun v : Places K S => Gloc K v.1)
        (fun v => locMap K S v.1) β hβ hβc).P 2 0 2 rfl ((rs K S A).f 2 2 rfl x) y' v :
          (lc K S T v).X 2) :
        (contCochains (ZMod 2) (Gloc K v.1) (ResMod (locMap K S v.1) T)).X 2) g -
      cFun (((localSumPair (ZMod 2) (GKS K S) (fun v : Places K S => Gloc K v.1)
        (fun v => locMap K S v.1) β.flip (fun g b a => hβ g a b)
        (hβc.comp continuous_swap)).P 0 2 2 rfl y' ((rs K S A).f 2 2 rfl x) v :
          (lc K S T v).X 2) :
        (contCochains (ZMod 2) (Gloc K v.1) (ResMod (locMap K S v.1) T)).X 2) g
  erw [cFun_localSumPair β hβ hβc 2 0 2 rfl ((rs K S A).f 2 2 rfl x) y' v g,
    cFun_localSumPair β.flip (fun g b a => hβ g a b) (hβc.comp continuous_swap) 0 2 2 rfl y'
      ((rs K S A).f 2 2 rfl x) v g]
  rw [cupFun_apply, cupFun_apply]
  have e1 : (fun i : Fin 2 => g (Fin.castLE (show 2 ≤ 2 by omega) i)) = g := by
    funext i; rfl
  have e2 : headProd 2 2 (by omega) g = g 0 * g 1 := by
    simp [headProd, Fin.partialProd]
  have e3 : headProd 0 2 (by omega) g = 1 := by
    simp [headProd, Fin.partialProd]
  have e4 : (fun j : Fin 2 => g ⟨0 + j.1, by have h := j.2; show 0 + j.1 < 2; omega⟩) = g := by
    funext i; fin_cases i <;> rfl
  rw [e1, e2, e3, e4, one_smul]
  have e0 : ∀ f : Fin 0 → Gloc K v.1, Y f = Y Fin.elim0 :=
    fun f => congrArg Y (Subsingleton.elim _ _)
  refine (LinearMap.map_sub (β (X (fun i => locMap K S v.1 (g i)))) _ _).trans ?_
  congr 1
  · show β (X _) (((g 0 * g 1) • Y Fin.elim0 : ResMod (locMap K S v.1) A')) =
      β (X _) (((g 0 * g 1) • Y _ : ResMod (locMap K S v.1) A'))
    exact congrArg (fun y : ResMod (locMap K S v.1) A' => β (X _) ((g 0 * g 1) • y)) (e0 _).symm
  · show β (X _) (Y Fin.elim0) = β (X _) (Y _)
    exact congrArg (β (X _)) (e0 _).symm

end ZInQ.Contrib.OneProof.Ms7Mx.R17.PTCup1
