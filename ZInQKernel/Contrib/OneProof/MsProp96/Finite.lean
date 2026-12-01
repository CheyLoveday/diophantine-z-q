import ZInQKernel.Contrib.OneProof.MsProp96.Local

/-!
# Proposition 9.6: a Λ-level stage is regular away from finitely many height-one primes

Manuscript `diophantine_zq.tex`, Proposition `ex:limits-uniform-lower-bound` (tex 4976–5194):
"Semicontinuity bounds that kernel by the central dimension one" (tex 4934) and "Whenever the
dimension exceeds one, one or two switches give a strict drop by two" (tex 5157–5158). For a square
integral model over `Λ` whose generic kernel has rank one (the rank-one start, tex 4928–4934), the
fibre kernel has dimension one at every height-one prime outside the finite set of height-one primes
containing one nonzero `n × n` minor; at those primes no switch is needed and terminal integrality
applies.

PROVED here:

* `finrank_ker_le_one_of_minor`: a nonzero `n × n` minor of an `(n+1) × (n+1)` matrix over a field
  bounds its kernel by one;
* `one_le_finrank_ker_of_det_eq_zero`: a singular square matrix has nonzero kernel;
* `finite_heightOne_primes_mem`: in `Λ`, a nonzero element lies in only finitely many height-one
  primes (each is minimal over it; `Λ` is noetherian);
* `stageAtPrime`: the base change of a `Λ`-level stage to `Λ_𝔭` (same coordinate);
* **`fiberDim_atPrime_eq_one`**: for a `Λ`-level stage whose generic kernel has dimension one, there
  is a nonzero `m ∈ Λ` such that the fibre kernel at every prime not containing `m` has dimension one;
* **`finite_exceptional`**: the set of height-one primes at which the fibre dimension differs from
  one is finite;
* **`regularAt_of_not_exceptional`**: at every other height-one prime the coordinate is regular
  (terminal integrality, `regularAt_of_stage`);
* `exists_adjugate_ne_zero_of_le_one`, `finrank_generic_le_one` (semicontinuity at one prime),
  `one_le_finrank_generic`, **`finrank_generic_eq_one`** (the rank-one start from a nonzero class
  and one fibre of dimension one);
* **`regularAt_cofinite`**: a `Λ`-level stage with one fibre of dimension one has its coordinate
  regular at every height-one prime outside a finite set (zero coordinate when the class is zero).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.MsProp96

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Uniform ZInQ.Manuscript.RC.Wiring
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.UniformSwitch Module

section LinearAlgebra

variable {K : Type} [Field K] {n : ℕ}

/-- **A nonzero `n × n` minor bounds the kernel by one.** Kind: PROVED. -/
theorem finrank_ker_le_one_of_minor (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (k0 j0 : Fin (n + 1)) (h : (M.submatrix k0.succAbove j0.succAbove).det ≠ 0) :
    finrank K (LinearMap.ker M.mulVecLin) ≤ 1 := by
  let e : LinearMap.ker M.mulVecLin →ₗ[K] K := (LinearMap.proj j0).comp (Submodule.subtype _)
  have he : Function.Injective e := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨v, hv⟩ hv0
    have hv0 : v j0 = 0 := hv0
    have hMv : M.mulVec v = 0 := hv
    have hsub : (M.submatrix k0.succAbove j0.succAbove).mulVec (v ∘ j0.succAbove) = 0 := by
      funext i
      have hi := congrFun hMv (k0.succAbove i)
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi ⊢
      rw [Fin.sum_univ_succAbove _ j0, hv0, mul_zero, zero_add] at hi
      simpa [Matrix.submatrix_apply] using hi
    have h0 := Matrix.eq_zero_of_mulVec_eq_zero h hsub
    ext j
    simp only [ZeroMemClass.coe_zero, Pi.zero_apply]
    rcases Fin.eq_self_or_eq_succAbove j0 j with rfl | ⟨i, rfl⟩
    · exact hv0
    · exact congrFun h0 i
  calc finrank K (LinearMap.ker M.mulVecLin) ≤ finrank K K :=
        LinearMap.finrank_le_finrank_of_injective he
    _ = 1 := finrank_self K

/-- **A singular square matrix has nonzero kernel.** Kind: PROVED. -/
theorem one_le_finrank_ker_of_det_eq_zero (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (h : M.det = 0) : 1 ≤ finrank K (LinearMap.ker M.mulVecLin) := by
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  have : (⟨v, hv⟩ : LinearMap.ker M.mulVecLin) ≠ 0 := fun h' => hv0 (congrArg Subtype.val h')
  exact Nat.one_le_iff_ne_zero.2 (Module.finrank_pos_iff_exists_ne_zero.2 ⟨_, this⟩).ne'

/-- **Fibre kernel of dimension one from a minor and the determinant**: for a ring map `f` to a
field, if `f` keeps an `n × n` minor nonzero and kills the determinant, the kernel of the mapped
matrix has dimension one. Kind: PROVED. -/
theorem finrank_ker_map_eq_one {R : Type} [CommRing R] (f : R →+* K)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (k0 j0 : Fin (n + 1))
    (hm : f (M.submatrix k0.succAbove j0.succAbove).det ≠ 0) (hdet : f M.det = 0) :
    finrank K (LinearMap.ker (M.map f).mulVecLin) = 1 := by
  rw [RingHom.map_det] at hm hdet
  exact le_antisymm (finrank_ker_le_one_of_minor _ k0 j0 hm)
    (one_le_finrank_ker_of_det_eq_zero _ hdet)

/-- **A square matrix over a field with kernel of dimension at most one has nonzero adjugate.**
Kind: PROVED. -/
theorem exists_adjugate_ne_zero_of_le_one (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (h : finrank K (LinearMap.ker M.mulVecLin) ≤ 1) : ∃ i j, M.adjugate i j ≠ 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h0 | h1
  · have hdet : M.det ≠ 0 := by
      intro hd
      obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
      have : (⟨v, hv⟩ : LinearMap.ker M.mulVecLin) ≠ 0 := fun h' => hv0 (congrArg Subtype.val h')
      have := (Module.finrank_pos_iff_exists_ne_zero (R := K)
        (M := LinearMap.ker M.mulVecLin)).2 ⟨_, this⟩
      omega
    by_contra hall
    push Not at hall
    have hA : M.adjugate = 0 := by ext i j; exact hall i j
    have := Matrix.adjugate_mul M
    rw [hA, zero_mul] at this
    have h00 := congrFun (congrFun this 0) 0
    simp [Matrix.smul_apply] at h00
    exact hdet h00.symm
  · obtain ⟨k0, j0, hdet⟩ := exists_minor_ne_zero_of_finrank_ker_eq_one M h1
    refine ⟨j0, k0, ?_⟩
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hdet

end LinearAlgebra

section Primes

/-- **A height-one prime containing a nonzero element is minimal over it.** Kind: PROVED. -/
theorem mem_minimalPrimes_of_height_one {m : Lambda} (hm : m ≠ 0) (P : Ideal Lambda) [P.IsPrime]
    (hP : P.height = 1) (hmP : m ∈ P) : P ∈ (Ideal.span {m}).minimalPrimes := by
  refine ⟨⟨inferInstance, (Ideal.span_singleton_le_iff_mem P).2 hmP⟩, ?_⟩
  rintro Q ⟨hQ, hmQ⟩ hQP
  by_contra hPQ
  have hlt : Q < P := lt_of_le_of_ne hQP fun h => hPQ (h ▸ le_refl Q)
  have h1' := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  rw [hP] at h1'
  have h1 : Q.height + 1 ≤ 0 + 1 := by rwa [zero_add]
  have h0 : Q.height = 0 := nonpos_iff_eq_zero.1 ((ENat.add_le_add_iff_right ENat.one_ne_top).1 h1)
  rw [Ideal.height_eq_zero_iff_eq_bot] at h0
  have : m ∈ Q := (Ideal.span_singleton_le_iff_mem Q).1 hmQ
  rw [h0] at this
  exact hm ((Submodule.mem_bot _).1 this)

/-- **A nonzero element of `Λ` lies in only finitely many height-one primes.** Kind: PROVED. -/
theorem finite_heightOne_primes_mem {m : Lambda} (hm : m ≠ 0) :
    {P : Ideal Lambda | ∃ _ : P.IsPrime, P.height = 1 ∧ m ∈ P}.Finite := by
  refine (Ideal.finite_minimalPrimes_of_isNoetherianRing Lambda (Ideal.span {m})).subset ?_
  rintro P ⟨hPr, hP, hmP⟩
  exact mem_minimalPrimes_of_height_one hm P hP hmP

end Primes

section Stage

/-- The base change of a `Λ`-level stage to `Λ_𝔭`: images of `D`, `z`, `w`, same coordinate.
Kind: definition. -/
def stageAtPrime (S : TwoTermStage (algebraMap Lambda (FractionRing Lambda)))
    (P : Ideal Lambda) [P.IsPrime] : TwoTermStage (toFracAt P) where
  n := S.n
  D := S.D.map (algebraMap Lambda (Localization.AtPrime P))
  z i := algebraMap Lambda (Localization.AtPrime P) (S.z i)
  w i := algebraMap Lambda (Localization.AtPrime P) (S.w i)
  u := S.u
  hz := by
    funext i
    have h := RingHom.map_mulVec (algebraMap Lambda (Localization.AtPrime P)) S.D S.z i
    rw [S.hz, Pi.zero_apply, map_zero] at h
    exact h.symm
  hw := by
    funext i
    have h := RingHom.map_vecMul (algebraMap Lambda (Localization.AtPrime P)) S.D S.w i
    rw [S.hw, Pi.zero_apply, map_zero] at h
    exact h.symm
  hu := by
    have hc : ∀ a : Lambda, toFracAt P (algebraMap Lambda (Localization.AtPrime P) a) =
        algebraMap Lambda (FractionRing Lambda) a := fun a =>
      (Localization.mapToFractionRing (FractionRing Lambda) P.primeCompl
        (Localization.AtPrime P) P.primeCompl_le_nonZeroDivisors).commutes a
    have := S.hu
    simpa [Matrix.map_map, Function.comp_def, hc] using this

variable (S : TwoTermStage (algebraMap Lambda (FractionRing Lambda)))

/-- **The fibre dimension is one away from one nonzero minor** (tex 4934, 5157–5158): if the generic
kernel has dimension one, some nonzero `m ∈ Λ` (an `n × n` minor of `D`) has the property that at
every prime `𝔭` not containing `m` the fibre kernel of the base-changed stage has dimension one.
Kind: PROVED. -/
theorem fiberDim_atPrime_eq_one
    (h1 : finrank (FractionRing Lambda)
      (LinearMap.ker (S.D.map (algebraMap Lambda (FractionRing Lambda))).mulVecLin) = 1) :
    ∃ m : Lambda, m ≠ 0 ∧ ∀ (P : Ideal Lambda) [P.IsPrime], m ∉ P →
      (stageAtPrime S P).fiberDim (resAt P) = 1 := by
  obtain ⟨k0, j0, hdet⟩ := exists_minor_ne_zero_of_finrank_ker_eq_one _ h1
  set m := (S.D.submatrix k0.succAbove j0.succAbove).det
  have hmF : algebraMap Lambda (FractionRing Lambda) m ≠ 0 := by
    rw [RingHom.map_det]; exact hdet
  have hm : m ≠ 0 := fun h => hmF (by rw [h, map_zero])
  have hdetF : (S.D.map (algebraMap Lambda (FractionRing Lambda))).det = 0 := by
    by_contra hne
    have hb : (S.D.map (algebraMap Lambda (FractionRing Lambda))).mulVecLin.ker = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro v hv
      exact Matrix.eq_zero_of_mulVec_eq_zero hne hv
    rw [hb, finrank_bot] at h1
    exact zero_ne_one h1
  have hdet0 : S.D.det = 0 := by
    apply IsFractionRing.injective Lambda (FractionRing Lambda)
    rw [RingHom.map_det, map_zero]; exact hdetF
  refine ⟨m, hm, fun P _ hmP => ?_⟩
  set f : Lambda →+* ResAt P := (resAt P).comp (algebraMap Lambda (Localization.AtPrime P))
  have hu : IsUnit (algebraMap Lambda (Localization.AtPrime P) m) :=
    IsLocalization.map_units (Localization.AtPrime P) (⟨m, hmP⟩ : P.primeCompl)
  have key : finrank (ResAt P) (LinearMap.ker (S.D.map f).mulVecLin) = 1 :=
    finrank_ker_map_eq_one f S.D k0 j0 ((IsLocalRing.residue_ne_zero_iff_isUnit _).2 hu)
      (by rw [hdet0, map_zero])
  have hmap : (stageAtPrime S P).D.map (resAt P) = S.D.map f := by
    simp [stageAtPrime, Matrix.map_map, f, Function.comp_def]
  unfold TwoTermStage.fiberDim
  exact (congrArg (fun M => finrank (ResAt P) (LinearMap.ker (Matrix.mulVecLin M))) hmap).trans key

/-- **Finitely many exceptional primes** (tex 5157–5158): for a `Λ`-level stage with generic kernel
of dimension one, the height-one primes at which the fibre kernel does not have dimension one form a
finite set. Kind: PROVED. -/
theorem finite_exceptional
    (h1 : finrank (FractionRing Lambda)
      (LinearMap.ker (S.D.map (algebraMap Lambda (FractionRing Lambda))).mulVecLin) = 1) :
    {P : Ideal Lambda | ∃ _ : P.IsPrime, P.height = 1 ∧
      (stageAtPrime S P).fiberDim (resAt P) ≠ 1}.Finite := by
  obtain ⟨m, hm, hP⟩ := fiberDim_atPrime_eq_one S h1
  refine (finite_heightOne_primes_mem hm).subset ?_
  rintro P ⟨hPr, hht, hne⟩
  exact ⟨hPr, hht, by_contra fun hmP => hne (hP P hmP)⟩

/-- **Regularity away from the exceptional primes** (tex 5159–5189): at a height-one prime where the
fibre dimension is one, the coordinate of a `Λ`-level stage is regular. Kind: PROVED. -/
theorem regularAt_of_not_exceptional (P : Ideal Lambda) [P.IsPrime] (hP : P.height = 1)
    (h : (stageAtPrime S P).fiberDim (resAt P) = 1) : RegularAt P S.u :=
  regularAt_of_stage P hP (stageAtPrime S P) h rfl

/-- **Semicontinuity at one prime** (tex 4934: "Semicontinuity bounds that kernel by the central
dimension one"): if the fibre kernel at some prime has dimension one, the generic kernel has
dimension at most one. Kind: PROVED. -/
theorem finrank_generic_le_one (P : Ideal Lambda) [P.IsPrime]
    (h : (stageAtPrime S P).fiberDim (resAt P) = 1) :
    finrank (FractionRing Lambda)
      (LinearMap.ker (S.D.map (algebraMap Lambda (FractionRing Lambda))).mulVecLin) ≤ 1 := by
  set f : Lambda →+* ResAt P := (resAt P).comp (algebraMap Lambda (Localization.AtPrime P))
  have hmap : (stageAtPrime S P).D.map (resAt P) = S.D.map f := by
    simp [stageAtPrime, Matrix.map_map, f, Function.comp_def]
  have h' : finrank (ResAt P) (LinearMap.ker (S.D.map f).mulVecLin) = 1 := by
    have := h
    unfold TwoTermStage.fiberDim at this
    exact (congrArg (fun M => finrank (ResAt P) (LinearMap.ker (Matrix.mulVecLin M))) hmap).symm.trans
      this
  obtain ⟨k0, j0, hdet⟩ := exists_minor_ne_zero_of_finrank_ker_eq_one _ h'
  refine finrank_ker_le_one_of_minor _ k0 j0 ?_
  have hf : f (S.D.submatrix k0.succAbove j0.succAbove).det ≠ 0 := by
    rw [RingHom.map_det]; exact hdet
  have hm : (S.D.submatrix k0.succAbove j0.succAbove).det ≠ 0 := fun h0 => hf (by rw [h0, map_zero])
  have : algebraMap Lambda (FractionRing Lambda) (S.D.submatrix k0.succAbove j0.succAbove).det ≠ 0 :=
    fun h0 => hm (IsFractionRing.injective Lambda (FractionRing Lambda) (by rw [h0, map_zero]))
  rw [RingHom.map_det] at this
  exact this

/-- **A nonzero integral class gives a nonzero generic kernel.** Kind: PROVED. -/
theorem one_le_finrank_generic (hz : ∃ i, S.z i ≠ 0) :
    1 ≤ finrank (FractionRing Lambda)
      (LinearMap.ker (S.D.map (algebraMap Lambda (FractionRing Lambda))).mulVecLin) := by
  obtain ⟨i, hi⟩ := hz
  have hv : (S.D.map (algebraMap Lambda (FractionRing Lambda))).mulVecLin
      (fun j => algebraMap Lambda (FractionRing Lambda) (S.z j)) = 0 := by
    funext a
    have h := RingHom.map_mulVec (algebraMap Lambda (FractionRing Lambda)) S.D S.z a
    rw [S.hz, Pi.zero_apply, map_zero] at h
    exact h.symm
  have hne : (⟨_, hv⟩ : LinearMap.ker (S.D.map (algebraMap Lambda (FractionRing Lambda))).mulVecLin)
      ≠ 0 := fun h0 => by
    have := congrFun (congrArg Subtype.val h0) i
    exact hi (IsFractionRing.injective Lambda (FractionRing Lambda) (by simpa using this))
  exact Nat.one_le_iff_ne_zero.2 (Module.finrank_pos_iff_exists_ne_zero.2 ⟨_, hne⟩).ne'

/-- **The rank-one start** (tex 4928–4934): a nonzero actual class and fibre dimension one at one
prime (the central specialization in the text) give generic kernel dimension one.
Kind: PROVED. -/
theorem finrank_generic_eq_one (hz : ∃ i, S.z i ≠ 0) (P : Ideal Lambda) [P.IsPrime]
    (h : (stageAtPrime S P).fiberDim (resAt P) = 1) :
    finrank (FractionRing Lambda)
      (LinearMap.ker (S.D.map (algebraMap Lambda (FractionRing Lambda))).mulVecLin) = 1 :=
  le_antisymm (finrank_generic_le_one S P h) (one_le_finrank_generic S hz)

/-- **Regular away from finitely many primes, from one fibre of dimension one** (tex 4928–4934,
5157–5194): for a `Λ`-level stage whose fibre kernel has dimension one at some prime `𝔭₀`, there is
a finite set of height-one primes outside which the coordinate is regular. If the actual class is
zero, the coordinate is zero ("If its actual generic class is zero, its coordinate is zero",
tex 5196–5197), hence regular everywhere. Kind: PROVED. -/
theorem regularAt_cofinite (P₀ : Ideal Lambda) [P₀.IsPrime]
    (h₀ : (stageAtPrime S P₀).fiberDim (resAt P₀) = 1) :
    ∃ E : Set (Ideal Lambda), E.Finite ∧ ∀ (P : Ideal Lambda) [P.IsPrime], P.height = 1 →
      P ∉ E → RegularAt P S.u := by
  by_cases hz : ∃ i, S.z i ≠ 0
  · have h1 := finrank_generic_eq_one S hz P₀ h₀
    refine ⟨_, finite_exceptional S h1, fun P _ hP hPE => ?_⟩
    have h : (stageAtPrime S P).fiberDim (resAt P) = 1 :=
      by_contra fun hne => hPE ⟨inferInstance, hP, hne⟩
    exact regularAt_of_not_exceptional S P hP h
  · push Not at hz
    have hle := finrank_generic_le_one S P₀ h₀
    obtain ⟨i, j, hij⟩ := exists_adjugate_ne_zero_of_le_one _ hle
    have h := congrFun (congrFun S.hu i) j
    simp only [Matrix.vecMulVec_apply, hz, map_zero, zero_mul, Matrix.smul_apply,
      smul_eq_mul] at h
    have hu0 : S.u = 0 := (mul_eq_zero.1 h.symm).resolve_right hij
    refine ⟨∅, Set.finite_empty, fun P _ _ _ => ⟨0, by rw [map_zero, hu0]⟩⟩

end Stage

end ZInQ.Contrib.OneProof.MsProp96
