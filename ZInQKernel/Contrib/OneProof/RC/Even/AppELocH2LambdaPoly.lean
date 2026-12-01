import ZInQKernel.Contrib.OneProof.RC.Even.AppELocH2Lambda

/-!
# Appendix E, cone clause 2: coinvariants, a characteristic polynomial and the length bound

Continuing the local limit `Lᴹ := katoGPLocLimTarget M E χ hχ 2`, with `T = γ − 1` for the generator
`γ = cycGamma`. Under the cited row `NSWDualQ2` and a uniform bound `B` on `#Hom_{G₂}(A_k, μ)`:

PROVED:
* `natCard_characters_le`, `natCard_le_of_characters` — for a finite abelian group, the number of
  `ℚ/ℤ`-characters is at most its order, and a bound on the characters bounds the group;
* `katoLamCoinv_card_le` — each level coinvariant group `Term_k / (γ − 1)` has at most `B`
  elements;
* `katoLocLim_coinv_finite` — `Lᴹ / (γ − 1) Lᴹ` is finite with at most `B` elements;
* `exists_charpoly_of_twoGen`, `katoLocLim_poly` — (5): a monic `R ∈ ℤ_[2][X]` of degree `≤ 2` with
  `R(0) ≠ 0` and `N` with `2^N R(T) Lᴹ = 0` (Cayley–Hamilton over `ℤ_[2]`, then the powers of `X`
  are removed using the finite cokernel of `T`);
* `length_tensor_le_of_killed`, `length_le_of_twoGen_killed`, `katoLocLim_length_le` — (6): at
  every prime `𝔭` of `lamHalf`, `length (Λ_𝔭 ⊗ Lᴹ) ≤ length (Λ_𝔭 / lamOf R²)`.

P2 consumes the cited row NSWDualQ2 only; it does not use hSixW's LocalDualityH2 / invv at v = 2,
and asserts no compatibility between NSWDualQ2's isomorphism and the inv ∘ cup pairing.
-/

namespace ZInQ.Manuscript.RC.Even.LocDual

open CategoryTheory ZInQ.Contrib.HochschildSerre ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.Even.AppE ZInQ.Contrib.KatoGaloisCoinduction
  ZInQ.Contrib.K16CoeffSheaf ZInQ.Manuscript.RC.IwasawaLimit

section Chars

/-- The map `ℚ/ℤ → ℝ/ℤ` (definition). -/
noncomputable def ratCircleToReal : AddCircle (1 : ℚ) →+ AddCircle (1 : ℝ) :=
  QuotientAddGroup.map _ _ (Rat.castHom ℝ).toAddMonoidHom (by
    rintro _ ⟨n, rfl⟩
    exact ⟨n, by simp⟩)

/-- `ℚ/ℤ → ℝ/ℤ` is injective (PROVED). -/
theorem ratCircleToReal_injective : Function.Injective ratCircleToReal := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
  change ((q : ℝ) : AddCircle (1 : ℝ)) = 0 at hx
  rw [AddCircle.coe_eq_zero_iff] at hx
  obtain ⟨n, hn⟩ := hx
  change ((q : ℚ) : AddCircle (1 : ℚ)) = 0
  rw [AddCircle.coe_eq_zero_iff]
  refine ⟨n, ?_⟩
  have : ((n • (1 : ℚ) : ℚ) : ℝ) = (q : ℝ) := by simpa using hn
  exact_mod_cast this

/-- A `ℚ/ℤ`-character as a complex character (definition). -/
noncomputable def charToAddChar {F : Type} [AddCommGroup F] (c : F →+ AddCircle (1 : ℚ)) :
    AddChar F ℂ where
  toFun x := ((AddCircle.toCircle (ratCircleToReal (c x)) : Circle) : ℂ)
  map_zero_eq_one' := by simp [AddCircle.toCircle_zero]
  map_add_eq_mul' x y := by simp [AddCircle.toCircle_add]

/-- The passage to complex characters is injective (PROVED). -/
theorem charToAddChar_injective {F : Type} [AddCommGroup F] :
    Function.Injective (charToAddChar (F := F)) := by
  intro c c' h
  ext x
  have h1 := congrArg (fun χ : AddChar F ℂ => χ x) h
  change ((AddCircle.toCircle (ratCircleToReal (c x)) : Circle) : ℂ) =
    ((AddCircle.toCircle (ratCircleToReal (c' x)) : Circle) : ℂ) at h1
  exact ratCircleToReal_injective (AddCircle.injective_toCircle one_ne_zero (Circle.coe_inj.mp h1))

/-- **A finite abelian group has at most as many `ℚ/ℤ`-characters as elements** (PROVED: via the
complex characters, `AddChar.card_eq`). -/
theorem natCard_characters_le (F : Type) [AddCommGroup F] [Finite F] :
    Nat.card (F →+ AddCircle (1 : ℚ)) ≤ Nat.card F := by
  have := Fintype.ofFinite F
  calc Nat.card (F →+ AddCircle (1 : ℚ)) ≤ Nat.card (AddChar F ℂ) :=
        Nat.card_le_card_of_injective _ charToAddChar_injective
    _ = Nat.card F := by rw [Nat.card_eq_fintype_card, AddChar.card_eq, Nat.card_eq_fintype_card]

/-- The `ℚ/ℤ`-characters of a finite abelian group form a finite group (PROVED). -/
theorem finite_characters (C : Type) [AddCommGroup C] [Finite C] :
    Finite (C →+ AddCircle (1 : ℚ)) := by
  set m := Nat.card C with hm_def
  have hm : 0 < m := Nat.card_pos
  have htor : Finite ↥{u : AddCircle (1 : ℚ) | m • u = 0} := (AddCircle.finite_torsion 1 hm).to_subtype
  refine Finite.of_injective (β := C → ↥{u : AddCircle (1 : ℚ) | m • u = 0})
    (fun c x => ⟨c x, by
      change m • c x = 0
      rw [← map_nsmul, card_nsmul_eq_zero', map_zero]⟩) ?_
  intro c c' h
  ext x
  exact congrArg Subtype.val (congrFun h x)

/-- **A bound on the characters bounds a finite group** (PROVED: the group embeds in the
characters of its characters). -/
theorem natCard_le_of_characters (C : Type) [AddCommGroup C] [Finite C] (B : ℕ)
    (h : Nat.card (C →+ AddCircle (1 : ℚ)) ≤ B) : Nat.card C ≤ B := by
  have := finite_characters C
  have := finite_characters (C →+ AddCircle (1 : ℚ))
  let ev : C → ((C →+ AddCircle (1 : ℚ)) →+ AddCircle (1 : ℚ)) := fun x =>
    { toFun := fun c => c x, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hev : Function.Injective ev := by
    intro x y hxy
    rw [← sub_eq_zero]
    apply CharacterModule.eq_zero_of_character_apply
    intro c
    change (show C →+ AddCircle (1 : ℚ) from c) (x - y) = 0
    rw [map_sub, sub_eq_zero]
    exact congrArg (fun f : (C →+ AddCircle (1 : ℚ)) →+ AddCircle (1 : ℚ) => f c) hxy
  calc Nat.card C ≤ Nat.card ((C →+ AddCircle (1 : ℚ)) →+ AddCircle (1 : ℚ)) :=
        Nat.card_le_card_of_injective ev hev
    _ ≤ Nat.card (C →+ AddCircle (1 : ℚ)) := natCard_characters_le _
    _ ≤ B := h

end Chars

section LimCard

variable {C : ℕ → Type} (pC : ∀ n, C (n + 1) → C n)

/-- Compatible sequences that agree at a level agree below it (PROVED). -/
theorem eq_of_eq_of_le {s t : ∀ n, C n} (hs : ∀ n, pC n (s (n + 1)) = s n)
    (ht : ∀ n, pC n (t (n + 1)) = t n) {n m : ℕ} (h : n ≤ m) (hm : s m = t m) : s n = t n := by
  induction m, h using Nat.le_induction with
  | base => exact hm
  | succ m _ ih => exact ih (by rw [← hs m, ← ht m, hm])

/-- **Compatible sequences in finite levels of order `≤ B` form a set of at most `B` elements**
(PROVED: finitely many sequences are separated at one level). -/
theorem finite_card_le_of_compat [∀ n, Finite (C n)] (B : ℕ) (hcard : ∀ n, Nat.card (C n) ≤ B)
    {X : Type} (ι : X → ∀ n, C n) (hι : Function.Injective ι)
    (hcomp : ∀ x n, pC n (ι x (n + 1)) = ι x n) : Finite X ∧ Nat.card X ≤ B := by
  classical
  have key : ∀ S : Finset X, S.card ≤ B := by
    intro S
    let lev : X × X → ℕ := fun q => Classical.epsilon (fun n => ι q.1 n ≠ ι q.2 n)
    let N := (S ×ˢ S).sup lev
    have hinj : Set.InjOn (fun x => ι x N) S := by
      intro a ha b hb hab
      by_contra hne
      have h1 : ι a ≠ ι b := fun h => hne (hι h)
      have hl : ι a (lev (a, b)) ≠ ι b (lev (a, b)) :=
        Classical.epsilon_spec (Function.ne_iff.mp h1)
      have hle : lev (a, b) ≤ N := Finset.le_sup (Finset.mem_product.mpr ⟨ha, hb⟩)
      exact hl (eq_of_eq_of_le pC (hcomp a) (hcomp b) hle hab)
    have := Fintype.ofFinite (C N)
    calc S.card = (S.image (fun x => ι x N)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Finset.univ.card := Finset.card_le_univ _
      _ = Nat.card (C N) := (Nat.card_eq_fintype_card).symm
      _ ≤ B := hcard N
  have hfin : Finite X := by
    by_contra hX
    have : Infinite X := not_finite_iff_infinite.mp hX
    obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq X (B + 1)
    have := key S
    omega
  refine ⟨hfin, ?_⟩
  have := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card]
  exact key Finset.univ

end LimCard

section Level

attribute [local instance] katoGLTop katoGLDiscrete

variable (M : ℕ) [NeZero M] (E : WeierstrassCurve ℚ) [E.IsElliptic] (χ : Gal(Qb/ℚ) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set (Gal(Qb/ℚ))))

omit [E.IsElliptic] in
/-- Invariance under one generating element of `Γ_k` gives invariance under all of `Γ_k`, for
morphisms `I_k ⟶ μ` (PROVED, as in `mem_katoIkHomFixed_of_generator`). -/
theorem mem_katoIkHomFixed_of_gen (k : ℕ) (h : CycGroup k) (hgen : ∀ γ : CycGroup k, ∃ m : ℕ, γ = h ^ m)
    (ψ : katoIk E χ hχ k ⟶ muDisc) (hψ : katoIkTranslate E χ hχ k h ≫ ψ = ψ) :
    ψ ∈ katoIkHomFixed E χ hχ k := by
  have hpow : ∀ n : ℕ, katoIkTranslate E χ hχ k (h ^ n) ≫ ψ = ψ := by
    intro n
    induction n with
    | zero => rw [pow_zero, katoIkTranslate_one, Category.id_comp]
    | succ n ih => rw [pow_succ, katoIkTranslate_mul, Category.assoc, hψ, ih]
  intro γ
  obtain ⟨m, rfl⟩ := hgen γ
  exact hpow m

omit [E.IsElliptic] in
/-- Every element of `Γ_k` is a power of the inverse generator (PROVED). -/
theorem cycGroup_eq_inv_generator_pow (k : ℕ) (γ : CycGroup k) :
    γ = (cycGenerator k)⁻¹ ^ (Multiplicative.toAdd γ⁻¹).val := by
  rw [inv_pow, ← cycGroup_eq_generator_pow k γ⁻¹, inv_inv]

/-- **Invariance under the inverse generator gives invariance under all of `Γ_k`**, for characters
of `H²(G₂, I_k)` (PROVED). The glue's `Λ`-action of `γ` is translation by `γ⁻¹`. -/
theorem mem_katoDualFixed_of_inv_generator
    (φ : ∀ A : DiscMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2), Finite A.obj.V →
      ((locH2 A →+ AddCircle (1 : ℚ)) ≃+ (A ⟶ muDisc)))
    (hφ : ∀ (A B : DiscMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) (hA : Finite A.obj.V)
      (hB : Finite B.obj.V) (f : A ⟶ B) (ξ : locH2 B →+ AddCircle (1 : ℚ)),
      φ A hA (ξ.comp (locH2Map f)) = f ≫ φ B hB ξ) (k : ℕ)
    (ξ : locH2 (katoIk E χ hχ k) →+ AddCircle (1 : ℚ))
    (h : ξ.comp (locH2Map (katoIkTranslate E χ hχ k (cycGenerator k)⁻¹)) = ξ) :
    ξ ∈ katoDualFixed E χ hχ k := by
  let hI := katoIk_finite E χ hχ k
  have hψ := mem_katoIkHomFixed_of_gen E χ hχ k (cycGenerator k)⁻¹
    (fun γ => ⟨_, cycGroup_eq_inv_generator_pow k γ⟩) (φ _ hI ξ)
    ((hφ _ _ hI hI _ ξ).symm.trans (congrArg (φ _ hI) h))
  intro γ
  exact (φ _ hI).injective ((hφ _ _ hI hI _ ξ).trans (hψ γ))

omit [E.IsElliptic] in
/-- **The generator `γ = cycGamma` acts on the `k`-th level as the sheaf map of translation by
`(cycGenerator k)⁻¹`** (PROVED: `lamObj_smul`, `katoGLAct_single_eq`). -/
theorem katoLamTerm_cycGamma_smul (k : ℕ) (t : katoLamTerm M E χ hχ k) :
    cycGamma • t = AddCommGrpCat.Hom.hom ((katoGPLocTerm M ((2 : ℕ) : ℤ)).map
      ((katoDCSheaf M).map (katoCoindTranslate E χ hχ k (cycGenerator k)⁻¹))) t := by
  rw [lamObj_smul]
  have h1 : seqRingLimProj cycTransition k cycGamma = MonoidAlgebra.single (cycGenerator k) 1 := rfl
  rw [h1, katoGLAct_single_eq]

/-- `γ − 1` on the `k`-th level (definition). -/
noncomputable def katoLamGammaSub (k : ℕ) : katoLamTerm M E χ hχ k →+ katoLamTerm M E χ hχ k where
  toFun t := (cycGamma - 1) • t
  map_zero' := smul_zero _
  map_add' _ _ := smul_add _ _ _

/-- The `k`-th level coinvariants `Term_k / (γ − 1) Term_k` (definition). -/
abbrev katoLamCoinv (k : ℕ) : Type :=
  katoLamTerm M E χ hχ k ⧸ (katoLamGammaSub M E χ hχ k).range

/-- **(4) at a level: the coinvariants are finite with at most `#Hom(A_k, μ)` elements** (PROVED
from `NSWDualQ2`: their characters are the characters of `H²(G₂, I_k)` fixed by the inverse
generator, hence by `Γ_k`, which are `Hom(A_k, μ)` by `katoDualFixedEquiv`). -/
theorem katoLamCoinv_card_le (hND : NSWDualQ2) (k : ℕ) (B : ℕ)
    (hB : Nat.card (katoAk E χ hχ k ⟶ muDisc) ≤ B) :
    Finite (katoLamCoinv M E χ hχ k) ∧ Nat.card (katoLamCoinv M E χ hχ k) ≤ B := by
  have hT : Finite (katoLamTerm M E χ hχ k) := katoTerm_finite M E χ hχ hND k
  have hfin : Finite (katoLamCoinv M E χ hχ k) := inferInstance
  refine ⟨hfin, natCard_le_of_characters _ B ?_⟩
  let φ := Classical.choose (nswDualQ2_mu hND)
  have hφ := Classical.choose_spec (nswDualQ2_mu hND)
  let cont := katoLocTermCont M E χ hχ k
  have hA := katoAk_finite E χ hχ k
  have hfinHom : Finite (katoAk E χ hχ k ⟶ muDisc) := finite_hom_muDisc _
  let eqv := katoDualFixedEquiv E χ hχ φ hφ k
  have hfinD : Finite (katoDualFixed E χ hχ k) := Finite.of_equiv _ eqv.symm.toEquiv
  let mk : katoLamTerm M E χ hχ k →+ katoLamCoinv M E χ hχ k := QuotientAddGroup.mk' _
  have hmk : ∀ t : katoLamTerm M E χ hχ k, mk (cycGamma • t) = mk t := by
    intro t
    refine (QuotientAddGroup.eq_iff_sub_mem).mpr ⟨t, ?_⟩
    change (cycGamma - 1) • t = cycGamma • t - t
    rw [sub_smul, one_smul]
  have hmk' : ∀ t : katoLamTerm M E χ hχ k, mk (AddCommGrpCat.Hom.hom ((katoGPLocTerm M ((2 : ℕ) : ℤ)).map
      ((katoDCSheaf M).map (katoCoindTranslate E χ hχ k (cycGenerator k)⁻¹))) t) = mk t :=
    fun t => (congrArg mk (katoLamTerm_cycGamma_smul M E χ hχ k t)).symm.trans (hmk t)
  let Φ : (katoLamCoinv M E χ hχ k →+ AddCircle (1 : ℚ)) → katoDualFixed E χ hχ k := fun c =>
    ⟨(c.comp mk).comp cont.symm.toAddMonoidHom, mem_katoDualFixed_of_inv_generator E χ hχ φ hφ k _ (by
      ext z
      obtain ⟨t, rfl⟩ := cont.surjective z
      change c (mk (cont.symm (locH2Map (katoIkTranslate E χ hχ k (cycGenerator k)⁻¹) (cont t)))) =
        c (mk (cont.symm (cont t)))
      rw [← katoLocTermCont_act M E χ hχ k (cycGenerator k)⁻¹ t, AddEquiv.symm_apply_apply,
        AddEquiv.symm_apply_apply]
      exact congrArg c (hmk' t))⟩
  have hΦ : Function.Injective Φ := by
    intro c c' h
    ext q
    have := congrArg (fun ξ : katoDualFixed E χ hχ k => ξ.1 (cont q)) h
    change c (mk (cont.symm (cont q))) = c' (mk (cont.symm (cont q))) at this
    exact (congrArg (fun z => c (mk z)) (cont.symm_apply_apply q)).symm.trans
      (this.trans (congrArg (fun z => c' (mk z)) (cont.symm_apply_apply q)))
  calc Nat.card (katoLamCoinv M E χ hχ k →+ AddCircle (1 : ℚ)) ≤ Nat.card (katoDualFixed E χ hχ k) :=
        Nat.card_le_card_of_injective Φ hΦ
    _ = Nat.card (katoAk E χ hχ k ⟶ muDisc) := Nat.card_congr eqv.toEquiv
    _ ≤ B := hB

/-- `T = γ − 1` on the local limit (definition). -/
noncomputable def katoLocLimT :
    katoGPLocLimTarget M E χ hχ 2 →ₗ[cycIwasawaRing] katoGPLocLimTarget M E χ hχ 2 :=
  (cycGamma - 1) • LinearMap.id

omit [E.IsElliptic] in
theorem katoLocLimT_apply_coe (y : katoGPLocLimTarget M E χ hχ 2) (n : ℕ) :
    (katoLocLimT M E χ hχ y).1 n = katoLamGammaSub M E χ hχ n (y.1 n) := rfl

/-- The transitions of the local limit (definition). -/
noncomputable abbrev katoLamTrans (n : ℕ) : katoLamTerm M E χ hχ (n + 1) →+ katoLamTerm M E χ hχ n :=
  (lamTrans (katoGPLocTerm M ((2 : ℕ) : ℤ)) (katoGL_hc M E χ hχ) n).toAddMonoidHom

omit [E.IsElliptic] in
theorem mem_katoLocLim_iff (x : ∀ n, katoLamTerm M E χ hχ n) :
    x ∈ katoGPLocLimTarget M E χ hχ 2 ↔ ∀ n, katoLamTrans M E χ hχ n (x (n + 1)) = x n :=
  mem_seqLim _

omit [E.IsElliptic] in
theorem katoLamTrans_gammaSub (n : ℕ) (t : katoLamTerm M E χ hχ (n + 1)) :
    katoLamTrans M E χ hχ n (katoLamGammaSub M E χ hχ (n + 1) t) =
      katoLamGammaSub M E χ hχ n (katoLamTrans M E χ hχ n t) :=
  (lamTrans (katoGPLocTerm M ((2 : ℕ) : ℤ)) (katoGL_hc M E χ hχ) n).map_smul _ _

/-- **A compatible sequence that is levelwise in the image of `γ − 1` is in the image of `T`**
(PROVED from `NSWDualQ2`: compatible choices of preimages in the finite levels). -/
theorem katoLocLim_preimage (hND : NSWDualQ2) (y : katoGPLocLimTarget M E χ hχ 2)
    (hy : ∀ n, y.1 n ∈ (katoLamGammaSub M E χ hχ n).range) :
    ∃ x : katoGPLocLimTarget M E χ hχ 2, katoLocLimT M E χ hχ x = y := by
  let P : ℕ → Type := fun n => {t : katoLamTerm M E χ hχ n // katoLamGammaSub M E χ hχ n t = y.1 n}
  have hPf : ∀ n, Finite (P n) := fun n => by
    have : Finite (katoLamTerm M E χ hχ n) := katoTerm_finite M E χ hχ hND n
    exact Subtype.finite
  have hPn : ∀ n, Nonempty (P n) := fun n => by
    obtain ⟨t, ht⟩ := hy n
    exact ⟨⟨t, ht⟩⟩
  have hyc := (mem_katoLocLim_iff M E χ hχ y.1).1 y.2
  let f : ∀ n, P (n + 1) → P n := fun n t => ⟨katoLamTrans M E χ hχ n t.1, by
    rw [← katoLamTrans_gammaSub, t.2]
    exact hyc n⟩
  obtain ⟨s, hs⟩ := exists_compatible_of_finite P f
  refine ⟨⟨fun n => (s n).1, (mem_katoLocLim_iff M E χ hχ _).2
    (fun n => congrArg Subtype.val (hs n))⟩, ?_⟩
  apply Subtype.ext
  funext n
  exact (s n).2

/-- The transitions on the level coinvariants (definition). -/
noncomputable def katoLamCoinvTrans (n : ℕ) :
    katoLamCoinv M E χ hχ (n + 1) →+ katoLamCoinv M E χ hχ n :=
  QuotientAddGroup.map _ _ (katoLamTrans M E χ hχ n) (by
    rintro _ ⟨t, rfl⟩
    exact ⟨katoLamTrans M E χ hχ n t, (katoLamTrans_gammaSub M E χ hχ n t).symm⟩)

/-- **(4) The coinvariants `Lᴹ / (γ − 1) Lᴹ` are finite with at most `B` elements** (PROVED from
`NSWDualQ2` and a uniform bound `B` on `#Hom_{G₂}(A_k, μ)`: they embed in the compatible sequences
of the level coinvariants). -/
theorem katoLocLim_coinv_finite (hND : NSWDualQ2) (B : ℕ)
    (hB : ∀ k, Nat.card (katoAk E χ hχ k ⟶ muDisc) ≤ B) :
    Finite (katoGPLocLimTarget M E χ hχ 2 ⧸ LinearMap.range (katoLocLimT M E χ hχ)) ∧
      Nat.card (katoGPLocLimTarget M E χ hχ 2 ⧸ LinearMap.range (katoLocLimT M E χ hχ)) ≤ B := by
  have hC := fun n => katoLamCoinv_card_le M E χ hχ hND n B (hB n)
  have hCf : ∀ n, Finite (katoLamCoinv M E χ hχ n) := fun n => (hC n).1
  let ι0 : katoGPLocLimTarget M E χ hχ 2 → ∀ n, katoLamCoinv M E χ hχ n :=
    fun y n => QuotientAddGroup.mk (y.1 n)
  have hι0 : ∀ a b : katoGPLocLimTarget M E χ hχ 2,
      a - b ∈ LinearMap.range (katoLocLimT M E χ hχ) → ι0 a = ι0 b := by
    rintro a b ⟨x, hx⟩
    funext n
    refine QuotientAddGroup.eq_iff_sub_mem.mpr ⟨x.1 n, ?_⟩
    have := congrArg (fun z : katoGPLocLimTarget M E χ hχ 2 => z.1 n) hx
    exact this
  let ι : katoGPLocLimTarget M E χ hχ 2 ⧸ LinearMap.range (katoLocLimT M E χ hχ) →
      ∀ n, katoLamCoinv M E χ hχ n :=
    Quotient.lift (s := Submodule.quotientRel _) ι0
      (fun a b hab => hι0 a b ((Submodule.quotientRel_def _).mp hab))
  have hι : Function.Injective ι := by
    intro q q' h
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ q'
    rw [Submodule.Quotient.eq]
    obtain ⟨x, hx⟩ := katoLocLim_preimage M E χ hχ hND (a - b) (fun n =>
      QuotientAddGroup.eq_iff_sub_mem.mp (congrFun (h : ι0 a = ι0 b) n))
    exact ⟨x, hx⟩
  have hcomp : ∀ q n, katoLamCoinvTrans M E χ hχ n (ι q (n + 1)) = ι q n := by
    intro q n
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change QuotientAddGroup.mk (katoLamTrans M E χ hχ n (a.1 (n + 1))) = QuotientAddGroup.mk (a.1 n)
    rw [(mem_katoLocLim_iff M E χ hχ a.1).1 a.2 n]
  exact finite_card_le_of_compat (fun n => katoLamCoinvTrans M E χ hχ n) B (fun n => (hC n).2)
    ι hι hcomp

end Level

section Poly

/-- An odd natural number is a unit of `ℤ_[2]` (PROVED: its residue modulo 2 is 1). -/
theorem isUnit_natCast_padicInt_two_of_odd {n : ℕ} (hn : Odd n) : IsUnit ((n : ℕ) : ℤ_[2]) := by
  by_contra hu
  have hlt : ‖((n : ℕ) : ℤ_[2])‖ < 1 := by
    rcases lt_or_eq_of_le (PadicInt.norm_le_one ((n : ℕ) : ℤ_[2])) with h | h
    · exact h
    · exact absurd (PadicInt.isUnit_iff.mpr h) hu
  obtain ⟨y, hy⟩ := (PadicInt.norm_lt_one_iff_dvd _).mp hlt
  have h2 := congrArg (PadicInt.toZMod (p := 2)) hy
  rw [map_natCast, map_mul, map_natCast, ZMod.natCast_self, zero_mul] at h2
  rw [ZMod.natCast_eq_zero_iff_even] at h2
  exact (Nat.not_even_iff_odd.mpr hn) h2

/-- `iwasawaAlgEquiv` on a polynomial is the polynomial in `cycGamma − 1` (PROVED). -/
theorem iwasawaAlgEquiv_coe_polynomial (R : Polynomial ℤ_[2]) :
    ZInQ.Manuscript.RC.K16Shapiro.iwasawaAlgEquiv (R : PowerSeries ℤ_[2]) =
      Polynomial.aeval (cycGamma - 1) R := by
  have hX : ZInQ.Manuscript.RC.K16Shapiro.iwasawaAlgEquiv PowerSeries.X = cycGamma - 1 := by
    rw [← ZInQ.Manuscript.RC.K16Shapiro.iwasawaAlgEquiv_one_add_X, map_add, map_one,
      add_sub_cancel_left]
  rw [← hX]
  let f : Polynomial ℤ_[2] →ₐ[ℤ_[2]] cycIwasawaRing :=
    (ZInQ.Manuscript.RC.K16Shapiro.iwasawaAlgEquiv : PowerSeries ℤ_[2] →ₐ[ℤ_[2]] cycIwasawaRing).comp
      (Polynomial.coeToPowerSeries.algHom ℤ_[2])
  have := Polynomial.aeval_algHom_apply f Polynomial.X R
  rw [Polynomial.aeval_X_left_apply] at this
  have hfX : f Polynomial.X = ZInQ.Manuscript.RC.K16Shapiro.iwasawaAlgEquiv PowerSeries.X := by
    simp [f]
  rw [hfX] at this
  exact this.symm

variable {L : Type} [AddCommGroup L] [Module cycIwasawaRing L]

/-- **(5), generic: a module generated over `ℤ_[2]` by two elements, on which `T = γ − 1` has finite
cokernel, is killed by `2^N R(T)` for a monic `R` of degree `≤ 2` with `R(0) ≠ 0`** (PROVED:
Cayley–Hamilton over `ℤ_[2]`, then the powers of `X` are removed using the finite cokernel). -/
theorem exists_charpoly_of_twoGen
    (hgen : ∃ v w : L, ∀ y : L, ∃ a b : ℤ_[2],
      y = algebraMap ℤ_[2] cycIwasawaRing a • v + algebraMap ℤ_[2] cycIwasawaRing b • w)
    (hcoker : Finite (L ⧸ LinearMap.range ((cycGamma - 1) • LinearMap.id : L →ₗ[cycIwasawaRing] L))) :
    ∃ (R : Polynomial ℤ_[2]) (N : ℕ), R.Monic ∧ R.natDegree ≤ 2 ∧ R.coeff 0 ≠ 0 ∧
      ∀ m : L, (ZInQ.Manuscript.RC.K16Shapiro.iwasawaAlgEquiv
        ((2 : PowerSeries ℤ_[2]) ^ N * (R : PowerSeries ℤ_[2]))) • m = 0 := by
  classical
  obtain ⟨v, w, hvw⟩ := hgen
  let _iM : Module ℤ_[2] L := Module.compHom L (algebraMap ℤ_[2] cycIwasawaRing)
  have _iST : IsScalarTower ℤ_[2] cycIwasawaRing L := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have _iSC : SMulCommClass cycIwasawaRing ℤ_[2] L := ⟨fun c a m => by
    change c • (algebraMap ℤ_[2] cycIwasawaRing a • m) = algebraMap ℤ_[2] cycIwasawaRing a • (c • m)
    rw [smul_smul, smul_smul, mul_comm]⟩
  let ℓ : cycIwasawaRing →ₐ[ℤ_[2]] Module.End ℤ_[2] L := Algebra.lsmul ℤ_[2] ℤ_[2] L
  let T : Module.End ℤ_[2] L := ℓ (cycGamma - 1)
  have hspan : (⊤ : Submodule ℤ_[2] L) = Submodule.span ℤ_[2] ({v, w} : Set L) := by
    refine (top_unique ?_).symm
    intro y _
    obtain ⟨a, b, rfl⟩ := hvw y
    exact Submodule.add_mem _ (Submodule.smul_mem _ a (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ b (Submodule.subset_span (by simp)))
  have _iF : Module.Finite ℤ_[2] L := ⟨⟨{v, w}, by rw [hspan]; simp⟩⟩
  obtain ⟨p, hmon, hdeg, -, hp⟩ :=
    LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero ℤ_[2] T ⊤
      (by simp)
  have hdeg2 : p.natDegree ≤ 2 := by
    rw [hdeg, hspan]
    refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)).trans ?_
    exact (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])
  have hp0 : p ≠ 0 := hmon.ne_zero
  obtain ⟨R, hpR, hR⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp0 0
  simp only [map_zero, sub_zero] at hpR hR
  set j := Polynomial.rootMultiplicity 0 p
  have hRmon : R.Monic := (Polynomial.monic_X_pow j).of_mul_monic_left (hpR ▸ hmon)
  have hRdeg : R.natDegree ≤ 2 :=
    (Polynomial.natDegree_le_of_dvd ⟨Polynomial.X ^ j, by rw [hpR, mul_comm]⟩ hp0).trans hdeg2
  have hR0 : R.coeff 0 ≠ 0 := fun h => hR (Polynomial.X_dvd_iff.mpr h)
  -- `R(T)` kills `T^j L`
  have hRT : ∀ m : L, Polynomial.aeval T R ((T ^ j) m) = 0 := by
    intro m
    have h1 : Polynomial.aeval T (R * Polynomial.X ^ j) = 0 := by rw [mul_comm, ← hpR]; exact hp
    rw [map_mul, map_pow, Polynomial.aeval_X] at h1
    exact congrArg (fun F : Module.End ℤ_[2] L => F m) h1
  -- the cokernel is killed by its order `c`
  set c := Nat.card (L ⧸ LinearMap.range ((cycGamma - 1) • LinearMap.id : L →ₗ[cycIwasawaRing] L))
  have hc0 : c ≠ 0 := Nat.card_pos.ne'
  have hcT : ∀ y : L, ∃ z : L, T z = c • y := by
    intro y
    have h0 : (c • Submodule.Quotient.mk y :
        L ⧸ LinearMap.range ((cycGamma - 1) • LinearMap.id : L →ₗ[cycIwasawaRing] L)) = 0 :=
      card_nsmul_eq_zero'
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h0
    obtain ⟨z, hz⟩ := h0
    exact ⟨z, hz⟩
  have hcTj : ∀ (i : ℕ) (y : L), ∃ z : L, (T ^ i) z = c ^ i • y := by
    intro i
    induction i with
    | zero => exact fun y => ⟨y, by simp⟩
    | succ i ih =>
      intro y
      obtain ⟨z, hz⟩ := ih y
      obtain ⟨z', hz'⟩ := hcT z
      refine ⟨z', ?_⟩
      rw [pow_succ, Module.End.mul_apply, hz', map_nsmul, hz, smul_smul, ← pow_succ']
  -- `c^j` kills `R(T) L`
  have hkill : ∀ m : L, c ^ j • Polynomial.aeval T R m = 0 := by
    intro m
    obtain ⟨z, hz⟩ := hcTj j m
    rw [← map_nsmul, ← hz]
    exact hRT z
  -- remove the odd part of `c`
  obtain ⟨a, u, hu, hcau⟩ := Nat.exists_eq_two_pow_mul_odd hc0
  have huj : IsUnit (((u ^ j : ℕ)) : ℤ_[2]) := isUnit_natCast_padicInt_two_of_odd (hu.pow)
  refine ⟨R, a * j, hRmon, hRdeg, hR0, fun m => ?_⟩
  have h2 : (2 ^ (a * j) : ℕ) • Polynomial.aeval T R m = 0 := by
    have h3 := hkill m
    rw [hcau, mul_pow, ← pow_mul, mul_comm, mul_nsmul, ← Nat.cast_smul_eq_nsmul ℤ_[2] (u ^ j)] at h3
    rw [smul_comm] at h3
    exact (huj.smul_eq_zero).mp h3
  have h4 : Polynomial.aeval T R m = Polynomial.aeval (cycGamma - 1) R • m := by
    change Polynomial.aeval (ℓ (cycGamma - 1)) R m = _
    rw [Polynomial.aeval_algHom_apply]
    rfl
  rw [map_mul, map_pow, iwasawaAlgEquiv_coe_polynomial, mul_smul, ← h4]
  have h5 : ZInQ.Manuscript.RC.K16Shapiro.iwasawaAlgEquiv (2 : PowerSeries ℤ_[2]) =
      ((2 : ℕ) : cycIwasawaRing) := by
    rw [show (2 : PowerSeries ℤ_[2]) = ((2 : ℕ) : PowerSeries ℤ_[2]) by norm_num, map_natCast]
  rw [h5, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  exact h2

/-- `iwasawaAlgEquiv` followed by `cycToLamHalf` is `lamOf` (PROVED: `cycToLamHalf` is
`lamToLamHalf ∘ iwasawaEquiv.symm`). -/
theorem cycToLamHalf_iwasawaAlgEquiv (F : PowerSeries ℤ_[2]) :
    cycToLamHalf (ZInQ.Manuscript.RC.K16Shapiro.iwasawaAlgEquiv F) =
      ZInQ.Manuscript.RC.Even.Assembled.lamOf F := by
  change lamToLamHalf (ZInQ.Manuscript.RC.K16Shapiro.iwasawaEquiv.symm
    (ZInQ.Manuscript.RC.K16Shapiro.iwasawaEquiv F)) = _
  rw [RingEquiv.symm_apply_apply]
  rfl

/-- **Length of a localised tensor of a two-generated module killed by `r`**, generic (PROVED: the
tensor is a quotient of `(A / s)²` when `r ↦ u s` with `u` a unit). -/
theorem length_tensor_le_of_killed {A : Type} [CommRing A] [Algebra cycIwasawaRing A] (v w : L)
    (hvw : ∀ y : L, ∃ α β : cycIwasawaRing, y = α • v + β • w) (s u : A) (hu : IsUnit u)
    (r : cycIwasawaRing) (hr : algebraMap cycIwasawaRing A r = u * s) (hkill : ∀ m : L, r • m = 0) :
    Module.length A (TensorProduct cycIwasawaRing A L) ≤
      Module.length A (A ⧸ Ideal.span {s}) + Module.length A (A ⧸ Ideal.span {s}) := by
  have hkillA : ∀ m : L, s • ((1 : A) ⊗ₜ[cycIwasawaRing] m) = 0 := by
    intro m
    have h1 : (algebraMap cycIwasawaRing A r) • ((1 : A) ⊗ₜ[cycIwasawaRing] m) = 0 := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, Algebra.algebraMap_eq_smul_one,
        TensorProduct.smul_tmul, hkill m, TensorProduct.tmul_zero]
    rw [hr, mul_smul] at h1
    exact (hu.smul_eq_zero).mp h1
  let fv : A →ₗ[A] TensorProduct cycIwasawaRing A L := LinearMap.toSpanSingleton A _ ((1 : A) ⊗ₜ v)
  let fw : A →ₗ[A] TensorProduct cycIwasawaRing A L := LinearMap.toSpanSingleton A _ ((1 : A) ⊗ₜ w)
  have hfv : Ideal.span {s} ≤ LinearMap.ker fv := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hkillA v
  have hfw : Ideal.span {s} ≤ LinearMap.ker fw := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hkillA w
  let g : (A ⧸ Ideal.span {s}) × (A ⧸ Ideal.span {s}) →ₗ[A] TensorProduct cycIwasawaRing A L :=
    ((Ideal.span {s}).liftQ fv hfv).coprod ((Ideal.span {s}).liftQ fw hfw)
  have hg : Function.Surjective g := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a m =>
      obtain ⟨α, β, rfl⟩ := hvw m
      refine ⟨(Submodule.Quotient.mk (algebraMap cycIwasawaRing A α * a),
        Submodule.Quotient.mk (algebraMap cycIwasawaRing A β * a)), ?_⟩
      simp only [g, LinearMap.coprod_apply, Submodule.liftQ_apply, fv, fw,
        LinearMap.toSpanSingleton_apply, TensorProduct.tmul_add, TensorProduct.smul_tmul', smul_eq_mul,
        mul_one]
      rw [← Algebra.smul_def, ← Algebra.smul_def, TensorProduct.smul_tmul, TensorProduct.smul_tmul]
    | add z z' hz hz' =>
      obtain ⟨q, rfl⟩ := hz
      obtain ⟨q', rfl⟩ := hz'
      exact ⟨q + q', map_add g q q'⟩
  calc Module.length A (TensorProduct cycIwasawaRing A L)
      ≤ Module.length A ((A ⧸ Ideal.span {s}) × (A ⧸ Ideal.span {s})) :=
        Module.length_le_of_surjective g hg
    _ = _ := Module.length_prod A _ _

/-- **(6), generic: the length bound at a prime of `lamHalf`** (PROVED: `length_tensor_le_of_killed`
with `s = lamOf R`, `u = 2^N` a unit, then additivity of length under `s ↦ s²`). -/
theorem length_le_of_twoGen_killed (𝔭 : Ideal lamHalf) [𝔭.IsPrime]
    (hgen : ∃ v w : L, ∀ y : L, ∃ a b : ℤ_[2],
      y = algebraMap ℤ_[2] cycIwasawaRing a • v + algebraMap ℤ_[2] cycIwasawaRing b • w)
    (R : Polynomial ℤ_[2]) (hR : R ≠ 0) (N : ℕ)
    (hkill : ∀ m : L, (ZInQ.Manuscript.RC.K16Shapiro.iwasawaAlgEquiv
      ((2 : PowerSeries ℤ_[2]) ^ N * (R : PowerSeries ℤ_[2]))) • m = 0) :
    letI _iA : Algebra cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrimeAlgebra 𝔭
    Module.length (Localization.AtPrime 𝔭) (TensorProduct cycIwasawaRing (Localization.AtPrime 𝔭) L) ≤
      Module.length (Localization.AtPrime 𝔭) (Localization.AtPrime 𝔭 ⧸ Ideal.span
        {algebraMap lamHalf (Localization.AtPrime 𝔭)
          (ZInQ.Manuscript.RC.Even.Assembled.lamOf ((R : PowerSeries ℤ_[2]) ^ 2))}) := by
  let _iA : Algebra cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrimeAlgebra 𝔭
  obtain ⟨v, w, hvw⟩ := hgen
  have hRne : (R : PowerSeries ℤ_[2]) ≠ 0 := by
    rw [Ne, Polynomial.coe_eq_zero_iff]
    exact hR
  have hs : algebraMap lamHalf (Localization.AtPrime 𝔭)
      (ZInQ.Manuscript.RC.Even.Assembled.lamOf (R : PowerSeries ℤ_[2])) ≠ 0 :=
    ZInQ.Manuscript.RC.Even.ConeLam.algebraMap_atPrime_ne_zero 𝔭
      (ZInQ.Manuscript.RC.Even.ConeLam.lamOf_ne_zero hRne)
  have hsq : algebraMap lamHalf (Localization.AtPrime 𝔭)
      (ZInQ.Manuscript.RC.Even.Assembled.lamOf ((R : PowerSeries ℤ_[2]) ^ 2)) =
      algebraMap lamHalf (Localization.AtPrime 𝔭)
        (ZInQ.Manuscript.RC.Even.Assembled.lamOf (R : PowerSeries ℤ_[2])) *
      algebraMap lamHalf (Localization.AtPrime 𝔭)
        (ZInQ.Manuscript.RC.Even.Assembled.lamOf (R : PowerSeries ℤ_[2])) := by
    rw [pow_two, ZInQ.Manuscript.RC.Even.ConeLam.lamOf_mul, map_mul]
  have h2 : ZInQ.Manuscript.RC.Even.Assembled.lamOf ((2 : PowerSeries ℤ_[2]) ^ N) =
      (2 : lamHalf) ^ N := by
    apply Subtype.ext
    change ZInQ.Manuscript.RC.Even.Outer.coeLam ((2 : PowerSeries ℤ_[2]) ^ N) =
      ((2 : lamHalf) ^ N : lamHalf)
    rw [map_pow, map_ofNat]
    rfl
  have himg : algebraMap cycIwasawaRing (Localization.AtPrime 𝔭)
      (ZInQ.Manuscript.RC.K16Shapiro.iwasawaAlgEquiv
        ((2 : PowerSeries ℤ_[2]) ^ N * (R : PowerSeries ℤ_[2]))) =
      algebraMap lamHalf (Localization.AtPrime 𝔭) ((2 : lamHalf) ^ N) *
        algebraMap lamHalf (Localization.AtPrime 𝔭)
          (ZInQ.Manuscript.RC.Even.Assembled.lamOf (R : PowerSeries ℤ_[2])) := by
    change algebraMap lamHalf (Localization.AtPrime 𝔭)
      (cycToLamHalf (ZInQ.Manuscript.RC.K16Shapiro.iwasawaAlgEquiv _)) = _
    rw [cycToLamHalf_iwasawaAlgEquiv, ZInQ.Manuscript.RC.Even.ConeLam.lamOf_mul, map_mul, h2]
  have hunit : IsUnit (algebraMap lamHalf (Localization.AtPrime 𝔭) ((2 : lamHalf) ^ N)) :=
    ((ZInQ.Manuscript.RC.Even.isUnit_two_lamHalf).pow N).map _
  have := length_tensor_le_of_killed v w
    (fun y => by
      obtain ⟨a, b, h⟩ := hvw y
      exact ⟨_, _, h⟩) _ _ hunit _ himg hkill
  rw [hsq, ZInQ.Manuscript.RC.Even.ConeLam.length_quot_span_mul 𝔭 _ _ hs]
  exact this

end Poly

section Deliverables

attribute [local instance] katoGLTop katoGLDiscrete

variable (M : ℕ) [NeZero M] (E : WeierstrassCurve ℚ) [E.IsElliptic] (χ : Gal(Qb/ℚ) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set (Gal(Qb/ℚ))))

/-- **(5) A characteristic polynomial for the local limit** (PROVED from `NSWDualQ2` and a uniform
bound on `#Hom_{G₂}(A_k, μ)`): there are a monic `R ∈ ℤ_[2][X]` of degree `≤ 2` with `R(0) ≠ 0`
and `N` such that `2^N R(T)`, `T = γ − 1`, kills `Lᴹ`. -/
theorem katoLocLim_poly (hND : NSWDualQ2)
    (hB : ∃ B, ∀ k, Nat.card (katoAk E χ hχ k ⟶ muDisc) ≤ B) :
    ∃ (R : Polynomial ℤ_[2]) (N : ℕ), R.Monic ∧ R.natDegree ≤ 2 ∧ R.coeff 0 ≠ 0 ∧
      ∀ m : katoGPLocLimTarget M E χ hχ 2, (ZInQ.Manuscript.RC.K16Shapiro.iwasawaAlgEquiv
        ((2 : PowerSeries ℤ_[2]) ^ N * (R : PowerSeries ℤ_[2]))) • m = 0 := by
  obtain ⟨B, hB⟩ := hB
  exact exists_charpoly_of_twoGen (katoLocLim_twoGen M E χ hχ hND)
    (katoLocLim_coinv_finite M E χ hχ hND B hB).1

/-- **(6) The length bound at every prime of `lamHalf`** (PROVED from `NSWDualQ2` and a uniform
bound on `#Hom_{G₂}(A_k, μ)`): with `R`, `N` as in (5), for every prime `𝔭` the localised local
limit (the `katoELH2loc` tensor) has length at most that of `Λ_𝔭 / (lamOf R²)`. -/
theorem katoLocLim_length_le (hND : NSWDualQ2)
    (hB : ∃ B, ∀ k, Nat.card (katoAk E χ hχ k ⟶ muDisc) ≤ B) :
    ∃ (R : Polynomial ℤ_[2]) (N : ℕ), R.Monic ∧ R.natDegree ≤ 2 ∧ R.coeff 0 ≠ 0 ∧
      (∀ m : katoGPLocLimTarget M E χ hχ 2, (ZInQ.Manuscript.RC.K16Shapiro.iwasawaAlgEquiv
        ((2 : PowerSeries ℤ_[2]) ^ N * (R : PowerSeries ℤ_[2]))) • m = 0) ∧
      ∀ (𝔭 : Ideal lamHalf) [𝔭.IsPrime],
        letI _iA : Algebra cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrimeAlgebra 𝔭
        Module.length (Localization.AtPrime 𝔭)
            (TensorProduct cycIwasawaRing (Localization.AtPrime 𝔭) (katoGPLocLimTarget M E χ hχ 2)) ≤
          Module.length (Localization.AtPrime 𝔭) (Localization.AtPrime 𝔭 ⧸ Ideal.span
            {algebraMap lamHalf (Localization.AtPrime 𝔭)
              (ZInQ.Manuscript.RC.Even.Assembled.lamOf ((R : PowerSeries ℤ_[2]) ^ 2))}) := by
  obtain ⟨R, N, hmon, hdeg, h0, hkill⟩ := katoLocLim_poly M E χ hχ hND hB
  exact ⟨R, N, hmon, hdeg, h0, hkill, fun 𝔭 _ =>
    length_le_of_twoGen_killed 𝔭 (katoLocLim_twoGen M E χ hχ hND) R hmon.ne_zero N hkill⟩

end Deliverables

end ZInQ.Manuscript.RC.Even.LocDual
