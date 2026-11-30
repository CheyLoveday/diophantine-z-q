import ZInQKernel.Contrib.OneProof.EtaleGaloisFiniteEffacement
import ZInQKernel.Contrib.OneProof.EtaleGaloisLocallyConstant

/-! # The canonical map in degree two

Setting: `U = Spec ℤ[1/(2M)]` (`katoTowU M`), `G_S = GS (k16S M)`, `F_N = k16SModuleSheaf M N`,
and the canonical map `c_q = etaleGaloisCq M hE N q : H^q(G_S, N) → H^q(U, F_N)`.

## Injectivity in degree two (`etaleGaloisCq_two_injective_of`)

Let `N` be finite of `2`-power order, and assume `c₁` is bijective on every finite module of
`2`-power order. Given `x ∈ H²(G_S, N)` with `c₂(x) = 0`, take the finite coinduced module
`I = I_U(N)` of `exists_finite_ext_comp_eq_zero`: `N ↪ I` with `x ↦ 0 ∈ H²(G_S, I)`, and `I` is
finite of `2`-power order. With `0 → N → I → Q → 0`, `x = y ∘ δ` for some `y ∈ H¹(G_S, Q)`; since
`N ↦ F_N` is exact, `c₂(y ∘ δ) = c₁(y) ∘ δ_F`, so `c₁(y)` comes from some `w ∈ H¹(U, F_I)`. By the
surjectivity of `c₁` on `I`, `w = c₁(v)`; by naturality and the injectivity of `c₁` on `Q`
(`etaleGaloisCq_one_injective`, every module), `y = v ∘ (I → Q)`, and `x = v ∘ (I → Q) ∘ δ = 0`.
`Q` needs no finiteness.

## Bijectivity by counting (`etaleGaloisCqBij_two_of`, `etaleGaloisCqBij_two`)

With the finiteness statement of Milne, ADT (2nd ed.), II, Theorem 2.13(a), p. 174
(`ADTII213aGlobal`) at `q = 2` and the printed instance of Milne, ADT II, Proposition 2.9, p. 170,
in degree `2` (`MilneADTII29Printed … 2`), `H²(U, F_N)` is finite of the cardinality of
`H²(G_S, N)`, so the injective `c₂` is bijective.

Scope of the applications of Proposition 2.9: the degree-`1` instance (`hP1`) is used only at the
finite coinduced modules `I = I_U(N)` (functions on `G_S / U` with values in `N`, finite of
`2`-power order), through `etaleGaloisCqBij_one`; these are not levels of a tower, so the
tower-only degree-`1` binder of `etaleGaloisCqBij_one_tower` does not suffice. The degree-`2`
instance (`hP2`) is used only at `N` itself. In both, `F = F_N` with `N` finite of `2`-power
order, `hF` the proved local constancy `galoisSheafLocallyConstant`, `e` the proved generic stalk
identification `k16GenericStalk_nonempty`, `ℓ = 2` invertible on `U` (`k16_two_isUnit`).

## The limit form in every degree (`etaleGaloisCqLimDeg`)

The degree-`q` analogue of `etaleGaloisCqLim`. -/

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry

noncomputable section

namespace ZInQ.Contrib.EtaleGaloisComparison

open ZInQ.Contrib.GaloisPT ZInQ.Contrib.MilneII29Printed ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.K16Finiteness

variable (M : ℕ) [NeZero M]

omit [NeZero M] in
/-- A finite module whose order is a power of the order of a module of `2`-power order has
`2`-power order. -/
theorem isFiniteTwoPower_of_card_eq_pow {N I : DiscreteModCat (GS (k16S M))}
    (hN : IsFiniteTwoPower N) (hI : Finite I.obj.V) (m : ℕ)
    (hm : Nat.card I.obj.V = Nat.card N.obj.V ^ m) : IsFiniteTwoPower I := by
  obtain ⟨_, k, hk⟩ := hN
  exact ⟨hI, k * m, by rw [hm, hk, pow_mul]⟩

omit [NeZero M] in
/-- The effacement of `exists_finite_ext_comp_eq_zero` for `G_S`, in `DiscreteModCat`. -/
theorem k16_exists_finite_ext_comp_eq_zero (N : DiscreteModCat (GS (k16S M))) [Finite N.obj.V]
    (x : Ext (trivialZS (GS (k16S M))) N 2) :
    ∃ (I : DiscreteModCat (GS (k16S M))) (f : N ⟶ I), Mono f ∧ Finite I.obj.V ∧
      (∃ m : ℕ, Nat.card I.obj.V = Nat.card N.obj.V ^ m) ∧
      x.comp (Ext.mk₀ f) (add_zero 2) = 0 := by
  have : HasExt.{1} (ZInQ.Contrib.HochschildSerre.DiscMod (GS (k16S M))) :=
    DiscreteModCat.instHasExt (GS (k16S M))
  exact exists_finite_ext_comp_eq_zero N x

/-- **Injectivity in degree two.** If the canonical map is bijective in degree one on every
finite module of `2`-power order, it is injective in degree two on every finite module of
`2`-power order. -/
theorem etaleGaloisCq_two_injective_of (hE : EtaleGaloisExactE M)
    (hB1 : ∀ I : DiscreteModCat (GS (k16S M)), EtaleGaloisCqBij M hE I 1)
    (N : DiscreteModCat (GS (k16S M))) (hN : IsFiniteTwoPower N) :
    Function.Injective (etaleGaloisCq M hE N 2) := by
  have : PreservesFiniteColimits (k16SModuleSheaf M) := hE
  have : PreservesFiniteLimits (k16SModuleSheaf M) :=
    sModuleSheaf_preservesFiniteLimits (katoGTEtaQ M) katoGTOmega (resKS (k16S M))
      (continuous_resKS (k16S M))
  have : (k16SModuleSheaf M).Additive :=
    sModuleSheaf_additive (katoGTEtaQ M) katoGTOmega (resKS (k16S M)) (continuous_resKS (k16S M))
  have : Finite N.obj.V := hN.1
  rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro x hx
  rw [AddMonoidHom.mem_ker] at hx
  rw [AddSubgroup.mem_bot]
  obtain ⟨I, f, hf, hIfin, ⟨m, hm⟩, hxI⟩ := k16_exists_finite_ext_comp_eq_zero M N x
  have hI : IsFiniteTwoPower I := isFiniteTwoPower_of_card_eq_pow M hN hIfin m hm
  let S := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
  have hS : S.ShortExact := { exact := S.exact_of_g_is_cokernel (cokernelIsCokernel f) }
  have hFS : (S.map (k16SModuleSheaf M)).ShortExact := hS.map_of_exact (k16SModuleSheaf M)
  obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS x hxI (show 1 + 1 = 2 from rfl)
  have key : etaleGaloisCq M hE N 2 (y.comp hS.extClass (show 1 + 1 = 2 from rfl)) =
      (etaleGaloisCq M hE S.X₃ 1 y).comp hFS.extClass (show 1 + 1 = 2 from rfl) := by
    show (Ext.mk₀ (cqUnit (katoGTEtaQ M) katoGTOmega (resKS (k16S M))
        (continuous_resKS (k16S M)))).comp
        ((y.comp hS.extClass (show 1 + 1 = 2 from rfl)).mapExactFunctor (k16SModuleSheaf M))
          (zero_add 2) =
      ((Ext.mk₀ (cqUnit (katoGTEtaQ M) katoGTOmega (resKS (k16S M))
        (continuous_resKS (k16S M)))).comp
        (y.mapExactFunctor (k16SModuleSheaf M)) (zero_add 1)).comp hFS.extClass
          (show 1 + 1 = 2 from rfl)
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass,
      Ext.comp_assoc _ _ _ (zero_add 1) (show 1 + 1 = 2 from rfl) (by simp)]
  rw [key] at hx
  obtain ⟨y₂, hy₂⟩ := Ext.covariant_sequence_exact₃ _ hFS _ (show 1 + 1 = 2 from rfl) hx
  obtain ⟨z₂, rfl⟩ := (hB1 S.X₂ hI).2 y₂
  have hz : etaleGaloisCq M hE S.X₃ 1 (z₂.comp (Ext.mk₀ S.g) (add_zero 1)) =
      etaleGaloisCq M hE S.X₃ 1 y := by
    rw [etaleGaloisCq_natural]
    exact hy₂
  rw [← etaleGaloisCq_one_injective M hE S.X₃ hz,
    Ext.comp_assoc _ _ _ (add_zero 1) (zero_add 1) (by simp), hS.comp_extClass, Ext.comp_zero]

/-- **Bijectivity in degree two by counting**, from bijectivity in degree one on the finite
modules of `2`-power order, local constancy `hF` of `F_N`, the generic stalk identification `e`,
the finiteness statement ADT II 2.13(a) and the printed instance of ADT II 2.9 in degree `2`. -/
theorem etaleGaloisCqBij_two_of (hE : EtaleGaloisExactE M) (hFin : ADTII213aGlobal)
    (hB1 : ∀ I : DiscreteModCat (GS (k16S M)), EtaleGaloisCqBij M hE I 1)
    (N : DiscreteModCat (GS (k16S M)))
    (hF : IsFiniteTwoPower N → IsFiniteLocallyConstantTwoPower ((k16SModuleSheaf M).obj N))
    (e : Nonempty ((genericStalk (katoGTEtaQ M) katoGTOmega).obj ((k16SModuleSheaf M).obj N) ≅
      (k16Infl M).obj N))
    (hP : ∀ hN : IsFiniteTwoPower N,
      MilneADTII29Printed M ((k16SModuleSheaf M).obj N) (hF hN) N e 2) :
    EtaleGaloisCqBij M hE N 2 := by
  intro hN
  have hfin : Finite (Sheaf.H ((k16SModuleSheaf M).obj N) 2) :=
    hFin ℚ M (NeZero.ne M) ((k16SModuleSheaf M).obj N) (hF hN) 2
  obtain ⟨φ⟩ := milneII29_integral M ((k16SModuleSheaf M).obj N) (hF hN) N hN e 2 (hP hN)
  have hfin' : Finite (Ext (trivialZS (GS (k16S M))) N 2) := Finite.of_equiv _ φ.toEquiv
  exact Function.Injective.bijective_of_nat_card_le
    (etaleGaloisCq_two_injective_of M hE hB1 N hN) (Nat.card_congr φ.toEquiv).le

/-- **The canonical map is bijective in degree two**, for every finite discrete `G_S`-module `N`
of `2`-power order, from the finiteness statement ADT II 2.13(a) and the printed instances of
ADT II 2.9 in degrees `1` (used at the finite coinduced modules) and `2` (used at `N`), each
applied to `F_N` with the proved local constancy and generic stalk. -/
theorem etaleGaloisCqBij_two (hFin : ADTII213aGlobal)
    (hP1 : ∀ (N : DiscreteModCat (GS (k16S M))) (hN : IsFiniteTwoPower N),
      MilneADTII29Printed M ((k16SModuleSheaf M).obj N) (galoisSheafLocallyConstant M N hN) N
        (k16GenericStalk_nonempty M N) 1)
    (hP2 : ∀ (N : DiscreteModCat (GS (k16S M))) (hN : IsFiniteTwoPower N),
      MilneADTII29Printed M ((k16SModuleSheaf M).obj N) (galoisSheafLocallyConstant M N hN) N
        (k16GenericStalk_nonempty M N) 2)
    (N : DiscreteModCat (GS (k16S M))) : EtaleGaloisCqBij M (etaleGaloisExactE M) N 2 :=
  etaleGaloisCqBij_two_of M (etaleGaloisExactE M) hFin (etaleGaloisCqBij_one M hFin hP1) N
    (galoisSheafLocallyConstant M N) (k16GenericStalk_nonempty M N) (hP2 N)

/-- **The tower form**: at every level of a sequence of discrete `G_S`-modules, the canonical
map is bijective in degree two on the levels of `2`-power order. -/
theorem etaleGaloisCqBij_two_tower (hFin : ADTII213aGlobal)
    (hP1 : ∀ (N : DiscreteModCat (GS (k16S M))) (hN : IsFiniteTwoPower N),
      MilneADTII29Printed M ((k16SModuleSheaf M).obj N) (galoisSheafLocallyConstant M N hN) N
        (k16GenericStalk_nonempty M N) 1)
    (hP2 : ∀ (N : DiscreteModCat (GS (k16S M))) (hN : IsFiniteTwoPower N),
      MilneADTII29Printed M ((k16SModuleSheaf M).obj N) (galoisSheafLocallyConstant M N hN) N
        (k16GenericStalk_nonempty M N) 2)
    (N : ℕ → DiscreteModCat (GS (k16S M))) :
    ∀ n, EtaleGaloisCqBij M (etaleGaloisExactE M) (N n) 2 := fun n =>
  etaleGaloisCqBij_two M hFin hP1 hP2 (N n)

variable (hE : EtaleGaloisExactE M)

/-- **The limit form in degree `q`.** Given (E) and (B) in degree `q` at every level of a tower
of finite `2`-power-order modules: `lim_n H^q(G_S, N_n) ≃ lim_n H^q(U, F_{N_n})`, componentwise
the canonical map (`etaleGaloisCqLimDeg_apply`). -/
def etaleGaloisCqLimDeg (q : ℕ) {N : ℕ → DiscreteModCat (GS (k16S M))}
    (t : ∀ n, N (n + 1) ⟶ N n) (hN : ∀ n, IsFiniteTwoPower (N n))
    (hB : ∀ n, EtaleGaloisCqBij M hE (N n) q) :
    invLimSubgroup (G := fun n => Ext (trivialZS (GS (k16S M))) (N n) q) (extTransition M t q) ≃+
      invLimSubgroup (G := fun n => Sheaf.H ((k16SModuleSheaf M).obj (N n)) q)
        (sheafHTransition M t q) :=
  invLimEquiv _ _ (fun n => AddEquiv.ofBijective _ (hB n (hN n)))
    (fun n x => etaleGaloisCq_transition M hE t n x)

theorem etaleGaloisCqLimDeg_apply (q : ℕ) {N : ℕ → DiscreteModCat (GS (k16S M))}
    (t : ∀ n, N (n + 1) ⟶ N n) (hN : ∀ n, IsFiniteTwoPower (N n))
    (hB : ∀ n, EtaleGaloisCqBij M hE (N n) q)
    (y : invLimSubgroup (G := fun n => Ext (trivialZS (GS (k16S M))) (N n) q)
      (extTransition M t q))
    (n : ℕ) :
    (etaleGaloisCqLimDeg M hE q t hN hB y).1 n = etaleGaloisCq M hE (N n) q (y.1 n) :=
  rfl

end ZInQ.Contrib.EtaleGaloisComparison
