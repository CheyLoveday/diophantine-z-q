import ZInQKernel.Contrib.OneProof.GaloisKummerAnn
import ZInQKernel.Contrib.OneProof.GaloisKummerQuotients
import ZInQKernel.Contrib.OneProof.GaloisCentralConcrete

/-! # `X₁ ≅ L₂ / J₂` for the tower `E[2ⁿ]` over `G_{ℚ,S}`

Let `S` be a finite set of primes with `2 ∈ S`, `E/ℚ` elliptic, `A n = E[2ⁿ](K_S)`, and let
`v₂ = 2 ∈ S` (`placeTwo`). Write `H¹_v(n) = H¹(G_v, A n)`, `K_v(n) ⊆ H¹_v(n)` for the Kummer image
(`kummerImage`, at the real place `kummerImageR`), and `W n = ∏_v K_v(n) × K_ℝ(n) ⊆ P¹(A n)`
(`kummerW`).

* **The local module at `2`.** `sysLoc v` is the system `n ↦ H¹(G_v, A n)` (transitions induced by
  multiplication by `2`), `kq v : sysLoc v → QSys v` the levelwise quotient by the Kummer images.
  `K₂ = ker (lim kq)` is the submodule of compatible families of Kummer classes (`mem_K₂`) and
  **`L₂ = lim_n H¹(G_{v₂}, A n) / K₂`**, i.e. `H¹(ℚ₂, T) / H¹_f(ℚ₂, T)` for `T = T₂E`. Limits of
  surjections of finite systems are surjective (Mittag-Leffler), so
  **`L₂ ≃ lim_n H¹(G_{v₂}, A n) / K_{v₂}(n)`** (`L₂Equiv`).
* **`J₂`** is the image of `lim_n H¹(G_S, A n) → lim_n H¹(G_{v₂}, A n) → L₂` (restriction
  `resv`, then the quotient map).
* **Main theorem** (`x1Equiv_L₂J₂`): for the system `X n = P¹(A n) / (W n + Im β¹)` (`sysQW` with
  the Kummer data), `lim X ≅ L₂ / J₂`. The map is induced by `ι : H¹(G_{v₂}, A n) → X n`,
  `x ↦ class of (x at v₂, 0 elsewhere)`. On the limits:
  - every compatible family `p ∈ lim P¹(A n)` has its components at `v ≠ v₂` and at `ℝ` in the
    Kummer images at every level, since `lim_n H¹_v(n)/K_v(n) = 0` for odd `v`
    (`QSys_lim_eq_zero_of_kummer`, from `MilneADT_I_3_3_odd v` and `KummerSelfAnnihilating`) and
    `lim_n H¹_ℝ(n)/K_ℝ(n) = 0` (`QRSys_lim_eq_zero_of_kummer`, from `MilneADT_I_3_7_real`); hence
    `ι(p_{v₂}) = [p]` levelwise (`ι_evalTwo`);
  - `lim ι` is onto, since `lim P¹ → lim X` is onto (`ι_lim_surjective`);
  - `ker (lim ι) = K₂ + Im(lim res_{v₂})` (`ker_ι_lim`): `⊇` from the previous point applied to
    `p = β¹(h)`; `⊆` because `ι(z_n) = 0` means `(z_n, 0) = w + β¹(h_n)`, so the class of `z_n`
    modulo `K_{v₂}(n)` is that of `res_{v₂} h_n`, and such levelwise preimages lift to a compatible
    family `h` (`FinSys.Hom.exists_preimage`, finite levels).
  Then `lim X ≅ lim H¹_{v₂} / (K₂ + Im res) ≅ L₂ / J₂` (`Submodule.quotientQuotientEquivQuotientSup`).
* **Consequences** (`X1_equiv`, `centralLengthE_i`): with `ker ψ = ker (lim σ)` (`ker_θσ`) and
  `ker (lim σ) ≅ lim X` (`kerσLimEquiv`, degree-one Poitou–Tate and local duality),
  `X₁ = ker ψ ≅ L₂ / J₂`, and the `i` of `centralLengthE` for the Kummer conditions is
  `flen (L₂ / J₂)`.
-/

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.TopDegreeDescent ZInQ.Manuscript.RC.Even WeierstrassCurve

noncomputable section

namespace ZInQ.Contrib.GaloisPT

/-- Equality of places of `S` is decided on the underlying primes. -/
@[instance_reducible]
def placesSDecEq (S : Finset ℕ) : DecidableEq (placesS S) := fun a b =>
  decidable_of_iff (a.1 = b.1) Subtype.ext_iff.symm

attribute [local instance] placesSDecEq

/-- The place `2 ∈ S`. -/
def placeTwo (S : Finset ℕ) (h2 : 2 ∈ S) : placesS S := ⟨2, h2, Nat.prime_two⟩

lemma val_ne_two_of_ne {S : Finset ℕ} {h2 : 2 ∈ S} {v : placesS S} (hv : v ≠ placeTwo S h2) :
    v.1 ≠ 2 := fun h => hv (Subtype.ext h)

/-- The length `flen` is invariant under `ℤ_[2]`-linear isomorphisms. -/
lemma flen_congr {M N : Type} [AddCommGroup M] [Module ℤ_[2] M] [AddCommGroup N]
    [Module ℤ_[2] N] (e : M ≃ₗ[ℤ_[2]] N) : flen M = flen N := by
  unfold flen
  rw [e.length_eq]

/-! ## The generic layer: a single place inside `P¹`, and the quotient map -/

namespace GSTower

variable {D : GSData} (T : GSTower D) (h1 : D.FiniteCohGS) (h2 : D.FiniteCohLocal)
  (h3 : D.FiniteCohReal)

/-- The system `n ↦ H¹(G_v, A n)` at one finite place `v`. -/
def sysLocG (v : D.ι) : FinSys where
  X n := D.Hv v 1 (T.A n)
  t n := extMap (trivialZDisc (D.Gv v)) 1 ((pullbackDisc (D.φv v)).map (T.u n))
  k := T.k
  hk n := T.ext_kill (D.φv v) n 1
  fin n := h2 v _ (T.hA n) 1

/-- The system `n ↦ P¹(A n) = ∏_v H¹(G_v, A n) × H¹(G_ℝ, A n)`. -/
abbrev sysPG : FinSys := FinSys.prod (T.sysHv 1 h2) (T.sysHR 1 h3)

/-- The projection `P¹(A n) → H¹(G_v, A n)`. -/
def evalG (v : D.ι) : FinSys.Hom (T.sysPG h2 h3) (T.sysLocG h2 v) where
  f n := (Pi.evalAddMonoidHom (fun v => D.Hv v 1 (T.A n)) v).comp (AddMonoidHom.fst _ _)
  comm _ _ := rfl

/-- The projection `P¹(A n) → H¹(G_ℝ, A n)`. -/
def evalRG : FinSys.Hom (T.sysPG h2 h3) (T.sysHR 1 h3) where
  f _ := AddMonoidHom.snd _ _
  comm _ _ := rfl

/-- Restriction `H¹(G, A n) → H¹(G_v, A n)` as a morphism of systems. -/
def resG (v : D.ι) : FinSys.Hom (T.sysH 1 h1) (T.sysLocG h2 v) where
  f n := resExt (D.φv v) (T.A n) 1
  comm n x := (resExt_extMap (D.φv v) (T.u n) 1 x).symm

/-- Localization `β¹ : H¹(G, A n) → P¹(A n)` as a morphism of systems. -/
def locG : FinSys.Hom (T.sysH 1 h1) (T.sysPG h2 h3) where
  f n := D.loc 1 (T.A n)
  comm n x := (D.loc_extMap 1 (T.u n) x).symm

lemma resG_lim (v : D.ι) (h : (T.sysH 1 h1).L) :
    (T.resG h1 h2 v).lim h = (T.evalG h2 h3 v).lim ((T.locG h1 h2 h3).lim h) :=
  Subtype.ext (funext fun _ => rfl)

variable {T} (LC : T.LocalConds) (W : ∀ n, AddSubgroup (D.Ploc 1 (T.A n)))
  (hann : ∀ n, W n = annPair (D.plocPair (T.A n) (T.hA n).1) (LC.L n))

/-- The levelwise quotient `P¹(A n) → P¹(A n) / (W n + Im β¹)`. -/
def qXG : FinSys.Hom (T.sysPG h2 h3) (sysQW LC W hann h2 h3) where
  f n := QuotientAddGroup.mk' (G := D.Ploc 1 (T.A n)) (W n ⊔ (D.loc 1 (T.A n)).range)
  comm _ _ := rfl

lemma qXG_surjective (n : ℕ) : Function.Surjective ((qXG h2 h3 LC W hann).f n) :=
  QuotientAddGroup.mk'_surjective (W n ⊔ (D.loc 1 (T.A n)).range)

lemma qXG_eq_iff (n : ℕ) (a b : (T.sysPG h2 h3).X n) :
    (qXG h2 h3 LC W hann).f n a = (qXG h2 h3 LC W hann).f n b ↔
      -a + b ∈ W n ⊔ (D.loc 1 (T.A n)).range :=
  QuotientAddGroup.eq (s := W n ⊔ (D.loc 1 (T.A n)).range)

lemma qXG_eq_zero_iff (n : ℕ) (a : (T.sysPG h2 h3).X n) :
    (qXG h2 h3 LC W hann).f n a = 0 ↔ a ∈ W n ⊔ (D.loc 1 (T.A n)).range :=
  QuotientAddGroup.eq_zero_iff (N := W n ⊔ (D.loc 1 (T.A n)).range) a

variable [DecidableEq D.ι] (v₀ : D.ι)

/-- The inclusion of `H¹(G_{v₀}, A n)` into `P¹(A n)` at the place `v₀`. -/
def inclG (n : ℕ) : (T.sysLocG h2 v₀).X n →+ (T.sysPG h2 h3).X n :=
  (AddMonoidHom.inl _ _).comp (AddMonoidHom.single (fun v => D.Hv v 1 (T.A n)) v₀)

lemma inclG_fst_self (n : ℕ) (x : (T.sysLocG h2 v₀).X n) : (T.inclG h2 h3 v₀ n x).1 v₀ = x :=
  Pi.single_eq_same (M := fun v => D.Hv v 1 (T.A n)) v₀ x

lemma inclG_fst_ne (n : ℕ) (x : (T.sysLocG h2 v₀).X n) (v : D.ι) (hv : v ≠ v₀) :
    (T.inclG h2 h3 v₀ n x).1 v = 0 :=
  Pi.single_eq_of_ne (M := fun v => D.Hv v 1 (T.A n)) hv x

lemma inclG_snd (n : ℕ) (x : (T.sysLocG h2 v₀).X n) : (T.inclG h2 h3 v₀ n x).2 = 0 := rfl

lemma sub_inclG_fst_self (n : ℕ) (y : (T.sysPG h2 h3).X n) :
    (-(T.inclG h2 h3 v₀ n (y.1 v₀)) + y).1 v₀ = 0 := by
  change -(T.inclG h2 h3 v₀ n (y.1 v₀)).1 v₀ + y.1 v₀ = 0
  exact (congrArg (fun t => -t + y.1 v₀) (T.inclG_fst_self h2 h3 v₀ n (y.1 v₀))).trans
    (neg_add_cancel _)

lemma sub_inclG_fst_ne (n : ℕ) (y : (T.sysPG h2 h3).X n) (v : D.ι) (hv : v ≠ v₀) :
    (-(T.inclG h2 h3 v₀ n (y.1 v₀)) + y).1 v = y.1 v := by
  change -(T.inclG h2 h3 v₀ n (y.1 v₀)).1 v + y.1 v = y.1 v
  exact (congrArg (fun t => -t + y.1 v) (T.inclG_fst_ne h2 h3 v₀ n (y.1 v₀) v hv)).trans
    ((congrArg (· + y.1 v) neg_zero).trans (zero_add _))

lemma sub_inclG_snd (n : ℕ) (y : (T.sysPG h2 h3).X n) :
    (-(T.inclG h2 h3 v₀ n (y.1 v₀)) + y).2 = y.2 := by
  change -(T.inclG h2 h3 v₀ n (y.1 v₀)).2 + y.2 = y.2
  exact (congrArg (fun t => -t + y.2) (T.inclG_snd h2 h3 v₀ n (y.1 v₀))).trans
    ((congrArg (· + y.2) neg_zero).trans (zero_add _))

lemma sysPG_t_inclG (n : ℕ) (x : (T.sysLocG h2 v₀).X (n + 1)) :
    (T.sysPG h2 h3).t n (T.inclG h2 h3 v₀ (n + 1) x) =
      T.inclG h2 h3 v₀ n ((T.sysLocG h2 v₀).t n x) := by
  refine Prod.ext (funext fun w => ?_) (map_zero ((T.sysHR 1 h3).t n))
  exact Pi.apply_single (fun w => extMap (trivialZDisc (D.Gv w)) 1
    ((pullbackDisc (D.φv w)).map (T.u n))) (fun _ => map_zero _) v₀ x w

/-- **`ι : H¹(G_{v₀}, A n) → P¹(A n)/(W n + Im β¹)`**, `x ↦ class of (x at v₀, 0 elsewhere)`. -/
def ιG : FinSys.Hom (T.sysLocG h2 v₀) (sysQW LC W hann h2 h3) where
  f n := ((qXG h2 h3 LC W hann).f n).comp (T.inclG h2 h3 v₀ n)
  comm n x := ((qXG h2 h3 LC W hann).comm n _).trans
    (congrArg ((qXG h2 h3 LC W hann).f n) (T.sysPG_t_inclG h2 h3 v₀ n x))

/-- If `y - (y_{v₀} at v₀)` lies in `W n`, then `ι(y_{v₀}) = [y]`. -/
theorem ιG_f_eq_of_mem (n : ℕ) (y : (T.sysPG h2 h3).X n)
    (hy : -(T.inclG h2 h3 v₀ n (y.1 v₀)) + y ∈ W n) :
    (ιG h2 h3 LC W hann v₀).f n (y.1 v₀) = (qXG h2 h3 LC W hann).f n y :=
  (qXG_eq_iff h2 h3 LC W hann n _ y).mpr (AddSubgroup.mem_sup_left hy)

/-- If `ι(x) = 0` at level `n`, then `(x at v₀) = w + β¹(h)` with `w ∈ W n`, so
`w_{v₀} = x - res_{v₀}(h)`. -/
theorem ιG_f_eq_zero (n : ℕ) (x : (T.sysLocG h2 v₀).X n) (hx : (ιG h2 h3 LC W hann v₀).f n x = 0) :
    ∃ h : (T.sysH 1 h1).X n, ∃ w ∈ W n, w.1 v₀ = -((T.resG h1 h2 v₀).f n h) + x := by
  have h0 := (qXG_eq_zero_iff h2 h3 LC W hann n (T.inclG h2 h3 v₀ n x)).mp hx
  obtain ⟨w, hw, y, ⟨h, rfl⟩, hwy⟩ := AddSubgroup.mem_sup.mp h0
  refine ⟨h, w, hw, ?_⟩
  have hc := congrArg (fun q : D.Ploc 1 (T.A n) => q.1 v₀) hwy
  change w.1 v₀ + resExt (D.φv v₀) (T.A n) 1 h = (T.inclG h2 h3 v₀ n x).1 v₀ at hc
  exact eq_neg_add_iff_add_eq.mpr ((add_comm _ _).trans (hc.trans (T.inclG_fst_self h2 h3 v₀ n x)))

end GSTower

open GSTower

/-! ## The concrete local systems -/

/-- Places of `gsDataS` are places of `S`. -/
@[instance_reducible]
def gsDataSDecEq (S : Finset ℕ) invv invR : DecidableEq (gsDataS S invv invR).ι := placesSDecEq S

attribute [local instance] gsDataSDecEq

variable (S : Finset ℕ) (E : WeierstrassCurve ℚ) [E.IsElliptic]
  (invv : ∀ v : placesS S,
    Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (μS S)) 2 →+ Λ₂)
  (invR : Ext.{0} (trivialZDisc (HrealS S))
    ((pullbackDisc (subgroupIncl (HrealS S))).obj (μS S)) 2 →+ Λ₂)
  (hloc : (gsDataS S invv invR).FiniteCohLocal)

/-- The system `n ↦ H¹(G_v, A n)` for `A n = E[2ⁿ](K_S)`, transitions induced by multiplication
by `2`. -/
abbrev sysLoc (v : placesS S) : FinSys := (gsTowerS S E invv invR).sysLocG hloc v

/-- The system `n ↦ H¹(G_ℝ, A n)`. -/
abbrev sysLocR : FinSys := (gsTowerS S E invv invR).sysHR 1 (finiteCohReal_S S invv invR)

/-- The system `n ↦ P¹(A n)`. -/
abbrev sysP : FinSys := (gsTowerS S E invv invR).sysPG hloc (finiteCohReal_S S invv invR)

/-- The levelwise quotient `H¹(G_v, A n) → H¹(G_v, A n) / K_v(n)`. -/
def kq (v : placesS S) :
    FinSys.Hom (sysLoc S E invv invR hloc v)
      (QSys S E v (finH1_of_finiteCohLocal S E invv invR hloc v)) where
  f n := QuotientAddGroup.mk' (kummerImage S E v n)
  comm _ _ := rfl

lemma kq_lim_eq_zero_iff (v : placesS S) (x : (sysLoc S E invv invR hloc v).L) :
    (kq S E invv invR hloc v).lim x = 0 ↔
      ∀ n, (x : ∀ n, (sysLoc S E invv invR hloc v).X n) n ∈ kummerImage S E v n := by
  constructor
  · intro hx n
    have h1 := PTLevels.eval_eq_zero hx n
    rw [FinSys.Hom.lim_apply] at h1
    exact (QuotientAddGroup.eq_zero_iff (N := kummerImage S E v n) _).mp h1
  · intro hx
    apply Subtype.ext
    funext n
    rw [FinSys.Hom.lim_apply]
    exact (QuotientAddGroup.eq_zero_iff (N := kummerImage S E v n) _).mpr (hx n)

lemma kq_lim_surjective (v : placesS S) : Function.Surjective (kq S E invv invR hloc v).lim :=
  FinSys.Hom.surjective _ fun n => QuotientAddGroup.mk'_surjective (kummerImage S E v n)

lemma kq_f_eq_iff (v : placesS S) (n : ℕ) (a b : (sysLoc S E invv invR hloc v).X n) :
    (kq S E invv invR hloc v).f n a = (kq S E invv invR hloc v).f n b ↔
      -a + b ∈ kummerImage S E v n :=
  QuotientAddGroup.eq

/-- The levelwise quotient at the real place, `H¹(G_ℝ, A n) → H¹(G_ℝ, A n) / K_ℝ(n)`. -/
def kqR (h2 : 2 ∈ S) : FinSys.Hom (sysLocR S E invv invR) (QRSys S E h2) where
  f n := QuotientAddGroup.mk' (kummerImageR S E h2 n)
  comm _ _ := rfl

lemma kqR_lim_eq_zero_iff (h2 : 2 ∈ S) (x : (sysLocR S E invv invR).L) :
    (kqR S E invv invR h2).lim x = 0 ↔
      ∀ n, (x : ∀ n, (sysLocR S E invv invR).X n) n ∈ kummerImageR S E h2 n := by
  constructor
  · intro hx n
    have h1 := PTLevels.eval_eq_zero hx n
    rw [FinSys.Hom.lim_apply] at h1
    exact (QuotientAddGroup.eq_zero_iff (N := kummerImageR S E h2 n) _).mp h1
  · intro hx
    apply Subtype.ext
    funext n
    rw [FinSys.Hom.lim_apply]
    exact (QuotientAddGroup.eq_zero_iff (N := kummerImageR S E h2 n) _).mpr (hx n)

variable (h1 : (gsDataS S invv invR).FiniteCohGS)

/-- Restriction `H¹(G_S, A n) → H¹(G_v, A n)` as a morphism of systems. -/
abbrev resv (v : placesS S) :
    FinSys.Hom ((gsTowerS S E invv invR).sysH 1 h1) (sysLoc S E invv invR hloc v) :=
  (gsTowerS S E invv invR).resG h1 hloc v

/-- `H¹(G_S, A n) → H¹(G_v, A n) / K_v(n)`. -/
def qH (v : placesS S) :
    FinSys.Hom ((gsTowerS S E invv invR).sysH 1 h1)
      (QSys S E v (finH1_of_finiteCohLocal S E invv invR hloc v)) where
  f n := ((kq S E invv invR hloc v).f n).comp ((resv S E invv invR hloc h1 v).f n)
  comm n x := ((kq S E invv invR hloc v).comm n _).trans
    (congrArg ((kq S E invv invR hloc v).f n) ((resv S E invv invR hloc h1 v).comm n x))

lemma qH_lim (v : placesS S) (h : ((gsTowerS S E invv invR).sysH 1 h1).L) :
    (qH S E invv invR hloc h1 v).lim h =
      (kq S E invv invR hloc v).lim ((resv S E invv invR hloc h1 v).lim h) :=
  Subtype.ext (funext fun _ => rfl)

/-! ## `L₂` and `J₂` -/

variable (h2 : 2 ∈ S)

/-- **`K₂ ⊆ lim_n H¹(G_{v₂}, A n)`**: the compatible families of Kummer classes (`mem_K₂`),
i.e. `H¹_f(ℚ₂, T)`. -/
def K₂ : Submodule ℤ_[2] (sysLoc S E invv invR hloc (placeTwo S h2)).L :=
  LinearMap.ker (kq S E invv invR hloc (placeTwo S h2)).lim

/-- `K₂` consists of the compatible families `(x_n)` with `x_n ∈ K_{v₂}(n)` for all `n`. -/
lemma mem_K₂ (x : (sysLoc S E invv invR hloc (placeTwo S h2)).L) :
    x ∈ K₂ S E invv invR hloc h2 ↔
      ∀ n, (x : ∀ n, (sysLoc S E invv invR hloc (placeTwo S h2)).X n) n ∈
        kummerImage S E (placeTwo S h2) n :=
  kq_lim_eq_zero_iff S E invv invR hloc (placeTwo S h2) x

/-- **`L₂ = lim_n H¹(G_{v₂}, A n) / K₂`**, i.e. `H¹(ℚ₂, T) / H¹_f(ℚ₂, T)`. -/
abbrev L₂ : Type :=
  (sysLoc S E invv invR hloc (placeTwo S h2)).L ⧸ K₂ S E invv invR hloc h2

/-- **`L₂ ≅ lim_n H¹(G_{v₂}, A n) / K_{v₂}(n)`**: the limit of the levelwise quotient maps is onto
(surjections of finite systems), with kernel `K₂` by definition. -/
def L₂Equiv :
    L₂ S E invv invR hloc h2 ≃ₗ[ℤ_[2]]
      (QSys S E (placeTwo S h2) (finH1_of_finiteCohLocal S E invv invR hloc (placeTwo S h2))).L :=
  LinearMap.quotKerEquivOfSurjective _ (kq_lim_surjective S E invv invR hloc (placeTwo S h2))

/-- **`J₂`**: the image of `lim_n H¹(G_S, A n) → lim_n H¹(G_{v₂}, A n) → L₂`. -/
def J₂ : Submodule ℤ_[2] (L₂ S E invv invR hloc h2) :=
  LinearMap.range ((K₂ S E invv invR hloc h2).mkQ ∘ₗ
    (resv S E invv invR hloc h1 (placeTwo S h2)).lim)

lemma J₂_eq_map :
    J₂ S E invv invR hloc h1 h2 =
      (LinearMap.range (resv S E invv invR hloc h1 (placeTwo S h2)).lim).map
        (K₂ S E invv invR hloc h2).mkQ :=
  LinearMap.range_comp _ _

/-- Under `L₂Equiv`, `J₂` is the image of `lim_n H¹(G_S, A n) → lim_n H¹(G_{v₂}, A n)/K_{v₂}(n)`. -/
theorem J₂_map_L₂Equiv :
    (J₂ S E invv invR hloc h1 h2).map (L₂Equiv S E invv invR hloc h2 : _ →ₗ[ℤ_[2]] _) =
      LinearMap.range (qH S E invv invR hloc h1 (placeTwo S h2)).lim := by
  rw [J₂, ← LinearMap.range_comp]
  refine congrArg LinearMap.range (LinearMap.ext fun h => ?_)
  rw [qH_lim]
  exact LinearMap.quotKerEquivOfSurjective_apply_mk _
    (kq_lim_surjective S E invv invR hloc (placeTwo S h2)) _

/-- `L₂ / J₂ ≅ (lim_n H¹(G_{v₂}, A n)/K_{v₂}(n)) / Im(lim H¹(G_S, A n))`. -/
def L₂J₂Equiv :
    (L₂ S E invv invR hloc h2 ⧸ J₂ S E invv invR hloc h1 h2) ≃ₗ[ℤ_[2]]
      ((QSys S E (placeTwo S h2)
          (finH1_of_finiteCohLocal S E invv invR hloc (placeTwo S h2))).L ⧸
        LinearMap.range (qH S E invv invR hloc h1 (placeTwo S h2)).lim) :=
  Submodule.Quotient.equiv _ _ (L₂Equiv S E invv invR hloc h2)
    (J₂_map_L₂Equiv S E invv invR hloc h1 h2)

/-! ## Vanishing away from `2` -/

variable (hM : MilneEC2Prop81C E S) (Wm : WeierstrassCurve ℤ)
  (hW : Wm.map (Int.castRingHom ℚ) = E)
  (hgood : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E.Δ = 0)
  (ep : ∀ n, WeilPairingData S E n) (hWc : WeilTowerCompat S E invv invR ep)
  (hSA : KummerSelfAnnihilating S E h2 ep invv invR)
  (hL3 : ∀ v : placesS S, MilneADT_I_3_3_odd v.1) (hLR : MilneADT_I_3_7_real)

include hM hW hgood hSA hL3 in
/-- **Components away from `2` are Kummer classes**: for a compatible family `p ∈ lim P¹(A n)`
and `v ≠ v₂`, `p_n(v) ∈ K_v(n)` for every `n`, since `lim_n H¹_v(n)/K_v(n) = 0`. -/
theorem comp_mem_kummer (p : (sysP S E invv invR hloc).L) (n : ℕ) (v : placesS S)
    (hv : v ≠ placeTwo S h2) :
    ((p : ∀ n, (sysP S E invv invR hloc).X n) n).1 v ∈ kummerImage S E v n :=
  (kq_lim_eq_zero_iff S E invv invR hloc v
      (((gsTowerS S E invv invR).evalG hloc (finiteCohReal_S S invv invR) v).lim p)).mp
    (QSys_lim_eq_zero_of_kummer S E invv invR hM Wm hW h2 hgood hloc ep hSA v
      (val_ne_two_of_ne hv) (hL3 v)
      ((kq S E invv invR hloc v).lim
        (((gsTowerS S E invv invR).evalG hloc (finiteCohReal_S S invv invR) v).lim p))) n

include hM hW hgood hSA hLR in
/-- **Real components are Kummer classes**: `p_n(ℝ) ∈ K_ℝ(n)`, since `lim_n H¹_ℝ(n)/K_ℝ(n) = 0`. -/
theorem compR_mem_kummer (p : (sysP S E invv invR hloc).L) (n : ℕ) :
    ((p : ∀ n, (sysP S E invv invR hloc).X n) n).2 ∈ kummerImageR S E h2 n :=
  (kqR_lim_eq_zero_iff S E invv invR h2
      (((gsTowerS S E invv invR).evalRG hloc (finiteCohReal_S S invv invR)).lim p)).mp
    (QRSys_lim_eq_zero_of_kummer S E invv invR hM Wm hW h2 hgood ep hSA hLR
      ((kqR S E invv invR h2).lim
        (((gsTowerS S E invv invR).evalRG hloc (finiteCohReal_S S invv invR)).lim p))) n

/-! ## The map `ι` and the main theorem -/

/-- The system `X n = P¹(A n) / (W n + Im β¹)` for the Kummer data. -/
abbrev sysX : FinSys :=
  sysQW (kummerConds S E invv invR h2 ep hWc) (kummerW S E invv invR h2)
    (kummer_hann S E invv invR h2 ep hWc hSA) hloc (finiteCohReal_S S invv invR)

/-- The levelwise quotient `P¹(A n) → X n`. -/
abbrev qX : FinSys.Hom (sysP S E invv invR hloc) (sysX S E invv invR hloc h2 ep hWc hSA) :=
  qXG hloc (finiteCohReal_S S invv invR) (kummerConds S E invv invR h2 ep hWc)
    (kummerW S E invv invR h2) (kummer_hann S E invv invR h2 ep hWc hSA)

/-- **`ι : H¹(G_{v₂}, A n) → X n`**, `x ↦ class of (x at v₂, 0 elsewhere)`. -/
abbrev ι : FinSys.Hom (sysLoc S E invv invR hloc (placeTwo S h2))
    (sysX S E invv invR hloc h2 ep hWc hSA) :=
  ιG hloc (finiteCohReal_S S invv invR) (kummerConds S E invv invR h2 ep hWc)
    (kummerW S E invv invR h2) (kummer_hann S E invv invR h2 ep hWc hSA) (placeTwo S h2)

lemma resv_lim (v : placesS S) (h : ((gsTowerS S E invv invR).sysH 1 h1).L) :
    (resv S E invv invR hloc h1 v).lim h =
      ((gsTowerS S E invv invR).evalG hloc (finiteCohReal_S S invv invR) v).lim
        (((gsTowerS S E invv invR).locG h1 hloc (finiteCohReal_S S invv invR)).lim h) :=
  Subtype.ext (funext fun _ => rfl)

include hM hW hgood hL3 hLR in
/-- **`ι(p_{v₂}) = [p]`** for every compatible family `p ∈ lim P¹(A n)`: the components of `p`
away from `v₂` lie in the Kummer images (`comp_mem_kummer`, `compR_mem_kummer`), hence in `W n`. -/
theorem ι_evalTwo (p : (sysP S E invv invR hloc).L) :
    (ι S E invv invR hloc h2 ep hWc hSA).lim
        (((gsTowerS S E invv invR).evalG hloc (finiteCohReal_S S invv invR) (placeTwo S h2)).lim p) =
      (qX S E invv invR hloc h2 ep hWc hSA).lim p := by
  apply Subtype.ext
  funext n
  refine ιG_f_eq_of_mem _ _ _ _ _ _ n ((p : ∀ n, (sysP S E invv invR hloc).X n) n)
    (AddSubgroup.mem_prod.mpr ⟨fun (v : placesS S) _ => ?_, ?_⟩)
  · by_cases hv : v = placeTwo S h2
    · subst hv
      exact (congrArg (fun t => t ∈ kummerImage S E (placeTwo S h2) n)
        (sub_inclG_fst_self hloc (finiteCohReal_S S invv invR) (placeTwo S h2) n
          ((p : ∀ n, (sysP S E invv invR hloc).X n) n))).mpr (zero_mem _)
    · exact (congrArg (fun t => t ∈ kummerImage S E v n)
        (sub_inclG_fst_ne hloc (finiteCohReal_S S invv invR) (placeTwo S h2) n
          ((p : ∀ n, (sysP S E invv invR hloc).X n) n) v hv)).mpr
        (comp_mem_kummer S E invv invR hloc h2 hM Wm hW hgood ep hSA hL3 p n v hv)
  · exact (congrArg (fun t => t ∈ kummerImageR S E h2 n)
      (sub_inclG_snd hloc (finiteCohReal_S S invv invR) (placeTwo S h2) n
        ((p : ∀ n, (sysP S E invv invR hloc).X n) n))).mpr
      (compR_mem_kummer S E invv invR hloc h2 hM Wm hW hgood ep hSA hLR p n)

include hM hW hgood hL3 hLR in
/-- **`lim ι` is onto**: `lim P¹ → lim X` is onto (surjections of finite systems), and
`ι(p_{v₂}) = [p]` (`ι_evalTwo`). -/
theorem ι_lim_surjective : Function.Surjective (ι S E invv invR hloc h2 ep hWc hSA).lim := by
  intro ξ
  obtain ⟨p, rfl⟩ := FinSys.Hom.surjective (qX S E invv invR hloc h2 ep hWc hSA)
    (qXG_surjective _ _ _ _ _) ξ
  exact ⟨_, ι_evalTwo S E invv invR hloc h2 hM Wm hW hgood ep hWc hSA hL3 hLR p⟩

include hM hW hgood hL3 hLR in
/-- **`ker (lim ι) = K₂ + Im(lim_n H¹(G_S, A n) → lim_n H¹(G_{v₂}, A n))`.** -/
theorem ker_ι_lim :
    LinearMap.ker (ι S E invv invR hloc h2 ep hWc hSA).lim =
      K₂ S E invv invR hloc h2 ⊔ LinearMap.range (resv S E invv invR hloc h1 (placeTwo S h2)).lim := by
  apply le_antisymm
  · intro z hz
    have hlev : ∀ n, (kq S E invv invR hloc (placeTwo S h2)).f n
        ((z : ∀ n, (sysLoc S E invv invR hloc (placeTwo S h2)).X n) n) ∈
          ((qH S E invv invR hloc h1 (placeTwo S h2)).f n).range := by
      intro n
      obtain ⟨h, w, hw, he⟩ := ιG_f_eq_zero h1 _ _ _ _ _ _ n _
        (PTLevels.eval_eq_zero (LinearMap.mem_ker.mp hz) n)
      have hmem : w.1 (placeTwo S h2) ∈ kummerImage S E (placeTwo S h2) n :=
        (AddSubgroup.mem_prod.mp hw).1 (placeTwo S h2) (Set.mem_univ _)
      rw [he] at hmem
      exact ⟨h, (kq_f_eq_iff S E invv invR hloc (placeTwo S h2) n _ _).mpr hmem⟩
    obtain ⟨h, hh⟩ := FinSys.Hom.exists_preimage (qH S E invv invR hloc h1 (placeTwo S h2))
      ((kq S E invv invR hloc (placeTwo S h2)).lim z) hlev
    have hK : z - (resv S E invv invR hloc h1 (placeTwo S h2)).lim h ∈
        K₂ S E invv invR hloc h2 := by
      rw [K₂, LinearMap.mem_ker, map_sub, ← qH_lim, hh, sub_self]
    exact Submodule.mem_sup.mpr ⟨_, hK, _, ⟨h, rfl⟩, sub_add_cancel _ _⟩
  · refine sup_le (fun z hz => ?_) ?_
    · rw [LinearMap.mem_ker]
      apply Subtype.ext
      funext n
      refine (qXG_eq_zero_iff _ _ _ _ _ n _).mpr (AddSubgroup.mem_sup_left
        (AddSubgroup.mem_prod.mpr ⟨fun (v : placesS S) _ => ?_, ?_⟩))
      · by_cases hv : v = placeTwo S h2
        · subst hv
          exact (congrArg (fun t => t ∈ kummerImage S E (placeTwo S h2) n)
            (inclG_fst_self hloc (finiteCohReal_S S invv invR) (placeTwo S h2) n
              ((z : ∀ n, (sysLoc S E invv invR hloc (placeTwo S h2)).X n) n))).mpr
            ((mem_K₂ S E invv invR hloc h2 z).mp hz n)
        · exact (congrArg (fun t => t ∈ kummerImage S E v n)
            (inclG_fst_ne hloc (finiteCohReal_S S invv invR) (placeTwo S h2) n
              ((z : ∀ n, (sysLoc S E invv invR hloc (placeTwo S h2)).X n) n) v hv)).mpr
            (zero_mem _)
      · exact zero_mem _
    · rintro _ ⟨h, rfl⟩
      rw [LinearMap.mem_ker, resv_lim, ι_evalTwo S E invv invR hloc h2 hM Wm hW hgood ep hWc hSA
        hL3 hLR]
      apply Subtype.ext
      funext n
      exact (qXG_eq_zero_iff _ _ _ _ _ n _).mpr (AddSubgroup.mem_sup_right ⟨_, rfl⟩)

include hM hW hgood hL3 hLR in
/-- **Main theorem: `lim_n P¹(A n) / (W n + Im β¹) ≅ L₂ / J₂`** for the Kummer data. The limit
of `ι` is onto with kernel `K₂ + Im(res_{v₂})` (`ι_lim_surjective`, `ker_ι_lim`), and
`(M / K₂) / ((Im res) mod K₂) ≅ M / (K₂ + Im res)`. -/
def x1Equiv_L₂J₂ :
    (sysQW (kummerConds S E invv invR h2 ep hWc) (kummerW S E invv invR h2)
        (kummer_hann S E invv invR h2 ep hWc hSA) hloc (finiteCohReal_S S invv invR)).L ≃ₗ[ℤ_[2]]
      (L₂ S E invv invR hloc h2 ⧸ J₂ S E invv invR hloc h1 h2) :=
  ((LinearMap.quotKerEquivOfSurjective _
      (ι_lim_surjective S E invv invR hloc h2 hM Wm hW hgood ep hWc hSA hL3 hLR)).symm.trans
    (Submodule.quotEquivOfEq _ _
      (ker_ι_lim S E invv invR hloc h1 h2 hM Wm hW hgood ep hWc hSA hL3 hLR))).trans
    ((Submodule.quotientQuotientEquivQuotientSup _ _).symm.trans
      (Submodule.quotEquivOfEq _ _ (J₂_eq_map S E invv invR hloc h1 h2).symm))

/-! ## Consequences for `X₁ = ker ψ` -/

variable (hPT1 : (gsDataS S invv invR).PoitouTate410b_one)
  (hLD1 : ∀ v, (gsDataS S invv invR).LocalDualityH1 v) (hLDR1 : (gsDataS S invv invR).LocalDualityH1R)
  (e : ∀ n, (gsDataS S invv invR).Sha 2 ((gsTowerS S E invv invR).A n) ≃+
    ((gsDataS S invv invR).Sha 1 (dualTwo ((gsTowerS S E invv invR).A n)
      ((gsTowerS S E invv invR).hA n).1 (gsDataS S invv invR).μ) →+ Λ₂))
  (he : (gsDataS S invv invR).ShaPairingNatural (gsTowerS S E invv invR).A
    (gsTowerS S E invv invR).hA (gsTowerS S E invv invR).u e)

include hM hW hgood hSA hL3 hLR in
/-- **`X₁ = ker ψ ≅ L₂ / J₂`** for `ψ = lim θ ∘ lim σ` (the map `PTLevels.ψ` of the assembly) and
the Kummer local conditions: `ker ψ = ker (lim σ)` (`ker_θσ`), `ker (lim σ) ≅ lim X`
(`kerσLimEquiv`), and `x1Equiv_L₂J₂`. -/
def X1_equiv :
    LinearMap.ker (((gsTowerS S E invv invR).θ h1 (μS_fin S) e he).lim ∘ₗ
        ((gsTowerS S E invv invR).σ h1 (μS_fin S) (kummerConds S E invv invR h2 ep hWc)).lim)
      ≃ₗ[ℤ_[2]] (L₂ S E invv invR hloc h2 ⧸ J₂ S E invv invR hloc h1 h2) :=
  (LinearEquiv.ofEq _ _ (ker_θσ (kummerConds S E invv invR h2 ep hWc) h1 (μS_fin S) e he)).trans
    ((kerσLimEquiv (kummerConds S E invv invR h2 ep hWc) (kummerW S E invv invR h2)
        (kummer_hann S E invv invR h2 ep hWc hSA) h1 (μS_fin S) hPT1 hLD1 hLDR1 hloc
        (finiteCohReal_S S invv invR)).trans
      (x1Equiv_L₂J₂ S E invv invR hloc h1 h2 hM Wm hW hgood ep hWc hSA hL3 hLR))

include hM hW hgood hSA hL3 hLR hPT1 hLD1 hLDR1 in
/-- **`flen X₁ = flen (L₂ / J₂)`**. -/
theorem flen_X1 :
    flen (LinearMap.ker (((gsTowerS S E invv invR).θ h1 (μS_fin S) e he).lim ∘ₗ
        ((gsTowerS S E invv invR).σ h1 (μS_fin S) (kummerConds S E invv invR h2 ep hWc)).lim)) =
      flen (L₂ S E invv invR hloc h2 ⧸ J₂ S E invv invR hloc h1 h2) :=
  flen_congr (X1_equiv S E invv invR hloc h1 h2 hM Wm hW hgood ep hWc hSA hL3 hLR hPT1 hLD1
    hLDR1 e he)

include hM hW hgood hSA hL3 hLR hPT1 hLD1 hLDR1 in
/-- **The central length `i` of `centralLengthE` for the Kummer conditions is
`flen (L₂ / J₂)`** (the `i` field of `PTLimitData.toCentral` is `flen (ker ψ)` by definition). -/
theorem centralLengthE_i (hM3 : ∀ v : placesS S, MilneADT_I_3_3 v.1)
    (hWP : ∀ n, WeilPairing (towerA S E n) (μS S))
    (hPT : (gsDataS S invv invR).PoitouTate410b)
    (hLD : ∀ v, (gsDataS S invv invR).LocalDualityH2 v)
    (fin₂ : Finite ((gsTowerS S E invv invR).sysSd h1 (μS_fin S)
      (kummerConds S E invv invR h2 ep hWc)).L) :
    (centralLengthE S invv invR E hM Wm hW h2 hgood hM3 hWP h1 hloc hPT hLD e he
        (kummerConds S E invv invR h2 ep hWc) fin₂).i =
      flen (L₂ S E invv invR hloc h2 ⧸ J₂ S E invv invR hloc h1 h2) :=
  flen_X1 S E invv invR hloc h1 h2 hM Wm hW hgood ep hWc hSA hL3 hLR hPT1 hLD1 hLDR1 e he

include hM hW hgood hSA hL3 hLR hPT1 hLD1 hLDR1 in
/-- **`X₁ ≅ L₂ / J₂`** for the field `X₁` of `centralLengthE` with the Kummer conditions
(`X₁ = ker ψ` by definition of `PTLimitData.toCentral`; `X1_equiv`). -/
def centralLengthE_X1_equiv (hM3 : ∀ v : placesS S, MilneADT_I_3_3 v.1)
    (hWP : ∀ n, WeilPairing (towerA S E n) (μS S))
    (hPT : (gsDataS S invv invR).PoitouTate410b)
    (hLD : ∀ v, (gsDataS S invv invR).LocalDualityH2 v)
    (fin₂ : Finite ((gsTowerS S E invv invR).sysSd h1 (μS_fin S)
      (kummerConds S E invv invR h2 ep hWc)).L) :
    (centralLengthE S invv invR E hM Wm hW h2 hgood hM3 hWP h1 hloc hPT hLD e he
        (kummerConds S E invv invR h2 ep hWc) fin₂).X₁ ≃ₗ[ℤ_[2]]
      (L₂ S E invv invR hloc h2 ⧸ J₂ S E invv invR hloc h1 h2) :=
  X1_equiv S E invv invR hloc h1 h2 hM Wm hW hgood ep hWc hSA hL3 hLR hPT1 hLD1 hLDR1 e he

end ZInQ.Contrib.GaloisPT
