import ZInQKernel.Contrib.RC53Assist.CentralBridge.KummerComparison
import ZInQKernel.Contrib.RC53Assist.CentralBridge.Inflation
import ZInQKernel.Contrib.RC53Assist.CentralBridge.RealPlace
import ZInQKernel.Contrib.RC53Assist.CentralBridge.LocalComparison
import ZInQKernel.Contrib.RC53Assist.CentralBridge.LocalKummer
import ZInQKernel.Contrib.RC53Assist.CentralBridge.LocalOutside
import ZInQKernel.Contrib.RC53Assist.CentralBridge.InflationDescent
import ZInQKernel.Contrib.RC53Assist.CentralBridge.SelmerUnramified

/-!
# The Kummer coefficient comparison for `E_ℓ` over `ℚ(√k)`

This file assembles the producer of `KummerCoefficientComparison` for `E_ℓ` over `K = ℚ(√k)` with
`k < 0`, at a finite set `S` of places containing the places above `6ℓ`.

* The inflation `C^•(G_{K,S}, E(K_S)[2^∞]) → C^•(G_K, E(ℚˢ)[2^∞])` is bijective on `0`-cocycles
  (both are the invariant points, which correspond under the coefficient isomorphism), and a
  `1`-cocycle whose inflation has zero class is a coboundary.
* Selmer membership is read through the localizations at the finite and the real places.
* The local conditions in degree one: an inflated cocycle is locally a point coboundary at every
  finite place (the discrete Kummer condition at places of `S`, good reduction outside `S`), and
  every Selmer cocycle is inflated from `G_{K,S}` (it is unramified outside `S`).
* The producer `kummerCoefficientComparisonEll`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC53Assist.CentralBridge

open CategoryTheory NumberField IsDedekindDomain
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.LambdaCoef
open ZInQ.Manuscript.RC53Assist.CentralUniversal ZInQ.Manuscript.RC53Assist.QuadraticDescent
open ZInQ.Manuscript.SelmerTwoPower TauCeti.ContCohomology ZInQ.Manuscript.RC.KummerMaps
open scoped ZInQ.Manuscript.RC53Assist.CentralBridge

variable (ℓ : ℕ) (k : ℤ) [(Ecurve ℓ).IsElliptic]
  (S : Set (HeightOneSpectrum (𝓞 (QuadraticField k))))
  (hFull : ∀ n : ℕ, FullTorsion (QuadraticField k) S (curveK ℓ k) (2 ^ n))

/-- The value at the point of a `0`-cochain of the inflation. -/
theorem cfun_inflHom_zero (c : (globalTorsCx ℓ k S).X 0) (x : Fin 0 → galK (sqrtK k)) :
    cfun (((inflHom k S ℓ hFull).f 0).hom c) x = inflCoeff k S ℓ hFull (cfun c default) := by
  have h1 : cfun (((inflHom k S ℓ hFull).f 0).hom c) x =
      inflCoeff k S ℓ hFull (cfun c fun i => inflGroupHom k S (x i)) :=
    inflHom_apply k S ℓ hFull 0 c x
  rw [h1, Subsingleton.elim (fun i => inflGroupHom k S (x i)) default]

/-- **Inflation is bijective on `0`-cocycles.** -/
theorem inflHom_cycleMap0_bijective : Function.Bijective (cycleMap0 (inflHom k S ℓ hFull)) := by
  constructor
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ h
    have h1 := congrArg (fun c : {c : contCochain ℤ (galK (sqrtK k)) (TwoPowerCoeff (Ecurve ℓ)) 0 //
      contD ℤ _ _ 0 c = 0} => cfun c.1 default) h
    change cfun (((inflHom k S ℓ hFull).f 0).hom x) default =
      cfun (((inflHom k S ℓ hFull).f 0).hom y) default at h1
    rw [cfun_inflHom_zero, cfun_inflHom_zero] at h1
    have h2 := (inflCoeff k S ℓ hFull).injective h1
    apply Subtype.ext
    change x = y
    rw [eq_constCochain x, eq_constCochain y, h2]
  · rintro ⟨c, hc⟩
    have hinv : cfun c default ∈ invariantsSub ℤ (galK (sqrtK k)) (TwoPowerCoeff (Ecurve ℓ)) :=
      (contD_zero_eq_zero_iff c).1 hc
    have hinv' := (mem_invariantsSub_iff_inflCoeff_mem k S ℓ hFull
      ((inflCoeff k S ℓ hFull).symm (cfun c default))).2 (by rwa [AddEquiv.apply_symm_apply])
    refine ⟨⟨constCochain ((inflCoeff k S ℓ hFull).symm (cfun c default)), ?_⟩, ?_⟩
    · have h0 := (contD_zero_eq_zero_iff (constCochain (k := ℤ) (G := GKS (QuadraticField k) S)
        ((inflCoeff k S ℓ hFull).symm (cfun c default)))).2 hinv'
      exact h0
    · apply Subtype.ext
      change ((inflHom k S ℓ hFull).f 0).hom
        (constCochain ((inflCoeff k S ℓ hFull).symm (cfun c default))) = c
      rw [eq_constCochain c]
      apply Subtype.ext
      funext x
      exact (cfun_inflHom_zero ℓ k S hFull
        (constCochain ((inflCoeff k S ℓ hFull).symm (cfun c default))) x).trans
        (AddEquiv.apply_symm_apply _ _)

/-- **A `1`-cocycle whose inflation has zero class is a coboundary.** -/
theorem inflHom_exists_d (a : (globalTorsCx ℓ k S).X 1)
    (ha : ((globalTorsCx ℓ k S).d 1 2).hom a = 0)
    (h : cycleClass (inflHom k S ℓ hFull) a ha = 0) :
    ∃ m, ((globalTorsCx ℓ k S).d 0 1).hom m = a := by
  obtain ⟨c, hc⟩ := (kerToH1_eq_zero_iff _).1 h
  have hmem : ((inflHom k S ℓ hFull).f (Int.ofNat 1)).hom a ∈
      contB1 ℤ (galK (sqrtK k)) (TwoPowerCoeff (Ecurve ℓ)) := ⟨c, hc⟩
  obtain ⟨m, hm⟩ := mem_contB1_of_inflHom k S ℓ hFull a hmem
  exact ⟨m, hm⟩

/-! ### Selmer membership through the localizations -/

omit [(Ecurve ℓ).IsElliptic] in
/-- **A class with trivial localizations at all finite and real places lies in the Selmer
group.** -/
theorem mem_SelK_of (s : H1 (galK (sqrtK k)) (TwoPowerCoeff (Ecurve ℓ)))
    (hfin : ∀ (p : Nat.Primes) (τ : SepEmb ℚ (QpCompletion p)),
      locK (sqrtK k) τ (Ecurve ℓ) (inclK (sqrtK k) (Ecurve ℓ) s) = 0)
    (hreal : ∀ τ : SepEmb ℚ (RealCompletion ()),
      locK (sqrtK k) τ (Ecurve ℓ) (inclK (sqrtK k) (Ecurve ℓ) s) = 0) :
    s ∈ SelK ℓ k := by
  show inclK (sqrtK k) (Ecurve ℓ) s ∈ shaK (sqrtK k) (Ecurve ℓ)
  refine ⟨(SelmerStructure.mem_selmerGroup_iff _).2 fun i => ?_,
    (SelmerStructure.mem_selmerGroup_iff _).2 fun τ => ?_⟩
  · exact AddSubgroup.mem_bot.2 (hfin i.1 i.2)
  · exact AddSubgroup.mem_bot.2 (hreal τ)

omit [(Ecurve ℓ).IsElliptic] in
/-- **The localizations of a Selmer class at the finite places are trivial.** -/
theorem locK_eq_zero_of_mem_SelK {s : H1 (galK (sqrtK k)) (TwoPowerCoeff (Ecurve ℓ))}
    (hs : s ∈ SelK ℓ k) (p : Nat.Primes) (τ : SepEmb ℚ (QpCompletion p)) :
    locK (sqrtK k) τ (Ecurve ℓ) (inclK (sqrtK k) (Ecurve ℓ) s) = 0 :=
  AddSubgroup.mem_bot.1 ((SelmerStructure.mem_selmerGroup_iff _).1 hs.1 ⟨p, τ⟩)

/-! ### The local conditions in degree one -/

/-- The crossed homomorphism of `G_{K,S}` attached to a global `1`-cocycle. -/
def globalZ1 (a : (globalTorsCx ℓ k S).X 1) (ha : ((globalTorsCx ℓ k S).d 1 2).hom a = 0) :
    Z1 (GKS (QuadraticField k) S) (twoPowTorsion (QuadraticField k) S (curveK ℓ k)) :=
  ⟨fun g => contFun (k := ℤ) a fun _ => g, mem_Z1_of_d_eq_zero _ ha⟩

/-- The crossed homomorphism of `G_K` attached to the inflation of a global `1`-cocycle. -/
def inflZ1 (a : (globalTorsCx ℓ k S).X 1) (ha : ((globalTorsCx ℓ k S).d 1 2).hom a = 0) :
    Z1 (galK (sqrtK k)) (TwoPowerCoeff (Ecurve ℓ)) :=
  ⟨fun σ => contFun (k := ℤ) (((inflHom k S ℓ hFull).f 1).hom a) fun _ => σ,
    mem_Z1_of_d_eq_zero _ (phi_f_one_mem_ker (inflHom k S ℓ hFull) a ha)⟩

theorem cycleClass_inflHom_eq (a : (globalTorsCx ℓ k S).X 1)
    (ha : ((globalTorsCx ℓ k S).d 1 2).hom a = 0) :
    cycleClass (inflHom k S ℓ hFull) a ha = (inflZ1 ℓ k S hFull a ha : H1 _ _) :=
  rfl

theorem inflZ1_apply (a : (globalTorsCx ℓ k S).X 1)
    (ha : ((globalTorsCx ℓ k S).d 1 2).hom a = 0) (σ : galK (sqrtK k)) :
    (((inflZ1 ℓ k S hFull a ha).1 σ : TwoPowerCoeff (Ecurve ℓ)) : (Ecurve ℓ).PointCoeff) =
      inflPt k S ℓ ((globalZ1 ℓ k S a ha).1 (inflGroupHom k S σ)).1 :=
  rfl

open scoped Classical in
/-- **The local conditions at `S` give a Selmer class.** For `k < 0` and `S` containing the places
above `6ℓ`, the inflation of a global `1`-cocycle whose restrictions to the places of `S` satisfy the
discrete Kummer condition lies in the Selmer group: at the places of `S` the condition gives a point
coboundary, at the other finite places the curve has good reduction away from `2` and the restriction
is a point coboundary, and the real places do not contribute. -/
theorem inflHom_mem_SelK (hk : k < 0)
    (h6 : ∀ q ∉ S, ((6 * ℓ : ℕ) : 𝓞 (QuadraticField k)) ∉ q.asIdeal)
    (a : (globalTorsCx ℓ k S).X 1) (ha : ((globalTorsCx ℓ k S).d 1 2).hom a = 0)
    (hmem : ∀ v : Places (QuadraticField k) S,
      resOne ℓ k S v a ∈ discreteKummerZ (curveK ℓ k) hFull v.1 ⊔
        contB1 ℤ (Gloc (QuadraticField k) v.1) (ResMod (locMap (QuadraticField k) S v.1)
          (twoPowTorsion (QuadraticField k) S (curveK ℓ k)))) :
    cycleClass (inflHom k S ℓ hFull) a ha ∈ SelK ℓ k := by
  rw [cycleClass_inflHom_eq]
  refine mem_SelK_of ℓ k _ (fun p τ => ?_) (fun τ => locK_real_eq_zero hk τ (Ecurve ℓ) _)
  rw [locK_inclK_eq_zero_iff (j := ksEmb k S) (jPt := inflPt k S ℓ) (π := inflGroupHom k S)
    (fun σ x => ksEmb_galS k S σ x) (fun _ _ _ => ⟨_, rfl⟩) (globalZ1 ℓ k S a ha)
    (inflZ1 ℓ k S hFull a ha) (inflZ1_apply ℓ k S hFull a ha)]
  rcases em (placeOf k p τ ∈ S) with hw | hw
  · obtain ⟨Q, hQ⟩ := isPtCoboundary_of_mem_sup (curveK ℓ k) hFull (placeOf k p τ)
      (hmem ⟨placeOf k p τ, hw⟩)
    exact ⟨Q, fun σ => hQ σ⟩
  · obtain ⟨hint, hΔ, h2⟩ := ecurve_good_at ℓ (placeOf k p τ) (h6 _ hw)
    have : HasFullTwoTorsion (QuadraticField k) S (curveK ℓ k) := ⟨hFull⟩
    exact P5b_fwd (placeOf k p τ) hw hint hΔ h2 (globalZ1 ℓ k S a ha).1
      (mem_Z1_iff.1 (globalZ1 ℓ k S a ha).2).1
      (fun g h => by rw [(mem_Z1_iff.1 (globalZ1 ℓ k S a ha).2).2 g h, add_comm])

open scoped Classical in
/-- **The local condition at a place of `S` from local triviality.** If the restriction of a
global crossed homomorphism to the place is a point coboundary, its cochain satisfies the discrete
Kummer condition there. -/
theorem resOne_mem_of_exists (a : (globalTorsCx ℓ k S).X 1)
    (ha : ((globalTorsCx ℓ k S).d 1 2).hom a = 0) (w : HeightOneSpectrum (𝓞 (QuadraticField k)))
    (hw : w ∈ S)
    (hQ : ∃ Q, ∀ σ : Gloc (QuadraticField k) w, compPt (curveK ℓ k) w
      ((globalZ1 ℓ k S a ha).1 (locMap (QuadraticField k) S w σ)).1 = σ • Q - Q) :
    resOne ℓ k S ⟨w, hw⟩ a ∈ discreteKummerZ (curveK ℓ k) hFull w ⊔
      contB1 ℤ (Gloc (QuadraticField k) w) (ResMod (locMap (QuadraticField k) S w)
        (twoPowTorsion (QuadraticField k) S (curveK ℓ k))) := by
  obtain ⟨Q, hQ⟩ := hQ
  exact mem_sup_of_isPtCoboundary (curveK ℓ k) hFull w ⟨Q, fun σ => hQ σ⟩

open scoped Classical in
/-- **A Selmer cocycle inflated from `G_{K,S}` is locally a point coboundary** at every finite
place, read through the descended cocycle. -/
theorem exists_ptCoboundary_of_mem_SelK
    (z : Z1 (galK (sqrtK k)) (TwoPowerCoeff (Ecurve ℓ)))
    (hs : (z : H1 (galK (sqrtK k)) (TwoPowerCoeff (Ecurve ℓ))) ∈ SelK ℓ k)
    (α : Z1 (GKS (QuadraticField k) S) (twoPowTorsion (QuadraticField k) S (curveK ℓ k)))
    (hα : ∀ σ, (z : galK (sqrtK k) → TwoPowerCoeff (Ecurve ℓ)) σ =
      inflCoeff k S ℓ hFull ((α : GKS (QuadraticField k) S → _) (inflGroupHom k S σ)))
    (v : HeightOneSpectrum (𝓞 (QuadraticField k)))
    (ha : ((globalTorsCx ℓ k S).d 1 2).hom (cocycleCochain α : (globalTorsCx ℓ k S).X 1) = 0) :
    ∃ Q, ∀ σ : Gloc (QuadraticField k) v, compPt (curveK ℓ k) v
      ((globalZ1 ℓ k S (cocycleCochain α) ha).1 (locMap (QuadraticField k) S v σ)).1 =
        σ • Q - Q := by
  have hz : inflZ1 ℓ k S hFull (cocycleCochain α) ha = z :=
    Subtype.ext (funext fun σ => (hα σ).symm)
  obtain ⟨p, hp⟩ := exists_prime_mem v
  obtain ⟨τ, rfl⟩ := exists_placeOf_eq k p v hp
  have hloc := locK_eq_zero_of_mem_SelK ℓ k hs p τ
  rw [← hz] at hloc
  exact (locK_inclK_eq_zero_iff (j := ksEmb k S) (jPt := inflPt k S ℓ) (π := inflGroupHom k S)
    (fun σ x => ksEmb_galS k S σ x) (fun _ _ _ => ⟨_, rfl⟩) (globalZ1 ℓ k S _ ha)
    (inflZ1 ℓ k S hFull _ ha) (inflZ1_apply ℓ k S hFull _ ha)).1 hloc

open scoped Classical in
/-- **A Selmer cocycle inflated from `G_{K,S}` comes from a cycle of the discrete Kummer cone.**
The cocycle of `G_{K,S}` satisfies the discrete Kummer condition at the places of `S` because the
class is locally trivial there. -/
theorem inflHom_exists_cycle_of_cocycle
    (z : Z1 (galK (sqrtK k)) (TwoPowerCoeff (Ecurve ℓ)))
    (hs : (z : H1 (galK (sqrtK k)) (TwoPowerCoeff (Ecurve ℓ))) ∈ SelK ℓ k)
    (α : Z1 (GKS (QuadraticField k) S) (twoPowTorsion (QuadraticField k) S (curveK ℓ k)))
    (hα : ∀ σ, (z : galK (sqrtK k) → TwoPowerCoeff (Ecurve ℓ)) σ =
      inflCoeff k S ℓ hFull ((α : GKS (QuadraticField k) S → _) (inflGroupHom k S σ))) :
    ∃ a ha, (∀ v : Places (QuadraticField k) S,
        resOne ℓ k S v a ∈ discreteKummerZ (curveK ℓ k) hFull v.1 ⊔
          contB1 ℤ (Gloc (QuadraticField k) v.1) (ResMod (locMap (QuadraticField k) S v.1)
            (twoPowTorsion (QuadraticField k) S (curveK ℓ k)))) ∧
        cycleClass (inflHom k S ℓ hFull) a ha = (z : H1 (galK (sqrtK k)) (TwoPowerCoeff (Ecurve ℓ))) := by
  have ha : ((globalTorsCx ℓ k S).d 1 2).hom (cocycleCochain α : (globalTorsCx ℓ k S).X 1) = 0 :=
    cocycleCochain_d_zero α
  have hz : inflZ1 ℓ k S hFull (cocycleCochain α) ha = z :=
    Subtype.ext (funext fun σ => (hα σ).symm)
  refine ⟨cocycleCochain α, ha, fun v => resOne_mem_of_exists ℓ k S hFull _ ha v.1 v.2
    (exists_ptCoboundary_of_mem_SelK ℓ k S hFull z hs α hα v.1 ha), ?_⟩
  exact (cycleClass_inflHom_eq ℓ k S hFull (cocycleCochain α) ha).trans
    (congrArg (fun w : Z1 (galK (sqrtK k)) (TwoPowerCoeff (Ecurve ℓ)) =>
      (w : H1 (galK (sqrtK k)) (TwoPowerCoeff (Ecurve ℓ)))) hz)

omit [(Ecurve ℓ).IsElliptic] in
/-- Every continuous cohomology class is the class of a crossed homomorphism. -/
theorem exists_Z1_eq (s : H1 (galK (sqrtK k)) (TwoPowerCoeff (Ecurve ℓ))) :
    ∃ z : Z1 (galK (sqrtK k)) (TwoPowerCoeff (Ecurve ℓ)),
      (z : H1 (galK (sqrtK k)) (TwoPowerCoeff (Ecurve ℓ))) = s := by
  obtain ⟨c, rfl⟩ := kerToH1_surjective (k := ℤ) s
  exact ⟨⟨fun g => contFun (k := ℤ) c.1 fun _ => g, mem_Z1_of_d_eq_zero _ c.2⟩, rfl⟩

open scoped Classical in
/-- **Every Selmer class is the inflation of a cocycle satisfying the local conditions at `S`**,
given that every Selmer cocycle descends to `G_{K,S}`. -/
theorem inflHom_exists_cycle
    (hdesc : ∀ z : Z1 (galK (sqrtK k)) (TwoPowerCoeff (Ecurve ℓ)),
      (z : H1 (galK (sqrtK k)) (TwoPowerCoeff (Ecurve ℓ))) ∈ SelK ℓ k →
      ∃ α : Z1 (GKS (QuadraticField k) S) (twoPowTorsion (QuadraticField k) S (curveK ℓ k)),
        ∀ σ, (z : galK (sqrtK k) → TwoPowerCoeff (Ecurve ℓ)) σ =
          inflCoeff k S ℓ hFull ((α : GKS (QuadraticField k) S → _) (inflGroupHom k S σ)))
    (s : H1 (galK (sqrtK k)) (TwoPowerCoeff (Ecurve ℓ))) (hs : s ∈ SelK ℓ k) :
    ∃ a ha, (∀ v : Places (QuadraticField k) S,
        resOne ℓ k S v a ∈ discreteKummerZ (curveK ℓ k) hFull v.1 ⊔
          contB1 ℤ (Gloc (QuadraticField k) v.1) (ResMod (locMap (QuadraticField k) S v.1)
            (twoPowTorsion (QuadraticField k) S (curveK ℓ k)))) ∧
        cycleClass (inflHom k S ℓ hFull) a ha = s :=
  (exists_Z1_eq ℓ k s).elim fun z hzs =>
    have hs' : (z : H1 (galK (sqrtK k)) (TwoPowerCoeff (Ecurve ℓ))) ∈ SelK ℓ k := by
      rw [hzs]
      exact hs
    (hdesc z hs').elim fun α hα =>
      (inflHom_exists_cycle_of_cocycle ℓ k S hFull z hs' α hα).elim fun a h =>
        h.elim fun ha h' => ⟨a, ha, h'.1, h'.2.trans hzs⟩

open scoped Classical in
/-- **The coefficient comparison for `E_ℓ` over `ℚ(√k)`, from unramifiedness of Selmer classes.**
For `k < 0` and a finite set `S` of places containing those above `6ℓ`, if every Selmer cocycle is
killed by the inertia groups at the places outside `S`, the inflation map gives a
`KummerCoefficientComparison`. -/
def kummerCoefficientComparisonOfUnramified (hk : k < 0) (hS : S.Finite)
    (h6 : ∀ q ∉ S, ((6 * ℓ : ℕ) : 𝓞 (QuadraticField k)) ∉ q.asIdeal)
    (hunr : ∀ z : Z1 (galK (sqrtK k)) (TwoPowerCoeff (Ecurve ℓ)),
      (z : H1 (galK (sqrtK k)) (TwoPowerCoeff (Ecurve ℓ))) ∈ SelK ℓ k →
      ∀ q ∉ S, ∀ g : Gloc (QuadraticField k) q, urRes (QuadraticField k) q g = 1 →
        (z : galK (sqrtK k) → TwoPowerCoeff (Ecurve ℓ))
          ((galKEquiv k).symm (decompMap (QuadraticField k) q g)) = 0) :
    KummerCoefficientComparison ℓ k S hFull :=
  kummerCoefficientComparisonOfInflation hS (inflHom k S ℓ hFull)
    (inflHom_cycleMap0_bijective ℓ k S hFull) (inflHom_exists_d ℓ k S hFull)
    (fun a ha hmem => inflHom_mem_SelK ℓ k S hFull hk h6 a ha hmem)
    (inflHom_exists_cycle ℓ k S hFull fun z hz =>
      exists_inflation_of_unramified k S ℓ hFull z (hunr z hz))

/-- **The coefficient comparison for `E_ℓ` over `ℚ(√k)`.** For `k < 0` and a finite set `S` of
places of `K = ℚ(√k)` containing the places above `6ℓ`, with full two-power torsion of `E_ℓ` over
`K_S`, the inflation map gives a `KummerCoefficientComparison`. -/
def kummerCoefficientComparisonEll (hk : k < 0) (hS : S.Finite)
    (h6 : ∀ q ∉ S, ((6 * ℓ : ℕ) : 𝓞 (QuadraticField k)) ∉ q.asIdeal) :
    KummerCoefficientComparison ℓ k S hFull :=
  kummerCoefficientComparisonOfUnramified ℓ k S hFull hk hS h6
    fun z hz q hq g hg => selmer_unramified z hz q (h6 q hq) g hg

end ZInQ.Manuscript.RC53Assist.CentralBridge
