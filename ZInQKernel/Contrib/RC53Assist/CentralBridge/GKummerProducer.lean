import ZInQKernel.Contrib.RC53Assist.CentralBridge.KummerProducer
import ZInQKernel.Contrib.RC53Assist.CentralBridge.GKummerComparison
import ZInQKernel.Contrib.RC53Assist.CentralBridge.GLocalComparison
import ZInQKernel.Contrib.RC53Assist.CentralBridge.GInflationDescent
import ZInQKernel.Contrib.RC53Assist.CentralBridge.GSelmerUnramified
import ZInQKernel.Contrib.OneProof.RC.Wiring.SignedCoefficient

/-!
# The Kummer coefficient comparison for a general curve `E/ℚ` over `ℚ(√k)`

This is `CentralBridge/KummerProducer.lean` (G-C, PR edition at main 49b17cbe) with these
substitutions, and statements and proofs otherwise verbatim:
* `Ecurve ℓ` becomes an arbitrary elliptic `E : WeierstrassCurve ℚ`;
* `SelK ℓ k` becomes `selmerK (sqrtK k) E`;
* the output `KummerCoefficientComparison ℓ k S hFull` becomes `KCC E k S hFull`;
* the hypothesis `6ℓ ∉ q` (through `ecurve_good_at`) becomes `GoodAt E q` for `q ∉ S`, which is
  exactly `ecurve_good_at`'s conclusion.

Namespace `…CentralBridge.Gen`.

* `Gen.kummerCoefficientComparisonEll`: G-C's producer, made generic.
* `Gen.kummerCoefficientComparisonSigned` (new): the output at `E = curve t`, read as
  `KummerCoefficientComparisonSigned t k S hFull`, the target of G-C's P6-b.
-/

noncomputable section

namespace ZInQ.Manuscript.RC53Assist.CentralBridge.Gen

open CategoryTheory NumberField IsDedekindDomain
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.LambdaCoef
open ZInQ.Manuscript.RC53Assist.CentralUniversal ZInQ.Manuscript.RC53Assist.QuadraticDescent
open ZInQ.Manuscript.SelmerTwoPower TauCeti.ContCohomology ZInQ.Manuscript.RC.KummerMaps
open scoped ZInQ.Manuscript.RC53Assist.CentralBridge

variable (E : WeierstrassCurve ℚ) (k : ℤ) [E.IsElliptic]
  (S : Set (HeightOneSpectrum (𝓞 (QuadraticField k))))
  (hFull : ∀ n : ℕ, FullTorsion (QuadraticField k) S (curveK E k) (2 ^ n))

/-- The value at the point of a `0`-cochain of the inflation. -/
theorem cfun_inflHom_zero (c : (globalTorsCx E k S).X 0) (x : Fin 0 → galK (sqrtK k)) :
    cfun (((inflHom k S E hFull).f 0).hom c) x = inflCoeff k S E hFull (cfun c default) := by
  have h1 : cfun (((inflHom k S E hFull).f 0).hom c) x =
      inflCoeff k S E hFull (cfun c fun i => inflGroupHom k S (x i)) :=
    inflHom_apply k S E hFull 0 c x
  rw [h1, Subsingleton.elim (fun i => inflGroupHom k S (x i)) default]

/-- **Inflation is bijective on `0`-cocycles.** -/
theorem inflHom_cycleMap0_bijective : Function.Bijective (cycleMap0 (inflHom k S E hFull)) := by
  constructor
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ h
    have h1 := congrArg (fun c : {c : contCochain ℤ (galK (sqrtK k)) (TwoPowerCoeff E) 0 //
      contD ℤ _ _ 0 c = 0} => cfun c.1 default) h
    change cfun (((inflHom k S E hFull).f 0).hom x) default =
      cfun (((inflHom k S E hFull).f 0).hom y) default at h1
    rw [cfun_inflHom_zero, cfun_inflHom_zero] at h1
    have h2 := (inflCoeff k S E hFull).injective h1
    apply Subtype.ext
    change x = y
    rw [eq_constCochain x, eq_constCochain y, h2]
  · rintro ⟨c, hc⟩
    have hinv : cfun c default ∈ invariantsSub ℤ (galK (sqrtK k)) (TwoPowerCoeff E) :=
      (contD_zero_eq_zero_iff c).1 hc
    have hinv' := (mem_invariantsSub_iff_inflCoeff_mem k S E hFull
      ((inflCoeff k S E hFull).symm (cfun c default))).2 (by rwa [AddEquiv.apply_symm_apply])
    refine ⟨⟨constCochain ((inflCoeff k S E hFull).symm (cfun c default)), ?_⟩, ?_⟩
    · have h0 := (contD_zero_eq_zero_iff (constCochain (k := ℤ) (G := GKS (QuadraticField k) S)
        ((inflCoeff k S E hFull).symm (cfun c default)))).2 hinv'
      exact h0
    · apply Subtype.ext
      change ((inflHom k S E hFull).f 0).hom
        (constCochain ((inflCoeff k S E hFull).symm (cfun c default))) = c
      rw [eq_constCochain c]
      apply Subtype.ext
      funext x
      exact (cfun_inflHom_zero E k S hFull
        (constCochain ((inflCoeff k S E hFull).symm (cfun c default))) x).trans
        (AddEquiv.apply_symm_apply _ _)

/-- **A `1`-cocycle whose inflation has zero class is a coboundary.** -/
theorem inflHom_exists_d (a : (globalTorsCx E k S).X 1)
    (ha : ((globalTorsCx E k S).d 1 2).hom a = 0)
    (h : cycleClass (inflHom k S E hFull) a ha = 0) :
    ∃ m, ((globalTorsCx E k S).d 0 1).hom m = a := by
  obtain ⟨c, hc⟩ := (kerToH1_eq_zero_iff _).1 h
  have hmem : ((inflHom k S E hFull).f (Int.ofNat 1)).hom a ∈
      contB1 ℤ (galK (sqrtK k)) (TwoPowerCoeff E) := ⟨c, hc⟩
  obtain ⟨m, hm⟩ := mem_contB1_of_inflHom k S E hFull a hmem
  exact ⟨m, hm⟩

/-! ### Selmer membership through the localizations -/

omit [E.IsElliptic] in
/-- **A class with trivial localizations at all finite and real places lies in the Selmer
group.** -/
theorem mem_SelK_of (s : H1 (galK (sqrtK k)) (TwoPowerCoeff E))
    (hfin : ∀ (p : Nat.Primes) (τ : SepEmb ℚ (QpCompletion p)),
      locK (sqrtK k) τ E (inclK (sqrtK k) E s) = 0)
    (hreal : ∀ τ : SepEmb ℚ (RealCompletion ()),
      locK (sqrtK k) τ E (inclK (sqrtK k) E s) = 0) :
    s ∈ selmerK (sqrtK k) E := by
  show inclK (sqrtK k) E s ∈ shaK (sqrtK k) E
  refine ⟨(SelmerStructure.mem_selmerGroup_iff _).2 fun i => ?_,
    (SelmerStructure.mem_selmerGroup_iff _).2 fun τ => ?_⟩
  · exact AddSubgroup.mem_bot.2 (hfin i.1 i.2)
  · exact AddSubgroup.mem_bot.2 (hreal τ)

omit [E.IsElliptic] in
/-- **The localizations of a Selmer class at the finite places are trivial.** -/
theorem locK_eq_zero_of_mem_SelK {s : H1 (galK (sqrtK k)) (TwoPowerCoeff E)}
    (hs : s ∈ selmerK (sqrtK k) E) (p : Nat.Primes) (τ : SepEmb ℚ (QpCompletion p)) :
    locK (sqrtK k) τ E (inclK (sqrtK k) E s) = 0 :=
  AddSubgroup.mem_bot.1 ((SelmerStructure.mem_selmerGroup_iff _).1 hs.1 ⟨p, τ⟩)

/-! ### The local conditions in degree one -/

/-- The crossed homomorphism of `G_{K,S}` attached to a global `1`-cocycle. -/
def globalZ1 (a : (globalTorsCx E k S).X 1) (ha : ((globalTorsCx E k S).d 1 2).hom a = 0) :
    Z1 (GKS (QuadraticField k) S) (twoPowTorsion (QuadraticField k) S (curveK E k)) :=
  ⟨fun g => contFun (k := ℤ) a fun _ => g, mem_Z1_of_d_eq_zero _ ha⟩

/-- The crossed homomorphism of `G_K` attached to the inflation of a global `1`-cocycle. -/
def inflZ1 (a : (globalTorsCx E k S).X 1) (ha : ((globalTorsCx E k S).d 1 2).hom a = 0) :
    Z1 (galK (sqrtK k)) (TwoPowerCoeff E) :=
  ⟨fun σ => contFun (k := ℤ) (((inflHom k S E hFull).f 1).hom a) fun _ => σ,
    mem_Z1_of_d_eq_zero _ (phi_f_one_mem_ker (inflHom k S E hFull) a ha)⟩

theorem cycleClass_inflHom_eq (a : (globalTorsCx E k S).X 1)
    (ha : ((globalTorsCx E k S).d 1 2).hom a = 0) :
    cycleClass (inflHom k S E hFull) a ha = (inflZ1 E k S hFull a ha : H1 _ _) :=
  rfl

theorem inflZ1_apply (a : (globalTorsCx E k S).X 1)
    (ha : ((globalTorsCx E k S).d 1 2).hom a = 0) (σ : galK (sqrtK k)) :
    (((inflZ1 E k S hFull a ha).1 σ : TwoPowerCoeff E) : E.PointCoeff) =
      inflPt k S E ((globalZ1 E k S a ha).1 (inflGroupHom k S σ)).1 :=
  rfl

open scoped Classical in
/-- **The local conditions at `S` give a Selmer class.** For `k < 0` and `S` containing the places
outside which `E` has good reduction, the inflation of a global `1`-cocycle whose restrictions to the places of `S` satisfy the
discrete Kummer condition lies in the Selmer group: at the places of `S` the condition gives a point
coboundary, at the other finite places the curve has good reduction away from `2` and the restriction
is a point coboundary, and the real places do not contribute. -/
theorem inflHom_mem_SelK (hk : k < 0)
    (hgood : ∀ q ∉ S, GoodAt E q)
    (a : (globalTorsCx E k S).X 1) (ha : ((globalTorsCx E k S).d 1 2).hom a = 0)
    (hmem : ∀ v : Places (QuadraticField k) S,
      resOne E k S v a ∈ discreteKummerZ (curveK E k) hFull v.1 ⊔
        contB1 ℤ (Gloc (QuadraticField k) v.1) (ResMod (locMap (QuadraticField k) S v.1)
          (twoPowTorsion (QuadraticField k) S (curveK E k)))) :
    cycleClass (inflHom k S E hFull) a ha ∈ selmerK (sqrtK k) E := by
  rw [cycleClass_inflHom_eq]
  refine mem_SelK_of E k _ (fun p τ => ?_) (fun τ => locK_real_eq_zero hk τ E _)
  rw [locK_inclK_eq_zero_iff (j := ksEmb k S) (jPt := inflPt k S E) (π := inflGroupHom k S)
    (fun σ x => ksEmb_galS k S σ x) (fun _ _ _ => ⟨_, rfl⟩) (globalZ1 E k S a ha)
    (inflZ1 E k S hFull a ha) (inflZ1_apply E k S hFull a ha)]
  rcases em (placeOf k p τ ∈ S) with hw | hw
  · obtain ⟨Q, hQ⟩ := isPtCoboundary_of_mem_sup (curveK E k) hFull (placeOf k p τ)
      (hmem ⟨placeOf k p τ, hw⟩)
    exact ⟨Q, fun σ => hQ σ⟩
  · obtain ⟨hint, hΔ, h2⟩ := hgood _ hw
    have : HasFullTwoTorsion (QuadraticField k) S (curveK E k) := ⟨hFull⟩
    exact P5b_fwd (placeOf k p τ) hw hint hΔ h2 (globalZ1 E k S a ha).1
      (mem_Z1_iff.1 (globalZ1 E k S a ha).2).1
      (fun g h => by rw [(mem_Z1_iff.1 (globalZ1 E k S a ha).2).2 g h, add_comm])

open scoped Classical in
/-- **The local condition at a place of `S` from local triviality.** If the restriction of a
global crossed homomorphism to the place is a point coboundary, its cochain satisfies the discrete
Kummer condition there. -/
theorem resOne_mem_of_exists (a : (globalTorsCx E k S).X 1)
    (ha : ((globalTorsCx E k S).d 1 2).hom a = 0) (w : HeightOneSpectrum (𝓞 (QuadraticField k)))
    (hw : w ∈ S)
    (hQ : ∃ Q, ∀ σ : Gloc (QuadraticField k) w, compPt (curveK E k) w
      ((globalZ1 E k S a ha).1 (locMap (QuadraticField k) S w σ)).1 = σ • Q - Q) :
    resOne E k S ⟨w, hw⟩ a ∈ discreteKummerZ (curveK E k) hFull w ⊔
      contB1 ℤ (Gloc (QuadraticField k) w) (ResMod (locMap (QuadraticField k) S w)
        (twoPowTorsion (QuadraticField k) S (curveK E k))) := by
  obtain ⟨Q, hQ⟩ := hQ
  exact mem_sup_of_isPtCoboundary (curveK E k) hFull w ⟨Q, fun σ => hQ σ⟩

open scoped Classical in
/-- **A Selmer cocycle inflated from `G_{K,S}` is locally a point coboundary** at every finite
place, read through the descended cocycle. -/
theorem exists_ptCoboundary_of_mem_SelK
    (z : Z1 (galK (sqrtK k)) (TwoPowerCoeff E))
    (hs : (z : H1 (galK (sqrtK k)) (TwoPowerCoeff E)) ∈ selmerK (sqrtK k) E)
    (α : Z1 (GKS (QuadraticField k) S) (twoPowTorsion (QuadraticField k) S (curveK E k)))
    (hα : ∀ σ, (z : galK (sqrtK k) → TwoPowerCoeff E) σ =
      inflCoeff k S E hFull ((α : GKS (QuadraticField k) S → _) (inflGroupHom k S σ)))
    (v : HeightOneSpectrum (𝓞 (QuadraticField k)))
    (ha : ((globalTorsCx E k S).d 1 2).hom (cocycleCochain α : (globalTorsCx E k S).X 1) = 0) :
    ∃ Q, ∀ σ : Gloc (QuadraticField k) v, compPt (curveK E k) v
      ((globalZ1 E k S (cocycleCochain α) ha).1 (locMap (QuadraticField k) S v σ)).1 =
        σ • Q - Q := by
  have hz : inflZ1 E k S hFull (cocycleCochain α) ha = z :=
    Subtype.ext (funext fun σ => (hα σ).symm)
  obtain ⟨p, hp⟩ := exists_prime_mem v
  obtain ⟨τ, rfl⟩ := exists_placeOf_eq k p v hp
  have hloc := locK_eq_zero_of_mem_SelK E k hs p τ
  rw [← hz] at hloc
  exact (locK_inclK_eq_zero_iff (j := ksEmb k S) (jPt := inflPt k S E) (π := inflGroupHom k S)
    (fun σ x => ksEmb_galS k S σ x) (fun _ _ _ => ⟨_, rfl⟩) (globalZ1 E k S _ ha)
    (inflZ1 E k S hFull _ ha) (inflZ1_apply E k S hFull _ ha)).1 hloc

open scoped Classical in
/-- **A Selmer cocycle inflated from `G_{K,S}` comes from a cycle of the discrete Kummer cone.**
The cocycle of `G_{K,S}` satisfies the discrete Kummer condition at the places of `S` because the
class is locally trivial there. -/
theorem inflHom_exists_cycle_of_cocycle
    (z : Z1 (galK (sqrtK k)) (TwoPowerCoeff E))
    (hs : (z : H1 (galK (sqrtK k)) (TwoPowerCoeff E)) ∈ selmerK (sqrtK k) E)
    (α : Z1 (GKS (QuadraticField k) S) (twoPowTorsion (QuadraticField k) S (curveK E k)))
    (hα : ∀ σ, (z : galK (sqrtK k) → TwoPowerCoeff E) σ =
      inflCoeff k S E hFull ((α : GKS (QuadraticField k) S → _) (inflGroupHom k S σ))) :
    ∃ a ha, (∀ v : Places (QuadraticField k) S,
        resOne E k S v a ∈ discreteKummerZ (curveK E k) hFull v.1 ⊔
          contB1 ℤ (Gloc (QuadraticField k) v.1) (ResMod (locMap (QuadraticField k) S v.1)
            (twoPowTorsion (QuadraticField k) S (curveK E k)))) ∧
        cycleClass (inflHom k S E hFull) a ha = (z : H1 (galK (sqrtK k)) (TwoPowerCoeff E)) := by
  have ha : ((globalTorsCx E k S).d 1 2).hom (cocycleCochain α : (globalTorsCx E k S).X 1) = 0 :=
    cocycleCochain_d_zero α
  have hz : inflZ1 E k S hFull (cocycleCochain α) ha = z :=
    Subtype.ext (funext fun σ => (hα σ).symm)
  refine ⟨cocycleCochain α, ha, fun v => resOne_mem_of_exists E k S hFull _ ha v.1 v.2
    (exists_ptCoboundary_of_mem_SelK E k S hFull z hs α hα v.1 ha), ?_⟩
  exact (cycleClass_inflHom_eq E k S hFull (cocycleCochain α) ha).trans
    (congrArg (fun w : Z1 (galK (sqrtK k)) (TwoPowerCoeff E) =>
      (w : H1 (galK (sqrtK k)) (TwoPowerCoeff E))) hz)

omit [E.IsElliptic] in
/-- Every continuous cohomology class is the class of a crossed homomorphism. -/
theorem exists_Z1_eq (s : H1 (galK (sqrtK k)) (TwoPowerCoeff E)) :
    ∃ z : Z1 (galK (sqrtK k)) (TwoPowerCoeff E),
      (z : H1 (galK (sqrtK k)) (TwoPowerCoeff E)) = s := by
  obtain ⟨c, rfl⟩ := kerToH1_surjective (k := ℤ) s
  exact ⟨⟨fun g => contFun (k := ℤ) c.1 fun _ => g, mem_Z1_of_d_eq_zero _ c.2⟩, rfl⟩

open scoped Classical in
/-- **Every Selmer class is the inflation of a cocycle satisfying the local conditions at `S`**,
given that every Selmer cocycle descends to `G_{K,S}`. -/
theorem inflHom_exists_cycle
    (hdesc : ∀ z : Z1 (galK (sqrtK k)) (TwoPowerCoeff E),
      (z : H1 (galK (sqrtK k)) (TwoPowerCoeff E)) ∈ selmerK (sqrtK k) E →
      ∃ α : Z1 (GKS (QuadraticField k) S) (twoPowTorsion (QuadraticField k) S (curveK E k)),
        ∀ σ, (z : galK (sqrtK k) → TwoPowerCoeff E) σ =
          inflCoeff k S E hFull ((α : GKS (QuadraticField k) S → _) (inflGroupHom k S σ)))
    (s : H1 (galK (sqrtK k)) (TwoPowerCoeff E)) (hs : s ∈ selmerK (sqrtK k) E) :
    ∃ a ha, (∀ v : Places (QuadraticField k) S,
        resOne E k S v a ∈ discreteKummerZ (curveK E k) hFull v.1 ⊔
          contB1 ℤ (Gloc (QuadraticField k) v.1) (ResMod (locMap (QuadraticField k) S v.1)
            (twoPowTorsion (QuadraticField k) S (curveK E k)))) ∧
        cycleClass (inflHom k S E hFull) a ha = s :=
  (exists_Z1_eq E k s).elim fun z hzs =>
    have hs' : (z : H1 (galK (sqrtK k)) (TwoPowerCoeff E)) ∈ selmerK (sqrtK k) E := by
      rw [hzs]
      exact hs
    (hdesc z hs').elim fun α hα =>
      (inflHom_exists_cycle_of_cocycle E k S hFull z hs' α hα).elim fun a h =>
        h.elim fun ha h' => ⟨a, ha, h'.1, h'.2.trans hzs⟩

open scoped Classical in
/-- **The coefficient comparison for `E` over `ℚ(√k)`, from unramifiedness of Selmer classes.**
For `k < 0` and a finite set `S` of places outside which `E` has good reduction, if every Selmer cocycle is
killed by the inertia groups at the places outside `S`, the inflation map gives a
`KummerCoefficientComparison`. -/
def kummerCoefficientComparisonOfUnramified (hk : k < 0) (hS : S.Finite)
    (hgood : ∀ q ∉ S, GoodAt E q)
    (hunr : ∀ z : Z1 (galK (sqrtK k)) (TwoPowerCoeff E),
      (z : H1 (galK (sqrtK k)) (TwoPowerCoeff E)) ∈ selmerK (sqrtK k) E →
      ∀ q ∉ S, ∀ g : Gloc (QuadraticField k) q, urRes (QuadraticField k) q g = 1 →
        (z : galK (sqrtK k) → TwoPowerCoeff E)
          ((galKEquiv k).symm (decompMap (QuadraticField k) q g)) = 0) :
    KCC E k S hFull :=
  kummerCoefficientComparisonOfInflation hS (inflHom k S E hFull)
    (inflHom_cycleMap0_bijective E k S hFull) (inflHom_exists_d E k S hFull)
    (fun a ha hmem => inflHom_mem_SelK E k S hFull hk hgood a ha hmem)
    (inflHom_exists_cycle E k S hFull fun z hz =>
      exists_inflation_of_unramified k S E hFull z (hunr z hz))

/-- **The coefficient comparison for `E` over `ℚ(√k)`.** For `k < 0` and a finite set `S` of
places of `K = ℚ(√k)` outside which `E` has good reduction, with full two-power torsion of `E` over
`K_S`, the inflation map gives a `KummerCoefficientComparison`. -/
def kummerCoefficientComparisonEll (hk : k < 0) (hS : S.Finite)
    (hgood : ∀ q ∉ S, GoodAt E q) :
    KCC E k S hFull :=
  kummerCoefficientComparisonOfUnramified E k S hFull hk hS hgood
    fun z hz q hq g hg => selmer_unramified z hz q (hgood q hq) g hg

/-- **The signed coefficient comparison for `E_t` over `ℚ(√k)`**, the target of G-C's P6-b. Take
`k < 0`, a finite `S` outside which `curve t` has good reduction, and full two-power torsion over
`K_S`. This is the generic producer at `E = curve t`, read in `KummerCoefficientComparisonSigned`,
which has the same three fields. Kind: definition (PROVED construction). -/
def kummerCoefficientComparisonSigned (t : ℚ) (k : ℤ) [(curve t).IsElliptic]
    (S : Set (HeightOneSpectrum (𝓞 (QuadraticField k))))
    (hFull : ∀ n : ℕ, FullTorsion (QuadraticField k) S
      ((curve t).baseChange (QuadraticField k)) (2 ^ n))
    (hk : k < 0) (hS : S.Finite) (hgood : ∀ q ∉ S, GoodAt (curve t) q) :
    ZInQ.Manuscript.RC.KummerCoefficientComparisonSigned t k S hFull :=
  let I := kummerCoefficientComparisonEll (curve t) k S hFull hk hS hgood
  ⟨I.finite_support, I.comparison, I.quasiIso⟩

end ZInQ.Manuscript.RC53Assist.CentralBridge.Gen
