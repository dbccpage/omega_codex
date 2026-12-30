import Gln.Reciprocity.RegularWeight.Schemes.OrdinaryLocusCover.Defs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.EtaleCohomology.BlowupTowers.CountingDivisibility
import Gln.Functoriality.SmallRank.EtaleCohomology.BlowupTowers.IntegralPushforwardStalks
import Gln.Functoriality.SmallRank.Schemes.GeometricFibreCompactification.Statement
import Gln.Functoriality.SmallRank.EtaleCohomology.BlowupTowers.RegularPairsDepthTwo
import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.ReversedPolynomial
import Gln.Functoriality.SmallRank.Schemes.GeometricFibreCompactification.IntegralityLocalisation
section
open CategoryTheory Limits AlgebraicGeometry
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt)
noncomputable section
namespace UnitaryCusps
namespace FiniteAlgebraContraction
open UniformisedCompactification (IsRingBaseChange)
open EtaleDuality.EtaleHenselLifting (spm_comp_spm₂ specMap_injective₉ exists_specMap_eq₂)
open EtaleDuality.ZeroLocusPreimage (specMap_preimage_compl_zeroLocus zeroLocus_map_eq_of_radical)

def LocBij {P E : Type} [CommRing P] [CommRing E] (θ : P →+* E) (a : P) : Prop :=
  (∀ y, ∃ (N : ℕ) (x : P), θ x = θ a ^ N * y) ∧ ∀ x, θ x = 0 → ∃ N : ℕ, a ^ N * x = 0

theorem LocBij.isLoc {P E : Type} [CommRing P] [CommRing E] {θ : P →+* E} {a : P} (h : LocBij θ a) :
    letI := ((algebraMap E (Localization.Away (θ a))).comp θ).toAlgebra
    IsLocalization.Away a (Localization.Away (θ a)) := by
  let _ := ((algebraMap E (Localization.Away (θ a))).comp θ).toAlgebra
  have hm : ∀ x : P, algebraMap P (Localization.Away (θ a)) x = algebraMap E _ (θ x) := fun _ => rfl
  refine IsLocalization.Away.mk a ?_ ?_ ?_
  · rw [hm]; exact IsLocalization.Away.algebraMap_isUnit (θ a)
  · intro z
    obtain ⟨n, y, hy⟩ := IsLocalization.Away.surj (θ a) z
    obtain ⟨N, x, hx⟩ := h.1 y
    refine ⟨n + N, x, ?_⟩
    rw [hm, hm, hx, map_mul, ← hy, map_pow]
    ring
  · intro x y hxy
    rw [hm, hm] at hxy
    obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (θ a) hxy
    obtain ⟨N, hN⟩ := h.2 (a ^ n * (x - y)) (by rw [map_mul, map_pow, map_sub, mul_sub, hn, sub_self])
    refine ⟨N + n, ?_⟩
    rw [← sub_eq_zero, ← hN]
    ring

theorem LocBij.uniq {P E Ω : Type} [CommRing P] [CommRing E] [Field Ω] {θ : P →+* E} {a : P} (h : LocBij θ a)
    {z z' : E →+* Ω} (hz : z (θ a) ≠ 0) (e : z.comp θ = z'.comp θ) : z = z' := by
  ext y
  obtain ⟨N, x, hx⟩ := h.1 y
  have e1 : z (θ x) = z' (θ x) := RingHom.congr_fun e x
  have e2 : z (θ a) = z' (θ a) := RingHom.congr_fun e a
  rw [hx, map_mul, map_mul, map_pow, map_pow, ← e2] at e1
  exact mul_left_cancel₀ (pow_ne_zero N hz) e1

theorem LocBij.extend {P E Ω : Type} [CommRing P] [CommRing E] [Field Ω] {θ : P →+* E} {a : P} (h : LocBij θ a)
    {w : P →+* Ω} (hw : w a ≠ 0) : ∃ z : E →+* Ω, z.comp θ = w := by
  let _ := ((algebraMap E (Localization.Away (θ a))).comp θ).toAlgebra
  have := h.isLoc
  have hu : IsUnit (w a) := hw.isUnit
  refine ⟨(IsLocalization.Away.lift (S := Localization.Away (θ a)) a hu).comp (algebraMap E _), ?_⟩
  exact IsLocalization.Away.lift_comp (S := Localization.Away (θ a)) a hu

theorem LocBij.card {P E D Ω : Type} [CommRing P] [CommRing E] [CommRing D] [Field Ω] {θ : P →+* E} {d : D →+* P}
    {b : D} (h : LocBij θ (d b)) (y : D →+* Ω) (hy : y b ≠ 0) :
    Nat.card {z : Sp Ω ⟶ Sp E // z ≫ specMapOfRingHom₂ (θ.comp d) = specMapOfRingHom₂ y} = Nat.card {w : Sp Ω ⟶ Sp P // w ≫ specMapOfRingHom₂ d = specMapOfRingHom₂ y} := by
  refine Nat.card_congr (Equiv.ofBijective
    (fun z => ⟨z.1 ≫ specMapOfRingHom₂ θ, by rw [Category.assoc, spm_comp_spm₂]; exact z.2⟩) ⟨?_, ?_⟩)
  · rintro ⟨z, hz⟩ ⟨z', hz'⟩ e
    obtain ⟨z, rfl⟩ := exists_specMap_eq₂ z
    obtain ⟨z', rfl⟩ := exists_specMap_eq₂ z'
    have e1 : specMapOfRingHom₂ z ≫ specMapOfRingHom₂ θ = specMapOfRingHom₂ z' ≫ specMapOfRingHom₂ θ := congrArg Subtype.val e
    rw [spm_comp_spm₂, spm_comp_spm₂] at e1
    have hz2 := hz
    rw [spm_comp_spm₂] at hz2
    have e2 : z (θ (d b)) = y b := RingHom.congr_fun (specMap_injective₉ hz2) b
    have e3 : z = z' := h.uniq (by rw [e2]; exact hy) (specMap_injective₉ e1)
    subst e3
    rfl
  · rintro ⟨w, hw⟩
    obtain ⟨w, rfl⟩ := exists_specMap_eq₂ w
    have hw2 := hw
    rw [spm_comp_spm₂] at hw2
    have e2 : w (d b) = y b := RingHom.congr_fun (specMap_injective₉ hw2) b
    obtain ⟨z, hz⟩ := h.extend (w := w) (by rw [e2]; exact hy)
    refine ⟨⟨specMapOfRingHom₂ z, ?_⟩, Subtype.ext ?_⟩
    · rw [spm_comp_spm₂, ← RingHom.comp_assoc, hz, hw2]
    · change specMapOfRingHom₂ z ≫ specMapOfRingHom₂ θ = specMapOfRingHom₂ w
      rw [spm_comp_spm₂, hz]

theorem pt_mem {D Ω : Type} [CommRing D] [Field Ω] (y : D →+* Ω) (b : D) :
    b ∈ (show PrimeSpectrum D from specMapOfRingHom₂ y (IsLocalRing.closedPoint Ω)).asIdeal ↔ y b = 0 := by
  change y b ∈ IsLocalRing.maximalIdeal Ω ↔ _
  rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]

theorem exists_gen {D : Type} [CommRing D] (S : Set D) (p : PrimeSpectrum D)
    (hp : p ∈ (PrimeSpectrum.zeroLocus ((Ideal.span S : Ideal D) : Set D))ᶜ) : ∃ g ∈ S, g ∉ p.asIdeal := by
  by_contra hn
  push Not at hn
  apply hp
  rw [PrimeSpectrum.zeroLocus_span]
  exact hn

set_option backward.isDefEq.respectTransparency.types false in
theorem etale_loc {P E D : Type} [CommRing P] [CommRing E] [CommRing D] (θ : P →+* E) (d : D →+* P) (S : Set D)
    (h : ∀ b ∈ S, LocBij θ (d b)) (W : (Sp D).Opens)
    (hW : (W : Set (Sp D)) = (PrimeSpectrum.zeroLocus ((Ideal.span S : Ideal D) : Set D))ᶜ)
    (hd : Etale (specMapOfRingHom₂ d ∣_ W)) : Etale (specMapOfRingHom₂ (θ.comp d) ∣_ W) := by
  have hmem : ∀ (x : PrimeSpectrum D), x ∈ (W : Set (Sp D)) ↔ ∃ g ∈ S, g ∉ x.asIdeal := fun x => by
    rw [hW]
    refine ⟨exists_gen S x, ?_⟩
    rintro ⟨g, hg, hx⟩ hz
    exact hx (hz (Ideal.subset_span hg))
  apply UniformisedCompactification.QuasiAffineCovers.etale_restr
  refine UniformisedCompactification.QuasiAffineCovers.src_local _ _ (fun g : S => (PrimeSpectrum.basicOpen (θ (d g)) : (Sp E).Opens)) ?_ fun g => ?_
  · ext x
    rw [SetLike.mem_coe, SetLike.mem_coe]
    erw [TopologicalSpace.Opens.mem_iSup]
    change (∃ g : S, x ∈ PrimeSpectrum.basicOpen (θ (d g))) ↔ specMapOfRingHom₂ (θ.comp d) x ∈ (W : Set (Sp D))
    refine Iff.trans ?_ (hmem _).symm
    exact ⟨fun ⟨g, hg⟩ => ⟨g, g.2, hg⟩, fun ⟨g, hg, hx⟩ => ⟨⟨g, hg⟩, hx⟩⟩
  · refine UniformisedCompactification.QuasiAffineCovers.etale_basicOpen (S := Localization.Away (θ (d g))) _ _ ?_
    let _ := ((algebraMap E (Localization.Away (θ (d g)))).comp θ).toAlgebra
    have := (h g g.2).isLoc
    have ho : IsOpenImmersion (specMapOfRingHom₂ ((algebraMap E (Localization.Away (θ (d g)))).comp θ)) :=
      IsOpenImmersion.of_isLocalization (S := Localization.Away (θ (d g))) (d g)
    have hr : Set.range (specMapOfRingHom₂ ((algebraMap E (Localization.Away (θ (d g)))).comp θ)) ⊆
        Set.range (specMapOfRingHom₂ d ⁻¹ᵁ W).ι := by
      rintro _ ⟨x, rfl⟩
      rw [Scheme.Opens.range_ι]
      change specMapOfRingHom₂ d _ ∈ (W : Set (Sp D))
      refine (hmem _).2 ⟨g, g.2, fun hx => ?_⟩
      change algebraMap E (Localization.Away (θ (d g))) (θ (d g)) ∈ x.asIdeal at hx
      exact x.2.ne_top (Ideal.eq_top_of_isUnit_mem _ hx (IsLocalization.Away.algebraMap_isUnit (θ (d g))))
    have e : specMapOfRingHom₂ (algebraMap E (Localization.Away (θ (d g)))) ≫ specMapOfRingHom₂ (θ.comp d) =
        IsOpenImmersion.lift _ _ hr ≫ (specMapOfRingHom₂ d ∣_ W) ≫ W.ι := by
      rw [morphismRestrict_ι, ← Category.assoc, IsOpenImmersion.lift_fac, spm_comp_spm₂, spm_comp_spm₂, RingHom.comp_assoc]
    change Etale (specMapOfRingHom₂ _ ≫ _)
    rw [e]
    infer_instance

theorem henselianContraction_transfer {l : ℕ} {R E P : Type} [CommRing R] [CommRing E] [CommRing P] {S : Set R} {h : R}
    {φ : R →+* R} (c : HenselianContraction l (Ideal.span S) h φ) (e : R →+* E) (he : e.Finite) (e₂ : R →+* P) (d₂ : E →+* P)
    (sq : IsRingBaseChange φ e e₂ d₂) (θ : P →+* E) (hθ : θ.comp e₂ = e) (hb : ∀ g ∈ S, LocBij θ (e₂ (φ g))) :
    HenselianContraction l ((Ideal.span S).map e) (e h) (θ.comp d₂) := by
  have w : e₂.comp φ = d₂.comp e := congrArg CommRingCat.Hom.hom sq.w
  have w' : ∀ g, d₂ (e g) = e₂ (φ g) := fun g => (RingHom.congr_fun w g).symm
  have hc : (θ.comp d₂).comp e = e.comp φ := by rw [RingHom.comp_assoc, ← w, ← RingHom.comp_assoc, hθ]
  have hc' : ∀ g, θ (d₂ (e g)) = e (φ g) := fun g => RingHom.congr_fun hc g
  have pb : IsPullback (specMapOfRingHom₂ e₂) (specMapOfRingHom₂ d₂) (specMapOfRingHom₂ φ) (specMapOfRingHom₂ e) := isPullback_SpecMap_of_isPushout _ _ _ _ sq
  have hS : (Ideal.span S).map e = Ideal.span (e '' S) := Ideal.map_span _ _
  have hb' : ∀ b ∈ e '' S, LocBij θ (d₂ b) := by
    rintro _ ⟨g, hg, rfl⟩
    rw [w']; exact hb g hg
  have hcard : ∀ y : GPt (Sp E), y.pt ∈ (PrimeSpectrum.zeroLocus (((Ideal.span S).map e : Ideal E) : Set E))ᶜ →
      Nat.card {z : Sp y.Ω ⟶ Sp E // z ≫ specMapOfRingHom₂ (θ.comp d₂) = y.x} =
        Nat.card {z : Sp y.Ω ⟶ Sp R // z ≫ specMapOfRingHom₂ φ = (y.map (specMapOfRingHom₂ e)).x} := by
    rintro ⟨Ω, x⟩ hy
    obtain ⟨x, rfl⟩ := exists_specMap_eq₂ x
    rw [hS] at hy
    obtain ⟨b, hb1, hb2⟩ := exists_gen _ _ hy
    exact ((hb' b hb1).card x fun h0 => hb2 ((pt_mem x b).2 h0)).trans (EtaleDuality.PrimeToEllEtaleDegree.card_fib pb _)
  have hpt : ∀ y : GPt (Sp E), y.pt ∈ (PrimeSpectrum.zeroLocus (((Ideal.span S).map e : Ideal E) : Set E))ᶜ →
      (y.map (specMapOfRingHom₂ e)).pt ∈ (PrimeSpectrum.zeroLocus ((Ideal.span S : Ideal R) : Set R))ᶜ := by
    intro y hy
    rw [← specMap_preimage_compl_zeroLocus] at hy
    exact hy
  let U : (Sp R).Opens := ⟨(PrimeSpectrum.zeroLocus ((Ideal.span S : Ideal R) : Set R))ᶜ,
    (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl⟩
  obtain ⟨hU1, hU2⟩ := c.etp.2 U rfl
  refine ⟨?_, ?_, ?_, ⟨?_, fun W hW => ⟨?_, fun y hy => ?_⟩⟩, fun y y' hy hy' => ?_⟩
  · intro a ha
    have : θ (d₂ a) ∈ Ideal.span ((fun g => e (φ g)) '' S) := by
      have h1 := Ideal.mem_map_of_mem (θ.comp d₂) ha
      rw [Ideal.map_map, hc, Ideal.map_span] at h1
      exact h1
    refine EtaleDuality.stInt.span _ 2 _ ?_ _ this
    rintro _ ⟨g, hg, rfl⟩
    exact EtaleDuality.stInt.map e _ _ 2 _ le_rfl (c.int g (Ideal.subset_span hg))
  · rw [Ideal.map_map, hc, ← Ideal.map_map]
    exact (Ideal.map_mono c.rad).trans (Ideal.map_radical_le e)
  · change Associated (θ (d₂ (e h))) _
    rw [hc']
    exact c.ass.map e
  · rw [IsFinite.SpecMap_iff]
    have hφ : φ.Finite := (IsFinite.SpecMap_iff _).1 c.etp.1
    have : ((θ.comp d₂).comp e).Finite := by rw [hc]; exact he.comp hφ
    exact RingHom.Finite.of_comp_finite this
  · refine etale_loc θ d₂ (e '' S) hb' W (by rw [← hS]; exact hW) (EtaleDuality.PrimeToEllEtaleDegree.etale_sub pb U hU1 W fun x hx => ?_)
    exact (Set.ext_iff.1 (hW.trans (specMap_preimage_compl_zeroLocus e _).symm) x).1 hx
  · have hy' := (Set.ext_iff.1 hW y.pt).1 hy
    rw [hcard y hy']
    exact hU2 _ (hpt y hy')
  · rw [hcard y hy, hcard y' hy']
    exact c.cst _ _ (hpt y hy) (hpt y' hy')

end FiniteAlgebraContraction
end UnitaryCusps
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt)
noncomputable section
namespace UnitaryCusps
namespace FiniteAlgebraContraction
open UniformisedCompactification (IsRingBaseChange)
open EtaleDuality.EtaleHenselLifting (spm_comp_spm₂ specMap_injective₉ exists_specMap_eq₂)
open EtaleDuality.ZeroLocusPreimage (specMap_preimage_compl_zeroLocus zeroLocus_map_eq_of_radical)

theorem periodic {α β : Type} [Finite β] (c : α → β) (f : α → α) (hf : Function.Surjective f)
    (hc : ∀ x y, c x = c y → c (f x) = c (f y)) : ∃ n : ℕ, 0 < n ∧ ∀ x, c (f^[n] x) = c x := by
  let τ : Set.range c → Set.range c := fun b => ⟨c (f b.2.choose), _, rfl⟩
  have hτ : ∀ x, τ ⟨c x, x, rfl⟩ = ⟨c (f x), _, rfl⟩ := fun x =>
    Subtype.ext (hc _ _ (Exists.choose_spec (⟨x, rfl⟩ : c x ∈ Set.range c)))
  have hs : Function.Surjective τ := by
    rintro ⟨_, y, rfl⟩
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨_, hτ x⟩
  let σ : Equiv.Perm (Set.range c) := Equiv.ofBijective τ (Finite.surjective_iff_bijective.1 hs)
  have hk : ∀ (k : ℕ) x, (σ ^ k) ⟨c x, x, rfl⟩ = ⟨c (f^[k] x), _, rfl⟩ := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [pow_succ, Equiv.Perm.mul_apply, Function.iterate_succ_apply, ← ih]
      exact congrArg _ (hτ x)
  refine ⟨orderOf σ, orderOf_pos σ, fun x => ?_⟩
  have := hk (orderOf σ) x
  rw [pow_orderOf_eq_one] at this
  exact (congrArg Subtype.val this).symm

variable {l : ℕ} {E : Type} [CommRing E] {J : Ideal E} {h : E} {ψ : E →+* E}

theorem pre_iff (c : HenselianContraction l J h ψ) (Q : PrimeSpectrum E) :
    PrimeSpectrum.comap ψ Q ∈ (PrimeSpectrum.zeroLocus (J : Set E))ᶜ ↔
      Q ∈ (PrimeSpectrum.zeroLocus (J : Set E))ᶜ := by
  have hr : J.map ψ ≤ J.radical :=
    Ideal.map_le_of_le_comap fun a ha => EtaleDuality.stInt.rad J 2 (ψ a) (by norm_num) (c.int a ha)
  have := Set.ext_iff.1 (specMap_preimage_compl_zeroLocus ψ J) Q
  rw [zeroLocus_map_eq_of_radical J ψ c.rad hr] at this
  exact this

theorem surj_off (c : HenselianContraction l J h ψ) (P : PrimeSpectrum E) (hP : P ∈ (PrimeSpectrum.zeroLocus (J : Set E))ᶜ) :
    ∃ Q, PrimeSpectrum.comap ψ Q = P := by
  let Ω := AlgebraicClosure P.asIdeal.ResidueField
  let x : E →+* Ω := (algebraMap P.asIdeal.ResidueField Ω).comp (algebraMap E P.asIdeal.ResidueField)
  have hx : specMapOfRingHom₂ x (IsLocalRing.closedPoint Ω) = P := by
    refine PrimeSpectrum.ext (Ideal.ext fun b => (pt_mem x b).trans ?_)
    change algebraMap P.asIdeal.ResidueField Ω (algebraMap E P.asIdeal.ResidueField b) = 0 ↔ _
    rw [map_eq_zero, Ideal.algebraMap_residueField_eq_zero]
  let U : (Sp E).Opens := ⟨(PrimeSpectrum.zeroLocus (J : Set E))ᶜ, (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl⟩
  have hn := (c.etp.2 U rfl).2 ⟨Ω, specMapOfRingHom₂ x⟩ (by
    change specMapOfRingHom₂ x (IsLocalRing.closedPoint Ω) ∈ U
    rw [hx]; exact hP)
  have h0 : Nat.card {z : Sp Ω ⟶ Sp E // z ≫ specMapOfRingHom₂ ψ = specMapOfRingHom₂ x} ≠ 0 := fun e => hn (e ▸ dvd_zero l)
  obtain ⟨z, hz⟩ := (Nat.card_ne_zero.1 h0).1
  refine ⟨z (IsLocalRing.closedPoint Ω), ?_⟩
  refine Eq.trans ?_ hx
  rw [← hz]
  rfl

theorem idem_mem {ε x : E} [IsLocalRing (E ⧸ Ideal.span {1 - ε})] (hx : IsIdempotentElem x)
    (Q Q' : PrimeSpectrum E) (hQ : 1 - ε ∈ Q.asIdeal) (hQ' : 1 - ε ∈ Q'.asIdeal) (hm : x ∈ Q.asIdeal) :
    x ∈ Q'.asIdeal := by
  rcases EtaleDuality.TensorIdempotentLocal.idem_local (hx.map (Ideal.Quotient.mk (Ideal.span {1 - ε}))) with h0 | h1
  · exact (Ideal.span_singleton_le_iff_mem _).2 hQ' (Ideal.Quotient.eq_zero_iff_mem.1 h0)
  · have h2 : x - 1 ∈ Q.asIdeal := (Ideal.span_singleton_le_iff_mem _).2 hQ (Ideal.Quotient.eq.1 h1)
    have h3 : (1 : E) ∈ Q.asIdeal := by simpa using Q.asIdeal.sub_mem hm h2
    exact absurd ((Ideal.eq_top_iff_one _).2 h3) Q.2.ne_top

theorem one_sub_mem {ε : E} (hε : IsIdempotentElem ε) (Q : PrimeSpectrum E) (hQ : ε ∉ Q.asIdeal) :
    1 - ε ∈ Q.asIdeal :=
  (Q.2.mem_or_mem (show ε * (1 - ε) ∈ Q.asIdeal by
    rw [mul_sub, mul_one, hε.eq, sub_self]; exact Q.asIdeal.zero_mem)).resolve_left hQ

theorem exists_stab (c : HenselianContraction l J h ψ) {M : Type} [Fintype M] (e : M → E) (he : CompleteOrthogonalIdempotents e)
    (hl : ∀ m, IsLocalRing (E ⧸ Ideal.span {1 - e m})) : ∃ n : ℕ, 0 < n ∧
      ∀ Q ∈ (PrimeSpectrum.zeroLocus (J : Set E))ᶜ, ∀ j, (ψ ^ n) (e j) ∈ Q.asIdeal ↔ e j ∈ Q.asIdeal := by
  let α := {Q : PrimeSpectrum E // Q ∈ (PrimeSpectrum.zeroLocus (J : Set E))ᶜ}
  let f : α → α := fun Q => ⟨PrimeSpectrum.comap ψ Q.1, (pre_iff c _).2 Q.2⟩
  have hf : Function.Surjective f := by
    rintro ⟨P, hP⟩
    obtain ⟨Q, rfl⟩ := surj_off c P hP
    exact ⟨⟨Q, (pre_iff c _).1 hP⟩, rfl⟩
  obtain ⟨n, hn, H⟩ := periodic (fun (Q : α) (j : M) => e j ∈ Q.1.asIdeal) f hf (by
    intro Q Q' hQ
    obtain ⟨m, hm⟩ : ∃ m, e m ∉ Q.1.asIdeal := by
      by_contra hn
      push Not at hn
      have h1 : ∑ m, e m ∈ Q.1.asIdeal := Ideal.sum_mem _ fun m _ => hn m
      rw [he.complete] at h1
      exact Q.1.2.ne_top ((Ideal.eq_top_iff_one _).2 h1)
    have hm' : e m ∉ Q'.1.asIdeal := fun h' => hm ((congrFun hQ m).mpr h')
    have := hl m
    have a := one_sub_mem (he.idem m) _ hm
    have b := one_sub_mem (he.idem m) _ hm'
    funext j
    exact propext ⟨idem_mem ((he.idem j).map ψ) _ _ a b, idem_mem ((he.idem j).map ψ) _ _ b a⟩)
  have hk : ∀ (k : ℕ) (Q : α) (x : E), x ∈ (f^[k] Q).1.asIdeal ↔ (ψ ^ k) x ∈ Q.1.asIdeal := by
    intro k
    induction k with
    | zero => intro Q x; rfl
    | succ k ih =>
      intro Q x
      rw [Function.iterate_succ_apply', pow_succ]
      exact ih Q (ψ x)
  refine ⟨n, hn, fun Q hQ j => ?_⟩
  rw [← hk n ⟨Q, hQ⟩]
  exact (congrFun (H ⟨Q, hQ⟩) j).to_iff

theorem henselianContraction_id (l : ℕ) (J : Ideal E) (h : E) (hJ : ∀ Q : PrimeSpectrum E, J ≤ Q.asIdeal) :
    HenselianContraction l J h (RingHom.id E) := by
  have hv : ∀ y : GPt (Sp E), y.pt ∉ (PrimeSpectrum.zeroLocus (J : Set E))ᶜ := fun y hy => hy (hJ _)
  have e : specMapOfRingHom₂ (RingHom.id E) = 𝟙 _ := Spec.map_id _
  refine ⟨fun a ha => ?_, ?_, Associated.refl _, ⟨?_, fun W hW => ⟨?_, fun y hy => ?_⟩⟩, fun y y' hy => (hv y hy).elim⟩
  · obtain ⟨n, hn⟩ : IsNilpotent a := nilpotent_iff_mem_prime.2 fun Q hQ => hJ ⟨Q, hQ⟩ ha
    refine IsIntegral.of_pow (Nat.succ_pos n) ?_
    rw [RingHom.id_apply, Polynomial.monomial_pow, pow_succ, hn, zero_mul, map_zero]
    exact isIntegral_zero
  · rw [Ideal.map_id]; exact Ideal.le_radical
  · rw [e]; infer_instance
  · rw [e]; infer_instance
  · exact (hv y ((Set.ext_iff.1 hW y.pt).1 hy)).elim

theorem contraction_factor (c : HenselianContraction l J h ψ) {ε : E} (hε : IsIdempotentElem ε) [IsLocalRing (E ⧸ Ideal.span {1 - ε})]
    (hs : ∀ Q ∈ (PrimeSpectrum.zeroLocus (J : Set E))ᶜ, ψ ε ∈ Q.asIdeal ↔ ε ∈ Q.asIdeal) :
    ∃ ψ' : E ⧸ Ideal.span {1 - ε} →+* E ⧸ Ideal.span {1 - ε},
      HenselianContraction l (J.map (Ideal.Quotient.mk _)) (Ideal.Quotient.mk _ h) ψ' := by
  let F := E ⧸ Ideal.span {1 - ε}
  let q : E →+* F := Ideal.Quotient.mk _
  have hq1 : q ε = 1 := by
    have : q (1 - ε) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    rw [map_sub, map_one, sub_eq_zero] at this
    exact this.symm
  rcases EtaleDuality.TensorIdempotentLocal.idem_local ((hε.map ψ).map q) with h0 | h1
  · refine ⟨_, henselianContraction_id l _ _ fun Q => Ideal.map_le_iff_le_comap.2 ?_⟩
    by_contra hn
    have h2 := (hs (PrimeSpectrum.comap q Q) hn).1 (by
      change q (ψ ε) ∈ Q.asIdeal
      rw [h0]; exact Q.asIdeal.zero_mem)
    change q ε ∈ Q.asIdeal at h2
    rw [hq1] at h2
    exact Q.2.ne_top ((Ideal.eq_top_iff_one _).2 h2)
  · let ψ' : F →+* F := Ideal.Quotient.lift _ (q.comp ψ) fun t ht => by
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp ht
      rw [map_mul, map_sub, map_one, RingHom.comp_apply q ψ ε, h1, sub_self, mul_zero]
    have sq := IsPushout.of_hasPushout (CommRingCat.ofHom ψ) (CommRingCat.ofHom q)
    let e₂ := (pushout.inl (CommRingCat.ofHom ψ) (CommRingCat.ofHom q)).hom
    let d₂ := (pushout.inr (CommRingCat.ofHom ψ) (CommRingCat.ofHom q)).hom
    let θ := sq.desc (CommRingCat.ofHom q) (CommRingCat.ofHom ψ') rfl
    have hθ : θ.hom.comp e₂ = q := congrArg CommRingCat.Hom.hom (sq.inl_desc _ _ _)
    have hw : ∀ x, e₂ (ψ x) = d₂ (q x) := fun x => RingHom.congr_fun (congrArg CommRingCat.Hom.hom sq.w) x
    have hqs : Function.Surjective q := Ideal.Quotient.mk_surjective
    have hsur : Function.Surjective e₂ :=
      (RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.2
        RingHom.surjective_isStableUnderBaseChange).of_isPushout sq hqs
    have hc : HenselianContraction l (Ideal.span (J : Set E)) h ψ := by rwa [Ideal.span_eq]
    have key := henselianContraction_transfer hc q (RingHom.Finite.of_surjective q hqs) e₂ d₂ sq θ.hom hθ (fun g hg => ⟨fun y => ?_, ?_⟩)
    · rw [Ideal.span_eq] at key
      exact ⟨_, key⟩
    · obtain ⟨t, rfl⟩ := hqs y
      exact ⟨0, e₂ t, by rw [pow_zero, one_mul]; exact RingHom.congr_fun hθ t⟩
    · intro x hx
      obtain ⟨t, rfl⟩ := hsur x
      have ht : q t = 0 := (RingHom.congr_fun hθ t).symm.trans hx
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq_zero_iff_mem.1 ht)
      obtain ⟨n, hn⟩ : IsNilpotent (ψ g * (ψ ε * (1 - ε))) := by
        refine nilpotent_iff_mem_prime.2 fun Q hQ => ?_
        by_cases h2 : ψ g ∈ Q
        · exact Q.mul_mem_right _ h2
        refine Q.mul_mem_left _ ?_
        by_cases h3 : ε ∈ Q
        · refine Q.mul_mem_right _ ((hs ⟨Q, hQ⟩ ((pre_iff c _).1 fun hz => h2 (hz hg))).2 h3)
        · exact Q.mul_mem_left _ (one_sub_mem hε ⟨Q, hQ⟩ h3)
      have h4 : e₂ (ψ ε) = 1 := by rw [hw, hq1, map_one]
      have h5 := congrArg e₂ (show ψ g ^ (n + 1) * (ψ ε ^ (n + 1) * (1 - ε)) = 0 by
        rw [← hε.one_sub.pow_succ_eq n, ← mul_pow, ← mul_pow, pow_succ, hn, zero_mul])
      rw [map_mul, map_mul, map_pow, map_pow, h4, one_pow, one_mul, map_zero] at h5
      exact ⟨n + 1, by rw [map_mul, mul_left_comm, h5, mul_zero]⟩

end FiniteAlgebraContraction
end UnitaryCusps
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt SH IsProEt)
noncomputable section
namespace UnitaryCusps
namespace FiniteAlgebraContraction
open UniformisedCompactification (IsRingBaseChange)
open EtaleDuality.EtaleHenselLifting (spm_comp_spm₂ specMap_injective₉ exists_specMap_eq₂)
open EtaleDuality.ProEtaleLifting (proEt_lift proEt_hom_eq)

section
variable {S A B C : Type} [CommRing S] [CommRing A] [CommRing B] [CommRing C] {φ : S →+* A} {j : S →+* B}
  {k : A →+* C} {m : B →+* C}

theorem baseChangeRing_comm (sq : IsRingBaseChange φ j k m) : k.comp φ = m.comp j := congrArg CommRingCat.Hom.hom sq.w

theorem isRingBaseChange_exists_desc (sq : IsRingBaseChange φ j k m) {T : Type} [CommRing T] (a : A →+* T) (b : B →+* T)
    (w : a.comp φ = b.comp j) : ∃ θ : C →+* T, θ.comp k = a ∧ θ.comp m = b := by
  have w' : CommRingCat.ofHom φ ≫ CommRingCat.ofHom a = CommRingCat.ofHom j ≫ CommRingCat.ofHom b :=
    congrArg CommRingCat.ofHom w
  exact ⟨(sq.desc _ _ w').hom, congrArg CommRingCat.Hom.hom (sq.inl_desc _ _ w'),
    congrArg CommRingCat.Hom.hom (sq.inr_desc _ _ w')⟩

theorem isRingBaseChange_hom_ext (sq : IsRingBaseChange φ j k m) {T : Type} [CommRing T] {a b : C →+* T} (h₁ : a.comp k = b.comp k)
    (h₂ : a.comp m = b.comp m) : a = b :=
  congrArg CommRingCat.Hom.hom (sq.hom_ext (k := CommRingCat.ofHom a) (l := CommRingCat.ofHom b)
    (congrArg CommRingCat.ofHom h₁) (congrArg CommRingCat.ofHom h₂))

theorem isRingBaseChange_finite (sq : IsRingBaseChange φ j k m) (h : j.Finite) : k.Finite :=
  (RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.2
    RingHom.finite_isStableUnderBaseChange).of_isPushout sq h
end

theorem factor_sl {κ A D R E : Type} [Field κ] [IsAlgClosed κ] [CommRing A] [CommRing D] [CommRing R] [CommRing E]
    [SH R] {π : A →+* D} {s : A →+* R} {e : R →+* E} {d : D →+* E} (sq : IsRingBaseChange s π e d) (he : e.Finite)
    (hs : IsProEt (specMapOfRingHom₂ s)) (r : IsLocalRing.ResidueField R →+* κ) (u : E →+* κ)
    (hu : u.comp e = r.comp (IsLocalRing.residue R)) {ε : E} (hε : IsIdempotentElem ε) (hue : u ε ≠ 0)
    [IsLocalRing (E ⧸ Ideal.span {1 - ε})] :
    SH (E ⧸ Ideal.span {1 - ε}) ∧ IsProEt (specMapOfRingHom₂ ((Ideal.Quotient.mk (Ideal.span {1 - ε})).comp d)) ∧
      ∃ rF : IsLocalRing.ResidueField (E ⧸ Ideal.span {1 - ε}) →+* κ,
        (rF.comp (IsLocalRing.residue _)).comp (Ideal.Quotient.mk (Ideal.span {1 - ε})) = u := by
  obtain ⟨⟨R', _, _, s', r', hSH', hs', hr'⟩, -⟩ := EtaleDuality.strictLocalizationExistsUnique_holds κ (u.comp d)
  have := hSH'.sep
  let res' := IsLocalRing.residue R'
  have w := baseChangeRing_comm sq
  obtain ⟨φ, hφ, hφr⟩ := proEt_lift s hs (s'.comp π) r' (r.comp (IsLocalRing.residue R)) (by
    rw [← RingHom.comp_assoc, hr', ← hu, RingHom.comp_assoc, w, RingHom.comp_assoc])
  obtain ⟨μ, hμe, hμd⟩ := isRingBaseChange_exists_desc sq φ s' hφ
  have hμu : (r'.comp res').comp μ = u :=
    isRingBaseChange_hom_ext sq (by rw [RingHom.comp_assoc, hμe, hφr, hu]) (by rw [RingHom.comp_assoc, hμd, hr'])
  have hμε : μ ε = 1 := by
    rcases EtaleDuality.TensorIdempotentLocal.idem_local (hε.map μ) with h0 | h1
    · exact absurd (by rw [← hμu]; change r' (res' (μ ε)) = 0; rw [h0, map_zero, map_zero]) hue
    · exact h1
  let J : Ideal E := Ideal.span {1 - ε}
  let F := E ⧸ J
  let q : E →+* F := Ideal.Quotient.mk J
  have hJμ : ∀ t ∈ J, μ t = 0 := fun t ht => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ht
    rw [map_mul, map_sub, map_one, hμε, sub_self, mul_zero]
  let μb : F →+* R' := Ideal.Quotient.lift J μ hJμ
  have hμb : μb.comp q = μ := RingHom.ext fun t => rfl
  let uF : F →+* κ := (r'.comp res').comp μb
  have huF : uF.comp q = u := hμu
  let _ : Algebra R F := (q.comp e).toAlgebra
  have hfin : Module.Finite R F := (RingHom.Finite.of_surjective q Ideal.Quotient.mk_surjective).comp he
  have hSH : SH F := EtaleCohomologyTheory.sh_of_integral4i (A := R) (B := F)
  have := hSH.sep
  have hFR : uF.comp (algebraMap R F) = r.comp (IsLocalRing.residue R) := by
    rw [← hu, ← huF]; rfl
  have hkF : RingHom.ker uF = IsLocalRing.maximalIdeal F := by
    have hP' : (RingHom.ker uF).IsPrime := RingHom.ker_isPrime uF
    have hc : (RingHom.ker uF).comap (algebraMap R F) = IsLocalRing.maximalIdeal R := by
      rw [RingHom.comap_ker, hFR, RingHom.ker_comp_of_injective _ r.injective, IsLocalRing.ker_residue]
    have hm : (RingHom.ker uF).IsMaximal :=
      CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap _ (by rw [hc]; infer_instance)
    exact IsLocalRing.eq_maximalIdeal hm
  have hlocF : IsLocalHom uF := by
    refine ⟨fun a ha => ?_⟩
    by_contra hna
    have : a ∈ RingHom.ker uF := by rw [hkF]; exact hna
    exact ha.ne_zero (RingHom.mem_ker.mp this)
  let rF : IsLocalRing.ResidueField F →+* κ := IsLocalRing.ResidueField.lift uF
  have hrF : rF.comp (IsLocalRing.residue F) = uF := RingHom.ext fun a => rfl
  obtain ⟨ρ, hρ₁, hρ₂⟩ := proEt_lift s' hs' (q.comp d) rF (r'.comp res')
    (by rw [hr', hrF, ← RingHom.comp_assoc, huF])
  rw [hrF] at hρ₂
  have h1 : μb.comp ρ = RingHom.id R' := by
    refine proEt_hom_eq s' hs' _ _ ?_ ?_
    · rw [RingHom.comp_assoc, hρ₁, ← RingHom.comp_assoc, hμb, hμd]; rfl
    · refine RingHom.ext fun a => r'.injective ?_
      exact RingHom.congr_fun hρ₂ a
  have h3 : ρ.comp φ = q.comp e := by
    refine proEt_hom_eq s hs _ _ ?_ ?_
    · rw [RingHom.comp_assoc, hφ, ← RingHom.comp_assoc, hρ₁, RingHom.comp_assoc, RingHom.comp_assoc, w]
    · refine RingHom.ext fun a => rF.injective ?_
      exact (RingHom.congr_fun hρ₂ (φ a)).trans ((RingHom.congr_fun hφr a).trans (RingHom.congr_fun hFR a).symm)
  have h4 : ρ.comp μb = RingHom.id F := by
    refine Ideal.Quotient.ringHom_ext ?_
    change ρ.comp μ = q
    exact isRingBaseChange_hom_ext sq (by rw [RingHom.comp_assoc, hμe, h3]) (by rw [RingHom.comp_assoc, hμd, hρ₁])
  have hi : IsIso (specMapOfRingHom₂ ρ) := ⟨specMapOfRingHom₂ μb, by rw [spm_comp_spm₂, h4]; exact Spec.map_id _,
    by rw [spm_comp_spm₂, h1]; exact Spec.map_id _⟩
  refine ⟨hSH, hs'.bc (a := specMapOfRingHom₂ ρ) (b := 𝟙 _) (IsPullback.of_horiz_isIso ⟨?_⟩), rF, huF⟩
  rw [spm_comp_spm₂, hρ₁, Category.comp_id]

end FiniteAlgebraContraction
open FiniteAlgebraContraction UniformisedCompactification

theorem rIter (hp : ContractionIterates) : ContractionLiftsToLocalFactor := by
  intro l κ A D R _ _ _ _ _ _ π G h s φ r χ' hl hπ hs hχ c ⟨E, _, e, d₁, d₂, sq, hd₂, hL⟩
  have w := baseChangeRing_comm sq
  have he : e.Finite := isRingBaseChange_finite sq hπ
  obtain ⟨φ', hφe, hφd⟩ := isRingBaseChange_exists_desc sq (e.comp φ) d₂ (by rw [RingHom.comp_assoc, hd₂])
  have sq₂ := IsPushout.of_hasPushout (CommRingCat.ofHom φ) (CommRingCat.ofHom e)
  let e₂ := (pushout.inl (CommRingCat.ofHom φ) (CommRingCat.ofHom e)).hom
  let f₂ := (pushout.inr (CommRingCat.ofHom φ) (CommRingCat.ofHom e)).hom
  have sq₂' : IsRingBaseChange φ e e₂ f₂ := sq₂
  have sq₃ : IsRingBaseChange (φ.comp s) π e₂ (f₂.comp d₁) := (IsPushout.paste_horiz sq.flip.flip sq₂'.flip.flip :)
  obtain ⟨θ, hθ₁, hθ₂⟩ := isRingBaseChange_exists_desc sq₂' e φ' hφe.symm
  rw [Ideal.map_span] at c
  have c₁ := henselianContraction_transfer c e he e₂ f₂ sq₂' θ hθ₁ (by
    rintro _ ⟨g, hg, rfl⟩
    have H := (hL g hg).2 _ e₂ (f₂.comp d₁) sq₃ θ hθ₁ (by rw [← RingHom.comp_assoc, hθ₂, hφd])
    refine ⟨?_, H.2⟩
    have e1 : θ (e₂ (φ (s g))) = e (φ (s g)) := RingHom.congr_fun hθ₁ _
    rw [e1]
    exact H.1)
  let _ : Algebra R E := e.toAlgebra
  have : Module.Finite R E := he
  obtain ⟨_, ε, hε, -, -, hloc⟩ :=
    HenselianLocalRing.exists_completeOrthogonalIdempotents_forall_isLocalRing_quotient_of_moduleFinite
      (R := R) (S := E)
  obtain ⟨u, hue, hud⟩ := isRingBaseChange_exists_desc sq (r.comp (IsLocalRing.residue R)) χ' hχ.symm
  obtain ⟨m, hm⟩ : ∃ m, u (ε m) ≠ 0 := by
    by_contra hn
    push Not at hn
    have h1 : u (∑ m, ε m) = 0 := by rw [map_sum]; exact Finset.sum_eq_zero fun m _ => hn m
    rw [hε.complete, map_one] at h1
    exact one_ne_zero h1
  have := hloc m
  obtain ⟨n, hn, hst⟩ := exists_stab c₁ ε hε hloc
  obtain ⟨ψ, c₂⟩ := contraction_factor (hp l E _ _ _ hl c₁ n hn) (hε.idem m) fun Q hQ => hst Q hQ m
  obtain ⟨hSH, hpe, rF, hr⟩ := factor_sl sq he hs r u hue (hε.idem m) hm
  refine ⟨_, inferInstance, hSH, (Ideal.Quotient.mk _).comp d₁, ψ, rF, hpe, ?_, ?_⟩
  · rw [← hud, ← hr]; rfl
  · have e1 : e (s h) = d₁ (π h) := RingHom.congr_fun w h
    rw [← Ideal.map_span, Ideal.map_map s e, w, ← Ideal.map_map, Ideal.map_map d₁, e1] at c₂
    exact c₂

end UnitaryCusps
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryCusps
namespace CocartesianEtaleIntegrality

theorem comp_etale {A B T : Type} [CommRing A] [CommRing B] [CommRing T] (p : A →+* B) (j : B →+* T)
    (W : (Sp A).Opens) (hW : Etale (specMapOfRingHom₂ p ∣_ W)) [IsOpenImmersion (specMapOfRingHom₂ j)]
    (hr : Set.range (specMapOfRingHom₂ j) ⊆ ((specMapOfRingHom₂ p ⁻¹ᵁ W : (Sp B).Opens) : Set (Sp B))) : (j.comp p).Etale := by
  let V : (Sp B).Opens := specMapOfRingHom₂ p ⁻¹ᵁ W
  have hle : Set.range (specMapOfRingHom₂ j) ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    exact hr
  let t : Sp T ⟶ V.toScheme := IsOpenImmersion.lift V.ι (specMapOfRingHom₂ j) hle
  have ht : t ≫ V.ι = specMapOfRingHom₂ j := IsOpenImmersion.lift_fac _ _ _
  have : IsOpenImmersion (t ≫ V.ι) := by rw [ht]; infer_instance
  have : IsOpenImmersion t := IsOpenImmersion.of_comp t V.ι
  have e : specMapOfRingHom₂ (j.comp p) = t ≫ (specMapOfRingHom₂ p ∣_ W) ≫ W.ι := by
    rw [morphismRestrict_ι, ← Category.assoc, ht, EtaleDuality.EtaleHenselLifting.spm_comp_spm₂]
  have : Etale (specMapOfRingHom₂ (j.comp p)) := by
    rw [e]
    infer_instance
  exact (HasRingHomProperty.Spec_iff (P := @Etale)).1 this

theorem away_etale {A B : Type} [CommRing A] [CommRing B] (p₂ : A →+* B) (b : B) (I : Ideal A) (g : A) (hg : g ∈ I)
    (W : (Sp A).Opens) (hWI : (W : Set (Sp A)) = (PrimeSpectrum.zeroLocus (I : Set A))ᶜ)
    (hW : Etale (specMapOfRingHom₂ p₂ ∣_ W)) :
    (Localization.awayMap ((algebraMap B (Localization.Away b)).comp p₂) g).Etale := by
  let T := Localization.Away b
  let u : A →+* T := (algebraMap B T).comp p₂
  let T' := Localization.Away (u g)
  haveI : IsLocalization.Away (algebraMap B T (p₂ g)) T' := inferInstanceAs (IsLocalization.Away (u g) T')
  haveI : IsLocalization.Away (b * p₂ g) T' := IsLocalization.Away.mul' T T' b (p₂ g)
  have hunit : IsUnit (algebraMap B T' (b * p₂ g)) := IsLocalization.Away.algebraMap_isUnit _
  have : IsOpenImmersion (specMapOfRingHom₂ (algebraMap B T')) := IsOpenImmersion.of_isLocalization (b * p₂ g)
  have hu : IsUnit (algebraMap B T' (p₂ g)) := by
    rw [map_mul] at hunit
    exact isUnit_of_mul_isUnit_right hunit
  have hr : Set.range (specMapOfRingHom₂ (algebraMap B T')) ⊆ ((specMapOfRingHom₂ p₂ ⁻¹ᵁ W : (Sp B).Opens) : Set (Sp B)) := by
    rintro _ ⟨y, rfl⟩
    change specMapOfRingHom₂ p₂ (specMapOfRingHom₂ (algebraMap B T') y) ∈ (W : Set (Sp A))
    rw [hWI]
    intro hz
    have hm : g ∈ (specMapOfRingHom₂ p₂ (specMapOfRingHom₂ (algebraMap B T') y)).asIdeal := hz hg
    have hm' : algebraMap B T' (p₂ g) ∈ y.asIdeal := hm
    exact y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm' hu)
  have hc := comp_etale p₂ (algebraMap B T') W hW hr
  letI : Algebra A T := u.toAlgebra
  haveI : Algebra.Etale A (Localization.Away (algebraMap A T g)) := by
    refine (RingHom.etale_algebraMap).1 ?_
    convert hc using 1
    skip
  exact UniformisedCompactification.GenericEtaleMonic.away_etale A T g

theorem int_all {A R : Type} [CommRing A] [CommRing R] (I : Ideal A) (s : A →+* R) (φ : R →+* R)
    (h : ∀ a ∈ I, EtaleDuality.IsIntegralOverIdealPow (I.map s) 2 (φ (s a))) : ∀ a ∈ I.map s, EtaleDuality.IsIntegralOverIdealPow (I.map s) 2 (φ a) := by
  intro a ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, rfl⟩ := hx
    exact h c hc
  | zero =>
    rw [map_zero]
    exact EtaleDuality.IntegralClosureOfIdeal.of_mem (Ideal.zero_mem _)
  | add x y _ _ hx hy =>
    rw [map_add]
    exact EtaleDuality.IntegralClosureOfIdeal.add_int hx hy
  | smul c x _ hx =>
    rw [smul_eq_mul, map_mul]
    exact UniformisedCompactification.IntegralSectionsRestriction.int_mul _ hx

open EtaleDuality.EtaleHenselLifting EtaleDuality.StrictLocalAlgebra EtaleDuality.TensorIdempotentLocal EtaleDuality.ClopenImmersionLift EtaleDuality.ZeroLocusPreimage in
theorem core (hN : LiftPassesToIntegralClosure) (hB : RBase) (hC : FiniteEtaleDegreeConstant) (l : ℕ) {κ A D : Type} [Field κ] [IsAlgClosed κ] [CommRing A]
    [CommRing D] (π : A →+* D) (G : Finset A) (I : Ideal A) (h : A) (χ : A →+* κ) (hGI : ∀ g ∈ G, g ∈ I)
    (hCore : HypCoreL l π G I h χ) :
    ∃ (R : Type) (_ : CommRing R) (_ : SH R) (s : A →+* R) (φ : R →+* R) (r : IsLocalRing.ResidueField R →+* κ),
      IsProEt (specMapOfRingHom₂ s) ∧ (r.comp (IsLocalRing.residue R)).comp s = χ ∧ HenselianContraction l (I.map s) (s h) φ ∧
      HasCocartesianLift (toIntegralClosure₂ π) G s (φ.comp s) := by
  obtain ⟨a₁, a₂, B, _, p₂, b, p₁, z, Γ, _, _, C, q, σ, hLft, ha₁, ha₂, hr₁, hr₂, hfin, het, hz, hx, hInt, hrad,
    hass, hl, hq, hσ, hσ1, hmul, htr, hW⟩ := hCore
  have hd := EtaleDuality.stDepth
  have hgal := EtaleDuality.stGal
  obtain ⟨⟨R, _, _, s, r, hSH, hs, hsr⟩, -⟩ := EtaleDuality.strictLocalizationExistsUnique_holds κ (z.comp p₁)
  have := hSH
  obtain ⟨ψ, φ, hψ₁, hψ₂, hφ₁, hφ₂, hI', hrad', hass'⟩ := EtaleDuality.StrictLocalAlgebra.algPart I h p₁
    ((algebraMap B (Localization.Away b)).comp p₂) het s hs r z hsr.symm
    (by rw [← RingHom.comp_assoc, ← hz]) hInt hrad hass
  letI : Algebra A B := p₂.toAlgebra
  letI : Algebra A R := s.toAlgebra
  have : Module.Finite A B := hfin
  have hφ' : φ.comp (algebraMap A R) = (ψ.comp (algebraMap B (Localization.Away b))).comp (algebraMap A B) := hφ₁
  obtain ⟨hsurj, e, he, hker⟩ := coreFactor (κ := κ) (Bb := Localization.Away b) (R' := R) b p₁ het s hs hs r r z ψ φ
    hψ₁ hψ₂ hφ' hφ₂
  have hk : specMapOfRingHom₂ (ψ.comp (algebraMap B (Localization.Away b))) ≫ specMapOfRingHom₂ (algebraMap A B) =
      specMapOfRingHom₂ φ ≫ specMapOfRingHom₂ (algebraMap A R) := by
    rw [spm_comp_spm₂, spm_comp_spm₂, hφ']
  obtain ⟨hop, hcl⟩ := pullback_lift_open_closed_immersion φ _ hφ' hk hsurj e he hker
  let U₀ : (Sp A).Opens := ⟨(PrimeSpectrum.zeroLocus (I : Set A))ᶜ, (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl⟩
  let U : (Sp R).Opens :=
    ⟨(PrimeSpectrum.zeroLocus ((I.map s : Ideal R) : Set R))ᶜ, (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl⟩
  have hU : (U : Set (Sp R)) = specMapOfRingHom₂ (algebraMap A R) ⁻¹' U₀ := (specMap_preimage_compl_zeroLocus s I).symm
  obtain ⟨hW1, hW2, hW3⟩ := hW U₀ rfl
  have hrange : specMapOfRingHom₂ (algebraMap A B) ⁻¹' (U₀ : Set (Sp A)) ⊆ Set.range q := by
    rw [hq]; exact (specMap_preimage_compl_zeroLocus p₂ I).le
  have : Module.Flat A R := hd.2.1 s hs
  obtain ⟨hreg₁, hreg₂⟩ := hd.2.2 (A := A) (R := R) a₁ a₂ hr₁ hr₂
  have hsa : ∀ a ∈ I, algebraMap A R a ∈ I.map s := fun a ha => Ideal.mem_map_of_mem s ha
  have hid := hd.1 (I.map s) (algebraMap A R a₁) (algebraMap A R a₂) (hsa _ ha₁) (hsa _ ha₂) hreg₁ hreg₂
  have hrad2 : (I.map s).map φ ≤ (I.map s).radical := by
    rw [Ideal.map_map]
    refine Ideal.map_le_of_le_comap fun a ha => ?_
    exact EtaleDuality.stInt.rad (I.map s) 2 (φ (s a)) (by norm_num) (hI' a ha)
  have hpre : ((specMapOfRingHom₂ φ ⁻¹ᵁ U : (Sp R).Opens) : Set (Sp R)) = (U : Set (Sp R)) := by
    change specMapOfRingHom₂ φ ⁻¹' (U : Set (Sp R)) = _
    change specMapOfRingHom₂ φ ⁻¹' (PrimeSpectrum.zeroLocus ((I.map s : Ideal R) : Set R))ᶜ = _
    rw [specMap_preimage_compl_zeroLocus φ (I.map s), zeroLocus_map_eq_of_radical (I.map s) φ hrad' hrad2]
    rfl
  obtain ⟨hfinφ, hetφ, hcount⟩ := @hgal (Sp A) (Sp R) C (Sp B) (Sp R) (specMapOfRingHom₂ (algebraMap A R))
    (specMapOfRingHom₂ (algebraMap A B)) (by rw [IsFinite.SpecMap_iff]; exact hfin) q (specMapOfRingHom₂ φ) _ hk hop hcl U₀ U hU hW1 hW2 hW3
    hrange Γ _ _ σ hσ hσ1 hmul htr (hid U rfl) (hid _ hpre) (fun hne => by rw [hpre]; exact hne)
  have hLi : HasCocartesianLift (toIntegralClosure₂ π) G p₁ ((algebraMap B (Localization.Away b)).comp p₂) :=
    hN A D _ π G p₁ _ het (fun g hg => away_etale p₂ b I g (hGI g hg) U₀ rfl hW1) hLft
  have hLR := hB A (icl π) _ R (toIntegralClosure₂ π) G p₁ _ ψ hLi
  rw [hψ₁, ← hφ₁] at hLR
  refine ⟨R, inferInstance, hSH, s, φ, r, hs, ?_, ⟨int_all I s φ hI', hrad', hass', ⟨hfinφ, fun W hWU => ?_⟩, ?_⟩,
    hLR⟩
  · rw [hsr]; exact hx
  · have e : W = U := TopologicalSpace.Opens.ext hWU
    subst e
    exact ⟨hetφ, fun y hy hdiv => hl (hdiv.trans (hcount y hy))⟩
  · intro y y' hy hy'
    haveI := hfinφ
    exact hC (Sp R) (Sp R) (specMapOfRingHom₂ φ) U hetφ (hid U rfl) y y' hy hy'

end CocartesianEtaleIntegrality

theorem kzL (hN : LiftPassesToIntegralClosure) (hB : RBase) (hI : ContractionLiftsToLocalFactor) (hC : FiniteEtaleDegreeConstant) : KzL := by
  intro l κ A D _ _ _ _ π G h χ χ' hl hfin hχ hCore
  obtain ⟨R, _, hSH, s, φ, r, hs, hsr, hctr, hL⟩ :=
    CocartesianEtaleIntegrality.core hN hB hC l π G _ h χ (fun g hg => Ideal.subset_span hg) hCore
  have := hSH
  exact hI l κ A (icl π) R (toIntegralClosure₂ π) G h s φ r χ' hl hfin hs (hχ.trans hsr.symm) hctr hL

end UnitaryCusps
end
end
