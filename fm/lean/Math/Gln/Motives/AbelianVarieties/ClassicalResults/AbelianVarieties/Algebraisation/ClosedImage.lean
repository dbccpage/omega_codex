import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Algebraisation.Defs
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.IdealSheaves.ReducedInducedSubscheme

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.SiegelFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra MvPolynomial HomogeneousLocalization TopologicalSpace
open VersalFamily (sp PP IsCoords)

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AnalyticImageIntegral

theorem eval₂_scale {σ R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : σ → S) (c : S)
    {g : MvPolynomial σ R} {k : ℕ} (hg : g.IsHomogeneous k) :
    eval₂ φ (fun j => x j * c) g = eval₂ φ x g * c ^ k := by
  rw [eval₂_eq, eval₂_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : Finsupp.degree d = k := by
    rw [Finsupp.degree_eq_weight_one]; exact hg (mem_support_iff.mp hd)
  have hsum : ∑ j ∈ d.support, d j = k := hdeg
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum, mul_assoc]

variable {K : Type} [Field K] {n : ℕ}

theorem mk_eq_eval₂ (i : Fin (n + 1)) {g : MvPolynomial (Fin (n + 1)) K} {k : ℕ} (hg : g.IsHomogeneous k)
    (h : g ∈ homogeneousSubmodule (Fin (n + 1)) K (k • 1)) :
    Away.mk (homogeneousSubmodule (Fin (n + 1)) K) (ProjSpace.X_mem_one K n i) k g h =
      eval₂ (algebraMap K _) (ProjSpace.ratio K n i) g := by
  apply HomogeneousLocalization.val_injective
  let L := Localization.Away (X i : MvPolynomial (Fin (n + 1)) K)
  let v : Away (homogeneousSubmodule (Fin (n + 1)) K) (X i) →+* L := algebraMap _ _
  let a : MvPolynomial (Fin (n + 1)) K →+* L := algebraMap _ _
  let w : Submonoid.powers (X i : MvPolynomial (Fin (n + 1)) K) := ⟨X i ^ 1, 1, rfl⟩
  let c : L := Localization.mk 1 w
  have h1 : v ∘ ProjSpace.ratio K n i = fun j => (a ∘ X) j * c := by
    funext j
    change Localization.mk (X j) w = Localization.mk (X j) 1 * Localization.mk 1 w
    rw [Localization.mk_mul, mul_one, one_mul]
  have h2 : v.comp (algebraMap K _) = a.comp C := RingHom.ext fun r => ProjSpace.val_algebraMap K n i r
  change _ = v _
  rw [eval₂_comp_left, h1, h2, eval₂_scale _ _ _ hg, ← eval₂_comp_left, eval₂_eta, Away.val_mk]
  change _ = Localization.mk g 1 * Localization.mk 1 w ^ k
  rw [Localization.mk_pow, Localization.mk_mul, one_pow, mul_one, one_mul]
  congr 1
  exact Subtype.ext (by simp [w])

theorem specMap_id_field : sp (RingHom.id K) = 𝟙 _ := Spec.map_id _

theorem mem_basicOpen_iff {y : Spec (.of K) ⟶ PP K n} {x : Fin (n + 1) → K} (hy : y ≫ ProjSpace.π K n = 𝟙 _)
    (hx : IsCoords y x) {g : MvPolynomial (Fin (n + 1)) K} {k : ℕ} (hk : 0 < k) (hg : g.IsHomogeneous k) :
    y (IsLocalRing.closedPoint K) ∈ Proj.basicOpen (homogeneousSubmodule (Fin (n + 1)) K) g ↔ eval x g ≠ 0 := by
  obtain ⟨i, ψ, rfl, hu, hr⟩ := hx
  have hψ : ψ.comp (algebraMap K _) = RingHom.id K := by
    rw [Category.assoc, ProjSpace.awayι_comp_π, ← Spec.map_comp, ← specMap_id_field] at hy
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hy)
  have hg' : g ∈ homogeneousSubmodule (Fin (n + 1)) K k := hg
  have h1 := Proj.awayι_preimage_basicOpen (homogeneousSubmodule (Fin (n + 1)) K) (ProjSpace.X_mem_one K n i) one_pos hg' hk
  have h2 : Away.isLocalizationElem (ProjSpace.X_mem_one K n i) hg' = eval₂ (algebraMap K _) (ProjSpace.ratio K n i) (g ^ 1) :=
    mk_eq_eval₂ i (by simpa using hg) _
  have h3 : eval x g = ψ (Away.isLocalizationElem (ProjSpace.X_mem_one K n i) hg') * x i ^ k := by
    rw [h2, pow_one, eval₂_comp_left, ← eval₂_scale _ _ _ hg, hψ, eval₂_id]
    exact congrArg (fun t => eval t g) (funext fun j => (hr j).symm)
  rw [← isUnit_iff_ne_zero, h3, IsUnit.mul_iff, and_iff_left (hu.pow k), ← IsLocalRing.notMem_maximalIdeal]
  exact SetLike.ext_iff.mp h1 (sp ψ (IsLocalRing.closedPoint K))

theorem exists_form (V : (PP K n).Opens) (p : PP K n) (hp : p ∈ V) : ∃ (g : MvPolynomial (Fin (n + 1)) K) (k : ℕ), 0 < k ∧
    g.IsHomogeneous k ∧ p ∈ Proj.basicOpen (homogeneousSubmodule (Fin (n + 1)) K) g ∧
    Proj.basicOpen (homogeneousSubmodule (Fin (n + 1)) K) g ≤ V := by
  obtain ⟨_, ⟨a, rfl⟩, hpa, haV⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp
    (Proj.isBasis_basicOpen (homogeneousSubmodule (Fin (n + 1)) K)) hp
  rw [Proj.basicOpen_eq_iSup_proj] at hpa haV
  obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp hpa
  have htop := Proj.iSup_basicOpen_eq_top (homogeneousSubmodule (Fin (n + 1)) K) X (ProjSpace.irrelevant_le_span_X K n)
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp (htop.ge (Set.mem_univ p))
  have hb : (GradedRing.proj (homogeneousSubmodule (Fin (n + 1)) K) k a).IsHomogeneous k :=
    (DirectSum.decompose (homogeneousSubmodule (Fin (n + 1)) K) a k).2
  refine ⟨GradedRing.proj (homogeneousSubmodule (Fin (n + 1)) K) k a * X j, k + 1, k.succ_pos, hb.mul (isHomogeneous_X K j), ?_, ?_⟩
  · rw [Proj.basicOpen_mul]
    exact ⟨hk, hj⟩
  · rw [Proj.basicOpen_mul]
    exact inf_le_left.trans ((le_iSup (fun k => Proj.basicOpen (homogeneousSubmodule (Fin (n + 1)) K)
      (GradedRing.proj (homogeneousSubmodule (Fin (n + 1)) K) k a)) k).trans haV)

theorem exists_both {g : ℕ} {P : (Fin g → ℂ) → Fin (n + 1) → ℂ} (hP : ∀ z, AnalyticAt ℂ P z)
    {A B : MvPolynomial (Fin (n + 1)) ℂ} {z w} (hA : eval (P z) A ≠ 0) (hB : eval (P w) B ≠ 0) :
    ∃ t, eval (P t) A ≠ 0 ∧ eval (P t) B ≠ 0 := by
  have an : ∀ (Q : MvPolynomial (Fin (n + 1)) ℂ) (t), AnalyticAt ℂ (fun s => eval (P s) Q) t := fun Q t =>
    AnalyticAt.aeval_mvPolynomial (fun i => analyticAt_pi_iff.mp (hP t) i) Q
  by_contra h
  refine hB (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (f := fun s => eval (P s) B)
    (fun t _ => an B t) isPreconnected_univ (Set.mem_univ z) ?_ (Set.mem_univ w))
  filter_upwards [(an A z).continuousAt.eventually_ne hA] with t ht
  by_contra h'
  exact h ⟨t, ht, h'⟩

end AnalyticImageIntegral

open AnalyticImageIntegral Scheme.IdealSheafData in
theorem sImage : VersalFamily.LCoords → SImage := by
  intro hC g n P hP h0 hZ
  obtain ⟨c1, -, c3, c4⟩ := hC ℂ ℂ n
  choose y hy hc using fun z => c3 (RingHom.id ℂ) (P z) ((Function.ne_iff.mp (h0 z)).imp fun _ h => isUnit_iff_ne_zero.mpr h)
  have hy' : ∀ z, y z ≫ ProjSpace.π ℂ n = 𝟙 _ := fun z => (hy z).trans specMap_id_field
  let S : Set (PP ℂ n) := Set.range fun z => y z (IsLocalRing.closedPoint ℂ)
  have hS : IsIrreducible S := by
    refine ⟨Set.range_nonempty _, ?_⟩
    rintro U V hU hV ⟨_, ⟨z, rfl⟩, hz⟩ ⟨_, ⟨w, rfl⟩, hw⟩
    obtain ⟨A, a, ha, hA, hzA, hAU⟩ := exists_form ⟨U, hU⟩ _ hz
    obtain ⟨B, b, hb, hB, hwB, hBV⟩ := exists_form ⟨V, hV⟩ _ hw
    obtain ⟨t, h1, h2⟩ := exists_both hP ((mem_basicOpen_iff (hy' z) (hc z) ha hA).mp hzA)
      ((mem_basicOpen_iff (hy' w) (hc w) hb hB).mp hwB)
    exact ⟨_, ⟨t, rfl⟩, hAU ((mem_basicOpen_iff (hy' t) (hc t) ha hA).mpr h1), hBV ((mem_basicOpen_iff (hy' t) (hc t) hb hB).mpr h2)⟩
  let Z : Closeds (PP ℂ n) := ⟨closure S, isClosed_closure⟩
  obtain ⟨hred, hker⟩ := isReduced_subscheme_vanishingIdeal_and_le_ker Z
  have hirr : IrreducibleSpace (vanishingIdeal Z).subscheme := Subtype.irreducibleSpace hS.closure
  have hle : ∀ z, (vanishingIdeal Z).subschemeι.ker ≤ (y z).ker := fun z => by
    rw [ker_subschemeι]
    refine hker (y z) ?_
    rintro _ ⟨p, rfl⟩
    exact subset_closure ⟨z, congrArg (y z) (Subsingleton.elim (α := PrimeSpectrum ℂ) _ _)⟩
  have hfac := fun z => IsClosedImmersion.lift_fac (vanishingIdeal Z).subschemeι (y z) (hle z)
  refine ⟨{ Z := (vanishingIdeal Z).subscheme
            ι := (vanishingIdeal Z).subschemeι
            closed := inferInstance
            integral := isIntegral_of_irreducibleSpace_of_isReduced _
            pt := fun z => ⟨IsClosedImmersion.lift _ (y z) (hle z), by rw [← Category.assoc, hfac, hy']⟩
            surj := ?_
            coords := fun z => (hfac z).symm ▸ hc z }⟩
  rintro ⟨q, hq⟩
  rw [← Category.assoc] at hq
  obtain ⟨x, hx⟩ := c1 (q ≫ (vanishingIdeal Z).subschemeι) inferInstance
  have hmem : (q ≫ (vanishingIdeal Z).subschemeι) (IsLocalRing.closedPoint ℂ) ∈ closure S := by
    have h : (vanishingIdeal Z).subschemeι (q (IsLocalRing.closedPoint ℂ)) ∈ Set.range (vanishingIdeal Z).subschemeι := ⟨_, rfl⟩
    rw [range_subschemeι, coe_support_vanishingIdeal] at h
    exact h
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := hx.imp fun _ ⟨_, _, h, _⟩ => h.ne_zero
  obtain ⟨z, hx0, c, hcz⟩ := hZ x (Function.ne_iff.mpr ⟨i, hi⟩) fun e Q hQ hv => by
    by_contra hne
    have hQ' := hQ.mul (isHomogeneous_X ℂ i)
    have h1 := (mem_basicOpen_iff hq hx e.succ_pos hQ').mpr (by rw [map_mul, eval_X]; exact mul_ne_zero hne hi)
    obtain ⟨_, h2, t, rfl⟩ := mem_closure_iff.mp hmem _ (Proj.basicOpen _ _).isOpen h1
    refine (mem_basicOpen_iff (hy' t) (hc t) e.succ_pos hQ').mp h2 ?_
    rw [map_mul, hv, zero_mul]
  have hc0 : c ≠ 0 := fun h => hx0 (by rw [hcz, h, zero_smul])
  have he := (c4 _ _ _ _ hx (hc z) (hq.trans (hy' z).symm)).mpr ⟨Units.mk0 c hc0, hcz⟩
  exact ⟨z, Subtype.ext ((cancel_mono (vanishingIdeal Z).subschemeι).mp ((hfac z).trans he.symm))⟩

end AbelianMotives.ClassicalResults₂.SiegelFamily
