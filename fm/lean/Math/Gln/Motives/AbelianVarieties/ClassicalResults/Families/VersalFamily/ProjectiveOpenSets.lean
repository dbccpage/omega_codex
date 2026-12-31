import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Statements

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.VersalFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace ProjectiveBasicOpens
open MvPolynomial HomogeneousLocalization

theorem eval₂_scale {σ R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : σ → S) (c : S)
    {g : MvPolynomial σ R} {k : ℕ} (hg : g.IsHomogeneous k) :
    eval₂ φ (fun j => x j * c) g = eval₂ φ x g * c ^ k := by
  rw [eval₂_eq, eval₂_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : Finsupp.degree d = k := by
    rw [Finsupp.degree_eq_weight_one]; exact hg (mem_support_iff.mp hd)
  have hsum : ∑ j ∈ d.support, d j = k := hdeg
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum, mul_assoc]

theorem mk_eq_eval₂ (n : ℕ) (i : Fin (n + 1)) {g : MvPolynomial (Fin (n + 1)) ℤ} {k : ℕ} (hg : g.IsHomogeneous k)
    (h : g ∈ homogeneousSubmodule (Fin (n + 1)) ℤ (k • 1)) :
    Away.mk (homogeneousSubmodule (Fin (n + 1)) ℤ) (ProjSpace.X_mem_one ℤ n i) k g h =
      eval₂ (Int.castRingHom _) (ProjSpace.ratio ℤ n i) g := by
  apply HomogeneousLocalization.val_injective
  let L := Localization.Away (X i : MvPolynomial (Fin (n + 1)) ℤ)
  let v : Away (homogeneousSubmodule (Fin (n + 1)) ℤ) (X i) →+* L := algebraMap _ _
  let a : MvPolynomial (Fin (n + 1)) ℤ →+* L := algebraMap _ _
  let w : Submonoid.powers (X i : MvPolynomial (Fin (n + 1)) ℤ) := ⟨X i ^ 1, 1, rfl⟩
  let c : L := Localization.mk 1 w
  have h1 : v ∘ ProjSpace.ratio ℤ n i = fun j => (a ∘ X) j * c := by
    funext j
    change Localization.mk (X j) w = Localization.mk (X j) 1 * Localization.mk 1 w
    rw [Localization.mk_mul, mul_one, one_mul]
  have h2 : v.comp (Int.castRingHom _) = a.comp C := RingHom.ext_int _ _
  change _ = v _
  rw [eval₂_comp_left, h1, h2, eval₂_scale _ _ _ hg, ← eval₂_comp_left, eval₂_eta, Away.val_mk]
  change _ = Localization.mk g 1 * Localization.mk 1 w ^ k
  rw [Localization.mk_pow, Localization.mk_mul, one_pow, mul_one, one_mul]
  congr 1
  exact Subtype.ext (by simp [w])

theorem mem_basicOpen_iff {n : ℕ} {S : Type} [CommRing S] [IsLocalRing S] {y : Spec (.of S) ⟶ PP ℤ n} {x : Fin (n + 1) → S}
    (hx : IsCoords y x) {g : MvPolynomial (Fin (n + 1)) ℤ} {k : ℕ} (hk : 0 < k) (hg : g.IsHomogeneous k) :
    y (IsLocalRing.closedPoint S) ∈ Proj.basicOpen (homogeneousSubmodule (Fin (n + 1)) ℤ) g ↔ IsUnit (aeval x g) := by
  obtain ⟨i, ψ, rfl, hu, hr⟩ := hx
  have hg' : g ∈ homogeneousSubmodule (Fin (n + 1)) ℤ k := hg
  have h1 := Proj.awayι_preimage_basicOpen (homogeneousSubmodule (Fin (n + 1)) ℤ) (ProjSpace.X_mem_one ℤ n i) one_pos hg' hk
  have h2 : Away.isLocalizationElem (ProjSpace.X_mem_one ℤ n i) hg' = eval₂ (Int.castRingHom _) (ProjSpace.ratio ℤ n i) (g ^ 1) :=
    mk_eq_eval₂ n i (by simpa using hg) _
  have h3 : aeval x g = ψ (Away.isLocalizationElem (ProjSpace.X_mem_one ℤ n i) hg') * x i ^ k := by
    rw [h2, pow_one, eval₂_comp_left, ← eval₂_scale _ _ _ hg, aeval_def]
    congr 1
    · exact RingHom.ext_int _ _
    · exact funext fun j => (hr j).symm
  rw [h3, IsUnit.mul_iff, and_iff_left (hu.pow k), ← IsLocalRing.notMem_maximalIdeal]
  exact SetLike.ext_iff.mp h1 (sp ψ (IsLocalRing.closedPoint S))

theorem exists_finite (n : ℕ) (V : (PP ℤ n).Opens) : ∃ (r : ℕ) (g : Fin r → MvPolynomial (Fin (n + 1)) ℤ) (d : Fin r → ℕ),
    (∀ i, 0 < d i ∧ (g i).IsHomogeneous (d i)) ∧
      ∀ p : PP ℤ n, p ∈ V ↔ ∃ i, p ∈ Proj.basicOpen (homogeneousSubmodule (Fin (n + 1)) ℤ) (g i) := by
  classical
  let T : Set (MvPolynomial (Fin (n + 1)) ℤ) :=
    {g | (∃ k, 0 < k ∧ g.IsHomogeneous k) ∧ Proj.basicOpen (homogeneousSubmodule (Fin (n + 1)) ℤ) g ≤ V}
  obtain ⟨t, ht, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := MvPolynomial (Fin (n + 1)) ℤ) T).mp
    (IsNoetherian.noetherian _)
  have hT : ∀ p : PP ℤ n, p ∈ V → ∃ g ∈ T, p ∈ Proj.basicOpen (homogeneousSubmodule (Fin (n + 1)) ℤ) g := by
    intro p hp
    obtain ⟨_, ⟨a, rfl⟩, hpa, haV⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp
      (Proj.isBasis_basicOpen (homogeneousSubmodule (Fin (n + 1)) ℤ)) hp
    rw [Proj.basicOpen_eq_iSup_proj] at hpa haV
    obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp hpa
    have htop := Proj.iSup_basicOpen_eq_top (homogeneousSubmodule (Fin (n + 1)) ℤ) X (ProjSpace.irrelevant_le_span_X ℤ n)
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp (htop.ge (Set.mem_univ p))
    have hb : (GradedRing.proj (homogeneousSubmodule (Fin (n + 1)) ℤ) k a).IsHomogeneous k :=
      (DirectSum.decompose (homogeneousSubmodule (Fin (n + 1)) ℤ) a k).2
    refine ⟨GradedRing.proj (homogeneousSubmodule (Fin (n + 1)) ℤ) k a * X j,
      ⟨⟨k + 1, k.succ_pos, hb.mul (isHomogeneous_X ℤ j)⟩, ?_⟩, ?_⟩
    · rw [Proj.basicOpen_mul]
      exact inf_le_left.trans ((le_iSup (fun k => Proj.basicOpen (homogeneousSubmodule (Fin (n + 1)) ℤ)
        (GradedRing.proj (homogeneousSubmodule (Fin (n + 1)) ℤ) k a)) k).trans haV)
    · rw [Proj.basicOpen_mul]
      exact ⟨hk, hj⟩
  have hmem : ∀ i : Fin t.card, (t.equivFin.symm i : MvPolynomial (Fin (n + 1)) ℤ) ∈ T := fun i => ht (t.equivFin.symm i).2
  choose d hd using fun i => (hmem i).1
  refine ⟨t.card, fun i => t.equivFin.symm i, d, hd, fun p => ⟨fun hp => ?_, fun ⟨i, hi⟩ => (hmem i).2 hi⟩⟩
  obtain ⟨g, hgT, hg⟩ := hT p hp
  by_contra hn
  refine (Proj.mem_basicOpen _ _ _).mp hg ?_
  have hle : Submodule.span (MvPolynomial (Fin (n + 1)) ℤ) (t : Set (MvPolynomial (Fin (n + 1)) ℤ)) ≤
      p.asHomogeneousIdeal.toIdeal := by
    refine Submodule.span_le.mpr fun a ha => ?_
    by_contra h
    refine hn ⟨t.equivFin ⟨a, ha⟩, ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact h
  exact hle (hspan.le (Submodule.subset_span hgT))

end ProjectiveBasicOpens

theorem openProj (_ : LCoords) : LOpenProj := by
  intro n V
  obtain ⟨r, g, d, hd, hV⟩ := ProjectiveBasicOpens.exists_finite n V
  have hk : 0 < ∏ i, d i := Finset.prod_pos fun i _ => (hd i).1
  choose c hc using fun i : Fin r => Finset.dvd_prod_of_mem d (Finset.mem_univ i)
  have hc0 : ∀ i, c i ≠ 0 := fun i h => hk.ne' (by rw [hc i, h, mul_zero])
  refine ⟨r, fun i => g i ^ c i, ⟨_, hk, fun i => hc i ▸ (hd i).2.pow (c i)⟩, fun S _ _ y x hx => ?_⟩
  have h1 : ⊤ ≤ y ⁻¹ᵁ V ↔ y (IsLocalRing.closedPoint S) ∈ V :=
    ⟨fun h => h (Set.mem_univ (IsLocalRing.closedPoint S)), fun h => (Scheme.preimage_eq_top_of_closedPoint_mem y h).ge⟩
  rw [h1, hV]
  refine exists_congr fun i => ?_
  rw [ProjectiveBasicOpens.mem_basicOpen_iff hx (hd i).1 (hd i).2, map_pow, isUnit_pow_iff (hc0 i)]

end AbelianMotives.ClassicalResults₂.VersalFamily
