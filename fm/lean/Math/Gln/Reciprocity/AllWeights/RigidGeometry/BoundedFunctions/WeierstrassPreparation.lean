import Gln.Reciprocity.AllWeights.RigidGeometry.BoundedFunctions.Basic

noncomputable section

open PowerSeries

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p


namespace Weierstrass

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem exists_max_norm {T B : Set K} (hB : IsCompact B) (hT : T ⊆ B) (ne : T.Nonempty) :
    ∃ x ∈ T, ∀ y ∈ T, ‖y‖ ≤ ‖x‖ := by
  have hc : IsCompact (closure T) := hB.of_isClosed_subset isClosed_closure (closure_minimal hT hB.isClosed)
  obtain ⟨x, hx, hmax⟩ := hc.exists_isMaxOn ne.closure continuous_norm.continuousOn
  have hle : ∀ y ∈ T, ‖y‖ ≤ ‖x‖ := fun y hy => hmax (subset_closure hy)
  rcases (norm_nonneg x).eq_or_lt with h | h
  · obtain ⟨t, ht⟩ := ne
    exact ⟨t, ht, fun y hy => (hle y hy).trans (h ▸ norm_nonneg t)⟩
  · obtain ⟨t, ht, hd⟩ := Metric.mem_closure_iff.1 hx _ h
    refine ⟨t, ht, fun y hy => (hle y hy).trans ?_⟩
    rw [dist_eq_norm] at hd
    have := IsUltrametricDist.norm_add_le_max (x - t) t
    rw [sub_add_cancel] at this
    rcases le_max_iff.1 this with h' | h'
    · exact absurd h' (not_le.2 hd)
    · exact h'

def integers (S : Subfield K) : Subring K where
  carrier := {x | x ∈ S ∧ ‖x‖ ≤ 1}
  add_mem' := fun {a b} ha hb =>
    ⟨S.add_mem ha.1 hb.1, (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha.2 hb.2)⟩
  mul_mem' := fun {a b} ha hb =>
    ⟨S.mul_mem ha.1 hb.1, by rw [norm_mul]; exact mul_le_one₀ ha.2 (norm_nonneg _) hb.2⟩
  one_mem' := ⟨S.one_mem, norm_one.le⟩
  zero_mem' := ⟨S.zero_mem, by simp⟩
  neg_mem' := fun {a} ha => ⟨S.neg_mem ha.1, by rw [norm_neg]; exact ha.2⟩

variable {S : Subfield K}

theorem dvd_iff (a x : integers S) : a ∣ x ↔ ‖(x : K)‖ ≤ ‖(a : K)‖ := by
  constructor
  · rintro ⟨b, rfl⟩
    rw [Subring.coe_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) b.2.2
  · intro h
    by_cases ha : (a : K) = 0
    · rw [ha, norm_zero, norm_le_zero_iff] at h
      have : x = 0 := Subtype.ext h
      rw [this]
      exact dvd_zero a
    · refine ⟨⟨(x : K) / a, S.div_mem x.2.1 a.2.1, ?_⟩, Subtype.ext ?_⟩
      · rw [norm_div]
        exact div_le_one_of_le₀ h (norm_nonneg _)
      · change (x : K) = a * ((x : K) / a)
        field_simp

theorem isUnit_iff (a : integers S) : IsUnit a ↔ 1 ≤ ‖(a : K)‖ := by
  rw [isUnit_iff_dvd_one, dvd_iff, Subring.coe_one, norm_one]

instance : IsLocalRing (integers S) := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  rw [isUnit_iff, isUnit_iff, ← le_max_iff]
  have := IsUltrametricDist.norm_add_le_max (a : K) ((1 - a : integers S) : K)
  rw [← Subring.coe_add, add_sub_cancel, Subring.coe_one, norm_one] at this
  exact this

theorem mem_maximalIdeal_iff (a : integers S) :
    a ∈ IsLocalRing.maximalIdeal (integers S) ↔ ‖(a : K)‖ < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff, not_le]

theorem isAdicComplete (hc : IsCompact {x : K | x ∈ S ∧ ‖x‖ ≤ 1}) :
    IsAdicComplete (IsLocalRing.maximalIdeal (integers S)) (integers S) := by
  obtain ⟨π, hπ, hmax⟩ := exists_max_norm (T := {x : K | x ∈ S ∧ ‖x‖ < 1}) hc
    (fun x hx => ⟨hx.1, hx.2.le⟩) ⟨0, S.zero_mem, by simp⟩
  have hm : IsLocalRing.maximalIdeal (integers S) = Ideal.span {(⟨π, hπ.1, hπ.2.le⟩ : integers S)} := by
    ext a
    rw [mem_maximalIdeal_iff, Ideal.mem_span_singleton, dvd_iff]
    exact ⟨fun h => hmax _ ⟨a.2.1, h⟩, fun h => h.trans_lt hπ.2⟩
  have key : ∀ (n : ℕ) (x y : integers S),
      x ≡ y [SMOD (IsLocalRing.maximalIdeal (integers S) ^ n • ⊤ : Submodule (integers S) (integers S))] ↔
        ‖(x : K) - y‖ ≤ ‖π‖ ^ n := by
    intro n x y
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, hm, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
      dvd_iff, Subring.coe_pow, norm_pow]
    rfl
  have lim : Filter.Tendsto (fun n : ℕ => ‖π‖ ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hπ.2
  refine { haus' := fun x hx => ?_, prec' := fun f hf => ?_ }
  · have : ‖(x : K) - (0 : integers S)‖ ≤ 0 := ge_of_tendsto' lim fun n => (key n x 0).1 (hx n)
    exact Subtype.ext (sub_eq_zero.1 (norm_le_zero_iff.1 this))
  · have hf' : ∀ m n, m ≤ n → ‖(f m : K) - f n‖ ≤ ‖π‖ ^ m := fun m n h => (key m _ _).1 (hf h)
    have hcau : CauchySeq fun n => (f n : K) :=
      cauchySeq_of_le_tendsto_0' _ (fun m n h => by rw [dist_eq_norm]; exact hf' m n h) lim
    obtain ⟨L, hL, ht⟩ := cauchySeq_tendsto_of_isComplete hc.isComplete (fun n => (f n).2) hcau
    refine ⟨⟨L, hL⟩, fun n => (key n _ _).2 ?_⟩
    exact le_of_tendsto ((tendsto_const_nhds.sub ht).norm) (Filter.eventually_atTop.2 ⟨n, fun m h => hf' n m h⟩)

theorem norm_root_lt_one {P : Polynomial K} (hm : P.Monic) (hP : ∀ n < P.natDegree, ‖P.coeff n‖ < 1) {c : K}
    (hc : P.IsRoot c) : ‖c‖ < 1 := by
  by_contra h
  rw [not_lt] at h
  have h0 : 0 < ‖c‖ := one_pos.trans_le h
  rw [Polynomial.IsRoot, Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_mul] at hc
  have : ‖∑ i ∈ Finset.range P.natDegree, P.coeff i * c ^ i‖ < ‖c‖ ^ P.natDegree := by
    refine Finset.sum_induction _ (fun x => ‖x‖ < ‖c‖ ^ P.natDegree)
      (fun a b ha hb => (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt ha hb))
      (by rw [norm_zero]; exact pow_pos h0 _) fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    rw [norm_mul, norm_pow]
    exact (mul_lt_of_lt_one_left (pow_pos h0 _) (hP i hi')).trans_le (pow_le_pow_right₀ h hi'.le)
  rw [eq_neg_of_add_eq_zero_left hc, norm_neg, norm_pow] at this
  exact lt_irrefl _ this

theorem exists_factors [IsAlgClosed K] (hc : ∀ r : ℝ, IsCompact {x : K | x ∈ S ∧ ‖x‖ ≤ r}) {f : K⟦X⟧}
    (hS : ∀ n, coeff n f ∈ S) {r : ℝ} (hr : ∀ n, ‖coeff n f‖ ≤ r) (ne : f ≠ 0) :
    ∃ (u : K) (Z : Multiset K) (w : K⟦X⟧), u ≠ 0 ∧ (∀ c ∈ Z, ‖c‖ < 1) ∧ (∀ n, coeff n w ∈ S) ∧
      constantCoeff w = 1 ∧ (∀ n, ‖coeff n w‖ ≤ 1) ∧ f = C u * (Z.map fun c => X - C c).prod * w := by
  have := isAdicComplete (hc 1)
  obtain ⟨a, ⟨N, hN⟩, hmax⟩ := exists_max_norm (T := Set.range fun n => coeff n f) (hc r)
    (by rintro _ ⟨n, rfl⟩; exact ⟨hS n, hr n⟩) (Set.range_nonempty _)
  have hN' : coeff N f = a := hN
  have hle : ∀ n, ‖coeff n f‖ ≤ ‖a‖ := fun n => hmax _ ⟨n, rfl⟩
  have ha : a ≠ 0 := by
    rintro rfl
    refine ne (PowerSeries.ext fun n => ?_)
    have := hle n
    rw [norm_zero, norm_le_zero_iff] at this
    rw [this, map_zero]
  have haS : a ∈ S := hN' ▸ hS N
  let g : (integers S)⟦X⟧ := PowerSeries.mk fun n => ⟨coeff n f / a, S.div_mem (hS n) haS, by
    rw [norm_div]; exact div_le_one_of_le₀ (hle n) (norm_nonneg _)⟩
  have hgN : coeff N g = 1 := by
    refine Subtype.ext ?_
    simp only [g, coeff_mk, hN', div_self ha, Subring.coe_one]
  have hg : g.map (IsLocalRing.residue (integers S)) ≠ 0 := by
    intro h
    have := congrArg (coeff N) h
    rw [coeff_map, hgN, map_one, map_zero] at this
    exact one_ne_zero this
  have hfg : f = C a * g.map (integers S).subtype := by
    ext n
    rw [coeff_C_mul, coeff_map]
    simp only [g, coeff_mk, Subring.subtype_apply]
    field_simp
  obtain ⟨P, h, H⟩ := exists_isWeierstrassFactorization hg
  obtain ⟨b, hb⟩ := isUnit_iff_constantCoeff.1 H.isUnit
  have hm : (P.map (integers S).subtype).Monic := H.isDistinguishedAt.monic.map _
  refine ⟨a * ((b : integers S) : K), (P.map (integers S).subtype).roots,
    (C ((b⁻¹ : (integers S)ˣ) : integers S) * h).map (integers S).subtype, mul_ne_zero ha ?_, fun c hc => ?_,
    fun n => ?_, ?_, fun n => ?_, ?_⟩
  · exact fun h0 => b.ne_zero (Subtype.ext h0)
  · refine norm_root_lt_one hm (fun n hn => ?_) (Polynomial.isRoot_of_mem_roots hc)
    rw [H.isDistinguishedAt.monic.natDegree_map] at hn
    rw [Polynomial.coeff_map]
    exact (mem_maximalIdeal_iff _).1 (H.isDistinguishedAt.mem hn)
  · rw [coeff_map]
    exact (coeff n (C ((b⁻¹ : (integers S)ˣ) : integers S) * h)).2.1
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_C_mul, coeff_zero_eq_constantCoeff_apply, ← hb,
      Units.inv_mul, map_one]
  · rw [coeff_map]
    exact (coeff n (C ((b⁻¹ : (integers S)ˣ) : integers S) * h)).2.2
  · have h1 : (((P.map (integers S).subtype).roots.map fun c => X - C c).prod : K⟦X⟧) =
        (P : (integers S)⟦X⟧).map (integers S).subtype := by
      rw [← Polynomial.polynomial_map_coe]
      conv_rhs => rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic hm]
      rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_multiset_prod, Multiset.map_map]
      congr 2
      ext1 c
      simp
    have h2 : (C ((b : integers S) : K) : K⟦X⟧) = (C (b : integers S)).map (integers S).subtype := by
      rw [map_C]
      rfl
    have h3 : g = C (b : integers S) * ((P : (integers S)⟦X⟧) * (C ((b⁻¹ : (integers S)ˣ) : integers S) * h)) := by
      rw [mul_left_comm, ← mul_assoc (C _), ← map_mul, Units.mul_inv, map_one, one_mul]
      exact H.eq_mul
    rw [h1, map_mul C, h2, mul_assoc, mul_assoc, ← map_mul, ← map_mul, ← h3]
    exact hfg

theorem isCompact_ball (E : IntermediateField ℚ_[p] 𝕂) [FiniteDimensional ℚ_[p] E] (r : ℝ) :
    IsCompact {x : 𝕂 | x ∈ E.toSubfield ∧ ‖x‖ ≤ r} := by
  have : FiniteDimensional ℚ_[p] (Subalgebra.toSubmodule E.toSubalgebra) := ‹FiniteDimensional ℚ_[p] E›
  have : ProperSpace (Subalgebra.toSubmodule E.toSubalgebra) := FiniteDimensional.proper ℚ_[p] _
  have h := (isCompact_closedBall (0 : Subalgebra.toSubmodule E.toSubalgebra) r).image continuous_subtype_val
  convert h using 1
  ext x
  constructor
  · intro hx
    exact ⟨⟨x, hx.1⟩, mem_closedBall_zero_iff.2 hx.2, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, mem_closedBall_zero_iff.1 hy⟩

end Weierstrass

theorem IsBounded.exists_factors {f : 𝕂⟦X⟧} (hf : IsBounded f) (ne : f ≠ 0) : ∃ (u : 𝕂) (Z : Multiset 𝕂) (w : 𝕂⟦X⟧),
    u ≠ 0 ∧ (∀ c ∈ Z, ‖c‖ < 1) ∧ IsPrincipalUnit w ∧ f = C u * (Z.map fun c => X - C c).prod * w := by
  obtain ⟨⟨E, hE, hmem⟩, r, hr⟩ := hf
  obtain ⟨u, Z, w, hu, hZ, hw, h1, hn, h⟩ :=
    Weierstrass.exists_factors (S := E.toSubfield) (Weierstrass.isCompact_ball E) hmem hr ne
  exact ⟨u, Z, w, hu, hZ, ⟨⟨⟨E, hE, hw⟩, 1, hn⟩, h1, hn⟩, h⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
