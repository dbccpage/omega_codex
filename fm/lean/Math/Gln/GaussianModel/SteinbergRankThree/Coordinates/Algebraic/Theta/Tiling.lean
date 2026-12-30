import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.Theta.FibrePolynomial
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Counts.Equidistribution
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Modulus
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

noncomputable section

namespace SteinbergRankThree.Coordinates.Theta
open Filter Topology MeasureTheory
open scoped Pointwise

variable [Datum] {m : ℕ} {T : Set Addr} {Z : Set G} {x : AffineTransversal}

structure IsTile (m : ℕ) (T : Set Addr) : Prop where
  measurable : MeasurableSet T
  bounded : IsCompact (closure T)
  cover (u : Addr) : ∃! a : D, matL a ∈ matricesWithRowsInSubgroup m ∧ u - addr a ∈ T

theorem eventually_exists_tile {V : Set Addr} (h : V ∈ 𝓝 0) : ∀ᶠ m in atTop, ∃ T ⊆ V, IsTile m T := by
  obtain ⟨W, n, l, k⟩ := local_compact_nhds h
  obtain ⟨e, me, inj⟩ : ∃ e : Addr → ℝ, Measurable e ∧ e.Injective :=
    let ⟨_, a, b⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated Addr
    ⟨_, (measurable_embeddingReal _).comp a, (measurableEmbedding_embeddingReal _).injective.comp b⟩
  filter_upwards [eventually_exists_site n] with m near
  refine ⟨{u | u ∈ W ∧ ∀ a : D, matL a ∈ matricesWithRowsInSubgroup m → u - addr a ∈ W → e u ≤ e (u - addr a)}, fun _ h => l h.1, ?_,
    k.closure_of_subset fun _ h => h.1, fun u => ?_⟩
  · have w := k.measurableSet.mem
    exact (w.and <| .forall fun a => measurable_const.imp <| (w.comp (measurable_sub_const _)).imp
      (measurableSet_le me (me.comp (measurable_sub_const _))).mem).setOf
  obtain ⟨a, ⟨p, q⟩, least⟩ := Set.exists_min_image {a : D | matL a ∈ matricesWithRowsInSubgroup m ∧ u - addr a ∈ W} (fun a => e (u - addr a))
    (finite_sites ((Homeomorph.subLeft u).isCompact_preimage.2 k) m) <| by
      obtain ⟨a, p, q⟩ := near 0 (-u)
      exact ⟨-a, by simpa using p, by simpa [add_comm] using q⟩
  refine ⟨a, ⟨p, q, fun b r => ?_⟩, fun b ⟨r, s, t⟩ => ?_⟩
  · rw [sub_sub, ← map_add]; exact fun s => least _ ⟨by simpa using add_mem p r, s⟩
  · have := t (a - b) (by simpa using sub_mem p r)
    rw [map_sub, sub_sub_sub_cancel_right] at this
    exact addr.injective (sub_right_injective (inj ((this q).antisymm (least b ⟨r, s⟩))))

theorem IsTile.volume_eq (h : IsTile m T) : volume T = .ofReal (density * (ℓ : ℝ) ^ (9 * m))⁻¹ := by
  classical
  obtain ⟨g, c, s, p, one⟩ := Sums.exists_unity
  have pos (m) : 0 < (ℓ : ℝ) ^ (9 * m) := pow_pos (one_pos.trans Sums.one_lt) _
  have d : density * ∫ u, g u = 1 := tendsto_nhds_unique (tendsto_sum_sites c s) <| tendsto_const_nhds.congr fun m => by
    have := Sums.finsum_eq s m 0 0
    simp only [sub_zero, add_zero, one] at this
    rw [this, div_self (pos m).ne']
  let F (a : D) (u : Addr) := if matL a ∈ matricesWithRowsInSubgroup m ∧ u - addr a ∈ T then ENNReal.ofReal (g u) else 0
  have me a : Measurable (F a) := .ite ((MeasurableSet.const _).inter (measurable_sub_const _ h.measurable)) (by fun_prop) measurable_const
  have a u : ∑' a, F a u = .ofReal (g u) :=
    let ⟨a, x, y⟩ := h.cover u
    (tsum_eq_single a fun b n => ite_eq_right (mt (y b) n)).trans (ite_eq_left x)
  have b u : ∑' a, F a (addr a + u) = T.indicator (fun _ => .ofReal (ℓ ^ (9 * m))) u := by
    by_cases i : u ∈ T
    · rw [Set.indicator_of_mem i, ← one m u, Sums.sum,
        ENNReal.ofReal_tsum_of_nonneg (fun a => by split_ifs; exacts [p _, le_rfl]) (Sums.hasSum s m 0 u).summable]
      simp [F, i, apply_ite ENNReal.ofReal]
    · simp [F, i]
  have e : ∫⁻ u, ∑' a, F a (addr a + u) = ∫⁻ u, ∑' a, F a u := by
    rw [lintegral_tsum fun a => (me a).aemeasurable, lintegral_tsum fun a => by fun_prop]
    exact tsum_congr fun a => lintegral_add_left_eq_self (F a) _
  simp only [a, b] at e
  rw [lintegral_indicator_const h.measurable, ← ofReal_integral_eq_lintegral_ofReal (c.integrable_of_hasCompactSupport s) (.of_forall p)] at e
  rw [mul_inv, inv_eq_of_mul_eq_one_right d, ← div_eq_mul_inv, ENNReal.ofReal_div_of_pos (pos m)]
  exact (ENNReal.eq_div_iff (ENNReal.ofReal_pos.2 (pos m)).ne' ENNReal.ofReal_ne_top).2 e

def tileOver (Z : Set G) (T : Set Addr) : Set AffineTransversal := {x | x.1 ∈ Z ∧ x.2 * (x.1.1⁻¹ : Addrˣ) ∈ T}

theorem mem_tileOver : x ∈ tileOver Z T ↔ x.1 ∈ Z ∧ ∃ v ∈ T, x.2 = v * x.1.1 := by
  simp only [← Units.mul_inv_eq_iff_eq_mul, exists_eq_right']; rfl

theorem mem_smul_tileOver' {a : D} : x ∈ Aff.ofShift a • tileOver Z T ↔ x.1 ∈ Z ∧ x.2 * (x.1.1⁻¹ : Addrˣ) - addr a ∈ T := by
  simp [Set.mem_smul_set_iff_inv_smul_mem, ofShift_inv, ofShift_smul_affineTransversal, tileOver, neg_add_eq_sub, sub_mul]

theorem mem_smul_tileOver {a : D} : x ∈ Aff.ofShift a • tileOver Z T ↔ x.1 ∈ Z ∧ ∃ v ∈ T, x.2 = (addr a + v) * x.1.1 := by
  simp only [mem_smul_tileOver', ← Units.mul_inv_eq_iff_eq_mul, ← sub_eq_iff_eq_add', exists_eq_right']

theorem continuous_untwist : Continuous fun x : AffineTransversal => x.2 * (x.1.1⁻¹ : Addrˣ) :=
  continuous_snd.mul (Units.continuous_val.comp continuous_fst.subtype_val.inv)

theorem measurableSet_tileOver (z : MeasurableSet Z) (t : MeasurableSet T) : MeasurableSet (tileOver Z T) :=
  (measurable_fst z).inter (continuous_untwist.measurable t)

theorem tileOver_mono {Z' T'} (z : Z ⊆ Z') (t : T ⊆ T') : tileOver Z T ⊆ tileOver Z' T' := fun _ h => ⟨z h.1, t h.2⟩

theorem isCompact_tileOver (z : IsCompact Z) (t : IsCompact T) : IsCompact (tileOver Z T) := by
  convert (z.prod t).image (f := fun x : AffineTransversal => (x.1, x.2 * x.1.1)) (by fun_prop)
  exact (congrFun (Set.image_eq_preimage_of_inverse (g := fun x : AffineTransversal => (x.1, x.2 * (x.1.1⁻¹ : Addrˣ))) (fun _ => by simp) fun _ => by simp) (Z ×ˢ T)).symm

theorem volume_tileOver (z : MeasurableSet Z) (t : MeasurableSet T) : volume (tileOver Z T) = volume Z * volume T := by
  rw [Measure.volume_eq_prod, Measure.prod_apply (measurableSet_tileOver z t), mul_comm, ← lintegral_indicator_const z]
  refine lintegral_congr fun g => ?_
  by_cases i : g ∈ Z
  · have := Addr.volume_mul_right g.1 T
    rw [Set.image_eq_preimage_of_inverse (g := fun u : Addr => u * (g.1⁻¹ : Addrˣ)) (fun _ => by simp) fun _ => by simp] at this
    simpa [tileOver, i, Set.preimage] using this
  · simp [tileOver, i]

namespace IsTile

theorem real_tileOver (h : IsTile m T) (z : MeasurableSet Z) : volume.real (tileOver Z T) = volume.real Z / (density * (ℓ : ℝ) ^ (9 * m)) := by
  have := density_pos
  rw [Measure.real, volume_tileOver z h.measurable, h.volume_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]; rfl

theorem pairwiseDisjoint (h : IsTile m T) (Z) : {a : D | matL a ∈ matricesWithRowsInSubgroup m}.PairwiseDisjoint fun a => Aff.ofShift a • tileOver Z T :=
  fun _ a _ b n => Set.disjoint_left.2 fun _ p q => n ((h.cover _).unique ⟨a, (mem_smul_tileOver'.1 p).2⟩ ⟨b, (mem_smul_tileOver'.1 q).2⟩)

theorem exists_mem (h : IsTile m T) (z : x.1 ∈ Z) : ∃ a : D, matL a ∈ matricesWithRowsInSubgroup m ∧ x ∈ Aff.ofShift a • tileOver Z T := by
  simpa only [mem_smul_tileOver', z, true_and] using (h.cover _).exists

theorem finite_meets (h : IsTile m T) {C : Set AffineTransversal} (c : IsCompact C) (Z) :
    {a : D | matL a ∈ matricesWithRowsInSubgroup m ∧ (Aff.ofShift a • tileOver Z T ∩ C).Nonempty}.Finite :=
  (finite_sites (((c.image continuous_untwist).prod h.bounded).image continuous_sub) m).subset fun _ ⟨p, x, q, r⟩ =>
    ⟨p, (_, _), ⟨⟨x, r, rfl⟩, subset_closure (mem_smul_tileOver'.1 q).2⟩, sub_sub_cancel ..⟩

theorem exists_cover (h : IsTile m T) {C : Set AffineTransversal} (c : IsCompact C) :
    ∃ F : Finset D, (∀ a ∈ F, matL a ∈ matricesWithRowsInSubgroup m) ∧ ∀ Z, ∀ x ∈ C, x.1 ∈ Z → ∃ a ∈ F, x ∈ Aff.ofShift a • tileOver Z T := by
  refine ⟨(h.finite_meets c .univ).toFinset, fun a p => ((Set.Finite.mem_toFinset _).1 p).1, fun Z x r z => ?_⟩
  obtain ⟨a, p, q⟩ := h.exists_mem (Set.mem_univ x.1)
  exact ⟨a, (Set.Finite.mem_toFinset _).2 ⟨p, x, q, r⟩, mem_smul_tileOver'.2 ⟨z, (mem_smul_tileOver'.1 q).2⟩⟩

end IsTile
end SteinbergRankThree.Coordinates.Theta
