import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.EvenLimit
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.SectionTerms

noncomputable section
namespace FormsAsCovers.Summit.Free
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Submodule
open scoped ENNReal

variable {K F I : Type} [OpField K] [OpField F] [Consts K F] {U : Ultrafilter I} {κ : I → ℕ} {A B : I → Set F} {n : ℕ} {x y : F} {z w : I → F} {v ε : ℝ}

theorem mem_fat_iff_ev_dvd : x ∈ fat K n ∅ y ↔ ev y ∣ cut K F n * x := mem_fat_iff_cut_mul_dvd.trans ⟨fun h => (Dvd.intro _ (commute_evenEmbedding_oddEmbedding ..).eq).trans h,
  fun h => by simpa only [← mul_assoc, ← map_mul, corner_spec.1] using mul_dvd_mul_left (cut K F n) h⟩

variable (K) in
def weight (n : ℕ) (x : F) : ℝ≥0∞ := ⨅ y : F, .ofReal ‖y‖ + Rk (Kᵐᵒᵖ ∙ x) (fat K n ∅ y)

theorem weight_le (x y : F) : weight K n x ≤ .ofReal ‖y‖ + Rk (Kᵐᵒᵖ ∙ x) (fat K n ∅ y) := iInf_le _ y

theorem weight_add (x x' : F) : weight K n (x + x') ≤ weight K n x + weight K n x' := ENNReal.le_iInf_add_iInf fun a b => by
  obtain ⟨y, e, f, l⟩ := exists_gcd a b
  have mono {a} (e : y * a = a) : fat K n ∅ a ≤ fat K n ∅ y := fun _ m => mem_fat_iff_ev_dvd.2 ((map_dvd ev (Dvd.intro _ e)).trans (mem_fat_iff_ev_dvd.1 m))
  grw [weight_le _ y, l, ENNReal.ofReal_add_le, add_add_add_comm, ← Rk.anti_right (mono e), ← Rk.anti_right (mono f), ← Rk.sup_le_add]
  exact add_le_add le_rfl (Rk.mono_left ((span_singleton_le_iff_mem ..).2 (add_mem_sup (mem_span_singleton_self _) (mem_span_singleton_self _))))

theorem weight_ev (s x : F) : weight K n (ev s * x) ≤ weight K n x := le_iInf fun y => by
  grw [weight_le _ (s * y), rank_mul_le_right, ← lmul_apply K (ev s), ← Set.image_singleton, span_image, Rk.map_left]
  exact add_le_add le_rfl (Rk.anti_right fun z m => mem_fat_iff_ev_dvd.2 (by
    simpa only [map_mul, lmul_apply, ← mul_assoc, (commute_evenEmbedding_oddEmbedding ..).eq] using mul_dvd_mul_left (ev s) (mem_fat_iff_ev_dvd.1 m)))

theorem weight_ev_le (s x : F) : weight K n (ev s * x) ≤ .ofReal ‖s‖ := (weight_le _ s).trans_eq <| by
  rw [Rk.eq_zero ((span_singleton_le_iff_mem ..).2 (mem_fat_iff_ev_dvd.2 ⟨_, (commute_evenEmbedding_oddEmbedding ..).symm.left_comm _⟩)), add_zero]

theorem weight_smul (c : Kᵐᵒᵖ) (x : F) : weight K n (c • x) ≤ weight K n x := iInf_mono fun _ => add_le_add le_rfl (Rk.mono_left (span_singleton_smul_le ..))

theorem exists_of_weight (l : weight K n x < .ofReal ε) : ∃ (y : F) (a : K), ‖y‖ < ε ∧ ‖a‖ < ε ∧ x - MulOpposite.op a • x ∈ fat K n ∅ y :=
  let ⟨y, l⟩ := iInf_lt_iff.1 l; let ⟨a, h⟩ := exists_of_Rk_lt (le_add_self.trans_lt l)
  ⟨y, a, (ENNReal.ofReal_lt_ofReal_iff'.1 (le_self_add.trans_lt l)).1, h⟩

variable (K U κ) in
def IsNull (z : I → F) : Prop := Tendsto (fun i => weight K (κ i) (z i)) U (𝓝 0)

namespace IsNull

theorem of_small {s : I → F} (h : Tendsto (‖s ·‖) U (𝓝 0)) (z : I → F) : IsNull K U κ fun i => ev (s i) * z i :=
  tendsto_nhds_bot_mono' (by simpa using ENNReal.tendsto_ofReal h) fun _ => weight_ev_le ..

theorem congr (h : IsNull K U κ z) (e : ∀ i, z i = w i) : IsNull K U κ w := funext e ▸ h

theorem zero : IsNull K U κ (0 : I → F) := (of_small (s := 0) (by simp) 0).congr (by simp)

theorem add (h : IsNull K U κ z) (k : IsNull K U κ w) : IsNull K U κ (z + w) := tendsto_nhds_bot_mono' (by simpa using Tendsto.add h k) fun _ => weight_add ..

theorem ev (h : IsNull K U κ z) (s : I → F) : IsNull K U κ fun i => ev (s i) * z i := tendsto_nhds_bot_mono' h fun _ => weight_ev ..

theorem smul (h : IsNull K U κ z) (c : I → Kᵐᵒᵖ) : IsNull K U κ fun i => c i • z i := tendsto_nhds_bot_mono' h fun _ => weight_smul ..

theorem sub (h : IsNull K U κ z) (k : IsNull K U κ w) : IsNull K U κ (z - w) := (h.add (k.smul (-1))).congr (by simp [sub_eq_add_neg])

theorem mk (h : IsNull K U κ z) : Ambient.mk K U κ z = 0 := Ambient.mk_eq_zero.2 <| NormedAddGroup.tendsto_nhds_zero.2 fun ε p => by
  filter_upwards [h.eventually_lt_const (ENNReal.ofReal_pos.2 (half_pos p))] with i l
  obtain ⟨y, a, l, k, m⟩ := exists_of_weight l
  obtain ⟨w, e⟩ := mem_fat_iff_cut_mul_dvd.1 m
  grw [Real.norm_of_nonneg (Variety.size_nonneg _), ← sub_add_cancel (z i) (MulOpposite.op a • z i), Variety.size_add_le, size_le_norm, e, rank_mul_le_left, mul_norm_cut_le, smul_eq,
    size_mul_le_norm, MulOpposite.unop_op]
  linarith

end IsNull

variable [Unbounded (U : Filter I)]

theorem exists_near (h : DimLe K U κ A B 0) (m : ∀ i, z i ∈ span Kᵐᵒᵖ (ev '' A i)) : ∃ w : I → F, (∀ i, w i ∈ span Kᵐᵒᵖ (ev '' B i)) ∧ IsNull K U κ (z - w) := by
  obtain ⟨y, h⟩ := h.exists_eventually_rk_fat_le_of_dimLe
  obtain ⟨w, t⟩ := exists_tendsto (l := U.1) (ℓ := 𝓝 0) (fun i (w : span Kᵐᵒᵖ (ev '' B i)) => weight K (κ i) (z i - w)) fun V v => by
    obtain ⟨e, p, sub⟩ := ENNReal.nhds_zero_basis.mem_iff.1 v
    obtain ⟨ε, -, p, le⟩ := ENNReal.lt_iff_exists_real_btwn.1 p
    obtain ⟨δ, p, small⟩ := exists_pos_mul_lt (ENNReal.ofReal_pos.1 p) 3
    filter_upwards [h δ p] with i ⟨l, k⟩
    obtain ⟨a, n, mem⟩ := exists_of_Rk_lt (r := 2 * δ) (((Rk.mono_left ((span_singleton_le_iff_mem ..).2 (m i))).trans k).trans_lt
      (ENNReal.ofReal_lt_ofReal_iff'.2 ⟨by linarith, by linarith⟩))
    obtain ⟨w, mw, x, mx, e⟩ := mem_sup.1 mem
    refine ⟨⟨w, mw⟩, sub (le.trans_le' ?_)⟩
    have : Kᵐᵒᵖ ∙ (z i - w) ≤ (Kᵐᵒᵖ ∙ MulOpposite.op a • z i) ⊔ fat K (κ i) ∅ (y i) :=
      (span_singleton_le_iff_mem ..).2 (mem_sup.2 ⟨_, mem_span_singleton_self _, x, mem_sup_right mx, by rw [eq_sub_of_add_eq' e]; abel⟩)
    grw [weight_le _ (y i), Rk.mono_left this, Rk.sup_le_add, Rk.self, add_zero, Rk_smul_le, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  exact ⟨_, fun i => (w i).2, t⟩

theorem isNull_of_mk (h : IsStable K U κ A v) (p : ∀ i, 0 < κ i) (f : ∀ i, (A i).Finite) (v0 : 0 ≤ v) (m : ∀ i, z i ∈ span Kᵐᵒᵖ (ev '' A i)) (e : Ambient.mk K U κ z = 0) :
    IsNull K U κ z := ENNReal.tendsto_nhds_zero.2 fun e q => by
  obtain ⟨y, a, b⟩ := exists_share h p f v0
  obtain ⟨ε, -, q, le⟩ := ENNReal.lt_iff_exists_real_btwn.1 q
  obtain ⟨δ, q, small⟩ := exists_pos_mul_lt (ENNReal.ofReal_pos.1 q) (2 * v + 5)
  filter_upwards [a δ q, b δ q, (Ambient.mk_eq_zero.1 ‹_›).eventually_lt_const q] with i a b c
  grw [weight_le _ (y i), b _ (m i) c, ← ENNReal.ofReal_add (norm_nonneg _) (by positivity), ← le]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end FormsAsCovers.Summit.Free
