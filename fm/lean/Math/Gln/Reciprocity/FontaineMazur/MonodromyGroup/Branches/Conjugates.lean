import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Branches.SampleIndependentSubspaces

noncomputable section

open Filter hiding map_sup map_inf
open Topology Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy.Branches

variable {Λ : DepthSpace} {G : Ground Λ} {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] {ξ : Grading G.Sub μ} {Ω Ω' : Set X}
  {V T T' : G.Sub} {x x' : X} {r r' η η' : ℝ}

open Metric (closedBall)

variable (ξ V) in
structure HasDistances : Prop where
  splits : (ξ.read G.tensor.left).Splits V
  val_inf : ∀ {Ω Ω'}, MeasurableSet Ω → MeasurableSet Ω' →
    val ((place G 0 0).sub (G.tensor.left (ξ Ω) ⊓ V) ⊓ (place G 1 0).sub (G.tensor.left (ξ Ω') ⊓ V)) =
      ∫ z in Ω ×ˢ Ω', val V - dist z.1 z.2 / 2 ∂μ.prod μ

variable (ξ V) in
structure IsBranching (b : X → G.Sub) : Prop where
  splits : (ξ.read G.tensor.left).Splits V
  isRight : ∀ x, IsRight (b x)
  isometry : Isometry b
  val_eq : ∀ x, val (b x) = val V
  dist_le : ∀ {Ω x r}, MeasurableSet Ω → Ω ⊆ closedBall x r → dist (G.tensor.left (ξ Ω) ⊓ b x) (G.tensor.left (ξ Ω) ⊓ V) ≤ r * μ.real Ω

variable (ξ V) in
structure NearBranch (x' : X) (T : G.Sub) (η : ℝ) : Prop where
  isRight : IsRight T
  abs_le : ∀ {Ω x r}, MeasurableSet Ω → Ω ⊆ closedBall x r →
    |dist (G.tensor.left (ξ Ω) ⊓ T) (G.tensor.left (ξ Ω) ⊓ V) - dist x x' * μ.real Ω| ≤ (r + η) * μ.real Ω

theorem NearBranch.dist_le (h : NearBranch ξ V x T η) (hΩ : MeasurableSet Ω) (sub : Ω ⊆ closedBall x r) :
    dist (G.tensor.left (ξ Ω) ⊓ T) (G.tensor.left (ξ Ω) ⊓ V) ≤ (r + η) * μ.real Ω := by simpa using h.abs_le hΩ sub

theorem NearBranch.abs_dist_sub_le (h : NearBranch ξ V x T η) (h' : NearBranch ξ V x' T' η') : |dist T T' - dist x x'| ≤ η + η' := by
  refine le_of_forall_le_add_mul (c := 2) fun r pos => ?_
  have m := real_closedBall_pos μ x pos
  have a := _root_.abs_le.1 ((_root_.abs_dist_sub_le _ _ (G.tensor.left (ξ (closedBall x r)) ⊓ T')).trans
    (h.dist_le (r := r) measurableSet_closedBall subset_rfl))
  have b := _root_.abs_le.1 (h'.abs_le (x := x) (r := r) measurableSet_closedBall subset_rfl)
  rw [h.1.dist_inf h'.1, ξ.val_eq measurableSet_closedBall, dist_comm (_ ⊓ V)] at a
  refine _root_.abs_le.2 ⟨le_of_mul_le_mul_right ?_ m, le_of_mul_le_mul_right ?_ m⟩ <;> linarith [a.1, a.2, b.1, b.2]

namespace HasDistances

variable (h : HasDistances ξ V) (hΩ : MeasurableSet Ω) (hΩ' : MeasurableSet Ω')
include h

include hΩ hΩ' in
theorem val_inf_mem (sub : Ω ⊆ closedBall x r) (sub' : Ω' ⊆ closedBall x' r') :
    val ((place G 0 0).sub (G.tensor.left (ξ Ω) ⊓ V) ⊓ (place G 1 0).sub (G.tensor.left (ξ Ω') ⊓ V)) ∈
      Icc ((val V - (dist x x' + r + r') / 2) * (μ.real Ω * μ.real Ω')) ((val V - (dist x x' - r - r') / 2) * (μ.real Ω * μ.real Ω')) := by
  rw [h.val_inf hΩ hΩ', ← measureReal_prod_prod]
  have near (z) (hz : z ∈ Ω ×ˢ Ω') := abs_le.1 ((dist_dist_dist_le z.1 z.2 x x').trans (add_le_add (sub hz.1) (sub' hz.2)))
  exact ⟨le_setIntegral (by fun_prop) (hΩ.prod hΩ') fun z hz => by linarith [(near z hz).2],
    setIntegral_le (by fun_prop) (hΩ.prod hΩ') fun z hz => by linarith [(near z hz).1]⟩

include hΩ in
theorem val_part : val (G.tensor.left (ξ Ω) ⊓ V) = val V * μ.real Ω := by
  have ge {Ω} (hΩ : MeasurableSet Ω) : -val (V ⊓ ξ.read G.tensor.left (by simp) Ω) ≤ ∫ _ in Ω, -val V ∂μ := by
    refine le_setIntegral_of_local (m := fun Ω => -val (V ⊓ ξ.read G.tensor.left (by simp) Ω)) (C := 1) continuous_const
      (neg_nonpos.2 (CompleteMetricLattice.val_nonneg _)) (fun hA hB d => by linarith [h.splits.val_inf_union hA hB d])
      (fun {A x r} hA _ sub => ?_) hΩ
    obtain zero | pos := (measureReal_nonneg (μ := μ) (s := A)).eq_or_lt
    · simpa [← zero] using CompleteMetricLattice.val_nonneg _
    have := (h.val_inf_mem hA hA sub sub).1.trans (val_mono (inf_le_inf_right _ ((place G 0 0).sub_le_sub.2 inf_le_left)))
    rw [place_left_eq, (on_atSample (mem_singleton _)).val_inf (on_placed (by simp) (by simp))] at this
    simp only [Embedding.val_sub, ξ.val_eq hA, dist_self, inf_comm _ V] at this
    exact le_of_mul_le_mul_right (by simp only [read_apply]; linarith) pos
  have a := ge hΩ
  have b := ge hΩ.compl
  have c := h.splits.val_add hΩ
  simp only [setIntegral_const, probReal_compl_eq_one_sub hΩ, read_apply, smul_eq_mul, inf_comm V] at a b c
  linarith

theorem exists_nearBranch (x' : X) (pos : 0 < r') : ∃ T, NearBranch ξ V x' T (4 * r') := by
  have m := real_closedBall_pos μ x' pos
  have hB : MeasurableSet (closedBall x' r') := measurableSet_closedBall
  obtain ⟨T, hT, near⟩ := exists_near_product (Z := ξ (closedBall x' r')) (c := 3 * r' * μ.real (closedBall x' r'))
    (inf_le_left (b := V)) (by
      have := (h.val_inf_mem hB hB subset_rfl subset_rfl).1
      rw [dist_self] at this
      rw [h.val_part hB, ξ.val_eq hB]; linarith [mul_pos pos (mul_pos m m)])
  refine ⟨T, hT, fun {Ω x r} hΩ sub => ?_⟩
  obtain ⟨lo, hi⟩ := h.val_inf_mem hΩ hB sub subset_rfl
  generalize closedBall x' r' = B at *
  have d {s s' : ℕ} (ne : s' ≠ s) (Z S S' : G.Sub) := dist_inf_inf_of_on (on_atSample (S := Z) (mem_singleton (.inl s : ℕ ⊕ ℕ)))
    (on_placed (s := s') (e := 0) (S := S) (by simpa) (by simp)) (on_placed (s := s') (e := 0) (S := S') (by simpa) (by simp))
  have v {s s' : ℕ} (ne : s' ≠ s) (Z S : G.Sub) := (on_atSample (S := Z) (mem_singleton (.inl s : ℕ ⊕ ℕ))).val_inf
    (on_placed (s := s') (e := 0) (S := S) (by simpa) (by simp))
  have d0 := d zero_ne_one (ξ B) (G.tensor.left (ξ Ω) ⊓ T) (G.tensor.left (ξ Ω) ⊓ V)
  have e : (atSample G 1).sub (ξ B) ⊓ (place G 0 0).sub (G.tensor.left (ξ Ω) ⊓ T) =
      (atSample G 0).sub (ξ Ω) ⊓ (place G 1 0).sub (G.tensor.left (ξ B) ⊓ T) := by
    simp only [map_inf, place_left_eq, hT 1 0]; exact inf_left_comm ..
  have e' : (atSample G 0).sub (ξ Ω) ⊓ (place G 1 0).sub (G.tensor.left (ξ B) ⊓ V) ⊓
      ((atSample G 1).sub (ξ B) ⊓ (place G 0 0).sub (G.tensor.left (ξ Ω) ⊓ V)) =
      (place G 0 0).sub (G.tensor.left (ξ Ω) ⊓ V) ⊓ (place G 1 0).sub (G.tensor.left (ξ B) ⊓ V) := by
    simp only [map_inf, place_left_eq]; order
  have t := abs_le.1 ((abs_dist_sub_le _ _ ((atSample G 1).sub (ξ B) ⊓ (place G 0 0).sub (G.tensor.left (ξ Ω) ⊓ V))).trans
    (d one_ne_zero (ξ Ω) (G.tensor.left (ξ B) ⊓ T) (G.tensor.left (ξ B) ⊓ V)).le)
  rw [← e, d0, dist_eq_val_add_sub ((atSample G 0).sub _ ⊓ _), e', v zero_ne_one, v one_ne_zero] at t
  simp only [Embedding.val_sub, Embedding.dist_sub, h.val_part hB, h.val_part hΩ, ξ.val_eq hB, ξ.val_eq hΩ] at t
  have := mul_le_mul_of_nonneg_left near (measureReal_nonneg (μ := μ) (s := Ω))
  refine abs_le.2 ⟨le_of_mul_le_mul_right ?_ m, le_of_mul_le_mul_right ?_ m⟩ <;> linarith [t.1, t.2]

theorem exists_isBranching : ∃ b, IsBranching ξ V b := by
  have ex (x : X) : ∃ T, NearBranch ξ V x T 0 := by
    choose T hT using fun n : ℕ => h.exists_nearBranch x (r' := 1 / (n + 1)) (by positivity)
    have lim : Tendsto (fun n : ℕ => 4 * (1 / (n + 1 : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 4
    obtain ⟨T', l⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' (s := T) _
      (fun n m le => le_trans (by simp) (((hT n).abs_dist_sub_le (hT m)).trans (by gcongr))) (add_zero (0 : ℝ) ▸ lim.add lim))
    exact ⟨T', isClosed_isRight.mem_of_tendsto l (.of_forall fun n => (hT n).1), fun hΩ sub => le_of_tendsto_of_tendsto'
      (((tendsto_const_nhds.inf_nhds l).dist tendsto_const_nhds).sub_const _).abs ((lim.const_add _).mul_const _)
      fun n => (hT n).2 hΩ sub⟩
  choose b hb using ex
  refine ⟨b, h.splits, fun x => (hb x).1, .of_dist_eq fun x y => by simpa [sub_eq_zero] using (hb x).abs_dist_sub_le (hb y),
    fun x => eq_of_forall_dist_le fun r pos => ?_, fun hΩ sub => by simpa using (hb _).dist_le hΩ sub⟩
  have := (abs_val_sub_val_le ..).trans ((hb x).dist_le (r := r) measurableSet_closedBall subset_rfl)
  have m := real_closedBall_pos μ x pos
  rw [(hb x).1.val_inf, h.val_part measurableSet_closedBall, ξ.val_eq measurableSet_closedBall, mul_comm, ← sub_mul, abs_mul,
    abs_of_pos m, add_zero] at this
  exact le_of_mul_le_mul_right this m

end HasDistances

namespace IsBranching

variable {b : X → G.Sub} (h : IsBranching ξ V b)
include h

theorem val_inf (x y : X) : val (b x ⊓ b y) = val V - dist x y / 2 := by
  rw [← h.isometry.dist_eq, dist_eq_val_add_sub, h.val_eq, h.val_eq]; ring

theorem val_sup (x y : X) : val (b x ⊔ b y) = val V + dist x y / 2 := by
  linarith [val_sup_add_val_inf (b x) (b y), h.val_inf x y, h.val_eq x, h.val_eq y]

theorem isIntegral (s e : ℕ) :
    IsIntegral {(.inl s : ℕ ⊕ ℕ)} (ξ.read (atSample G s).sub) ((place G s e).sub V) fun x => (place G s e).sub (b x) := by
  refine ⟨fun _ => on_atSample rfl, fun x => (h.isRight x).on (by simp), (place G s e).continuous_sub.comp h.isometry.continuous, 1,
    fun {Ω x r} hΩ _ sub => ?_⟩
  simp only [read_apply, ← place_left_eq (e := e), ← map_inf, ← map_sup, Embedding.relVal_sub, one_mul]
  refine ⟨(relVal_mono le_rfl inf_le_right).trans ((relVal_le_dist' ..).trans (h.dist_le hΩ sub)), ?_⟩
  refine (relVal_mono (h.splits hΩ) le_rfl).trans ?_
  simp only [read_apply]
  rw [relVal_sup_eq_of_le (inf_le_right.trans le_sup_left), inf_comm]
  exact (relVal_mono le_rfl (inf_le_right.trans le_sup_right)).trans
    ((relVal_le_dist' ..).trans ((dist_comm ..).trans_le (h.dist_le hΩ sub)))

end IsBranching

end FontaineMazurTheory.Monodromy.Branches
