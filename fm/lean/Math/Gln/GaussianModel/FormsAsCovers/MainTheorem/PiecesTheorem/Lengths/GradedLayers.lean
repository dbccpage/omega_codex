import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lengths.RankOnLayer
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lengths.LengthMeasure
import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.GradingAction
import Gln.GaussianModel.FormsAsCovers.NearClass.Diagonal.Jets
noncomputable section
namespace FormsAsCovers.Summit.Prime.Banded
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Residues Lin.Sub MeasureTheory Filter Topology Finset
open GaussianFoundations.TestsBoundedBy (even odd spare)
open GaussianFoundations.Galois (SubField)
open Grand.Volume (Exact)
open scoped NNReal
variable {Ω L : Lin} [Tensor Ω] [Complete Ω] [Products Ω] [Tensor L] [Complete L] [Products L] {k : SubField Ω} [Exact k] {Z G : Type} [MetricSpace Z] [CompactSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [Group G] [TopologicalSpace G] [MulAction G Z] {B : Banded k Z G} {r ε : ℝ} {m n b : ℕ} {δ : ℝ≥0} {M : B.Rep L} {S : Set Site}

theorem exists_odd {α : Type} [MulAction Laurent.Sym α] [Nominal α] (x : α) (c : S.Countable) : ∃ g : Laurent.Sym, (∀ s ∈ S, g s = s) ∧ Lies (.range odd ∪ S) (g • x) :=
  let ⟨_, t, l⟩ := exists_lies x
  (Near.Diagonal.exists_into c t (Set.subset_union_right (s := .range odd)) fun f => Set.not_countable_univ (α := Site) <| by
    simpa using ((f.countable.union c).mono (s₁ := .range odd) (by simp)).preimage odd.injective).imp fun g h => ⟨h.1, (l.image g).mono h.2⟩

theorem excess_img_add_le {a : Op L} {X Y U : L.Sub Unit} (h : Keeps a Y) (p : X ≤ Y) (q : Y ≤ U) : exc (img a U) Y + exc (img a Y) X ≤ exc (img a U) X := by
  have := excess_mono₃ (le_inf (img_mono (a := a) q) h) (inf_le_right (a := img a U) (b := X))
  rw [excess_of_ge₂ (inf_le_inf_left _ p)] at this
  linarith [excess_eq_rank_sub_rank_inf₂ (img a U) Y, excess_eq_rank_sub_rank_inf₂ (img a U) X]

theorem exists_odd_grading {A P} {X : ℕ → L.Sub Unit} (mono : Monotone X) (zero : X 0 = ⊥) (last : ∀ l, n ≤ l → X l = P) (lies : ∀ l, On (.range odd ∪ S) (X l))
    (keeps : ∀ l, ∀ a ∈ A, Keeps a (X l)) : ∃ F : Grading A P, F.n = n ∧ (∀ l, F.step l = X l) ∧ ∀ i, Lies (.range odd ∪ S) (F.e i) := by
  obtain ⟨F, e, step⟩ := exists_grading mono zero last keeps
  choose T sub c fix using lies
  obtain ⟨g, f, l⟩ := exists_odd F.e (Set.countable_iUnion c)
  have eq (l) : (∑ i ∈ range l, g • F.e i).range = X l := by
    rw [← smul_sum, Op.range_smul, ← Grading.step, step]; exact fix _ g fun s m => f s (Set.mem_iUnion.2 ⟨_, m⟩)
  exact ⟨⟨n, (g • F.e ·), F.orth.map (MulSemiringAction.toRingHom _ _ g), fun l => by simp [F.zero (e ▸ l)], by simp [eq, last], by simpa only [eq]⟩, rfl, eq,
    fun i => (l.apply i).mono (by simpa)⟩

structure Rep.Grades (M : B.Rep L) (X : ℕ → L.Sub Unit) (n : ℕ) (M' : B.Rep L) : Prop where
  norm (x) : ‖M'.ρ x‖ = ∑ j ∈ range n, exc (img (M.ρ x) (X j)) (X (j + 1))
  same (x) : ∀ j < n, img (M'.ρ x - M.ρ x) (X j) ≤ X (j + 1)

theorem Rep.exists_grades (M : B.Rep L) {X : ℕ → L.Sub Unit} (anti : Antitone X) (zero : X 0 = ⊤) (last : X n = ⊥) (lies : ∀ j, On (.range odd) (X j))
    (keeps : ∀ x j, Keeps (M.ρ x) (X j)) : ∃ M', M.Grades X n M' := by
  obtain ⟨F, rfl, step, odd⟩ := exists_odd_grading (A := .range M.ρ) (P := ⊤) (X := fun l => X (n - l)) (n := n) (S := ∅) (fun _ _ _ => anti (by omega)) last
    (by simp +contextual [zero]) (by simp [lies]) fun _ => Set.forall_mem_range.2 (keeps · _)
  have top : F.total = 1 := Op.ext fun v => (Op.mem_range_idem F.total_idem (v := fun _ => v)).1 (by simp)
  refine ⟨⟨.mk' ⟨⟨(F.gr <| M.ρ ·), by simp [top]⟩, fun x y => by simp [F.gr_mul]⟩ (by simp [F.gr_add]), fun g x => ?_⟩, fun x => ?_, fun x j l => ?_⟩
  · have this (i) : spare g • F.e i = F.e i := (odd i).fixed (by simp)
    change F.gr _ = _ • F.gr _; simp [Grading.gr, smul_sum, this, M.smul]
  · exact (F.norm_gr ⟨x, rfl⟩).trans ((sum_congr rfl fun i m => by have := mem_range.1 m; simp only [step]; congr 3 <;> omega).trans (sum_range_reflect ..))
  obtain ⟨i, a, b, l⟩ : ∃ i, F.step (i + 1) = X j ∧ F.step i = X (j + 1) ∧ i < F.n := ⟨F.n - (j + 1), by rw [step]; congr; omega, by rw [step]; congr; omega, by omega⟩
  change img (F.gr (M.ρ x) - _) _ ≤ _
  have keep : F.part (i + 1) * ((F.gr (M.ρ x) - M.ρ x) * F.part (i + 1)) = (F.gr (M.ρ x) - M.ρ x) * F.part (i + 1) := by
    rw [sub_mul, mul_sub, F.part_mul ⟨x, rfl⟩, ← mul_assoc, show F.part (i + 1) * F.gr (M.ρ x) = F.gr (M.ρ x) * F.part (i + 1) by simp [Grading.part, sum_mul, mul_sum],
      mul_assoc, F.part_idem]
  have kill : F.e i * ((F.gr (M.ρ x) - M.ρ x) * F.part (i + 1)) = 0 := by
    rw [sub_mul, mul_sub, ← mul_assoc, F.e_mul_gr, mul_assoc, F.e_mul_part]; simp [F.part_succ, mul_add, F.e_mul_mul_part, mul_assoc]
  nth_rw 1 [F.part_succ, add_mul, kill, add_zero] at keep
  rw [← a, ← b, ← F.range_part, img_range, ← keep]; exact Op.range_mul_le

def graded (ρ : B.ring →+* Op L) (m b : ℕ) (x : B.ring) : ℝ := ∑ j ∈ range (m / (b + 1) + 1), rankAt ρ (j * (b + 1)) (b + 1) x

theorem enough (m b : ℕ) : m + 1 ≤ ↑(m / (b + 1) + 1) * (b + 1 : ℝ≥0) := mod_cast (Nat.lt_mul_div_succ m b.succ_pos).trans_eq (mul_comm ..)

namespace Below
variable (h : B.Below r m (‖M.ρ ·‖))
include h

theorem lies_tail (t) : On (.range odd) (tail M.ρ t) := by
  simpa using (on_even_iff (X := tail M.ρ t) Set.countable_empty).2 fun g _ => tendsto_nhds_unique
    ((((perm (spare g)).isometry.continuous.tendsto _).comp (h.tendsto t)).congr fun u => by simp [M.smul]) ((h.tendsto t).comp (tendsto_smul_localEquations fun _ => g))

theorem exists_grades (l : m + 1 ≤ n * δ) : ∃ M', M.Grades (fun j => tail M.ρ (j * δ)) n M' :=
  M.exists_grades (fun _ _ _ => h.anti (by gcongr)) (by simp [h.tail_zero]) (h.tail_last l) (fun _ => h.lies_tail _) fun _ _ => h.keeps ..

theorem sum_corank (l : m + 1 ≤ n * δ) (x) : ∑ j ∈ range n, corankAt M.ρ (j * δ) δ x = 1 - ∑ j ∈ range n, rankAt M.ρ (j * δ) δ x := by
  simpa [eq_sub_iff_add_eq', ← sum_add_distrib, h.rank_add_corank, add_mul, h.tail_zero, h.tail_last l, -sum_sub_distrib] using sum_range_sub' (fun j => rk (tail M.ρ (j * δ))) n

theorem sum_corank_le (l : m + 1 ≤ n * δ) (le : δ ≤ m + 1) (x) : ∑ j ∈ range n, corankAt M.ρ (j * δ) δ x ≤ lack (B.length (‖M.ρ ·‖)) x := by
  obtain ⟨M', e, -⟩ := h.exists_grades l
  replace e (x) : ‖M'.ρ x‖ = ∑ j ∈ range n, rankAt M.ρ (j * δ) δ x := by simp [e, rankAt, add_mul]
  have r0 := zero_le_one.trans h.one_le
  obtain ⟨ℓ, prob, le⟩ := M'.exists_length (r := n * (r * δ / (m + 1))) (by positivity) fun x => by
    grw [e, ← h.sum_corank l, sum_le_sum fun _ _ => h.corankAt_le _ x le]; simp [mul_assoc]
  have key (x n) : ∑ j ∈ range n, rankAt M.ρ (j * δ) δ x ≤ exc (img (M.ρ x) ⊤) (tail M.ρ (n * δ)) := by
    induction n with
    | zero => simp
    | succ n ih => grw [sum_range_succ, ih, Nat.cast_succ, add_one_mul]; exact excess_img_add_le (h.keeps ..) (h.anti le_self_add) le_top
  rw [h.sum_corank l, ← e, lack_eq, probReal_univ, h.isLength.unique h ⟨prob, fun x => by grw [le, e, key, excess_le_rk₂]; simp⟩]
  linarith [le x]

theorem graded (le : b ≤ m) : B.Below (2 * r) b (graded M.ρ m b) := fun x => by
  have : ↑(m / (b + 1) + 1) * (r * (b + 1) / (m + 1)) ≤ 2 * r := by
    have : ↑(m / (b + 1) + 1) * (b + 1 : ℝ) ≤ 2 * (m + 1) := by norm_cast; linarith [Nat.div_mul_le_self m (b + 1)]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith [h.one_le]
  have one : 0 ≤ 1 - B.depth b x := sub_nonneg.2 (Laurent.rank_le_one _)
  rw [Banded.graded, ← h.sum_corank (enough m b)]
  grw [sum_le_sum fun _ _ => (h.layer le _ x).1, sum_le_sum fun _ _ => (h.layer le _ x).2, ← this]
  simp only [sum_const, card_range, nsmul_eq_mul, mul_assoc, le_rfl, and_self]

theorem abs_graded {v η} (l : B.IsLadder δ η v) (z : 0 ≤ η) (eq : (n + 1) * δ = b + 1) (le : b ≤ m) (x) :
    |Banded.graded M.ρ m b x - integral (B.length (‖M.ρ ·‖)) (B.density v n x)| ≤ r * (2 * (3 / (n + 1) + η) + (b + 1) / (m + 1)) := by
  lift r to ℝ≥0 using zero_le_one.trans h.one_le
  obtain ⟨C, e⟩ : ∃ C : ℝ≥0, C = r * (b + 1 : ℝ) / (m + 1) := ⟨⟨_, by positivity⟩, rfl⟩
  have thin : δ ≤ m + 1 := (le_mul_of_one_le_left zero_le (by simp)).trans (eq.trans_le (by gcongr))
  have small : C ≤ r := by rw [← NNReal.coe_le_coe, e, div_le_iff₀ (by positivity)]; gcongr
  have key := l.bounds z h (n := n) (ν := B.length (‖M.ρ ·‖) + C • B.μ) (C := r + C) (s := fun j : Fin (m / (b + 1) + 1) => j.1 * (b + 1))
    (by rw [add_smul]; gcongr; simpa using h.isLength.le_smul h) (fun x => by
      have this (N) : (n + 1) * ∑ j ∈ range (N + 1), corankAt M.ρ (j * (b + 1)) δ x ≤ (n + 1) * corankAt M.ρ 0 δ x + ∑ j ∈ range (N * (n + 1)), corankAt M.ρ (j * δ) δ x := by
        induction N with
        | zero => simp
        | succ N ih =>
          grw [sum_range_succ, mul_add, ih, Nat.succ_mul, sum_range_add _ (N * _), add_assoc]
          gcongr
          exact le_trans (by simp) (card_nsmul_le_sum _ _ (corankAt M.ρ ((N + 1) * (b + 1)) δ x) fun j m => h.corank_anti δ x (by
            rw [← eq, ← mul_assoc]; gcongr; norm_cast; linarith [mem_range.1 m]))
      specialize this (m / (b + 1) + 1)
      grw [h.sum_corank_le (by simpa [mul_assoc, eq] using enough m b) thin, h.corankAt_le 0 x thin, sum_range_succ,
        ← show 0 ≤ corankAt M.ρ (↑(m / (b + 1) + 1) * (b + 1)) δ x from exc_nonneg ..] at this
      rw [Fin.sum_univ_eq_sum_range (fun j => corankAt M.ρ (j * (b + 1)) δ x), le_inv_mul_iff₀ (by positivity), lack, integral_add_measure (by fun_prop) (by fun_prop),
        integral_smul_nnreal_measure, NNReal.smul_def, e, show (b + 1 : ℝ) = (n + 1) * δ from congrArg NNReal.toReal eq.symm]
      simp only [lack, smul_eq_mul] at this ⊢; linear_combination this) x
  rw [eq, Fin.sum_univ_eq_sum_range (fun j => rankAt M.ρ (j * (b + 1)) (b + 1) x), Fin.sum_univ_eq_sum_range (fun j => corankAt M.ρ (j * (b + 1)) (b + 1) x),
    h.sum_corank (enough m b), ← Banded.graded, integral_add_measure (by fun_prop) (by fun_prop), integral_smul_nnreal_measure, measureReal_add_apply] at key
  have lo : 0 ≤ integral B.μ (B.density v n x) := integral_nonneg (density_mem · |>.1)
  have hi : integral B.μ (B.density v n x) ≤ 1 := (integral_le (density_mem · |>.2)).trans (by simp)
  have := mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 small) (show 0 ≤ 3 / (n + 1) + η by positivity)
  simp [NNReal.smul_def, -tsub_le_iff_right] at key
  rw [mul_add, ← mul_div_assoc, ← e, abs_le]
  constructor <;> nlinarith [C.coe_nonneg]

end Below

theorem conj_con (g c) : B.conj g (B.con c) = B.con c := Subtype.ext (B.act_const g (B.const_con c))

@[simps] def Rep.twist (M : B.Rep L) (g : G) : B.Rep L :=
  ⟨M.ρ.comp (B.conj g), fun s x => (congrArg M.ρ (Subtype.ext ((B.act g).map_smul' s x))).trans (M.smul s _)⟩

variable [ContinuousSMul G Z]

namespace Below
variable (h : B.Below r m (‖M.ρ ·‖)) (g : G)
include h

theorem twist : B.Below r m (‖(M.twist g).ρ ·‖) := fun x => depth_conj m g x ▸ h (B.conj g x)

theorem tail_twist : tail (M.twist g).ρ = tail M.ρ := funext fun t => let ⟨_, a, b⟩ := B.exists_seq_tendsto_localEquations g t
  tendsto_nhds_unique (((h.twist g).tendsto t).comp a) ((h.tendsto t).comp b)

theorem integral_twist (f : Z → ℝ) : integral (B.length (‖(M.twist g).ρ ·‖)) f = integral (B.length (‖M.ρ ·‖)) (f <| g⁻¹ • ·) := by
  have e := (Homeomorph.smul (α := Z) g⁻¹).measurableEmbedding
  rw [(h.twist g).isLength.unique (h.twist g) (ℓ' := .map (Homeomorph.smul g⁻¹) (B.length (‖M.ρ ·‖))) ⟨⟨by simp [Measure.map_apply e.measurable]⟩, fun x => ?_⟩, e.integral_map]
  · rfl
  exact (e.integral_map _).trans_le (le_of_eq_of_le (congrArg _ (funext fun σ => by simpa using! (B.res_act g (g⁻¹ • σ) x).symm)) (h.isLength.le (B.conj g x)))

end Below

variable (B) in
theorem exists_density [IsTopologicalGroup G] [CompactSpace G] (x : B.ring) (b : ℕ) (p : 0 < ε) : ∃ f : C(Z, ℝ), (∀ g, B.act g x = x → ∀ σ, f (g • σ) = f σ) ∧
    ∀ {L : Lin} [Tensor L] [Complete L] [Products L] {M : B.Rep L} {r m}, B.Below r m (‖M.ρ ·‖) → b ≤ m →
      |graded M.ρ m b x - integral (B.length (‖M.ρ ·‖)) f| ≤ r * (ε + (b + 1) / (m + 1)) := by
  obtain ⟨n, δ, η, pos, q, eq, e⟩ := exists_fine b (half_pos p)
  obtain ⟨v, l, -⟩ := exists_ladder (B := B) 1 pos q
  let H : Subgroup G := ⟨⟨⟨{g | B.act g x = x}, fun a b => by simp_all [B.act_mul]⟩, B.act_one _⟩, fun {g} a => by simpa [← B.act_mul, B.act_one] using congrArg (B.act g⁻¹) a.symm⟩
  have : CompactSpace H := isCompact_iff_compactSpace.1 (isClosed_eq (B.continuous_act x) continuous_const).isCompact
  borelize ↥H
  let ν : Measure H := .haarMeasure ⊤
  have : IsProbabilityMeasure ν := ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩
  let F : C(H × Z, ℝ) := ⟨fun p => B.density v n x (p.1.1⁻¹ • p.2), by fun_prop⟩
  have val (σ) := ContinuousMap.integral_apply (F.curry.continuous.integrable_of_hasCompactSupport (μ := ν) (.of_compactSpace _)) σ
  refine ⟨integral ν F.curry, fun g m σ => ?_, fun {L _ _ _ M r m} h le => ?_⟩
  · rw [val, val, ← integral_mul_left_eq_self _ (⟨g, m⟩ : H)]; simp [F, mul_smul]
  rw [funext val, ← integral_integral_swap_of_hasCompactSupport (f := fun g σ => F.curry g σ) F.continuous (.of_compactSpace _), abs_sub_comm]
  refine (convex_closedBall ..).integral_mem Metric.isClosed_closedBall (.of_forall fun g => ?_) (Continuous.integrable_of_hasCompactSupport
    (continuousOn_univ.1 (continuousOn_integral_of_compact_support (f := fun g σ => F.curry g σ) isCompact_univ F.continuous.continuousOn (by simp))) (.of_compactSpace _))
  have := (h.twist g.1).abs_graded l q.le eq le x
  rw [h.integral_twist, e, mul_div_cancel₀ _ two_ne_zero, abs_sub_comm] at this
  simpa only [graded, rankAt, h.tail_twist, show (M.twist g.1).ρ x = M.ρ x from congrArg M.ρ (Subtype.ext g.2)] using! this

end FormsAsCovers.Summit.Prime.Banded
