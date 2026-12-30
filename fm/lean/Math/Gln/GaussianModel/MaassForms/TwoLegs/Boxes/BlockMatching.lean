import Gln.GaussianModel.MaassForms.TwoLegs.Boxes.BubblesAreBoxes
import Gln.GaussianModel.MaassForms.TwoLegs.ExactSolutions.BlockComparison
import Gln.GaussianModel.MaassForms.TwoLegs.ExactSolutions.Blocks.MarkedLine.Main

noncomputable section
namespace Maass.Legs.Box
open GaussianFoundations Finset
open GaussianFoundations.Ideles (Place)
open scoped Classical BigOperators

variable {τ : Scale} {F : Type} [Field F] [NumberField F] {L : Lin} [World L] {𝓦 : Wide τ F L} {𝓑 : Blocks F L} {Y : 𝓑.Line} {X : Marked F L}
  {s : ℝ} {m : ℕ} {a : F}

def profile (𝓜 : Matrices τ F Adic.Admissible L) (X : Marked F L) (n t : ℝ) : ℝ := count 𝓜 X 1 (t * n) / n

structure Match (𝓦 : Wide τ F L) (X : Marked F L) (s : ℝ) (m : ℕ) (Y : 𝓑.Line) : Prop where
  size : 𝓑.HasSize 𝓦 (s / m)
  mark : Y.mark = X
  s_pos : 0 < s
  m_pos : 0 < m

theorem exists_match [HasBlocks] (𝓦 : Wide τ F L) {A} (h : X.support ⊆ A) (p : 0 < s) (q : 0 < m) :
    ∃ (𝓑 : Blocks F L) (Y : 𝓑.Line), Y.pts = A ∧ Match 𝓦 X s m Y := by
  have := Ideles.countable F
  choose S c e using fun b => Sited.exists_fixed (X b)
  obtain ⟨𝓑, d, k⟩ := HasBlocks.out 𝓦 (β := s / m) (by positivity) (Set.countable_iUnion c)
  exact ⟨𝓑, X.line 𝓑 (fun b => ⟨_, (Set.subset_iUnion S b).trans d.subset_compl_right, c b, e b⟩) A h, rfl, k, rfl, p, q⟩

theorem pts_bubble (Y : 𝓑.Line) (p θ a) : (Y.bubble p θ a).pts = Y.pts.filter (Close p θ a) := rfl

theorem Bubbling.line {ρ p θ n h} (B : Bubbling Y.pts ρ p θ n h) (q : 0 < m) : Y.Bubbling ρ p θ m n h :=
  ⟨B.n_pos, B.h_pos, mul_right_comm h n m ▸ one_le_mul_of_one_le_of_one_le B.one_le (mod_cast q), B.valuation_le, B.le_card, B.radius⟩

theorem Bubbling.nonempty {ρ p θ n h} (B : Bubbling Y.pts ρ p θ n h) (i : a ∈ Y.pts) : (Y.bubble p θ a).pts.Nonempty :=
  card_pos.1 (Nat.cast_pos.1 (B.n_pos.trans_le (B.le_card a i)))

namespace Match
variable (M : Match 𝓦 X s m Y)
include M

theorem bubble (p θ a) : Match 𝓦 (keep X (Close p θ a)) s m (Y.bubble p θ a) :=
  ⟨M.size, funext fun b => ite_congr rfl (fun _ => congrFun M.mark b) fun _ => rfl, M.s_pos, M.m_pos⟩

theorem card_add : #Y.unmarkedPoints₂ + #X.support = #Y.pts := by
  rw [← card_filter_add_card_filter_not (s := Y.pts) (Y.mark · = ⊤)]; congr with b
  rw [Marked.mem_support, mem_filter, ← M.mark, iff_and_self]; exact not_imp_comm.1 Y.mark_eq_top

theorem share_eq (n : Y.pts.Nonempty) : Y.share = 1 - #X.support / #Y.pts := by
  rw [Blocks.Line.share, eq_sub_iff_add_eq, ← add_div, ← Nat.cast_add, M.card_add, div_self (mod_cast n.card_ne_zero)]

theorem mul_size : m * (s / m) = s := mul_div_cancel₀ _ (mod_cast M.m_pos.ne')

theorem sum_dist (n : Y.pts.Nonempty) (u : X a = ⊤) : ∑ i ∈ range m, dist (Y.value m a i) (step 𝓦.toMatrices X s a (i * (#Y.pts * (s / m)))) ≤ 5 := by
  have p : 0 < s / m := div_pos M.s_pos (mod_cast M.m_pos)
  have n : (1 : ℝ) ≤ #Y.pts := mod_cast n.card_pos
  have c : (#X.support : ℝ) ≤ #Y.pts := mod_cast (Nat.le_add_left ..).trans M.card_add.le
  simp only [dist_eq_excess_add_excess, sum_add_distrib]
  refine (add_le_add (GaussianFoundations.Theta.sum_exc_le_of_le_shift (c := 3) (fun _ _ l => monotone_step X s a (by gcongr)) fun i _ => ?_)
    (GaussianFoundations.Theta.sum_exc_le_of_le_shift (c := 2) (fun _ _ l => Blocks.Lines.step_mono Y m a (by gcongr)) fun i _ => ?_)).trans (by norm_num)
  · exact (M.size.le_step M.mark M.m_pos u (by push_cast; nlinarith)).trans_eq (congrArg (step _ X · a _) M.mul_size)
  · exact (congrArg (step _ X · a _) M.mul_size).ge.trans (M.size.step_le M.mark M.m_pos u (by push_cast; nlinarith))

variable (n : Y.pts.Nonempty) (c : ∀ D, count 𝓦.toMatrices X s (s * D) = s * count 𝓦.toMatrices X 1 D)
include n c

theorem rk_sections (D : ℕ) : rk (Y.sections m D) = m * #Y.pts * profile 𝓦.toMatrices X #Y.pts (D / (m * #Y.pts)) := by
  have := M.s_pos; have := M.m_pos; have := n.card_pos
  refine mul_left_cancel₀ (by positivity : s / m ≠ 0) ?_
  rw [M.size.rk_sections D M.mark M.m_pos, M.mul_size, mul_div_left_comm, c, profile]
  field_simp

theorem count_eq : Y.count m 1 = 𝔼 α ∈ range m, 𝔼 l ∈ range (m + 1), profile 𝓦.toMatrices X #Y.pts (max (α / m - l / m * Y.share) 0) := by
  have := M.m_pos; have := n.card_pos
  rw [Blocks.Line.count, mul_one, Nat.cast_one, mul_one]
  refine expect_congr rfl fun α _ => expect_congr rfl fun l _ => ?_
  have e (a b : ℕ) : ((a - b : ℕ) : ℝ) = max (a - b : ℝ) 0 := by obtain h | h := le_total a b <;> simp [h]
  rw [M.rk_sections n c, mul_div_cancel_left₀ _ (by positivity), e, ← max_div_div_right (by positivity), zero_div, Blocks.Line.share]
  congr 2; push_cast; field

end Match
end Maass.Legs.Box
