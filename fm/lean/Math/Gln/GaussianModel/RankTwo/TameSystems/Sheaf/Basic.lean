import Gln.GaussianModel.RankTwo.TameSystems.Sheaf.HeightSemicontinuity

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)}
  {X Y Z Z' : ∀ n, (Ω n).Sub Unit} {α β : 𝓕.Cl} {c ε τ τ' : ℝ}

theorem Subsheaf.trunc_le (x : 𝓕.Subsheaf X) (a : Nef α) (t : 0 ≤ τ) (Y) : 𝓕.trunc α τ Y ≤ 𝓕.dot α (𝓕.chern X) + τ * 𝓕.gap X Y :=
  ciInf_le (f := fun X : {X // 𝓕.Subsheaf X} => 𝓕.dot α (𝓕.chern X.1) + τ * 𝓕.gap X.1 Y)
    ⟨0, Set.forall_mem_range.2 fun _ => add_nonneg (a.dot_nonneg (nef_chern _)) (mul_nonneg t (gap_nonneg ..))⟩ ⟨X, x⟩

theorem le_trunc (h : ∀ X, 𝓕.Subsheaf X → c ≤ 𝓕.dot α (𝓕.chern X) + τ * 𝓕.gap X Y) : c ≤ 𝓕.trunc α τ Y :=
  have : Nonempty {X // 𝓕.Subsheaf X} := ⟨⊤, .top⟩
  le_ciInf fun X => h _ X.2

theorem trunc_nonneg (a : Nef α) (t : 0 ≤ τ) (Y) : 0 ≤ 𝓕.trunc α τ Y :=
  le_trunc fun _ _ => add_nonneg (a.dot_nonneg (nef_chern _)) (mul_nonneg t (gap_nonneg ..))

theorem trunc_le_corank (a : Nef α) (t : 0 ≤ τ) (Y) : 𝓕.trunc α τ Y ≤ τ * 𝓕.corank Y := by
  simpa [gap_of_ge] using Subsheaf.top.trunc_le a t Y

theorem trunc_zero (a : Nef α) (Y) : 𝓕.trunc α 0 Y = 0 := le_antisymm (by simpa using trunc_le_corank a le_rfl Y) (trunc_nonneg a le_rfl Y)

theorem mul_trunc_le (a : Nef α) (t : 0 ≤ τ) (p : 0 ≤ c) (l : c • α ≼ β) (l' : c * τ ≤ τ') (Y) : c * 𝓕.trunc α τ Y ≤ 𝓕.trunc β τ' Y := le_trunc fun X x => by
  have := l (nef_chern X)
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, dot_comm (𝓕.chern X)] at this
  linarith [mul_le_mul_of_nonneg_left (x.trunc_le a t Y) p, mul_le_mul_of_nonneg_right l' (gap_nonneg (𝓕 := 𝓕) X Y)]

theorem trunc_mono (a : Nef α) (t : 0 ≤ τ) (l : τ ≤ τ') (Y) : 𝓕.trunc α τ Y ≤ 𝓕.trunc α τ' Y := by
  simpa using mul_trunc_le (β := α) (τ' := τ') a t zero_le_one (by simp) (by simpa) Y

theorem trunc_smul (a : Nef α) (t : 0 ≤ τ) (p : 0 < c) (Y) : 𝓕.trunc (c • α) (c * τ) Y = c * 𝓕.trunc α τ Y :=
  le_antisymm ((inv_mul_le_iff₀ p).1 (mul_trunc_le (a.smul p.le) (by positivity) (by positivity) (by simp [p.ne']) (by simp [p.ne']) Y))
    (mul_trunc_le a t p.le (.refl _) le_rfl Y)

theorem trunc_le_add_gap (a : Nef α) (t : 0 ≤ τ) (X Y) : 𝓕.trunc α τ Y ≤ 𝓕.trunc α τ X + τ * 𝓕.gap X Y :=
  sub_le_iff_le_add.1 <| le_trunc fun Z z => by linarith [z.trunc_le a t Y, mul_le_mul_of_nonneg_left (gap_triangle (𝓕 := 𝓕) Z X Y) t]

theorem trunc_le_add (a : Nef α) (t : 0 ≤ τ) (l : τ ≤ τ') (Y) : 𝓕.trunc α τ' Y ≤ 𝓕.trunc α τ Y + (τ' - τ) :=
  sub_le_iff_le_add.1 <| le_trunc fun Z z => by nlinarith [z.trunc_le a (t.trans l) Y, gap_le_one (𝓕 := 𝓕) Z Y]

theorem Subsheaf.slack_nonneg (y : 𝓕.Subsheaf Y) (a : Nef α) (t : 0 ≤ τ) : 0 ≤ 𝓕.slack α Y τ := by simpa [slack] using y.trunc_le a t Y

theorem slack_le (a : Nef α) (t : 0 ≤ τ) (Y) : 𝓕.slack α Y τ ≤ 𝓕.dot α (𝓕.chern Y) := sub_le_self _ (trunc_nonneg a t Y)

theorem slack_anti (a : Nef α) (t : 0 ≤ τ) (l : τ ≤ τ') (Y) : 𝓕.slack α Y τ' ≤ 𝓕.slack α Y τ := sub_le_sub_left (trunc_mono a t l Y) _

theorem Subsheaf.dot_le_slack (x : 𝓕.Subsheaf X) (a : Nef α) (t : 0 ≤ τ) (Y) :
    𝓕.dot α (𝓕.chern Y) ≤ 𝓕.dot α (𝓕.chern X) + τ * 𝓕.gap X Y + 𝓕.slack α Y τ := by
  rw [slack]; linarith [x.trunc_le a t Y]

theorem Nef.total_le_div (b : Nef β) (p : 0 < c) (ample : c • 𝓕.rulings ≼ α) : 𝓕.dot 𝓕.rulings β ≤ 𝓕.dot α β / c :=
  (le_div_iff₀' p).2 (by simpa [dot_comm β] using ample b)

section
variable (a : Nef α) (p : 0 < c) (ample : c • 𝓕.rulings ≼ α)
include a p ample

theorem Subsheaf.exists_minimiser (z : 𝓕.Subsheaf Z) (l : Z ≤ Z') (Y) {φ : ℝ × ℝ → ℝ} (h : Continuous φ) : ∃ X, 𝓕.Subsheaf X ∧ Z ≤ X ∧ X ≤ Z' ∧
    ∀ X', 𝓕.Subsheaf X' → Z ≤ X' → X' ≤ Z' → 𝓕.dot α (𝓕.chern X) + φ (𝓕.corank X, 𝓕.gap X Y) ≤ 𝓕.dot α (𝓕.chern X') + φ (𝓕.corank X', 𝓕.gap X' Y) := by
  have mem (X) : (𝓕.corank X, 𝓕.gap X Y) ∈ Set.Icc (0 : ℝ × ℝ) 1 := ⟨⟨corank_nonneg X, gap_nonneg ..⟩, corank_le_one X, gap_le_one ..⟩
  obtain ⟨m, lo⟩ := (isCompact_Icc (a := (0 : ℝ × ℝ)) (b := 1)).bddBelow_image h.continuousOn
  replace lo (X) := lo ⟨_, mem X, rfl⟩
  let s := (fun X => 𝓕.dot α (𝓕.chern X) + φ (𝓕.corank X, 𝓕.gap X Y)) '' {X | 𝓕.Subsheaf X ∧ Z ≤ X ∧ X ≤ Z'}
  have bdd : BddBelow s := ⟨m, Set.forall_mem_image.2 fun X _ => by linarith [lo X, a.dot_nonneg (nef_chern X)]⟩
  obtain ⟨v, anti, t, h'⟩ := exists_seq_tendsto_sInf (S := s) ⟨_, Z, ⟨z, le_rfl, l⟩, rfl⟩ bdd
  choose X x e using h'
  obtain ⟨⟨w, g⟩, -, f, mono, u⟩ := isCompact_Icc.tendsto_subseq fun j => mem (X j)
  have : Tendsto (fun j => 𝓕.dot α (𝓕.chern (X (f j)))) atTop (𝓝 (sInf s - φ (w, g))) :=
    ((t.comp mono.tendsto_atTop).sub ((h.tendsto _).comp u)).congr fun j => by simp [← e]
  obtain ⟨k, ⟨y, cw, le⟩, cg⟩ := ((subsheaf_slow_diagonal (X := X ∘ f) (C := (v 0 - m) / c) a (fun j => (x _).1)
    (fun j => ((nef_chern _).total_le_div p ample).trans (by gcongr; dsimp; linarith [e (f j), lo (X (f j)), anti (f j).zero_le])) u.fst_nhds
    fun ε e => this.eventually_le_const (lt_add_of_pos_right _ e)).and (Sheaf.tendsto_diagonal (fun j => tendsto_gap (X (f j)) Y) u.snd_nhds)).exists
  refine ⟨_, y, fun n => (x _).2.1 n, fun n => (x _).2.2 n, fun X' x' l₁ l₂ => le_trans ?_ (csInf_le bdd ⟨X', ⟨x', l₁, l₂⟩, rfl⟩)⟩
  rw [cw, show 𝓕.gap (fun n => (X ∘ f) (k n) n) Y = g from 𝓕.lim_eq cg]
  linarith

theorem Subsheaf.exists_step (z : 𝓕.Subsheaf Z) (l : Z ≤ Z') (u : ℝ) : ∃ X, 𝓕.Subsheaf X ∧ Z ≤ X ∧ X ≤ Z' ∧
    ∀ X', 𝓕.Subsheaf X' → Z ≤ X' → X' ≤ Z' → 𝓕.dot α (𝓕.chern X) - u * 𝓕.corank X ≤ 𝓕.dot α (𝓕.chern X') - u * 𝓕.corank X' :=
  z.exists_minimiser a p ample l Z (φ := fun p => -(u * p.1)) (by fun_prop)

theorem exists_trunc_eq (t : 0 ≤ τ) (Y) : ∃ X, 𝓕.Subsheaf X ∧ 𝓕.dot α (𝓕.chern X) + τ * 𝓕.gap X Y = 𝓕.trunc α τ Y :=
  let ⟨X, x, _, _, h⟩ := Subsheaf.bot.exists_minimiser a p ample le_top Y (φ := fun p => τ * p.2) (by fun_prop)
  ⟨X, x, (le_trunc fun X' x' => h X' x' bot_le le_top).antisymm (x.trunc_le a t Y)⟩

theorem Subsheaf.slack_arbitrarily_small (y : 𝓕.Subsheaf Y) : Tendsto (𝓕.slack α Y) atTop (𝓝 0) := by
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e => ?_
  obtain ⟨δ, d, h⟩ := y.semicontinuous a (𝓕.dot α (𝓕.chern Y) / c) e
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (𝓕.dot α (𝓕.chern Y) / δ)] with τ t l
  obtain ⟨X, x, eq⟩ := exists_trunc_eq a p ample t.le Y
  have s := y.slack_nonneg a t.le
  have g := mul_nonneg t.le (gap_nonneg (𝓕 := 𝓕) X Y)
  rw [mem_closedBall_zero_iff, Real.norm_of_nonneg s]
  rw [slack] at s ⊢
  linarith [h X x (((nef_chern _).total_le_div p ample).trans (by gcongr ?_ / _; linarith))
    (le_of_mul_le_mul_left (by linarith [(div_le_iff₀ d).1 l, a.dot_nonneg (nef_chern X)]) t)]

end

theorem Subsheaf.slack_eq_zero (x : 𝓕.Subsheaf X) (a : Nef α) (t : 0 ≤ τ) (h : 𝓕.dot α (𝓕.chern X) + τ * 𝓕.gap X Y = 𝓕.trunc α τ Y) :
    𝓕.slack α X τ = 0 := le_antisymm (by rw [slack]; linarith [trunc_le_add_gap a t X Y]) (x.slack_nonneg a t)

theorem dot_ruling_succ (i : Fin 2) (ξ : 𝓕.Cl) : 𝓕.dot (𝓕.ruling (i + 1)) ξ = 𝓕.degree i ξ := by
  rw [dot_ruling, show i + 1 + 1 = i by revert i; decide]

theorem Subsheaf.tilt_le_gap (x : 𝓕.Subsheaf X) (y : ∀ᶠ n in 𝓕.𝒰, 𝓕.field n (Y n)) (i) (t : 0 ≤ τ) :
    𝓕.corank Y * 𝓕.tilt (quot Y) i τ ≤ 𝓕.degree i (𝓕.chern X) + τ * 𝓕.gap X Y := by
  grw [tilt_quot_le x.field y i t, x.tilt_le i t]

theorem Subsheaf.slack_ruling_le (y : 𝓕.Subsheaf Y) (i) (t : 0 ≤ τ) :
    𝓕.slack (𝓕.ruling i) Y τ ≤ 𝓕.degree (i + 1) (𝓕.chern Y) - 𝓕.corank Y * 𝓕.tilt (quot Y) (i + 1) τ := by
  rw [slack, dot_ruling]
  exact sub_le_sub_left (le_trunc fun X x => dot_ruling (𝓕 := 𝓕) .. ▸ x.tilt_le_gap y.field _ t) _

theorem Subsheaf.slack_arbitrarily_small_ruling (y : 𝓕.Subsheaf Y) (i) : Tendsto (𝓕.slack (𝓕.ruling i) Y) atTop (𝓝 0) :=
  squeeze_zero' ((eventually_ge_atTop 0).mono fun _ => y.slack_nonneg (by simp)) ((eventually_ge_atTop 0).mono fun _ => y.slack_ruling_le i)
    (by simpa using (y.tendsto_tilt (i + 1)).const_sub (𝓕.degree (i + 1) (𝓕.chern Y)))

theorem Subsheaf.slack_le_tail (y : 𝓕.Subsheaf Y) (t : 0 ≤ τ) : 𝓕.slack 𝓕.rulings Y (2 * τ) ≤ 𝓕.corank Y * 𝓕.tail (quot Y) τ := by
  refine sub_le_comm.1 (le_trunc fun X x => ?_)
  simp only [dot_rulings, tail, Fin.sum_univ_two, y.degree_chern]
  linarith [x.tilt_le_gap y.field 0 t, x.tilt_le_gap y.field 1 t]

end
end Maass.Varieties
