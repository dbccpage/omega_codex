import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Flow
import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Comparison.ProductCover
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.SingleScale.Main
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.Transfer.PetridisInequality

namespace SteinbergRankThree.Descent.Count
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Hodge Hodge.Variety
variable {G : HaarGroup} {B : Base G} {X Y : Sys B.Ω} {w w' η η' v b L Λ Λ' : ℝ}

variable (B) in
def Thin (X : Sys B.Ω) (w η : ℝ) : Prop := ∃ (ι : Type) (_ : Fintype ι) (T : _) (α : ι → Profile G), B.v.Leaves B.v.tower.level T α ∧
  ∑ i, (T i).width ≤ w ∧ B.S.bound * ∑ i, (α i).peak ≤ η ∧ X.IsSub B.V.const (∏ i, B.v.pad (T i) (α i)) ∧ X.rank = (∏ i, B.v.pad (T i) (α i)).rank

namespace Thin
variable (x : Thin B X w η)
include x

theorem mono (a : w ≤ w') (b : η ≤ η') : Thin B X w' η' := let ⟨ι, i, T, α, l, c, d, s⟩ := x; ⟨ι, i, T, α, l, c.trans a, d.trans b, s⟩

theorem mul (y : Thin B Y w' η') : Thin B (X * Y) (w + w') (η + η') := by
  obtain ⟨ι, _, T, α, l, a, b, s, r⟩ := x
  obtain ⟨ι', _, T', α', l', a', b', s', r'⟩ := y
  refine ⟨ι ⊕ ι', inferInstance, Sum.elim T T', Sum.elim α α',
    ⟨Sum.rec l.mem l'.mem, Sum.rec l.fits l'.fits, Sum.rec l.fixes l'.fixes, Sum.rec l.ne_zero l'.ne_zero⟩, ?_⟩
  simpa [mul_add, r, r'] using ⟨add_le_add a a', add_le_add b b', s.mul s' (B.v.source_prod_pad l.mem α)⟩

theorem pow (m : ℕ) : Thin B (X ^ m) (m * w) (m * η) := by
  induction m with
  | zero => exact ⟨Empty, inferInstance, nofun, nofun, ⟨nofun, nofun, nofun, nofun⟩, by simpa using .refl (Sys.Over.one (F := ⊤)).source⟩
  | succ m h => simpa [pow_succ, add_mul] using h.mul x

theorem flow (Φ : B.Flow) (s) : Thin B (Φ.sys s X) (Real.exp s * w) (Real.exp s * η) := by
  obtain ⟨ι, _, L, α, l, a, b, sub, r⟩ := x
  choose T m e _ h using fun i => (Φ.fn s).map_pad (l.mem i)
  have p := Real.exp_pos s
  have o (i) (_ : i ∈ Finset.univ) := B.v.over_pad (l.mem i) (l.fits i) (l.ne_zero i)
  refine ⟨ι, ‹_›, T, fun i => (Scaling.exp s).app (α i), ⟨m, fun i => ⟨B.v.subset (m i), ?_, ?_⟩, fun i => (l.fixes i).scaling fun _ => id, fun i => ?_⟩, ?_, ?_, ?_⟩
  · exact (closure_mono (Function.support_subset_iff'.2 fun u z => by simp [Function.notMem_support.1 z])).trans (l.fits i).small
  · rw [e, Scaling.peak_app, mul_left_comm]; exact mul_le_mul_of_nonneg_left (l.fits i).wide p.le
  · rw [← Divisor.area_pos, Scaling.area_app]; exact mul_pos (pow_pos p 2) (Divisor.area_pos.2 (l.ne_zero i))
  · simpa only [e, Scaling.exp_scale, ← Finset.mul_sum] using mul_le_mul_of_nonneg_left a p.le
  · simp only [Scaling.peak_app, Scaling.exp_scale, ← Finset.mul_sum]; linear_combination Real.exp s * b
  · simp only [← h]
    have op := Sys.Over.prod o
    have le : B.v.const ≤ B.v.field := B.V.le
    have := RankTwoForms.Hybrid.Transfer.isSub_map (Φ.fn s).emb le (fun _ => (Φ.fn s).const) sub op
    rwa [r, ← Sys.rank_map (Φ.fn s).emb le op, Sys.map_prod _ le o] at this

theorem exists_width : ∃ P, B.V.Width P (w + 2 * η) ∧ X.Over B.V.const B.V.field ∧ Sys.Covers B.V.const 0 P X := by
  obtain ⟨ι, _, T, α, l, a, b, s, r⟩ := x
  have p : B.V.Width _ (w + 2 * η) := ⟨ι, _, T, α, l, by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; linarith, rfl⟩
  have o := B.V.width_over p
  have x := s.over o (r ▸ o.pos)
  refine ⟨_, p, x, mul_zero (2 : ℝ) ▸ Sys.Incl.covers ?_ B.V.polarised_const_rich x o⟩
  obtain ⟨C, N, A, -, le, rfl, e⟩ := s
  rw [← e] at r ⊢
  exact Sys.incl_sys le (by simp) (by simpa using r.ge)

theorem finite : B.V.Finite X := by
  obtain ⟨_, p, o, c⟩ := x.exists_width
  exact (Polarised.Finite.of_width p).of_covers o c

theorem tail (n : 0 < η) (l : 0 ≤ Λ') (big : (η + w) ^ 2 ≤ Λ) :
    ∀ᶠ p in B.V.pads η, (p.1 * X).hull B.V.const (p.2 * Λ') ≤ (p.1 * X).hull B.V.const (p.2 * Λ) + p.2 * (23 * (η + w) * η) := by
  have ox := x.finite.over
  obtain ⟨ι, _, T, α, s, a, b, sub, r⟩ := x
  have w0 : 0 ≤ ∑ i, (T i).width := Finset.sum_nonneg fun i _ => (T i).width_pos.le
  have l0 := (sq_nonneg _).trans big
  have wide : B.V.Width _ (∑ i, (T i).width + 2 * η) := ⟨ι, _, T, α, s, by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; linarith, rfl⟩
  have op := B.V.width_over wide
  refine (B.V.pad_width.choose_spec η n).mp (B.v.tower.eventually_pads.2 fun U m e => ?_)
  filter_upwards [Surface.Var.Width.hull_le B.v.tower.small n wide (ε := η ^ 2 / 2 / (1 + Λ')) (by positivity),
    s.le_hull B.v.tower.small n rfl rfl b (ε := η ^ 2 / 2) (by positivity)] with β hi lo ⟨u, z⟩
  obtain le | le := le_total Λ' Λ
  · have := w0.trans a
    exact le_add_of_le_of_nonneg (by gcongr) (by positivity)
  replace u := B.V.width_over u
  have rise := (sub.mul_left u.source).unnormalisedHull_sub_le (u.mul op).source (mul_nonneg z.le l0) (mul_le_mul_of_nonneg_left le z.le)
  simp only [(u.mul op).raw_eq_rank_mul_hull, (u.mul ox).raw_eq_rank_mul_hull, Sys.rank_mul, r, ← mul_sub, mul_le_mul_iff_right₀ (mul_pos u.pos op.pos)] at rise
  specialize hi U m e Λ' l; specialize lo U m e Λ l0
  rw [min_eq_right (le_trans (by gcongr) big)] at lo
  rw [add_assoc, ← mul_one_add, div_mul_cancel₀ _ (by positivity)] at hi
  rw [← sub_le_iff_le_add']
  refine rise.trans ?_
  simp only [one_div_mul_eq_div, le_div_iff₀' (one_div_pos.1 z), show B.V.const = B.v.const from rfl]
  linear_combination hi + lo + 14 * (η + ∑ i, (T i).width) * b + 23 * η * a + 5 * η * w0

end Thin

variable (B) in
theorem exists_dot_le (ξ : B.SurfaceClass) : ∃ C ≥ 0, ∀ {X w η}, Thin B X w η → Nef ξ → ξ ⬝ B.V.cls X ≤ C * (w + 2 * η) := by
  obtain ⟨C, c⟩ := B.V.exists_norm_cls_le
  refine ⟨‖ξ‖ * |C|, by positivity, fun x n => ?_⟩
  obtain ⟨P, p, -, h⟩ := x.exists_width
  have := B.V.width_nonneg p
  grw [n.dot_le (cls_le_of_covers (.of_width p) h), le_abs_self (_ ⬝ _), abs_dot_le, c _ _ p, mul_assoc, ← le_abs_self C]

theorem hull_le {𝓕 : Family B.V} {X : ℕ → Sys B.Ω} (n : 0 < η) (v0 : 0 < v) (l1 : 1 ≤ L) (l : 0 ≤ Λ) (big : (η + w) ^ 2 ≤ v * L ^ 2) (full : v ≤ 𝓕.hull X v)
    (x : ∀ᶠ n in 𝓕.𝒰, letI u := 𝓕.unit n; letI ξ := (η * u) • B.H + B.V.cls (X n); Thin B (X n) (w * u) (η * u) ∧ ξ ⬝ ξ ≤ (v + 2 * b) * u ^ 2) :
    𝓕.hull X Λ ≤ v + (L + 1) * b + 23 * (η + w) * η := le_of_forall_pos_le_add fun δ d => by
  obtain ⟨ε, e, small⟩ := exists_pos_mul_lt d (3 * (L + 1))
  have s : 𝓕.Sourced X := x.mono fun _ x => x.1.finite.over.source
  obtain ⟨j, ⟨x, vol⟩, lo, hi⟩ := (x.and ((Family.eventually_lt_term s n v0.le ((sub_lt_self _ e).trans_le full)).and
    (Family.eventually_lt_term s n l (sub_lt_self _ e)))).exists
  have u := 𝓕.unit_pos j
  have nu := mul_pos n u
  have := B.V.pads_neBot nu
  have lim := (B.v.tower.tendsto_pads nu).add_const (B.V.cls (X j))
  refine (eventually_const (f := B.V.pads (η * 𝓕.unit j))).1 ?_
  filter_upwards [lo, hi, B.V.pad_width.choose_spec _ nu,
    x.tail nu (Λ' := 𝓕.unit j ^ 2 * Λ) (Λ := 𝓕.unit j ^ 2 * v * L ^ 2) (by positivity) (by linear_combination 𝓕.unit j ^ 2 * big),
    IsSharp.bogomolov (V := B.V) B.v.tower.isSharp (Compare.isTame B) x.finite nu (u := 𝓕.unit j ^ 2 * v) (ε := 𝓕.unit j ^ 2 * ε) (by positivity) l1 (by positivity),
    ((Continuous.tendsto (f := fun ξ : B.SurfaceClass => ξ ⬝ ξ) (by fun_prop) _).comp lim).eventually_le_const (u := (v + 2 * b + 2 * ε) * 𝓕.unit j ^ 2)
      (vol.trans_lt (by gcongr ?_ * _; linarith))] with p lo hi ⟨wide, k⟩ tail chord vol
  simp only [Function.comp_apply] at vol
  erw [← cls_mul (.of_width wide) x.finite] at vol
  have z := cls_dot_nonneg (V := B.V) (p.1 * X j) (p.1 * X j)
  have root : √(𝓕.unit j ^ 2 * v * (B.V.cls (p.1 * X j) ⬝ B.V.cls (p.1 * X j))) ≤ (𝓕.unit j ^ 2 * v + B.V.cls (p.1 * X j) ⬝ B.V.cls (p.1 * X j)) / 2 :=
    Real.sqrt_le_iff.2 ⟨by positivity, by linarith [sq_nonneg (𝓕.unit j ^ 2 * v - B.V.cls (p.1 * X j) ⬝ B.V.cls (p.1 * X j))]⟩
  rw [Family.term, lt_div_iff₀ (by positivity), mul_assoc] at lo hi
  refine le_of_mul_le_mul_left (a := p.2 * 𝓕.unit j ^ 2) ?_ (by positivity)
  linear_combination L * lo.le + hi.le + tail + chord + (L + 1) * p.2 * (root + vol / 2) + p.2 * 𝓕.unit j ^ 2 * small.le

end SteinbergRankThree.Descent.Count
