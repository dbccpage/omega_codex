import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.RiemannTheorem.ExactRoofExistence
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.RiemannTheorem.MapsFromRoofs

noncomputable section

namespace SteinbergRankThree.Hodge.Variety
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {X Z : Sys Ω} {ε v Λ : ℝ}

omit [Complete Ω] in
theorem _root_.SteinbergRankThree.Hodge.Riemann.mapsInto_mono {k : SubField Ω} {δ} (h : MapsInto k δ X Z) (l : δ ≤ ε) : MapsInto k ε X Z := by
  revert h; unfold MapsInto; gcongr; exact exc_nonneg ..

theorem exists_isRoof_self_intersection_le (x : V.Finite X) (z : V.Finite Z) (le : V.cls X ≤ V.cls Z) (big : 0 < V.cls Z ⬝ V.cls Z) (lt : V.cls Z ⬝ V.cls Z < v) :
    ∃ m : ℕ, 0 < m ∧ ∃ R, V.IsRoof R (X ^ m) (Z ^ m) ∧ V.cls R ⬝ V.cls R / m ^ 2 ≤ v := by
  obtain ⟨m, p, R, r, l⟩ := exists_isRoof_pow_riemann x z le z big (sub_pos.2 (Real.lt_sqrt_of_sq_lt ((sq _).trans_lt (mul_lt_mul_of_pos_left lt big))))
  refine ⟨m, p, R, r, ?_⟩
  have := (((nef_cls Z).timelike big).index _).trans (pow_le_pow_left₀ (cls_dot_nonneg Z R) l 2)
  rw [add_sub_cancel, mul_pow, Real.sq_sqrt (mul_pos big (big.trans lt)).le] at this
  rw [div_le_iff₀ (by positivity)]
  exact le_of_mul_le_mul_left (by linarith) big

theorem eventually_hull_mem (x : V.Finite X) {m : ℕ} (p : 0 < m) (l : 0 ≤ Λ) (e : 0 < ε) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ᶠ j : ℕ in atTop, ∀ᶠ p in V.pads (η * (m * j : ℕ)), (p.1.Over V.const V.field ∧ (0 : ℝ) < p.2 * (m * j : ℕ) ^ 2) ∧
      (p.1 * X ^ j).hull V.const (p.2 * (m * j : ℕ) ^ 2 * Λ) ∈ Set.Icc (p.2 * (m * j : ℕ) ^ 2 * (min (V.cls X ⬝ V.cls X / m ^ 2) Λ - ε))
        (p.2 * (m * j : ℕ) ^ 2 * (min (V.cls X ⬝ V.cls X / m ^ 2) Λ + ε)) := by
  have z : (0 : ℝ) < m := by positivity
  have t : Tendsto (· * (m : ℝ)) (𝓝[>] 0) (𝓝[>] 0) := by simpa using TendstoNhdsWithinIoi.mul_const z (tendsto_id (x := 𝓝[>] (0 : ℝ)))
  filter_upwards [t.eventually (hasVolume x (m ^ 2 * Λ) (by positivity) (m ^ 2 * ε) (by positivity)), self_mem_nhdsWithin] with η h (w : 0 < η)
  filter_upwards [h, eventually_gt_atTop 0] with j h j0
  rw [Nat.cast_mul, ← mul_assoc]
  filter_upwards [h, V.pad_over (show 0 < η * m * j by positivity)] with q h ⟨o, k⟩
  refine ⟨⟨o, by positivity⟩, ?_⟩
  rw [← mul_div_cancel₀ (V.cls X ⬝ V.cls X) (pow_pos z 2).ne', ← mul_min_of_nonneg _ _ (sq_nonneg _), abs_le, le_sub_iff_add_le, sub_le_iff_le_add,
    le_div_iff₀ (by positivity), div_le_iff₀ (by positivity), show q.2 * j ^ 2 * (m ^ 2 * Λ) = q.2 * (m * j) ^ 2 * Λ by ring] at h
  exact ⟨by linarith only [h.1], by linarith only [h.2]⟩

theorem frequently_isRoof_hull_le (x : V.Finite X) (z : V.Finite Z) (t : Timelike (V.cls Z - V.cls X)) (e : 0 < ε) :
    ∃ᶠ m : ℕ in atTop, ∃ R : Sys Ω, R.Over V.const V.field ∧ Sys.Incl V.const ε (X ^ m) R ∧ Sys.Incl V.const ε (Z ^ m) R ∧
      ∃ η ∈ Set.Ioc 0 ε, ∀ᶠ p in V.pads (η * m), (p.1 * R).hull V.const (p.2 * m ^ 2 / ε) ≤ p.2 * m ^ 2 * (V.cls Z ⬝ V.cls Z + ε) := by
  have le := sub_nonneg.1 t.nonneg
  obtain ⟨m, p, R, r, l⟩ := exists_isRoof_self_intersection_le x z le (by
    have := t.pos
    simp only [dot_sub, sub_dot] at this
    linarith [(nef_cls X).dot_le le, cls_dot_nonneg (V := V) Z X]) (lt_add_of_pos_right _ (half_pos e))
  obtain ⟨η, h, w⟩ := ((eventually_hull_mem r.finite p (inv_pos.2 e).le (half_pos e)).and (Ioc_mem_nhdsGT e)).exists
  refine (tendsto_id.const_mul_atTop' p).frequently (h.mono fun j h => ?_).frequently
  refine ⟨R ^ j, (r.pow j).finite.over, pow_mul X m j ▸ (r.pow j).left.mono e.le, pow_mul Z m j ▸ (r.pow j).right.mono e.le, η, w,
    h.mono fun q h => h.2.2.trans (mul_le_mul_of_nonneg_left ?_ h.1.2.le)⟩
  grw [min_le_left]; linarith

theorem frequently_mapsInto_of_le (x : V.Finite X) (z : V.Finite Z) (big : 0 < V.cls X ⬝ V.cls X) (le : V.cls X ≤ V.cls Z) (e : 0 < ε) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∃ᶠ m : ℕ in atTop, ∀ᶠ p in V.pads (η * m), ∃ (Q : _) (Y : Sys Ω), V.const Q ∧ Q ≠ ⊥ ∧
      Y.IsSub V.const (p.1 * X ^ m * sys Q ⊥) ∧ Y.rank = (p.1 * X ^ m * sys Q ⊥).rank ∧
        (p.1 * X ^ m * sys Q ⊥).size - Y.size ≤ ε * (p.2 * m ^ 2) * Y.rank ∧ MapsInto V.const ε Y (p.1 * Z ^ m) := by
  have v : 0 < V.cls Z ⬝ V.cls Z := big.trans_le (((nef_cls X).dot_le le).trans (le Z))
  obtain ⟨δ, d, maps⟩ := exists_mapsInto V.polarised_const_rich V.swaps (lt_min (div_pos e v) e) (div_pos big v)
  have small := div_pos (mul_pos d v) three_pos
  obtain ⟨m, p, R, r, l⟩ := exists_isRoof_self_intersection_le x z le v (lt_add_of_pos_right _ small)
  have sq {Y} (y : V.Finite Y) : V.cls (Y ^ m) ⬝ V.cls (Y ^ m) / m ^ 2 = V.cls Y ⬝ V.cls Y := by rw [cls_pow y, smul_dot, dot_smul]; field_simp
  filter_upwards [eventually_hull_mem r.finite p (mul_pos two_pos v).le small, eventually_hull_mem (x.pow m) p big.le small,
    eventually_hull_mem (z.pow m) p v.le small] with η a b c
  refine (tendsto_id.const_mul_atTop' p).frequently (Eventually.frequently ?_)
  filter_upwards [a, b, c] with j a b c
  filter_upwards [a, b, c] with q ⟨⟨o, k⟩, _, a⟩ ⟨_, b, _⟩ ⟨_, c, _⟩
  simp only [sq x, sq z, min_self] at b c
  simp only [id, pow_mul]
  generalize q.2 * ((m * j : ℕ) : ℝ) ^ 2 = κ at k a b c ⊢
  grw [min_le_left, l, mul_left_comm κ] at a
  have cancel (t : ℝ) : t / (V.cls Z ⬝ V.cls Z) * (κ * (V.cls Z ⬝ V.cls Z)) = t * κ := by field_simp
  obtain ⟨Q, Y, u, u0, sub, rank, size, f⟩ := maps _ _ _ _ (o.mul ((x.pow m).pow j).over) (o.mul ((z.pow m).pow j).over) (o.mul (r.pow j).finite.over)
    (((r.pow j).left.mul_left q.1).mono d.le) (((r.pow j).right.mul_left q.1).mono d.le) (mul_pos k v) (by linarith only [a, c])
    (by rw [sub_mul, cancel, mul_comm _ κ]; linarith only [b, mul_pos k small])
  exact ⟨Q, Y, u, u0, sub, rank, size.trans (by have := Y.rank_nonneg; grw [min_le_left, cancel]), Riemann.mapsInto_mono f (min_le_right ..)⟩

theorem frequently_mapsInto (x : V.Finite X) (z : V.Finite Z) (big : 0 < V.cls X ⬝ V.cls X) (t : Timelike (V.cls Z - V.cls X)) (e : 0 < ε) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∃ᶠ m : ℕ in atTop, ∀ᶠ p in V.pads (η * m), ∃ (Q : _) (Y : Sys Ω), V.const Q ∧ Q ≠ ⊥ ∧
      Y.IsSub V.const (p.1 * X ^ m * sys Q ⊥) ∧ Y.rank = (p.1 * X ^ m * sys Q ⊥).rank ∧
        (p.1 * X ^ m * sys Q ⊥).size - Y.size ≤ ε * (p.2 * m ^ 2) * Y.rank ∧ MapsInto V.const ε Y (p.1 * Z ^ m) :=
  frequently_mapsInto_of_le x z big (sub_nonneg.1 t.nonneg) e

end SteinbergRankThree.Hodge.Variety
