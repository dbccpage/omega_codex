import Gln.GaussianModel.RankTwo.Multipliers.SharedClass.Taming
import Gln.GaussianModel.RankTwo.TameSystems.Perturbation.ClassSemicontinuity
import Gln.GaussianModel.RankTwo.TameSystems.Norm.OptimalPerturbation

namespace RankTwoForms.Tails.Block
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Maass.Cut Lin.Sub Filter Topology

theorem quot_of_near {Ω : Lin} [Tensor Ω] {X Y : Sys Ω} {d} (h : Sys.Near d X Y) (e : d = Y.rank - X.rank) : IsQuot X Y := by
  obtain ⟨N, A, B, rfl, rfl, l⟩ := h
  refine ⟨N, B, A, le_trans (excess_eq_zero₂.1 ((exc_nonneg _ (N ⊓ A)).antisymm' ?_)) inf_le_right, rfl, rfl⟩
  simp only [e, Sys.rank_sys, dist_eq_excess_add_excess, excess_eq_rank_sub_rank_inf₂, inf_comm (N ⊓ A)] at l ⊢
  linarith

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {X H : ∀ n, Sys (Ω n)}
  {Y : ∀ n, (Ω n).Sub Unit} {i : Fin 2} {r η C : ℝ}

theorem deg_quot (h : 𝓕.Rational H) (x : 𝓕.Rational X) (c : 0 ≤ C) (low : 𝓕.lower H i C ≤ 0) (q : ∀ᶠ n in 𝓕.𝒰, IsQuot (H n) (X n))
    (t : Tendsto (fun n => (X n).rank / (H n).rank) 𝓕.𝒰 (𝓝 r)) : 𝓕.deg H i ≤ r * 𝓕.deg X i + C * (r - 1) := by
  refine (sub_nonpos.1 low).trans (ciSup_le fun u => ?_)
  have r0 : 0 ≤ r := ge_of_tendsto' t fun _ => div_nonneg (Sys.rank_nonneg _) (Sys.rank_nonneg _)
  have l : 0 ≤ u + C := by positivity
  grw [← x.over.tilt_le_of_nat (x.tilt_le i) l]
  refine le_of_tendsto_of_tendsto (h.over.tendsto_skew i u.cast_nonneg c) ((t.mul (x.over.tendsto_tilt i l)).add ((t.sub_const 1).const_mul C)) ?_
  filter_upwards [q, h.over, x.over] with n ⟨N, A, B, le, e, e'⟩ o o'
  simp only [← e, ← e', Sys.over_sys, Sys.rank_sys] at o o' ⊢
  have fn := (𝓕.term n).le o.1
  generalize (𝓕.term n).height i = H
  have u0 := 𝓕.unit_pos n
  have ⟨p, p'⟩ := And.intro o.2.2 o'.2.2
  have fa := (𝓕.field n).inf fn o'.2.1
  have fb := (𝓕.field n).inf fn o.2.1
  rw [Norms.skew_sys H fn o.2.1, H.tilt_sys fn o'.2.1, ← H.emb.map_inf fn o.2.1, ← H.emb.map_inf fn o'.2.1]
  have : skewHt (u * 𝓕.unit n) (C * 𝓕.unit n) (H.emb (N ⊓ B)) - C * 𝓕.unit n * (exc N A - exc N B) ≤ tiltHt ((u + C) * 𝓕.unit n) (H.emb (N ⊓ A)) :=
    le_tiltHt fun D d => by
      have sub := H.emb.mono fa fb (le_inf inf_le_left le)
      grw [Norms.skewHt_le (by positivity) (by positivity) d, excess_triangle₄ (H.emb (N ⊓ B)) (H.emb (N ⊓ A)) D, excess_of_ge₂ sub, H.emb.rk_eq fa, H.emb.rk_eq fb,
        show exc D (H.emb (N ⊓ B)) ≤ exc D (H.emb (N ⊓ A)) by gcongr, dist_eq_excess_add_excess, excess_eq_rank_sub_rank_inf₂ N, excess_eq_rank_sub_rank_inf₂ N]
      linear_combination 𝓕.unit n * (C * exc_nonneg D (H.emb (N ⊓ A)) + (u : ℝ) * exc_nonneg (H.emb (N ⊓ A)) D)
  field_simp at this ⊢
  linarith

theorem exists_normal (h : 𝓕.Over H) (c : 0 < C) (size : ∀ᶠ n in 𝓕.𝒰, (H n).size ≤ C * (H n).rank) : ∃ Q Y : ∀ n, (Ω n).Sub Unit, 0 < 𝓕.corank Y ∧
    (∀ᶠ n in 𝓕.𝒰, (𝓕.const n (Q n) ∧ Q n ≠ ⊥) ∧ 𝓕.field n (Y n) ∧ Sys.Alike (𝓕.const n) (𝓕.field n) (quot Y n) (H n)) ∧
    ∀ Z, 𝓕.Over (quot Z) → ∃ G, 𝓕.Over G ∧ Tendsto (fun n => (G n).rank / (H n * sys (Q n) ⊥).rank) 𝓕.𝒰 (𝓝 (𝓕.corank Z / 𝓕.corank Y)) ∧ ∀ᶠ n in 𝓕.𝒰,
      Sys.Alike (𝓕.const n) (𝓕.field n) (G n) (quot Z n) ∧ (Y ≤ Z → IsQuot (G n) (H n * sys (Q n) ⊥)) ∧ (Z ≤ Y → IsQuot (H n * sys (Q n) ⊥) (G n)) := by
  obtain ⟨Q, e⟩ := Filter.skolem.1 (Eventually.mono h fun n => Sys.exists_normal' (𝓕.term n).rich (𝓕.term n).packings (𝓕.term n).le)
  obtain ⟨Y, e⟩ := Filter.skolem.1 e
  have pos : 0 < 𝓕.corank Y := (inv_pos.2 c).trans_le <| ge_of_tendsto (tendsto_corank Y) <| by
    filter_upwards [e, size, h] with n ⟨_, _, r, _⟩ s o
    exact (inv_le_iff_one_le_mul₀' c).2 (le_of_mul_le_mul_right (by rwa [mul_assoc, r, one_mul]) (o.pos.trans_le (H n).rank_le_size))
  refine ⟨Q, Y, pos, ?_, fun Z z => ?_⟩
  · filter_upwards [e, h, (tendsto_corank Y).eventually_const_lt pos] with n ⟨q, y, _, e⟩ o p
    obtain ⟨G, g, -, a, near⟩ := e (Y n) (Sys.over_sys.2 ⟨Class.top _, y, by simpa [exc] using p⟩)
    exact ⟨q, y, a.symm.trans (((near.mono (by simp)).alike g (o.mul (Sys.over_const q.1 q.2))).trans (Sys.alike_mul_const (𝓕.term n).rich o q.1 q.2))⟩
  obtain ⟨G, g⟩ := Filter.skolem.1 ((e.and z).mono fun n h => h.1.2.2.2 _ h.2)
  refine ⟨G, g.mono fun _ h => h.1, ((tendsto_corank Z).div (tendsto_corank Y) pos.ne').congr' ?_, ?_⟩
  · filter_upwards [e, h, g] with n ⟨q, _, r, _⟩ o ⟨_, s, _⟩
    have := (Sys.over_const (F := ⊤) q.1 q.2).pos
    simp only [Sys.rank_mul, Sys.rank_sys, excess_bot₂, s, ← r, mul_assoc] at this ⊢
    exact (mul_div_mul_right _ _ (mul_pos (o.pos.trans_le (H n).rank_le_size) this).ne').symm
  · filter_upwards [e, g] with n ⟨_, _, r, _⟩ ⟨_, s, a, near⟩
    refine ⟨a, fun l => quot_of_near near ?_, fun l => quot_of_near near.symm ?_⟩ <;>
      simp only [Sys.rank_mul, Sys.rank_sys, excess_bot₂, s, ← r, dist_eq_excess_add_excess, excess_of_ge₂ (l n), excess_eq_zero₂.2 (l n)] <;> ring

theorem exists_tames (y : 𝓕.Subsheaf Y) {N : ℕ} (many : 𝓕.dot 𝓕.rulings (𝓕.chern Y) < N * η) {l : ℕ}
    (low : ∀ X ≤ Y, 𝓕.Subsheaf X → 𝓕.dot 𝓕.rulings (𝓕.chern Y) ≤ 𝓕.dot 𝓕.rulings (𝓕.chern X) + 2 * l * (𝓕.corank X - 𝓕.corank Y)) :
    ∃ j < N, ∃ Z ≥ Y, 𝓕.Tames (2 ^ (j + 1) * l) Z Y ∧ 2 ^ (j + 1) * l * 𝓕.gap Z Y ≤ 2 * η := by
  obtain ⟨j, m, flat⟩ := Finset.exists_lt_of_sum_lt (s := .range N) (g := fun _ => η)
    (f := fun j => 𝓕.slack 𝓕.rulings Y (2 ^ j * l) - 𝓕.slack 𝓕.rulings Y (2 ^ (j + 1) * l)) <| by
      rw [Finset.sum_range_sub' fun j => 𝓕.slack 𝓕.rulings Y (2 ^ j * l), slack, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      linarith [Move.slack_nonneg y (τ := 2 ^ N * l) (by positivity), Move.trunc_nonneg (𝓕 := 𝓕) (Y := Y) (τ := 2 ^ 0 * l) (by positivity)]
  obtain ⟨Z, z⟩ := 𝓕.exists_tames (τ := 2 ^ (j + 1) * l) (by positivity) Y
  have s := z.subsheaf.sup y
  have t : 𝓕.Tames (2 ^ (j + 1) * l) (Z ⊔ Y) Y := ⟨z.nonneg, s, (s.trunc_le 𝓕.nef_rulings z.nonneg Y).antisymm' <| by
    have d := (tendsto_corank (𝓕 := 𝓕) (Z ⊓ Y)).sub (tendsto_corank Y)
    have gap : 𝓕.gap Z Y = 𝓕.gap (Z ⊔ Y) Y + (𝓕.corank (Z ⊓ Y) - 𝓕.corank Y) := 𝓕.lim_eq <| ((tendsto_gap ..).add d).congr fun n => by
      simp only [Pi.sup_apply, Pi.inf_apply, dist_eq_excess_add_excess, excess_eq_zero₂.2 le_sup_right, excess_eq_rank_sub_rank_inf₂ (Y n) (Z n), inf_comm]; simp [exc]
    have p := ge_of_tendsto' (b := 0) d fun n => by simpa using rk_mono inf_le_right
    have sub := NumLe.of_le (z.subsheaf.submodular y) 𝓕.nef_rulings
    rw [map_add, map_add] at sub
    rw [← z.eq, gap]
    linear_combination sub + low _ inf_le_right (z.subsheaf.inf y) + 2 * (l : ℝ) * mul_le_mul_of_nonneg_right (one_le_pow₀ (n := j) (one_le_two (α := ℝ))) p⟩
  refine ⟨j, Finset.mem_range.1 m, _, le_sup_right, t, ?_⟩
  linear_combination 2 * (t.gap_le (σ := 2 ^ j * l) (by positivity) + flat.le)

theorem exists_tame {C : ℕ} (c : 0 < C) (e : 0 < η) : ∃ N : ℕ, ∀ (I : Type) (Ω : I → Lin) [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] (𝓕 : Varieties Ω (Fin 2)) H,
    𝓕.Rational H → (∀ᶠ n in 𝓕.𝒰, (H n).size ≤ C * (H n).rank) → (∀ i, 𝓕.deg H i ≤ C) → (∀ i, 𝓕.lower H i C ≤ 0) → ∃ τ ∈ Set.Icc 1 N,
    ∃ (Q : ∀ n, (Ω n).Sub Unit) (G : _), 𝓕.NormLe G (2 * √(8 * heightsConst * C * τ)) ∧ (∀ i, 𝓕.deg G i ∈ Set.Icc (𝓕.tilt H i C - η) (2 * 𝓕.deg H i + η)) ∧
      ∀ᶠ n in 𝓕.𝒰, (𝓕.const n (Q n) ∧ Q n ≠ ⊥) ∧ IsQuot (G n) (H n * sys (Q n) ⊥) ∧ (H n * sys (Q n) ⊥).rank ≤ (1 + η / τ) * (G n).rank := by
  have c1 : (1 : ℝ) ≤ C := by exact_mod_cast c
  have h0 := heightsConst_pos
  have g0 := gapConst_pos
  obtain ⟨δ, d0, small⟩ := Degree.exists_small (fun δ => 4 * C * δ + 2 * (gapConst / 12 * √(8 * C * δ))) (b := min η 1) (by simpa)
  rw [lt_min_iff] at small
  have root : 0 ≤ gapConst / 12 * √(8 * C * δ) := by positivity
  have cd : δ ≤ C * δ := by nlinarith
  obtain ⟨N, many⟩ := exists_lt_nsmul d0 (2 * C)
  refine ⟨2 ^ N * C, fun I Ω _ _ 𝓕 H h size deg low => ?_⟩
  obtain ⟨Q, Y, pos, normal, back⟩ := exists_normal h.over (by positivity) size
  have o : 𝓕.Over (quot Y) := by
    filter_upwards [normal, (tendsto_corank Y).eventually_const_lt pos] with n y p using Sys.over_sys.2 ⟨Class.top _, y.2.1, by simpa [exc] using p⟩
  obtain ⟨r, -, same, -⟩ := h.of_alike o (normal.mono fun _ h => h.2.2)
  have y : 𝓕.Subsheaf Y := ⟨normal.mono fun _ h => h.2.1, fun _ => r⟩
  have oq : 𝓕.Over fun n => sys (Q n) ⊥ := normal.mono fun _ h => Sys.over_const h.1.1 h.1.2
  obtain ⟨hq, -, dq, -⟩ := h.of_alike (h.over.mul oq) ((normal.and h.over).mono fun n h => Sys.alike_mul_const (𝓕.term n).rich h.2 h.1.1.1 h.1.1.2)
  have ht {X} (x : 𝓕.Rational (quot X)) : 𝓕.dot 𝓕.rulings (𝓕.chern X) = 𝓕.corank X * (𝓕.deg (quot X) 0 + 𝓕.deg (quot X) 1) := by
    rw [chern, map_smul, dot_rulings_cls x, smul_eq_mul]
  have total : 𝓕.dot 𝓕.rulings (𝓕.chern Y) ≤ 𝓕.corank Y * (2 * C) := by grw [ht r, same, deg, deg, two_mul]
  obtain ⟨j, jN, Z, le, z, gap⟩ := exists_tames y (N := N) (η := 𝓕.corank Y * δ) (l := C) (by rw [nsmul_eq_mul] at many; nlinarith) fun X l x => by
    have r' := x.rational (pos.trans_le (le_of_tendsto_of_tendsto' (tendsto_corank Y) (tendsto_corank X) fun n => by grw [l n]))
    obtain ⟨G, g, t, q⟩ := back X r'.over
    obtain ⟨g, -, d, -⟩ := r'.of_alike g (q.mono fun _ h => h.1)
    have b (i) := deg_quot (i := i) hq g C.cast_nonneg (((incl_mul h.over oq).lower_le h.over hq i C.cast_nonneg).trans (by simp [dq, low]))
      (q.mono fun _ h => h.2.2 l) t
    have := add_le_add (b 0) (b 1)
    rw [dq, d] at this
    grw [ht r, ht r', same, this]
    field_simp
    linarith
  refine ⟨2 ^ (j + 1) * C, ⟨Nat.succ_le_of_lt (by positivity), by gcongr <;> omega⟩, Q, ?_⟩
  push_cast
  have t1 : (1 : ℝ) ≤ 2 ^ (j + 1) * C := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) c1
  generalize (2 : ℝ) ^ (j + 1) * C = τ at *
  have near : 𝓕.gap Z Y ≤ 2 * (𝓕.corank Y * δ) := (le_mul_of_one_le_left (gap_nonneg ..) t1).trans gap
  have lose := (abs_le.1 (abs_corank_sub_le (𝓕 := 𝓕) Z Y)).1
  have half : 𝓕.corank Y ≤ 2 * 𝓕.corank Z := by nlinarith [small.2]
  have p : 0 < 𝓕.corank Z := by linarith
  have r' := z.subsheaf.rational p
  have sq : SquaresLe (𝓕.slack 𝓕.rulings Z) (2 * τ * (𝓕.corank Y * (2 * C))) := fun R l => by grw [z.squaresLe y R l, total]
  obtain ⟨G, g, t, q⟩ := back Z r'.over
  refine ⟨G, (z.subsheaf.normLe_of_slack p sq (by positivity) (by rw [Real.sq_sqrt (by positivity)]; grw [half]; linarith)).of_alike (by positivity) g
    (q.mono fun _ h => h.1), fun i => ?_, ?_⟩
  · rw [(r'.of_alike g (q.mono fun _ h => h.1)).2.2.1]
    have z0 := 𝓕.deg_nonneg (quot Z) i
    refine ⟨le_of_mul_le_mul_left ?_ pos, le_of_mul_le_mul_left ?_ pos⟩
    · have : 𝓕.corank Y * 𝓕.tilt H i C ≤ 𝓕.corank Y * 𝓕.tilt (quot Z) i C + C * 𝓕.gap Z Y := by
        refine le_of_tendsto_of_tendsto ((tendsto_corank Y).mul (h.over.tendsto_tilt i C.cast_nonneg))
          (((tendsto_corank Y).mul (r'.over.tendsto_tilt i C.cast_nonneg)).add ((tendsto_gap ..).const_mul _)) ?_
        filter_upwards [normal, z.subsheaf.field] with n ⟨_, y, a⟩ z
        have l := 𝓕.mul_unit_nonneg_for_price C.cast_nonneg n
        have move := ((𝓕.term n).height i).tilt_move (Class.top _) y z l
        simp only [excess_of_ge₂ le_top, rk_top, Nat.card_unique, Nat.cast_one, top_inf_eq, dist_comm (Y n)] at move
        have u := 𝓕.unit_pos n
        have p := sub_nonneg.2 (rk_le_one (Y n))
        have q := ((𝓕.term n).height i).tilt_nonneg (quot Z n) l
        grw [a.2.tilt _ l, ← mul_div_assoc, move, ← rk_mono (le n)]
        field_simp
        rfl
      grw [r'.tilt_le, near] at this
      nlinarith [small.1]
    · have := Move.chern_le z.subsheaf sq y (𝓕.nef_ruling (i + 1))
      have e : √(2 * τ * (𝓕.corank Y * (2 * C))) * √(𝓕.gap Y Z) ≤ 𝓕.corank Y * √(8 * C * δ) := by
        rw [← Real.sqrt_mul (by positivity), Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity), gap_comm]
        linear_combination 4 * C * 𝓕.corank Y * gap
      simp only [dot_ruling, show i + 1 + 1 = i by fin_cases i <;> rfl, chern, map_add, map_smul, degree_cls r, degree_cls r', degree_rulings_eq, smul_eq_mul, same] at this
      linear_combination 2 * this + 𝓕.deg (quot Z) i * half + gapConst / 6 * e + 𝓕.corank Y * (small.1.le + 4 * (C : ℝ) * d0.le)
  · have : 1 < (1 + η / τ) * (𝓕.corank Z / 𝓕.corank Y) := by field_simp; nlinarith [small.1]
    filter_upwards [normal, q, hq.over, (t.const_mul _).eventually_const_le this] with n h q o l
    exact ⟨h.1, q.2.1 le, (one_le_div o.pos).1 (by rwa [mul_div_assoc])⟩

end RankTwoForms.Tails.Block
