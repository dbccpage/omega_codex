import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Analytic.Polydiscs
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Analytic.ThreeCirclesLine

noncomputable section
namespace SteinbergRankThree.Half
open scoped NNReal
open Function Set

variable [Datum] {P : Type} [Leaf P] {𝕜 : Coef} {f : P → Cl} {r : ℝ≥0}

variable (P) in
theorem exists_finset_walls (R : ℕ) : ∃ W : Finset (walls (P := P)), ∀ x : Var P → Cl, (∀ i, ‖x i‖₊ ≤ ℓ ^ R) →
    (∀ a ∈ W, 1 ≤ ‖a.1 x‖₊ * ℓ ^ R) → ∃ z ∈ region P R, coord z = x := by
  choose c n e using fun a : walls (P := P) => Leaf.isWall _ a.2
  obtain ⟨η, p, l⟩ := exists_pos_mul_lt one_pos ((ℓ : ℝ≥0) ^ R * ℓ ^ R)
  have t : TotallyBounded (c '' univ) := (isCompact_closedBall 0 1).totallyBounded.subset (by rintro _ ⟨a, -, rfl⟩; exact mem_closedBall_zero_iff.2 (n a).le)
  obtain ⟨W, -, fin, cov⟩ := exists_subset_image_finite_and.1 (Metric.finite_approx_of_totallyBounded t η p)
  refine ⟨fin.toFinset, fun x b h => ?_⟩
  have k (a : walls (P := P)) : 1 ≤ ‖a.1 x‖₊ * ℓ ^ R := by
    obtain ⟨_, ⟨w, m, rfl⟩, d⟩ := mem_iUnion₂.1 (cov ⟨a, trivial, rfl⟩)
    have d : ‖c a - c w‖ ≤ η := (mem_ball_iff_norm.1 d).le
    have h := h w (fin.mem_toFinset.2 m)
    suffices ‖a.1 x - w.1 x‖₊ ≤ η * ℓ ^ R by
      rwa [nnnorm_eq_of_sub_lt (this.trans_lt (lt_of_mul_lt_mul_right' (((mul_rotate ..).trans_lt l).trans_le h)))]
    simp only [e, add_sub_add_comm, ← Finset.sum_sub_distrib, ← sub_smul, ← map_sub]
    exact nnnorm_add_le_of_le ((nnnorm_algebraMap' ..).trans_le (le_mul_of_le_of_one_le ((norm_fst_le _).trans d) (one_le_pow₀ one_lt_ell.le)))
      (IsUltrametricDist.nnnorm_sum_le_of_forall_le fun i _ => (nnnorm_smul ..).trans_le
        (mul_le_mul' ((norm_le_pi_norm _ i).trans ((norm_snd_le _).trans d)) (b i)))
  have n (a : walls (P := P)) : a.1 x ≠ 0 := fun e => by simpa [e] using k a
  obtain ⟨z, rfl⟩ := (exists_coord x).2 fun a m => n ⟨a, m⟩
  exact ⟨z, ⟨b, fun a m => by rw [nnnorm_inv, inv_le_iff_one_le_mul₀' (nnnorm_pos.2 (n ⟨a, m⟩))]; exact k ⟨a, m⟩⟩, rfl⟩

theorem IsWall.exists_line {σ : Type} [Fintype σ] {a : (σ → Cl) → Cl} (h : IsWall a) (u v : σ → Cl) : ∃ b, ∀ t : Cl, a (u + t • v) = a u + t * b :=
  let ⟨c, _, e⟩ := h
  ⟨∑ i, c.2 i • v i, by simp [e, Finset.sum_add_distrib, Finset.mul_sum, add_assoc]⟩

theorem IsFn.exists_line (h : IsFn 𝕜 f) (u v : Var P → Cl) :
    ∃ p q : Polynomial Cl, ∀ (t : Cl) w, coord w = u + t • v → q.eval t ≠ 0 ∧ p.eval t = f w * q.eval t := by
  induction h using IsFn.induction with
  | const c => exact ⟨.C c, 1, by simp⟩
  | coord i => exact ⟨.C (u i) + .X * .C (v i), 1, fun t w e => by simp [-Polynomial.X_mul_C, e]⟩
  | wall a m =>
    obtain ⟨b, k⟩ := (Leaf.isWall a m).exists_line u v
    exact ⟨1, .C (a u) + .X * .C b, fun t w e => by simp [-Polynomial.X_mul_C, ← k, ← e, wall_ne_zero m]⟩
  | add f g _ _ a b =>
    obtain ⟨⟨p, q, a⟩, r, s, b⟩ := And.intro a b
    exact ⟨p * s + r * q, q * s, fun t w e => by simp [a t w e, b t w e]; ring⟩
  | mul f g _ _ a b =>
    obtain ⟨⟨p, q, a⟩, r, s, b⟩ := And.intro a b
    exact ⟨p * r, q * s, fun t w e => by simp [a t w e, b t w e]; ring⟩

variable (P) in
theorem three_circles_uniform (R : ℕ) (p : 0 < r) : ∃ C : ℕ, 0 < C ∧ ∀ z ∈ region P R, ∀ (𝕜) (ε : ℝ≥0), ∀ f ∈ Integral 𝕜 (region P (R + 1)),
    (∀ y ∈ disc z r, ‖f y‖₊ ≤ ε ^ C) → ∀ y ∈ region P R, ‖f y‖₊ ≤ ε := by
  classical
  obtain ⟨W, cut⟩ := exists_finset_walls P (R + 1)
  obtain ⟨s, q, sm⟩ := exists_pos_mul_lt one_pos ((ℓ : ℝ≥0) ^ R)
  obtain ⟨ρ, pos, lt⟩ := exists_pos_mul_lt (lt_min p q) ((ℓ : ℝ≥0) ^ R)
  rw [mul_comm] at sm lt
  obtain ⟨C, c, H⟩ := Harnack.line_circles W.card (ρ := ρ) pos
  refine ⟨C, c, fun z hz 𝕜 ε f h small y hy => le_of_forall_gt_imp_ge_of_dense fun η l => ?_⟩
  set v := coord y - coord z
  have V {t : Cl} {B} (h : ‖t‖₊ ≤ B) (i) : ‖t * v i‖₊ ≤ B * ℓ ^ R := (nnnorm_mul ..).trans_le (mul_le_mul' h (nnnorm_sub_le_of_le (hy.1 i) (hz.1 i)))
  have two : (2 : ℝ≥0) ≤ ℓ := mod_cast (Fact.out : ℓ.Prime).two_le
  have near {w} (m : w ∈ region P R) {t : Cl} (h : ‖t‖₊ ≤ ρ) : ∃ x ∈ disc w r, coord x = coord w + t • v :=
    let ⟨x, a, b⟩ := exists_mem_disc (mul_height_lt m ((mul_le_mul_left (lt.le.trans inf_le_right) _).trans_lt sm)) (V h)
    ⟨x, disc_mono (lt.le.trans inf_le_left) a, funext fun i => eq_add_of_sub_eq' (b i)⟩
  obtain ⟨p, q, e⟩ := h.1.exists_line (coord z) v
  have E {t : Cl} {w} (k : coord w = coord z + t • v) (B : ℝ≥0) : ‖p.eval t‖ ≤ B * ‖q.eval t‖ ↔ ‖f w‖₊ ≤ B := by
    rw [(e t w k).2, norm_mul, mul_le_mul_iff_left₀ (norm_pos_iff.2 (e t w k).1)]; rfl
  choose b line using fun a : walls (P := P) => (Leaf.isWall _ a.2).exists_line (coord z) v
  refine (E (by simp [v]) η).1 (H (W.image fun a => -a.1 (coord z) / b a) p q η l.pos Finset.card_image_le (fun c o x d far => ?_) (fun x d => ?_) fun x d => ?_)
  · obtain ⟨w, m, k⟩ : ∃ w ∈ region P R, coord w = coord z + c • v := by obtain rfl | rfl := o; exacts [⟨z, hz, by simp⟩, ⟨y, hy, by simp [v]⟩]
    obtain ⟨u, m, k⟩ := cut (coord z + x • v) (fun i => by
        refine le_of_eq_of_le (congrArg _ (by simp [k]; ring)) (nnnorm_add_le_of_le ((region_mono R.le_succ m).1 i)
          ((V (t := x - c) (le_trans (dist_eq_norm x c ▸ d :) two) i).trans_eq (pow_succ' ..).symm)))
      fun a i => ((one_le_wall_mul_height a.2 w).trans (mul_le_mul_right (mem_region_iff_height.1 m) _)).trans (by
        rw [pow_succ', ← mul_assoc]; gcongr ?_ * _
        refine le_trans ?_ (mul_le_mul_right two _)
        rw [k, line, line, show a.1 (coord z) + c * b a = a.1 (coord z) + x * b a - (x - c) * b a by ring]
        refine nnnorm_sub_le_of_le (le_mul_of_one_le_right' one_le_two) ?_
        obtain n | n := eq_or_ne (b a) 0
        · simp [n]
        have far := far _ (Finset.mem_image_of_mem _ i)
        rw [show a.1 (coord z) + x * b a = (x - -a.1 (coord z) / b a) * b a by field_simp; ring, nnnorm_mul, nnnorm_mul, ← mul_rotate 2]
        simp only [dist_eq_norm] at far
        gcongr; exact far)
    exact ⟨(e x u k).1, by simpa using (E k 1).2 (h.2 u m)⟩
  · obtain ⟨w, -, k⟩ := near hy (t := x - 1) (dist_eq_norm' 1 x ▸ d :)
    exact (e x w (by rw [k]; simp only [v]; module)).1
  · obtain ⟨w, m, k⟩ := near hz d
    exact (E k (η ^ C)).2 ((small w m).trans (pow_le_pow_left' l.le C))

end SteinbergRankThree.Half
