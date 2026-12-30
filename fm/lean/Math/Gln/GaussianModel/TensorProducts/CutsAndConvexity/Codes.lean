import Gln.GaussianModel.TensorProducts.CutsAndConvexity.Labels

noncomputable section
namespace GaussianTensorProducts
open Grand Grand.𝔸 Grand.Limit Real Ages Theory Finset

variable {I P ι : Type} {r : I → ℕ} [Fintype I] [Setting I r P] {R Q B K δ : ι → ℝ} {𝒯 : Theory R P} {n : ℕ} {c : ι → P → Chain n}
  {x H U θ w : ι → P → ℝ} {ψ : ι → Test (Fin n) ℝ} {A : ι → Type} [∀ i, Fintype (A i)] {u : ∀ i, P → EuclideanSpace ℝ (A i)}

namespace Ages

theorem convex_add_mul_of_abs_le_one (a : 𝒯.Cvx fun i p => H i p + w i p) (b : 𝒯.Cvx fun i p => H i p - w i p) (l : ∀ i, |B i| ≤ 1) : 𝒯.Cvx fun i p => H i p + B i * w i p :=
  have := (Bounded.const (R := R) (1 : ℝ)).of_abs_le l
  ((a.const_mul (K := fun i => (1 + B i) * 2⁻¹) (by bounded) fun i => by linarith [abs_le.1 (l i)]).add
    (b.const_mul (K := fun i => (1 - B i) * 2⁻¹) (by bounded) fun i => by linarith [abs_le.1 (l i)])).congr fun _ _ _ => by ring

theorem exists_near_codes (s : 𝒯.Slim U) (card : Bounded R fun i => (Fintype.card (A i) : ℝ)) (one : ∀ i p a, |u i p a| ≤ 1)
    (label : (𝒯.comp (Sigma.fst (β := A))).Label (fun k => U k.1) fun k p => u k.1 p k.2) (T : ι → Set P) :
    ∃ D, 𝒯.Slim D ∧ ∀ i, ∀ p ∈ 𝒯.good i, (p ∈ T i → U i p ≤ 32 * D i p) ∧ (D i p ≠ 0 → ∃ q ∈ T i, dist (u i p) (u i q) ≤ 1 / 4) := by
  choose F sub fin net using fun i => Metric.finite_approx_of_totallyBounded (s := u i '' T i)
    (((isCompact_closedBall (0 : A i → ℝ) 1).image (PiLp.continuous_toLp 2 _)).totallyBounded.subset (by
      rintro _ ⟨p, -, rfl⟩; exact ⟨(u i p).ofLp, mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 (one i p)), rfl⟩)) (1 / 8) (by simp)
  have := fun i => (fin i).to_subtype
  choose D z top eq using fun i p => Ages.exists_top fun y : F i => U i p * (1 / 16 - dist (u i p) y ^ 2)
  have mul {w : (Σ i, A i) → P → ℂ} (h : (𝒯.comp Sigma.fst).Label (fun k => U k.1) w) :=
    (h.good (s.good.comp _) (.const 1) fun k p m => by rw [one_mul, abs_of_nonneg (s.nonneg _ p m)]).re.comp fun k : Σ i, (univ : Finset (A i)) => ⟨k.1, k.2⟩
  have square : 𝒯.Good fun i p => ∑ a, u i p a * u i p a * U i p := .sum_finset card ((mul (label.mul label)).congr (by simp))
  obtain ⟨H, gH, cH, plus, minus⟩ := Good.exists_common (𝒯 := 𝒯) (s := fun _ => univ) (u := fun k p => u k.1 p k.2 * U k.1 p) card ((mul label).congr (by simp))
  obtain ⟨G, gG, cG, plus', minus'⟩ := s.good.exists_good_cvx_add_sub
  obtain ⟨S, gS, cS, base, -⟩ := square.exists_good_cvx_add_sub
  have le (k : Σ k : Σ i, F i, (univ : Finset (A k.1))) : |k.1.2.1 k.2| ≤ 1 := by obtain ⟨p, -, e⟩ := sub _ k.1.2.2; rw [← e]; exact one ..
  let j (k : Σ k : Σ i, F i, (univ : Finset (A k.1))) : Σ i, (univ : Finset (A i)) := ⟨k.1.1, k.2⟩
  have last := convex_add_mul_of_abs_le_one (B := fun k => -k.1.2.1 k.2 ^ 2) (plus'.comp fun k => (j k).1) (minus'.comp fun k => (j k).1) fun k => by simpa using le k
  have each := Cvx.sum_finset (𝒯 := 𝒯.comp (Sigma.fst (β := (F ·)))) (s := fun k => (univ : Finset (A k.1)))
    (u := fun k a p => 2 * (H k.1 p + k.2.1 a * (u k.1 p a * U k.1 p)) + (G k.1 p + -k.2.1 a ^ 2 * U k.1 p)) (card.comp _)
    (((convex_add_mul_of_abs_le_one (plus.comp j) (minus.comp j) le).const_mul (.const 2) (by simp)).add last)
  have vert : 𝒯.Vertical D := s.vertical.of_le fun i p m => (abs_of_nonneg (z i p)).trans_le <| by
    have := s.nonneg i p m
    obtain e | ⟨y, e⟩ := eq i p <;> rw [e]
    exacts [this, mul_le_of_le_one_right this (by linarith [sq_nonneg (dist (u i p) y)])]
  have key (i p) (y : F i) : ∑ a, (2 * (H i p + y.1 a * (u i p a * U i p)) + (G i p + -y.1 a ^ 2 * U i p)) =
      Fintype.card (A i) * (H i p + H i p + G i p) + ∑ a, u i p a * u i p a * U i p - U i p * dist (u i p) y ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, mul_sum, ← nsmul_eq_mul, ← card_univ, ← sum_const, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun a _ => by rw [dist_eq, sq_abs]; ring
  refine ⟨D, ⟨(((base.add cG).add (((cH.add cH).add cG).const_mul card (by simp))).of_sup
    (each.add ((cS.add (convex_add_mul_of_abs_le_one (B := fun _ => 1 / 16) plus' minus' (by norm_num))).comp _)) .zero
    (fun i p _ => ⟨by linarith [z i p], fun y => by linarith [key i p y, top i p y]⟩)
    fun i p _ => (eq i p).imp (fun e => by linarith) (.imp fun y e => by linarith [key i p y])).good_of_add_vertical
      (((gS.add square).add gG).add (((gH.add gH).add gG).const_mul card)) vert, vert, fun i p _ => z i p⟩, fun i p m => ⟨fun mem => ?_, fun ne => ?_⟩⟩
  · obtain ⟨y, my, l⟩ := Set.mem_iUnion₂.1 (net i ⟨p, mem, rfl⟩)
    have := s.nonneg i p m
    grw [← top i p ⟨y, my⟩, (Metric.mem_ball.1 l).le]; linarith
  obtain ⟨⟨y, my⟩, e⟩ := (eq i p).resolve_left ne
  obtain ⟨q, mq, rfl⟩ := sub i my
  exact ⟨q, mq, le_of_sq_le_sq (by linarith [pos_of_mul_pos_right (e ▸ (z i p).lt_of_ne' ne) (s.nonneg i p m)]) (by simp)⟩

theorem label_of_codes (s : 𝒯.Slim U) (card : Bounded R fun i => (Fintype.card (A i) : ℝ)) (one : ∀ i p a, |u i p a| ≤ 1)
    (label : (𝒯.comp (Sigma.fst (β := A))).Label (fun k => U k.1) fun k p => u k.1 p k.2) (d : Negligible R δ) (bound : ∀ i p, |w i p| ≤ 1)
    (h : ∀ i, ∀ p ∈ 𝒯.good i, ∀ q ∈ 𝒯.good i, (∀ a, |u i p a - u i q a| ≤ 1 / 4) → |w i p - w i q| ≤ δ i) : 𝒯.Label U fun i p => w i p := by
  refine Detects.label (fun κ e S => ?_) s d (.const 1) fun i p _ _ => bound i p
  obtain ⟨D, slim, near⟩ := exists_near_codes (u := fun k => u (e k)) (s.comp e) (card.comp e) (fun _ => one _) (label.comp fun k : Σ k, A (e k) => ⟨e k.1, k.2⟩)
    fun k => {p | p ∈ 𝒯.good (e k) ∧ w (e k) p ∈ S k}
  replace slim := (s.comp e).min (slim.const_mul (.const 32) (by simp))
  refine ⟨_, slim.good, fun k p m => ⟨slim.nonneg k p m, min_le_left .., fun mem => min_eq_left ((near k p m).1 ⟨m, mem⟩), fun z => ?_⟩⟩
  obtain ⟨q, mq, l⟩ := (near k p m).2 fun zero => z (by simp [zero, s.nonneg _ p m])
  exact ⟨_, mq.2, h _ p m q mq.1 fun a => (PiLp.dist_apply_le _ _ a).trans l⟩

theorem abs_sub_le_of_waves {a b : ℝ} (l : |a - b| ≤ 1) (K : ℕ) (h : ∀ k ≤ K, ∀ j ≤ (1 : ℕ), |sin (2 ^ k * a + j * (π / 2)) - sin (2 ^ k * b + j * (π / 2))| ≤ 1 / 4) :
    2 ^ K * |a - b| ≤ 1 := by
  induction K with
  | zero => simpa
  | succ K ih =>
    replace ih := ih fun k l => h k (by omega)
    have x := pow_le_pow_left₀ (abs_nonneg _) (h _ le_rfl 0 zero_le_one) 2
    have y := pow_le_pow_left₀ (abs_nonneg _) (h _ le_rfl 1 le_rfl) 2
    simp only [sq_abs, Nat.cast_zero, Nat.cast_one, zero_mul, add_zero, one_mul, sin_add_pi_div_two] at x y
    have e : |2 ^ (K + 1) * a - 2 ^ (K + 1) * b| = 2 ^ (K + 1) * |a - b| := by simp [← mul_sub]
    have le := cos_le_one_sub_mul_cos_sq (e.trans_le (by rw [pow_succ]; linarith [two_le_pi]))
    grw [cos_sub, pi_le_four] at le
    rw [← e, ← sq_le_one_iff_abs_le_one]; linarith [sin_sq_add_cos_sq (2 ^ (K + 1) * a), sin_sq_add_cos_sq (2 ^ (K + 1) * b)]

end Ages

theorem Theory.IsCut.label_inv (h : 𝒯.IsCut c Q x) (k : 𝒯.Probes c Q ψ) (b : Bounded R K) (d : Negligible R δ) (s : 𝒯.Slim U)
    (old : ∀ i, ∀ p ∈ 𝒯.good i, 0 < U i p → ∃ t < x i p, U i p ≤ K i * (x i p - t) ∧ |θ i p - (c i p).mass 1 t (ψ i)| ≤ δ i ∧
      ∀ t' < x i p, ∀ v ∈ (c i p).group 1 t', δ i < |ψ i v| → (ψ i).level • real v ∈ points (c i p) t) :
    𝒯.Label U fun i p => ((max 1 (θ i p))⁻¹ : ℝ) := by
  obtain ⟨φ, ε, rough, e, -, old⟩ := exists_rough_le_mul_ageOf h k d old
  obtain ⟨M, H, t, -⟩ := h.exists_timely
  obtain ⟨B, hB, B1, bound⟩ := rough.bound
  have hM := (Bounded.const 4).mul t.bounded
  obtain ⟨S, net⟩ := exists_cells n h.bounded hM fun i => by linarith [t.pos i]
  let L (i) := 2 * ⌈big (R i)⌉₊
  let A (i) := S i × Fin (L i + 1) × Fin 2
  let χ (i e v) := φ i v * share (4 * M i) (S i) e v
  let f (i) (a : A i) (t : ℝ) := sin (2 ^ a.2.1.1 * (t / (2 * B i)) + a.2.2.1 * (π / 2))
  have cell (i e v) (z : χ i e v ≠ 0) : 2 * M i * ‖real v - e‖ ≤ 1 := by linarith [of_hat (left_ne_zero_of_mul (right_ne_zero_of_mul z))]
  have supp {i a e v} (z : f i a (χ i e v) - f i a 0 ≠ 0) : χ i e v ≠ 0 := fun e => z (by rw [e, sub_self])
  have hL : Bounded R fun i => (L i : ℝ) := by simp only [L, Nat.cast_mul]; bounded
  have := net.card
  have wave : (𝒯.comp (Sigma.fst (β := A))).Rough (c ·.1) (Q ·.1) fun k v => f k.1 k.2 (χ k.1 k.2.1 v) - f k.1 k.2 0 := by
    refine Lip.rough ((((rough.comp _).mul (net.lip hM) fun _ _ => abs_share_le).lip.comp fun k : Σ i, A i => ⟨k.1, k.2.1⟩).of_le (huge_exp (hL.comp Sigma.fst)) fun k u v => ?_)
      (.const (1 + 1)) (fun _ _ => (abs_sub ..).trans (add_le_add (abs_sin_le_one _) (abs_sin_le_one _))) fun _ _ z => rough.support (left_ne_zero_of_mul (supp z))
    have one : 1 ≤ |2 * B k.1| := le_abs.2 (.inl (by linarith [B1 k.1]))
    grw [sub_sub_sub_cancel_right, abs_sin_sub_sin_le, add_sub_add_right_eq_sub, ← mul_sub, ← sub_div, abs_mul, abs_div, ← one, div_one, abs_pow, abs_two,
      ← exp_one_pow, ← exp_one_gt_two]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two k.2.2.1.is_le) (abs_nonneg _)
  refine (label_of_codes (A := A) (u := fun i p => .toLp 2 fun a => f i a (total (c i p) (x i p) (χ i a.1))) (w := fun i p => (max 1 (ψ i 0 + total (c i p) (x i p) (φ i)))⁻¹)
    s (by simp [A]; bounded) (fun _ _ _ => abs_sin_le_one _) (((swaps (h.comp _) wave (b.comp _) (s.comp _) fun k p m z u a ne =>
      (old k.1 p m z).2 u a (left_ne_zero_of_mul (supp ne))).1.add
        (.const (s.comp _) ((Bounded.const 1).of_abs_le (a := fun k : Σ i, A i => f k.1 k.2 0) fun _ => abs_sin_le_one _).ofReal)).congr fun ⟨i, a⟩ p m _ => ?_)
    (net.card.mul_negligible (((Bounded.const 2).mul hB).mul_negligible (negligible_exp R))) (fun _ _ => abs_inv_max_le _) fun i p m q m' near => ?_).near e fun i p m z => ?_
  · obtain ⟨u, eq⟩ := t.cell m a.1
    dsimp only; rw [(eq _ (cell i a.1)).2, (eq (fun v => f i a (χ i a.1 v) - f i a 0) fun v z => cell i a.1 v (supp z)).2]
    split_ifs <;> simp
  · have sum {p} (m : p ∈ 𝒯.good i) : ∑ e ∈ S i, total (c i p) (x i p) (χ i e) = total (c i p) (x i p) (φ i) :=
      t.ages_share rough net m (fun a => if 0 < a then 1 else 0) (by simp)
    have le {p} (m : p ∈ 𝒯.good i) (e) : |total (c i p) (x i p) (χ i e)| ≤ B i := by
      obtain ⟨u, eq⟩ := t.cell m e
      grw [(eq _ (cell i e)).2, abs_mul, abs_mul, abs_share_le, bound]; split_ifs <;> simp; linarith [B1 i]
    grw [abs_inv_max_sub, add_sub_add_left_eq_sub, ← sum m, ← sum m', ← sum_sub_distrib, ← nsmul_eq_mul]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_card_nsmul _ _ _ fun e me => ?_)
    have pos : 0 < 2 * B i := by linarith [B1 i]
    have := abs_sub_le_of_waves (by grw [← sub_div, abs_div, abs_of_pos pos, div_le_one pos, abs_sub, le m e, le m' e, two_mul] :
      |total (c i p) (x i p) (χ i e) / (2 * B i) - total (c i q) (x i q) (χ i e) / (2 * B i)| ≤ 1) (L i)
      fun k x j y => near (⟨e, me⟩, ⟨k, by omega⟩, ⟨j, by omega⟩)
    have large : exp (big (R i)) ≤ 2 ^ L i := by
      refine (exp_le_exp.2 (Nat.le_ceil _)).trans ?_; rw [pow_mul, ← exp_one_pow]; gcongr; linarith [exp_one_lt_d9]
    grw [← large, ← sub_div, abs_div, abs_of_pos pos, ← mul_div_assoc, div_le_one pos] at this
    rwa [exp_neg, le_mul_inv_iff₀' (exp_pos _)]
  rw [← Complex.ofReal_sub, Complex.norm_real]; exact (abs_inv_max_sub ..).trans (old i p m z).1

end GaussianTensorProducts
