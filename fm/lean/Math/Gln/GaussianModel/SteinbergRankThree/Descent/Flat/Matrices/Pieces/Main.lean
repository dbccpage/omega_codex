import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Matrices.Pieces.Mixture
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Matrices.Pieces.SinglePiece

namespace SteinbergRankThree.Descent.Matrices

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv Filter Topology Finset Pieces

namespace Pieces

theorem sum_windows {x : ℕ → ℝ} {N : ℕ} (z : ∀ r < N, x r = 0) (n) : ∑ m : Fin n, (x (m + N) - x m) = ∑ r ∈ range N, x (n + r) := by
  have h := sum_range_add x n N
  rw [add_comm, sum_range_add, sum_eq_zero (by simpa)] at h
  rw [← sum_range fun m => x (m + N) - x m, sum_sub_distrib]; simp only [add_comm _ N]; linarith

theorem le_sum_windows {x : ℕ → ℝ} {N n : ℕ} {c : ℝ} (z : ∀ r < N, x r = 0) (h : ∀ r, c ≤ x (n + r)) : N * c ≤ ∑ m : Fin n, (x (m + N) - x m) := by
  grw [sum_windows z, ← h]; simp

theorem sum_defects {t u v d b : ℕ → ℝ} {a ε : ℝ} (a0 : 0 ≤ a) (e : 0 ≤ ε) (z : u 0 = 0 ∧ v 0 = 0 ∧ d 0 = 0 ∧ b 0 = 0)
    (ratio : ∀ m, t m = (1 + ε) * t (m + 1)) (h : ∀ m, t (m + 1) * (v (m + 1) - v m) ≤ u (m + 1) - u m)
    (k : ∀ m, b (m + 1) - b m ≤ t m * (d (m + 1) - d m)) (n) :
    ε * ∑ m : Fin n, t m * (a * v m - d m) + (1 + ε) * (t n * (a * v n - d n)) ≤ a * (1 + ε) * u n - b n := by
  induction n with
  | zero => simp [z]
  | succ n ih =>
    simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    specialize k n; rw [ratio n] at ih k ⊢
    linarith [mul_le_mul_of_nonneg_left (h n) (show 0 ≤ a * (1 + ε) by positivity)]

theorem exists_middle {S H : Set Site} (l : S ⊆ H) (i : (H \ S).Infinite) : ∃ R, S ⊆ R ∧ R ⊆ H ∧ (R \ S).Infinite ∧ (H \ R).Infinite := by
  have j := Subtype.val_injective.comp i.natEmbedding.injective
  refine ⟨H \ .range fun n => (i.natEmbedding _ (2 * n)).1, fun x m => ⟨l m, ?_⟩, Set.sdiff_subset,
    Set.infinite_of_injective_forall_mem (j.comp (f := (2 * · + 1)) fun _ _ => by simp) fun n => ⟨⟨(i.natEmbedding _ _).2.1, ?_⟩, (i.natEmbedding _ _).2.2⟩,
    Set.infinite_of_injective_forall_mem (j.comp (f := (2 * ·)) fun _ _ => by simp) fun n => ⟨(i.natEmbedding _ _).2.1, fun h => h.2 ⟨n, rfl⟩⟩⟩
  · rintro ⟨n, rfl⟩; exact (i.natEmbedding _ _).2.2 m
  · rintro ⟨m, h⟩; have : 2 * m = 2 * n + 1 := j h; omega

end Pieces

theorem exists_pieces (κ : Type) [Finite κ] {δ : ℝ} (pos : 0 < δ) : ∃ ε > 0,
    ∀ {K F : Lin} [Tensor K] [Complete K] [IsRich K] [Tensor F] [Complete F] [IsRich F] (e : SitedFieldEmbedding K F) {H₀ H T P : Set Site} {a : ℝ}
      {M : F.Sub Unit} {X : K.Sub κ}, H.Countable → H₀ ⊆ H → (H \ H₀).Infinite → T.Countable → Disjoint H T → P ⊆ T → M ≠ ⊥ → On H₀ M →
      On (H₀ ∪ T) X → Stable P a 0 X → (a - ε) * rk M ≤ rk (e X ⊓ M.pow κ) →
      ∃ (Z : K.Sub κ) (B : F.Sub κ), On (H ∪ T) Z ∧ On (H ∪ T) B ∧ Alike e H δ Z B ∧ Stable P a δ Z ∧
        ∀ ⦃α : Type⦄ [Finite α] ⦃g : α → Perm Site⦄ ⦃Y⦄, (∀ a, ∀ s ∈ H, g a s = s) → On Hᶜ Y →
          rk (copies g (e X) ⊓ Y ⊓ M.pow _) ≤ rk M * (rk (copies g B ⊓ Y) + δ * Nat.card α) := by
  obtain ⟨k, card⟩ : ∃ k : ℝ, Nat.card κ = k := ⟨_, rfl⟩
  have k0 : 0 ≤ k := card ▸ by positivity
  obtain ⟨N, large⟩ := exists_lt_nsmul pos (16 * (1 + k))
  rw [nsmul_eq_mul] at large
  have N0 : (0 : ℝ) < N := pos_of_mul_pos_left (by linarith) pos.le
  obtain ⟨ε, e0, half, small⟩ : ∃ ε > (0 : ℝ), ε ≤ 1 / 2 ∧ (3 * k + 1) * ((1 + ε) ^ N - 1) + (1 + k) * ε ≤ δ / 4 := Eventually.exists_gt <|
    (eventually_le_nhds (by norm_num)).and ((Continuous.tendsto (by fun_prop) _).eventually_le_const (by simpa))
  have one : 1 ≤ (1 + ε) ^ N := one_le_pow₀ (by linarith)
  refine ⟨ε, e0, fun {K F} _ _ _ _ _ _ e H₀ H T P a M X cH sub inf cT apart sub' ne oM oX stable full => ?_⟩
  have M0 : 0 < rk M := (rk_nonneg _).lt_of_ne' (by simpa)
  have a0 := slope_nonneg stable
  have ak : a - ε ≤ k := le_of_mul_le_mul_right (by grw [full, inf_le_right, rk_pow, card]) M0
  obtain ⟨t, n, t0, ratio, top, bot⟩ : ∃ (t : ℕ → ℝ) (n : ℕ), (∀ m, 0 ≤ t m) ∧ (∀ j m, t m = (1 + ε) ^ j * t (m + j)) ∧ (∀ r < N, 1 < t r) ∧
      ∀ r, t (n + r) ≤ ε * rk M := by
    have l : 1 < 1 + ε := by simpa
    obtain ⟨n, h⟩ := eventually_atTop.1 (((tendsto_pow_atTop_atTop_of_one_lt l).const_div_atTop ((1 + ε) ^ N)).eventually_le_const (mul_pos e0 M0))
    exact ⟨fun m => (1 + ε) ^ N / (1 + ε) ^ m, n, fun _ => by positivity, fun j m => by simp only [pow_add]; field_simp,
      fun r m => (one_lt_div (by positivity)).2 (pow_lt_pow_right₀ l m), fun r => h _ (by simp)⟩
  obtain ⟨V, mono, oV, peak⟩ : ∃ V : ℕ → K.Sub Unit, (∀ j m, V m ≤ V (m + j)) ∧ (∀ m, On H₀ (V m)) ∧ ∀ m, Peak e M (t m) (V m) :=
    let ⟨V, l, o, p⟩ := exists_peaks e oM
    ⟨V ∘ t, fun j m => l ((le_mul_of_one_le_left (t0 _) (one_le_pow₀ (by linarith))).trans (ratio j m).ge), fun _ => o _, fun _ => p _⟩
  have zero (r) (l : r < N) := (peak r).eq_bot (top r l)
  have mono' (j m) : M ⊓ e (V m) ≤ M ⊓ e (V (m + j)) := inf_le_inf_left M (e.mono (mono j m))
  have windows {ι : Type} [Finite ι] (Y : F.Sub ι) := le_sum_windows (x := fun m => rk (Y ⊓ (M ⊓ e (V m)).pow ι)) (n := n) (N := N)
    (c := rk (Y ⊓ M.pow ι) - Nat.card ι * (ε * rk M)) (fun r l => by simp [zero r l]) fun r => by grw [(peak (n + r)).tail (t0 _), bot]; simp
  have upper : ∑ m : Fin n, (rk (M ⊓ e (V (m + N))) - rk (M ⊓ e (V m))) ≤ N * rk M := by
    grw [sum_windows (x := fun m => rk (M ⊓ e (V m))) fun r l => by simp [zero r l], inf_le_left]; simp
  have defects : ∑ m : Fin n, t m * (a * rk (V m) - rk (X ⊓ (V m).pow κ)) ≤ (a + 1 + k) * rk M := by
    have h := sum_defects (t := t) (u := fun m => rk (M ⊓ e (V m))) (v := fun m => rk (V m)) (d := fun m => rk (X ⊓ (V m).pow κ))
      (b := fun m => rk (e X ⊓ (M ⊓ e (V m)).pow κ)) a0 e0.le (by simp [zero 0 (by simpa using N0)]) (by simpa using ratio 1)
      (fun m => by linarith only [peak (m + 1) (V m)]) (fun m => by
        rw [← excess_inf_pow_pow _ (mono' 1 m), ← excess_inf_pow_pow _ (mono 1 m)]
        exact (peak m).exc_le_mul_of_peak (inf_le_right.trans (pow_mono inf_le_left))
          (le_trans (by rw [Hom.map_inf, Lax.map_pow]; gcongr; simp) (e.mono le_sup_left))) n
    have f : 0 ≤ a * rk (V n) - rk (X ⊓ (V n).pow κ) := by linarith only [stable (On.compl (oV n) (apart.symm.mono sub' sub))]
    have tail := (peak n).tail (t0 _) (e X)
    grw [card, show t n ≤ _ from bot 0] at tail
    refine le_of_mul_le_mul_left ?_ e0
    linarith only [h, full, tail, mul_nonneg (add_nonneg zero_le_one e0.le) (mul_nonneg (t0 n) f),
      mul_le_mul_of_nonneg_left (rk_mono (inf_le_left (a := M) (b := e (V n)))) (show 0 ≤ a * (1 + ε) by positivity)]
  obtain ⟨R, lo, hi, i, i'⟩ := exists_middle sub inf
  choose Z B η z b alike st error rises using fun m : Fin n =>
    (peak m).exists_piece (t0 m) (mono N m) (cH.mono sub) lo i (apart.mono_left hi) sub' oM (oV _) (oV _) oX stable
  have lower : N * rk M / 2 ≤ ∑ m : Fin n, (rk (M ⊓ e (V (m + N))) - rk (M ⊓ e (V m))) := by
    have h := windows (⊤ : F.Sub Unit)
    simp only [top_inf_eq, pow_unit, Nat.card_unique, Nat.cast_one] at h
    linarith only [h, mul_le_mul_of_nonneg_left half (mul_pos N0 M0).le]
  obtain ⟨Z', B', z', b', alike_swap, st', mean⟩ := exists_mixture (δ := δ) (fun m : Fin n => sub_nonneg.2 (rk_mono (mono' N m)))
    (lower.trans_lt' (by positivity)) (cH.mono hi) hi i' cT apart sub' z b alike st (by
      have dense (m) : t m * (rk (V (m + N)) - rk (V m)) ≤ (1 + ε) ^ N * (rk (M ⊓ e (V (m + N))) - rk (M ⊓ e (V m))) := by
        rw [ratio N m, mul_assoc]; gcongr _ * ?_; linarith only [peak (m + N) (V m)]
      have h := sum_le_sum (s := univ) fun m _ => (error m).trans (add_le_add (mul_le_mul_of_nonneg_left (dense m) (by positivity)) le_rfl)
      have w := windows (e X)
      simp only [mul_add, sum_add_distrib, ← sum_mul, ← mul_sum, card] at h w
      have l : a ≤ k + 1 := by linarith only [ak, half]
      have nm := (mul_pos N0 M0).le; have one' := sub_nonneg.2 one
      linarith only [h, w, mul_le_mul_of_nonneg_left upper (show 0 ≤ (2 * k + a) * ((1 + ε) ^ N - 1) + a by positivity),
        mul_le_mul_of_nonneg_left lower pos.le, mul_le_mul_of_nonneg_left full N0.le, defects, mul_le_mul_of_nonneg_left small nm,
        mul_le_mul_of_nonneg_left large.le M0.le, mul_le_mul_of_nonneg_left l M0.le, mul_le_mul_of_nonneg_left l (mul_nonneg nm one')])
  refine ⟨Z', B', z', b', alike_swap, st', fun α _ g Y f y => le_of_mul_le_mul_left ?_ N0⟩
  have h := (windows (copies g (e X) ⊓ Y)).trans (sum_le_sum fun m _ => rises m (fun a x k => f a x (hi k)) (On.mono y (Set.compl_subset_compl.2 hi)))
  rw [mean f y, Nat.card_prod, Nat.cast_mul, card] at h
  have l : k * ε ≤ δ := by linarith only [small, pos, e0, one, mul_le_mul_of_nonneg_left one k0]
  linarith only [h, mul_le_mul_of_nonneg_left upper (rk_nonneg (copies g B' ⊓ Y)),
    mul_le_mul_of_nonneg_left l (show 0 ≤ N * rk M * Nat.card α by positivity)]

end SteinbergRankThree.Descent.Matrices
