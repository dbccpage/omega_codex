import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.MeanValue.LineFrames

namespace SteinbergRankThree.Coordinates.Many
open Filter Topology GaussianFoundations Maass RankTwoForms Half Real

variable [Datum] {σ : Scale} (K : Lin) [Tensor K] [ValuedField K] [AdicField σ K]

omit [Datum] in
theorem Mean.le_of_blocks {a b : ℝ} {d : ℕ} (h : ∀ q : ℕ, (q + 1) * a ≤ (q + 1 + d) * b) : a ≤ b := by
  by_contra! l
  obtain ⟨q, k⟩ := exists_lt_nsmul (sub_pos.2 l) (d * b)
  rw [nsmul_eq_mul] at k
  linarith [h q]

open Mean in
theorem exists_mean (B₀ : ℝ) {w : ℝ} (p : 0 < w) : ∃ B, ∃ C > 0,
    ∀ {α : Type} [Finite α] (Y : α → K.Sub Unit) {A : α → Addr → ℝ} {V H M}, IsCompact V → Window V H A → 0 ≤ M → ∀ᶠ m : ℕ in atTop,
      ∀ (g : G) {z z₀ : Fin 3 → Cl} {s Φ gain : ℝ}, HasBoundedDistortion z B₀ → HasBoundedDistortion z₀ B₀ → 1 ≤ s → 0 ≤ gain →
        (∀ y, HasBoundedDistortion y B → length Y M (point y (fun _ : σ => m) w (seen g A)) ≤ Φ) →
        (∀ y, ‖y - z₀‖ ≤ exp (-s) → length Y M (point y (fun _ : σ => m) w (seen g A)) ≤ Φ - gain) →
          length Y M (point z (fun _ : σ => m) w (seen g A)) ≤ Φ - gain / (C * s) + C := by
  obtain ⟨B, C₁, p₁, line⟩ := exists_line (le_max_right B₀ 1)
  obtain ⟨C₂, p₂, thin⟩ := exists_thin K B p
  refine ⟨B, C₁ + 2 * C₂ + 2, by positivity, fun {α} _ Y A V H M c win M₀ => ?_⟩
  filter_upwards [thin Y c win M₀] with m thin g z z₀ s Φ gain hz hz₀ s₁ g₀ all near
  obtain ⟨D, Q, L, le, root, W, dvd, mW, fits⟩ := line (hz.mono (le_max_left ..)) (hz₀.mono (le_max_left ..)) s₁
  obtain ⟨ρ, E, t, P⟩ := L.exists_points
  have ρ₀ := P.pos
  have b₀ := hz.pos
  have D₀ := L.degree.pos
  have r₀ : 0 < ρ ⊓ B₀⁻¹ := by positivity
  obtain ⟨η, η₀, thin⟩ := thin g Unit _ r₀
  obtain ⟨T, hT⟩ : ∃ T, (ρ ^ (D + 1))⁻¹ ⊔ E * ‖Q.eval 0‖ / ρ ^ D = T := ⟨_, rfl⟩
  have T₀ : 0 < T := by rw [← hT]; positivity
  obtain ⟨n, d, deg, small⟩ := exists_order σ m (η := η / D ⊓ T⁻¹) p (by positivity)
  have wide : ∀ᶠ i in σ.𝒰, 0 < D * n i ∧ (D * n i : ℕ) ≤ η * σ.N i := small.mono fun i ⟨a, b⟩ =>
    ⟨by positivity, by grw [Nat.cast_mul, b, inf_le_left]; apply le_of_eq; field_simp⟩
  have narrow : ∀ᶠ i in σ.𝒰, 0 < n i ∧ n i ≤ η * σ.N i := wide.mono fun i ⟨a, b⟩ =>
    ⟨Nat.pos_of_mul_pos_left a, (Nat.cast_le.2 (Nat.le_mul_of_pos_left _ D₀)).trans b⟩
  suffices D * (length Y M (point z (fun _ : σ => m) w (seen g A)) - C₂) ≤ D * (Φ + C₂ + 2) - gain by
    have a : gain / ((C₁ + 2 * C₂ + 2) * s) ≤ gain / D := by gcongr; grw [le]; gcongr; linarith only [p₂]
    rw [← mul_div_cancel₀ gain (b := (D : ℝ)) (by positivity), ← mul_sub, mul_le_mul_iff_right₀ (by positivity)] at this
    linarith only [a, this, p₁]
  refine le_of_blocks (d := d) fun q => ?_
  have mem {ι} [Finite ι] (x : ι → Cl) := eventually_all.2 fun i => Coef.eventually_mem (x i)
  obtain ⟨𝕜, mW, mQ, mz, mv, mt⟩ := (mW.and <| (eventually_polys Q).and <| (mem z).and <| (mem (z₀ - z)).and <|
    eventually_all.2 fun i : Fin (q + 1 + d) => mem (t i)).exists
  let b a n' := boxAt a n' (fun s => Q.eval a ^ (d * n s)) (onLine z (z₀ - z) Q W m w (d * n ·) (seen g A))
  have key {a} {n' : σ → ℕ} (o : a = 0 ∨ ‖a‖ ^ D = ‖Q.eval a‖) (f : Mean.Flat a ρ Q) (ma : a ∈ 𝕜) (l : ∀ᶠ i in σ.𝒰, 0 < n' i ∧ n' i ≤ η * σ.N i) :
      Over 𝕜 (b a n') ∧ |length Y M (b a n') - length Y M (point (z + a • (z₀ - z)) (fun _ => m) w (seen g A))| ≤ C₂ := by
    obtain ⟨u, F, e⟩ := (fits a o).isFrame (f.mono inf_le_left) r₀ (by grw [norm_dir_le hz hz₀, inf_le_right, mul_inv_le_one])
      dvd deg mz mv mQ mW ma n' (seen g A)
    simp only [b, e]
    exact ⟨F.over r₀ p _ l, thin F l⟩
  obtain ⟨o₀, l₀⟩ := key (.inl rfl) P.flat_zero (zero_mem _) wide
  choose o l using fun (i : Fin (q + 1 + d)) j => key (.inr (P.norm_eq i j)) (P.flat i j) (mt i j) narrow
  have := P.compare Y M (fun _ _ _ _ => (natDegree_onLine L dvd deg ..).trans_eq (by ring)) mQ mt (small.mono fun i ⟨a, k⟩ => ⟨a, ?_⟩) o₀ o
  · rw [Finset.sum_product] at this
    refine le_trans ?_ (this.trans ((Finset.sum_le_card_nsmul _ _ (D * (Φ + C₂ + 2) - gain) fun i _ => ?_).trans (by rw [nsmul_eq_mul]; simp)))
    · rw [mul_left_comm]; gcongr
      rw [zero_smul, add_zero] at l₀
      exact sub_le_of_abs_sub_le_left l₀
    obtain ⟨u, u₁, k⟩ := P.fibre i
    obtain ⟨a, e, close⟩ := root u u₁
    obtain ⟨j, rfl⟩ := k a e
    refine (Finset.sum_le_sum (g := fun k => Φ + C₂ + 2 - if k = j then gain else 0) fun k _ => ?_).trans (by simp [mul_add])
    have := (abs_le.1 (l i k)).2
    split_ifs with e
    · subst e; linarith only [this, near _ close]
    · linarith only [this, all _ (fits _ (.inr (P.norm_eq i k))).distorts]
  · grw [hT, show T ≤ exp T by linarith only [add_one_le_exp T], ← exp_nat_mul, k, inf_le_right]
    apply le_of_eq; field_simp

end SteinbergRankThree.Coordinates.Many
