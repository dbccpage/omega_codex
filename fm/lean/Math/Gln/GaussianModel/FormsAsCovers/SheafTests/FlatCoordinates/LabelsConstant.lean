import Gln.GaussianModel.FormsAsCovers.SheafTests.FlatCoordinates.StoppingTimes

noncomputable section
namespace FormsAsCovers.Tests.Flat
open Grand Grand.Limit Set Metric
variable {n : ℕ} {P α ι : Type} [Divisors P] [TopologicalSpace α] [Fintype ι] {x v u : Fin n → ℝ} {b t : ℝ} {Z : Set P}

theorem Clear.eq {c : Chain n} {s} (h : Clear c (ball 0 2⁻¹) b) (m : u ∈ pts c t) (m' : v ∈ pts c s) (l : t < b) (l' : s < b) (d : dist u v < 2⁻¹) : u = v :=
  sub_eq_zero.1 <| (h _ (max_lt l l')).2 _ (sub_mem (pts_mono (le_max_left ..) m) (pts_mono (le_max_right ..) m')) (by simpa [← dist_eq_norm])

theorem EntersWithoutShortVector.clear_near {c : Chain n} (h : EntersWithoutShortVector c v b) : Clear c (ball v 2⁻¹ ∪ ball 0 2⁻¹) (arrive c v) := fun t l =>
  (h.clear t (l.trans h.lt)).imp_right fun e u m => Or.rec (fun d => by_contra fun z =>
    l.not_ge (h.clear.eq m h.mem (l.trans h.lt) h.lt d ▸ (mem_pts_iff z m).1 m)) (e u m)

theorem far_of_near (hx : 1 ≤ ‖x‖) (d : dist v x ≤ 16⁻¹) : 2⁻¹ < ‖v‖ := by linarith [norm_le_insert v x, dist_eq_norm v x]

theorem IsUnits.exists_arrive {c : P → Chain n} (U : IsUnits c) (hx : 1 ≤ ‖x‖) : ∃ Y : P → ℝ, IsConvex (fun p => -Y p) ∧
    (∀ p, (c p).z = 0 → Clear (c p) (closedBall x 8⁻¹) (Y p)) ∧ ∀ p v b, dist v x ≤ 16⁻¹ → EntersWithoutShortVector (c p) v b → Y p = arrive (c p) v := by
  obtain ⟨Y, a, h⟩ := U.exists_stop (isCompact_closedBall x 8⁻¹) (O := ball x 4⁻¹ ∪ ball 0 2⁻¹) (isOpen_ball.union isOpen_ball)
    ((closedBall_subset_ball (by norm_num)).trans subset_union_left) (by simp)
  refine ⟨Y, a, fun p s => (h p s).1, fun p v b d L => le_antisymm (not_lt.1 fun l => ?_)
    ((h p L.sharp).2 _ (L.clear_near.mono (union_subset_union_left _ (ball_subset_ball' (by linarith [dist_comm x v])))))⟩
  have := far_of_near hx d
  norm_num [((h p L.sharp).1 _ l).2 v L.mem (d.trans (by norm_num))] at this

theorem IsUnits.exists_penalty {c : P → Chain n} (U : IsUnits c) (hx : 1 ≤ ‖x‖) {f : α → Fin n → ℝ} (hf : Continuous f) (d : ∀ a, dist (f a) x ≤ 16⁻¹) :
    ∃ Y : P → ℝ, IsConvex (fun p => -Y p) ∧ ∀ K : NNReal, ∃ Φ : α → P → ℝ, Fam univ (fun a p => -Φ a p) ∧ (∀ a p, (c p).z = 0 → Y p ≤ Φ a p) ∧
      ∀ p g b, EntersWithoutShortVector (c p) (f g) b → Y p = arrive (c p) (f g) ∧ Φ g p = Y p ∧ ∀ a, (b - Y p) * min 1 (K * dist (f a) (f g)) ≤ 2 * (Φ a p - Y p) := by
  obtain ⟨Y, cY, clear, eY⟩ := U.exists_arrive hx
  obtain ⟨X, cX, hX⟩ := U.exists_stop isCompact_empty (O := ball 0 2⁻¹) isOpen_ball (empty_subset _) (by simp)
  refine ⟨fun p => min (X p) (Y p), (cX.max cY).congr fun _ => max_neg_neg .., fun K => ?_⟩
  obtain ⟨w, hw, w₁, w₂⟩ : ∃ w : ℝ, 0 < w ∧ w ≤ 16⁻¹ ∧ 2 * K * w ≤ 1 :=
    let ⟨w, a, b⟩ := exists_pos_mul_lt one_pos (2 * K + 16 : ℝ); ⟨w, a, by nlinarith [K.2, K.coe_nonneg], by linarith⟩
  have small (k : ℕ) : w / 2 ^ k ≤ 16⁻¹ := (div_le_self hw.le (one_le_pow₀ one_le_two)).trans w₁
  have far (a k) : w / 2 ^ k < ‖f a‖ := by linarith [far_of_near hx (d a), small k]
  obtain ⟨R, hR⟩ := (isCompact_closedBall x 16⁻¹).exists_bound_of_continuousOn (f := WithLp.toLp 2) (by fun_prop)
  obtain ⟨C, hC⟩ := U.exists_le_T hw (by linarith) R
  obtain ⟨M, hM⟩ := cX.exists_size
  set y := fun (k : ℕ) a p => min (X p) (T (c p) (w / 2 ^ k) (f a))
  have size (k : ℕ) a : SizeLE (fun p => 1 / 2 / 2 ^ k * -y k a p) (1 / 2 / 2 ^ k * (M + |C| * (k + 1))) := .const_mul (fun p => by
    have pos := majorant_pos p
    have u := hC k (f a) p (by linarith [far_of_near hx (d a)]) (hR _ (d a))
    grw [le_abs_self C] at u
    have : 0 ≤ |C| * (k + 1) * majorant p := by positivity
    rw [norm_neg]
    exact abs_le.2 ⟨le_min (by linarith [hM.le p]) (by linarith [mul_nonneg hM.nonneg pos.le]), min_le_of_left_le (by linarith [hM.neg_le p])⟩) (by positivity)
  have sum : Summable fun k : ℕ => 1 / 2 / 2 ^ k * (M + |C| * (k + 1)) :=
    ((summable_geometric_two' (M + |C|)).add ((summable_pow_mul_geometric_of_norm_lt_one 1 (r := (2⁻¹ : ℝ)) (by norm_num)).mul_left (|C| / 2))).congr
      fun k => by rw [inv_pow]; ring
  have has a p : HasSum (fun k : ℕ => 1 / 2 / 2 ^ k * (y k a p - min (X p) (Y p))) (-(∑' k : ℕ, 1 / 2 / 2 ^ k * -y k a p) - min (X p) (Y p)) :=
    ((SizeLE.summable (size · a) sum p).hasSum.neg.sub (hasSum_geometric_two' _)).congr_fun fun _ => by ring
  have pos a p (s : (c p).z = 0) (k : ℕ) : 0 ≤ 1 / 2 / 2 ^ k * (y k a p - min (X p) (Y p)) := mul_nonneg (by positivity) <| sub_nonneg.2 <| min_le_min_left _ <|
    le_T s (by positivity) (far a k) ((clear p s).mono (closedBall_subset_closedBall' (by linarith [small k, d a])))
  refine ⟨fun a p => -∑' k : ℕ, 1 / 2 / 2 ^ k * -y k a p, ?_, fun a p s => sub_nonneg.1 ((has a p).nonneg (pos a p s)), fun p g b L => ?_⟩
  · simp only [neg_neg]
    exact .tsum (fun k => .mul (((Fam.const (.of cX)).max ((U.fam_T (w / 2 ^ k) _).2.comp hf)).congr fun _ _ _ => neg_inf ..) continuous_const
      fun _ => by positivity) size sum
  have bX := (hX p L.sharp).2 b L.clear
  have e : min (X p) (Y p) = arrive (c p) (f g) := by rw [eY p _ b (d g) L, min_eq_right (L.lt.le.trans bX)]
  have nn a := (has a p).nonneg (pos a p L.sharp)
  refine ⟨e, sub_eq_zero.1 (le_antisymm ((has g p).nonpos fun k => mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_) (nn g)), fun a => ?_⟩
  · rw [e, sub_nonpos]
    exact min_le_of_right_le (T_le L.sharp (by positivity) (far g k) (L.clear.mono (closedBall_subset_ball (by linarith [small k])) L.lt.le) L.mem)
  obtain z | z := (by positivity : (0 : ℝ) ≤ min 1 (K * dist (f a) (f g))).eq_or_lt
  · rw [← z]; linarith [nn a]
  obtain ⟨k, k₁, k₂⟩ := exists_nat_pow_near_of_lt_one z (min_le_left ..) (y := 2⁻¹) (by norm_num) (by norm_num)
  have miss : w / 2 ^ k < dist (f a) (f g) := by
    rw [div_eq_mul_inv, ← inv_pow]
    nlinarith [pow_succ (2⁻¹ : ℝ) k ▸ (lt_min_iff.1 k₁).2, dist_nonneg (x := f a) (y := f g)]
  have late : b ≤ y k a p := le_min bX <| le_T L.sharp (by positivity) (far a k) fun t l => ⟨(L.clear t l).1, fun v m (q : dist _ _ ≤ _) => by
    obtain rfl := L.clear.eq m L.mem l L.lt (by linarith [dist_triangle v (f a) (f g), dist_triangle_right (f a) (f g) x, d a, d g, small k])
    linarith [dist_comm (f a) (f g)]⟩
  have := sub_pos.2 L.lt
  beta_reduce
  grw [← le_hasSum (has a p) k fun j _ => pos a p L.sharp j, e, k₂, ← late, inv_pow]
  exact le_of_eq (by ring)

variable {c : ι → P → Chain n} {x : ι → Fin n → ℝ}

theorem exists_convexAt [CompactSpace α] (U : ∀ i, IsUnits (c i)) (hx : ∀ i, 1 ≤ ‖x i‖) {f : ι → α → Fin n → ℝ} (hf : ∀ i, Continuous (f i))
    (d : ∀ i a, dist (f i a) (x i) ≤ 16⁻¹) : ∃ Y : ι → P → ℝ, (∀ i, IsConvex fun p => -Y i p) ∧
      (∀ i p g b, EntersWithoutShortVector (c i p) (f i g) b → Y i p = arrive (c i p) (f i g)) ∧
      ∀ (C K : NNReal) Z (F : α → P → ℝ) (H : P → ℝ), Fam Z (fun a p => H p + F a p + 2 * C * ∑ i, Y i p) → (∀ p ∈ Z, ∀ i, (c i p).z = 0) → Nonempty α →
      ∃ v, IsConvex v ∧ ∀ p ∈ Z, ((∀ a, F a p ≤ 0) → v p ≤ H p) ∧ ∀ g (b : ι → ℝ), (∀ i, EntersWithoutShortVector (c i p) (f i g) (b i)) →
        (∀ a, F a p ≤ F g p + C * ∑ i, (b i - arrive (c i p) (f i g)) * min 1 (K * dist (f i a) (f i g))) → v p = H p + F g p := by
  choose Y cY Φ fam le lone using fun i => (U i).exists_penalty (hx i) (hf i) (d i)
  refine ⟨Y, cY, fun i p g b L => (lone i 0 p g b L).1, fun C K Z F H h s _ => ?_⟩
  have : Fam Z fun a p => H p + F a p - C * ∑ i, 2 * (Φ i K a p - Y i p) :=
    (h.add ((Fam.sum .univ fun i _ => (fam i K).mono (subset_univ _)).mul (k := fun _ => 2 * C) continuous_const fun _ => by positivity)).congr
      fun _ _ _ => by rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_neg_distrib]; ring
  obtain ⟨v, cv, e⟩ := this.exists_sup isCompact_univ univ_nonempty
  refine ⟨v, cv, fun p m => ?_⟩
  obtain ⟨⟨a, -, q⟩, e⟩ := e p m
  refine ⟨fun l => ?_, fun g b L l => le_antisymm ?_ (le_trans ?_ (e ⟨g, trivial, rfl⟩))⟩
  · linarith [l a, mul_nonneg C.coe_nonneg (Finset.sum_nonneg (s := .univ) fun i _ => mul_nonneg zero_le_two (sub_nonneg.2 (le i K a p (s p m i))))]
  · have := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := .univ) fun i _ => (lone i K p g _ (L i)).2.2 a) C.coe_nonneg
    simp only [← fun i => (lone i K p g _ (L i)).1] at l
    linarith [l a]
  · simp [fun i => (lone i K p g _ (L i)).2.1]

theorem weight_le {K : NNReal} {w : (ι → Fin n → ℝ) → ℝ} (L : LipschitzWith K w) {g h} (l : |w g| ≤ 1) (l' : |w h| ≤ 1) {u C : ℝ} {e : ι → ℝ}
    (p : ∀ i, 0 ≤ e i) (k : ∀ i, |u| ≤ C * e i) : w h * u ≤ w g * u + (2 * ‖C‖₊ : NNReal) * ∑ i, e i * min 1 (K * dist (h i) (g i)) := by
  cases isEmpty_or_nonempty ι
  · simp [Subsingleton.elim g h]
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => dist (h i) (g i)
  have a : |w h - w g| ≤ 2 * min 1 (K * dist (h i) (g i)) := by
    rw [mul_min_of_nonneg _ _ zero_le_two]
    refine le_min (by linarith [abs_sub (w h) (w g)]) ((L.dist_le_mul_of_le ((dist_pi_le_iff dist_nonneg).2 hi)).trans ?_)
    exact le_mul_of_one_le_left (by positivity) one_le_two
  have := p i
  grw [← sub_le_iff_le_add', ← sub_mul, le_abs_self (_ * u), abs_mul, a, k i, le_abs_self C,
    ← Finset.single_le_sum (f := fun i => e i * min 1 (K * dist (h i) (g i))) (fun i _ => mul_nonneg (p i) (by positivity)) (Finset.mem_univ i)]
  simp; linarith

theorem exists_weighs_aux (U : ∀ i, IsUnits (c i)) (hx : ∀ i, 1 ≤ ‖x i‖) : ∃ Y : ι → P → ℝ, (∀ i, IsConvex fun p => -Y i p) ∧
    (∀ i p g b, dist g x ≤ 16⁻¹ → EntersWithoutShortVector (c i p) (g i) b → Y i p = arrive (c i p) (g i)) ∧
    ∀ (C : ℝ) Z (u H : P → ℝ), (∀ s : ℝ, |s| = 1 → ConvexAt Z fun p => H p + 4 * |C| * ∑ i, Y i p + s * u p) → (∀ p ∈ Z, ∀ i, (c i p).z = 0) →
    ∀ K w, LipschitzWith K w → (∀ y ∈ closedBall x 16⁻¹, |w y| ≤ (1 : ℝ)) → ∃ v, IsConvex v ∧ ∀ p ∈ Z, (u p = 0 → v p ≤ H p) ∧
      ∀ g, dist g x ≤ 16⁻¹ → (∀ i, ∃ b, EntersWithoutShortVector (c i p) (g i) b ∧ |u p| ≤ C * (b - arrive (c i p) (g i))) → v p = H p + w g * u p := by
  obtain ⟨Y, a, b, h⟩ := exists_convexAt (α := closedBall x 16⁻¹) U hx (f := fun i a => a.1 i) (fun i => (continuous_apply i).comp continuous_subtype_val)
    fun i a => (dist_le_pi_dist ..).trans a.2
  refine ⟨Y, a, fun i p g t d => b i p ⟨g, d⟩ t, fun C Z u H k s K w L l => ?_⟩
  have := L.continuous
  obtain ⟨v, cv, e⟩ := h (2 * ‖C‖₊) K Z (fun a p => w a * u p) H
    ((((Fam.const (k 1 abs_one)).mul (k := fun a : closedBall x 16⁻¹ => (1 + w a) / 2) (by fun_prop) fun a => by linarith [abs_le.1 (l a a.2)]).add
      ((Fam.const (k (-1) (by simp))).mul (k := fun a : closedBall x 16⁻¹ => (1 - w a) / 2) (by fun_prop) fun a => by linarith [abs_le.1 (l a a.2)])).congr
      fun _ _ _ => by simp; ring) s ⟨x, by simp⟩
  refine ⟨v, cv, fun p m => ⟨fun z => by simpa [z] using (e p m).1, fun g d q => ?_⟩⟩
  choose t q r using q
  exact (e p m).2 ⟨g, d⟩ t q fun a => weight_le L (l g d) (l a a.2) (fun i => sub_nonneg.2 (q i).lt.le) r

theorem exists_weighs (U : ∀ i, IsUnits (c i)) (hx : ∀ i, 1 ≤ ‖x i‖) {g : P → ι → Fin n → ℝ} {H u : P → ℝ} (D : Dominates H u) {C : ℝ}
    (s : ∀ p ∈ Z, ∀ i, (c i p).z = 0)
    (h : ∀ p ∈ Z, u p ≠ 0 → dist (g p) x ≤ 16⁻¹ ∧ ∀ i, ∃ b, EntersWithoutShortVector (c i p) (g p i) b ∧ |u p| ≤ C * (b - arrive (c i p) (g p i))) :
    ∃ H', IsConvex H' ∧ ∀ K (w : (ι → Fin n → ℝ) → ℝ), LipschitzWith K w → (∀ y, |w y| ≤ 1) → ConvexAt Z fun p => H' p + w (g p) * u p := by
  obtain ⟨Y, a, -, k⟩ := exists_weighs_aux U hx
  have cH := D.convex.add ((IsConvex.sum (s := .univ) fun i _ => a i).const_mul (c := 4 * |C|) (by positivity))
  have cN : IsConvex fun p => H p + |u p| := (D.convex_add.max D.convex_sub).congr fun _ => max_add_add_left ..
  refine ⟨_, cH.add cN, fun K w L l => ?_⟩
  obtain ⟨v, cv, e⟩ := k C Z u (fun p => H p + 4 * |C| * ∑ i, -Y i p + (H p + |u p|))
    (fun s e => .of (((D.shrink e.le).convex_add.add cN).congr fun _ => by simp; ring)) s K w L fun y _ => l y
  refine ⟨_, cv.max (cH.add D.convex), fun p m => ?_⟩
  by_cases z : u p = 0
  · simpa [z] using (e p m).1
  simp only [(e p m).2 _ (h p m z).1 (h p m z).2, left_eq_sup]
  nlinarith [neg_abs_le (w (g p) * u p), abs_mul (w (g p)) (u p), l (g p), abs_nonneg (u p)]

end FormsAsCovers.Tests.Flat
