import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Windows.UniformRank

namespace SteinbergRankThree.Separation.Coords
open GaussianFoundations Lin.Sub Filter Topology Finset MeasureTheory

variable [Datum] {K : Lin} [Tensor K] (𝒞 : Coords K)

def Clear (P : Val K) (δ R : ℝ) (y : CMPoint) (u : Addr) : Prop := ∀ v ∈ shell, δ ≤ 𝒞.meanGap P R 𝒞.ruler y y u (u + re v)

def Tells (P : Val K) (δ R : ℝ) (y : CMPoint) (u u' : Addr) : Prop :=
  ∃ v, ‖v‖ ≤ 1 ∧ 𝒞.meanGap P R 𝒞.ruler y y u' (u + re v) + δ ≤ 𝒞.meanGap P R 𝒞.ruler y y u (u + re v)

variable {𝒞} {ι : Type} [Fintype ι] (al : 𝒞.IsAlgebraic) (ch : 𝒞.Charts ι) {δ r : ℝ} {N : ℕ}

theorem Clear.tells {P R y u u' v} (h : 𝒞.Clear P δ R y u) (m : v ∈ shell) (e : u' = u + re v) : 𝒞.Tells P δ R y u u' :=
  ⟨v, m.1, by simpa [e] using h v m⟩

namespace Charts

theorem count (n0 : N ≠ 0) (r0 : 0 < r) (r1 : r ≤ 1) (C : ℝ) : ∃ l : ℕ, ∀ {P y rel} {j J : ℤ} (p : Fin l → ι → Addr), j ≤ 0 → 0 ≤ J →
    ch.Apart P y (dilSet j (levelCell N r)) (C * dilRatio ^ J) rel →
    ¬ ∀ a b, b ≤ a → ∀ v v' : ι → RealAddress, (∀ o, ‖dilRe J (v o)‖ ≤ 1) → (∀ o, ‖dilRe J (v' o)‖ ≤ 1) →
      (b < a ∧ v = v' ∨ ∃ o, ∃ i ∈ Icc j J, dilRe i (v' o - v o) ∈ shell) → rel (fun o => p a o + re (v o)) fun o => p b o + re (v' o) := by
  classical
  obtain ⟨B, b0, hB⟩ := ch.bezout_apart
  obtain ⟨k, k0, hk⟩ := exists_packing
  have v0 := volume_levelCell_pos n0 r0
  obtain ⟨l, hl⟩ := exists_nat_gt (B * (1 + |C|) ^ (3 * Fintype.card ι) / (k * volume.real (levelCell N r)) ^ Fintype.card ι)
  refine ⟨l, fun {P y rel j J} p j0 J0 A h => hl.not_ge ?_⟩
  obtain ⟨n, u, b, s, c⟩ := hk j J
  have q : 1 ≤ dilRatio ^ J := one_le_zpow₀ one_lt_dilRatio.le J0
  have := hB (A.mono le_rfl (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) fun _ _ => id)
    ((dilSet_levelCell_mono j0).trans (by simpa using levelCell_subset_unitCell r1)) (isOpen_dilSet _ (isOpen_levelCell n0))
    (fun (x : Fin l × (ι → Fin n)) o => p x.1 o + re (u (x.2 o))) (·.1) fun x x' ne le => h _ _ le _ _ (fun _ => b _) (fun _ => b _) <| by
      by_cases e : x'.2 = x.2
      · exact .inl ⟨lt_of_le_of_ne le fun e' => ne (Prod.ext e' e).symm, by rw [e]⟩
      · exact .inr ((Function.ne_iff.1 e).imp fun o => s _ _)
  rw [le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ (show 0 < (dilRatio ^ J) ^ (3 * Fintype.card ι) by positivity)
  calc _ = l * (k * volume.real (levelCell N r) * (dilRatio ^ J) ^ 3) ^ Fintype.card ι := by ring
    _ ≤ l * (n * volume.real (dilSet j (levelCell N r))) ^ Fintype.card ι := by gcongr _ * ?_ ^ _; exact c _
    _ ≤ B * (1 + |C| * dilRatio ^ J) ^ (3 * Fintype.card ι) := by simpa [mul_pow, mul_assoc] using this
    _ ≤ _ := by rw [mul_assoc, ← mul_pow]; gcongr; linarith

include al

theorem apart_meanGap (e : 0 < δ) : ∃ C > 0, ∃ r > 0, r ≤ 1 ∧ ∀ᶠ R in atTop, ∀ P y (o : ι) (w : Addr) (i : ℤ) (z : (ι → Addr) → Addr),
    ch.Apart P y (dilSet i (levelCell 1 r)) (C * dilRatio ^ i) fun u u' =>
      𝒞.meanGap P R 𝒞.ruler (y o) (y o) (u' o * (dil ^ i).1.1 + w) (z u) + δ ≤ 𝒞.meanGap P R 𝒞.ruler (y o) (y o) (u o * (dil ^ i).1.1 + w) (z u) := by
  obtain ⟨η, η0, C, c0, V, hV, h⟩ := ch.test (fun _ : Unit => 𝒞.ruler) (show 0 < δ / 4 by positivity)
  obtain ⟨r, r0, r1, hr⟩ := exists_levelCell_subset_add hV
  refine ⟨C, c0, r, r0, r1, ?_⟩
  filter_upwards [al.eventually_even ι (fun _ : Unit => 𝒞.ruler) η0, al.eventually_rk 𝒞.ruler (half_pos e)] with R ev rks P y o w i z
  refine .of_sep (h P y _ _ ⟨fun _ => ⟨o, 𝒞.ruler, dil ^ i, 0, w⟩, R, 0⟩ (ev _ _ _ fun _ => rfl) (zpow_pos dilRatio_pos i).le
    (fun _ => ⟨rfl, fun v m => Set.add_subset_add_left 𝒞.ruler_add (hr 1 m)⟩) fun _ _ => by simp only [Letter.degree, modulus_dil_zpow]; simp)
    fun u => ⟨fun v => Lin.Sub.pi fun _ => P.red (𝒞.val 𝒞.ruler (y o) 0 (z u + v)), by fun_prop, fun u' m => ?_⟩
  have k x : 𝒞.meanGap P R 𝒞.ruler (y o) (y o) x (z u) = 2 * mean R (fun v => exc (P.red (𝒞.val 𝒞.ruler (y o) 0 (x + v))) (P.red (𝒞.val 𝒞.ruler (y o) 0 (z u + v)))) +
      mean R (fun v => rk (𝒞.val 𝒞.ruler (y o) 0 (z u + v))) - mean R fun v => rk (𝒞.val 𝒞.ruler (y o) 0 (x + v)) := by
    simp only [meanGap, gap, dist_eq_two_mul_excess, P.rk_red]
    rw [mean_sub, mean_add, mean_const_mul]
  simp only [Set.mem_ofPred, k] at m
  simp only [Gauge.result, mean_zero, Letter.val, add_zero, dil_zpow_inv_smul, excess_pi₂, Fintype.sum_unique]
  linarith [rks (y o) 0 (u' o * (dil ^ i).1.1 + w) (u o * (dil ^ i).1.1 + w)]

theorem digit (e : 0 < δ) : ∃ C ≥ 0, ∃ r > 0, r ≤ 1 ∧ ∀ᶠ R in atTop, ∀ P y (o : ι) (w : Addr) (i : ℤ),
    ch.Apart P y (dilSet i (levelCell 1 r)) (C * dilRatio ^ i) fun u u' => 𝒞.Tells P δ R (y o) (u o * (dil ^ i).1.1 + w) (u' o * (dil ^ i).1.1 + w) := by
  obtain ⟨C, c0, r, r0, r1, h⟩ := ch.apart_meanGap al (half_pos e)
  obtain ⟨S, -, hS⟩ := (isCompact_closedBall (0 : RealAddress) 1).elim_nhds_subcover _ fun s _ =>
    ((show Continuous fun v => re (v - s) by fun_prop).tendsto' s 0 (by simp)).eventually (𝒞.eventually_meanGap 𝒞.ruler (show 0 < δ / 4 by positivity))
  refine ⟨#S * C, by positivity, r, r0, r1, h.mono fun R h P y o w i => ?_⟩
  refine (Apart.sum S fun s _ => h P y o w i fun u => u o * (dil ^ i).1.1 + w + re s).mono le_rfl (by simp [mul_assoc]) fun u u' ⟨v, b, t⟩ => ?_
  obtain ⟨s, m, k⟩ := Set.mem_iUnion₂.1 (hS (mem_closedBall_zero_iff.2 b))
  refine ⟨s, m, ?_⟩
  generalize u o * (dil ^ i).1.1 + w = x, u' o * (dil ^ i).1.1 + w = x' at t ⊢
  have := k P R (y o) (x + re s)
  rw [map_sub, add_add_sub_cancel] at this
  linarith [𝒞.meanGap_triangle P R 𝒞.ruler (y o) (y o) (y o) x' (x + re v) (x + re s),
    𝒞.meanGap_triangle P R 𝒞.ruler (y o) (y o) (y o) x (x + re s) (x + re v), 𝒞.meanGap_comm P R 𝒞.ruler (y o) (y o) (x + re s) (x + re v)]

theorem digits (e : 0 < δ) : ∃ C ≥ 0, ∃ r > 0, r ≤ 1 ∧ ∀ᶠ R in atTop, ∀ P y N (w : ι → Addr) (j J : ℤ),
    ch.Apart P y (dilSet j (levelCell N r)) (C * dilRatio ^ J) fun u u' =>
      ∃ o, ∃ i ∈ Icc j J, 𝒞.Tells P δ R (y o) ((u o - w o) * (dil ^ i).1.1) ((u' o - w o) * (dil ^ i).1.1) := by
  obtain ⟨C, c0, r, r0, r1, h⟩ := ch.digit al e
  refine ⟨Fintype.card ι * C * 2, by positivity, r, r0, r1, h.mono fun R h P y N w j J => ?_⟩
  refine (Apart.sum univ fun o _ => Apart.sum (Icc j J) fun i m => (h P y o (-(w o * (dil ^ i).1.1)) i).mono
    (dilSet_levelCell_mono (mem_Icc.1 m).1) le_rfl fun _ _ => id).mono (fun _ m => levelCell_mono (one_dvd N) le_rfl m) ?_
    fun u u' ⟨o, i, m, t⟩ => ⟨o, mem_univ _, i, m, by simpa only [← sub_eq_add_neg, sub_mul] using t⟩
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, mul_assoc]
  grw [sum_dilRatio_le]

theorem digits_separate_clear_blocks (e : 0 < δ) : ∀ᶠ R in atTop, ∀ N ≠ 0, ∀ C : ℝ, ∃ l : ℕ, ∀ {P y rel r} {J : ℤ} (p : Fin l → ι → Addr), 0 < r → 0 ≤ J →
    (∀ a o v (i : ℤ), 𝒞.Clear P δ R (y o) ((p a o + re v) * (dil ^ i).1.1)) → ch.Apart P y (levelCell N r) (C * dilRatio ^ J) rel →
    ¬ ∀ a b, b < a → ∀ v v' : ι → RealAddress, (∀ o, ‖dilRe J (v o)‖ ≤ 1) → (∀ o, ‖dilRe J (v' o)‖ ≤ 1) → rel (fun o => p a o + re (v o)) fun o => p b o + re (v' o) := by
  obtain ⟨B, -, s, s0, s1, h⟩ := ch.digits al e
  refine h.mono fun R h N n0 C => (ch.count n0 s0 s1 (C + B)).imp fun l k P y rel r J p r0 J0 c A t => ?_
  obtain ⟨j, hj, j0⟩ := ((eventually_dilSet_subset s r0).and (eventually_le_atBot 0)).exists
  refine k p j0 J0 (add_mul C B _ ▸ (A.mono (hj N) le_rfl fun _ _ => id).or (h P y N 0 j J)) fun a b le v v' m m' d => ?_
  obtain lt | rfl := le.lt_or_eq
  · exact .inl (t a b lt v v' m m')
  obtain ⟨o, i, mi, sh⟩ := d.resolve_left (by simp)
  refine .inr ⟨o, i, mi, ?_⟩
  simp only [Pi.zero_apply, sub_zero]
  exact (c b o (v o) i).tells sh (by rw [re_dilRe, map_sub]; noncomm_ring)

theorem few_blocks {good} (W : 𝒞.Windows good) (n0 : N ≠ 0) (C : ℝ) : ∃ l : ℕ, ∀ {P y rel r} {J : ℤ} (p : Fin l → ι → Addr), 0 < r → 0 ≤ J →
    (∀ o, good P (y o)) → ch.Apart P y (levelCell N r) (C * dilRatio ^ J) rel →
    ¬ ∀ a b, b < a → ∀ v v' : ι → RealAddress, (∀ o, ‖dilRe J (v o)‖ ≤ 1) → (∀ o, ‖dilRe J (v' o)‖ ≤ 1) → rel (fun o => p a o + re (v o)) fun o => p b o + re (v' o) := by
  obtain ⟨δ, e, c⟩ := W.clear
  obtain ⟨R, c, h⟩ := (c.and (ch.digits_separate_clear_blocks al e)).exists
  exact (h N n0 C).imp fun l k P y rel r J p r0 J0 g => k p r0 J0 fun _ o _ _ => c P _ (g o) _

end Charts
end SteinbergRankThree.Separation.Coords
