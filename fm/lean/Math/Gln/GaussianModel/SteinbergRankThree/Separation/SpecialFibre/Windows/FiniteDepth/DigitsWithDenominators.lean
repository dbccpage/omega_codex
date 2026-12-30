import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Windows.FiniteDepth.ArbitraryDepth

noncomputable section
namespace SteinbergRankThree.Separation
open GaussianFoundations Lin.Sub Filter Topology RankTwoForms RankTwoForms.ValuedField

variable [Datum] {K : Lin} [Tensor K] {𝒞 : Coords K} {δ : ℝ}

theorem exists_cosets_dil (w : Addr) : ∃ F : Finset Addr, ∀ k : ℤ, ∃ f ∈ F, w * (dil ^ k).1.1 - f ∈ Addr.multiples 1 := by
  classical
  obtain ⟨n, p, h⟩ := exists_nsmul_mem_multiples one_ne_zero w
  obtain ⟨F, -, c⟩ := exists_cosets_lattice p 1
  choose q e using exists_nsmul_eq p
  refine ⟨F.image q, fun k => ?_⟩
  obtain ⟨f, m, l⟩ := c _ (addrFinitePart_mem_lattice.2 ((mul_dil_mem_multiples (k := k)).2 h))
  refine ⟨_, F.mem_image_of_mem q m, (nsmul_mem_multiples_iff p).1 ?_⟩
  have := add_mem (re_mem_multiples (realPart₂ (n • w * (dil ^ k).1.1)) n) l.2
  rwa [← add_sub_assoc, realAddress_add_addrFinitePart, smul_mul_assoc, ← e f, ← smul_sub, ← congrArg Addr.multiples (mul_one n)] at this

namespace Coords

variable (𝒞) in
def deepGap (P : Val K) (y : CMPoint) (a R : ℝ) (u u' : Addr) : ℝ :=
  mean R fun t => boundedElementaryDivisorRank a (P.emb (𝒞.val 𝒞.ruler y 0 (u + t))) (P.emb (𝒞.val 𝒞.ruler y 0 (u' + t)))

variable {ch : 𝒞.Charts Unit} {good : Val K → CMPoint → Prop} (al : 𝒞.IsAlgebraic) (W : RealWindows ch good) (De : Denominators ch) {P : Val K} {y : CMPoint}

theorem Denominators.sum {α : Type*} (s : Finset α) {c b} {κ a : α → ℝ} {r : α → Addr → Addr → Prop} (h : ∀ i ∈ s, De.Deep P y c (κ i) (a i) b (r i)) :
    De.Deep P y c (∑ i ∈ s, κ i) (∑ i ∈ s, a i) b fun u u' => ∃ i ∈ s, r i u u' := by
  classical
  induction s using Finset.induction with
  | empty => simpa using De.zero P y c b
  | insert a s n ih => simpa [Finset.sum_insert n] using De.add (h a (by simp)) (ih fun b m => h b (by simp [m]))

include al

theorem deep_digit (p : 0 < δ) : ∃ C > 0, ∃ r > 0, r ≤ 1 ∧ ∀ᶠ R in atTop, ∀ (P y N v) (k : ℤ), ∀ a ≥ 0, ∀ b ≥ 0,
    De.Deep P y (dilSet k (levelCell N r)) (C * dilRatio ^ k) (C * a) b fun u u' =>
      𝒞.deepGap P y (C * b) R (u' * (dil ^ k).1.1) (u * (dil ^ k).1.1 + v) + δ ≤ 𝒞.deepGap P y a R (u * (dil ^ k).1.1) (u * (dil ^ k).1.1 + v) := by
  obtain ⟨η, e, C, c, V, o, h⟩ := De.test (fun _ : Unit => 𝒞.ruler) 0 p
  obtain ⟨r, r0, r1, s⟩ := exists_levelCell_subset_add o
  refine ⟨C, c, r, r0, r1, (al.eventually_even Unit (fun _ : Unit => 𝒞.ruler) e).mono fun R ev P y N v k a a0 b b0 => ?_⟩
  have := h P y (dilSet k (levelCell N r)) (dilRatio ^ k) (fun _ => ⟨(), 𝒞.ruler, dil ^ k, 0, 0⟩) R 0
    ⟨ev _ _ _ fun _ => rfl, (zpow_pos dilRatio_pos k).le,
      fun _ => ⟨rfl, fun _ m => Set.add_subset_add_left 𝒞.ruler_add (s 1 (levelCell_mono (one_dvd N) le_rfl m))⟩,
      fun _ _ => by simp only [Letter.degree, modulus_dil_zpow]; simp⟩
    (fun _ => rfl) 1 le_rfl a a0 (C * b) (by positivity) (fun u t => pi fun _ => P.emb (𝒞.val 𝒞.ruler y 0 (u * (dil ^ k).1.1 + v + t))) (by fun_prop)
  simpa only [deepGap, letterSum, Letter.val, boundedElementaryDivisorRank_pi, mean_zero, add_zero, mul_one, one_mul, mul_div_cancel_left₀ _ c.ne', dil_zpow_inv_smul,
    Fintype.sum_unique] using this

include W De

theorem deep_clear (g : good P y) : ∃ δ > 0, ∀ᶠ R in atTop, ∀ w, ∀ v ∈ shell, ∀ᶠ a in atTop, ∀ u, δ ≤ 𝒞.deepGap P y a R (w + re u) (w + re u + re v) := by
  obtain ⟨δ, p, c⟩ := W.clear
  have e : 0 < δ / 16 := by positivity
  obtain ⟨R₀, h⟩ := exists_deepMean al W De (fun _ : Bool => ⟨(), 𝒞.ruler, 1, 0, 0⟩) e
  obtain ⟨Y, pair⟩ := exists_boundedElementaryDivisorRank_pair (L := P.L) (κ := Unit)
  refine ⟨_, e, ?_⟩
  filter_upwards [c, eventually_ge_atTop R₀, al.even_sup 𝒞.ruler e, al.eventually_rk 𝒞.ruler e] with R c l s ev w v m
  let A := 𝒞.val 𝒞.ruler y 0
  have cA : Continuous A := 𝒞.continuous_val ..
  have ev (u u') : mean R (fun t => rk (A (u + t))) ≤ mean R (fun t => rk (A (u' + t))) + δ / 16 := ev y 0 u u'
  have far : 5 * (δ / 16) < mean R fun t => exc (A (w + t)) (A (w + re v + t)) := by
    have a : δ ≤ mean R fun t => 2 * rk (A (re 0 + t) ⊔ A (re 0 + re v + t)) - rk (A (re 0 + t)) - rk (A (re 0 + re v + t)) :=
      (c P y g 0 v m).trans <| mean_mono fun _ _ => (𝒞.gap_le_dist ..).trans_eq (by rw [dist_eq_two_mul_excess, exc]; ring)
    have b : mean R (fun t => rk (A (re 0 + t) ⊔ A (re 0 + re v + t))) ≤ mean R (fun t => rk (A (w + t) ⊔ A (w + re v + t))) + δ / 16 :=
      mean_le fun _ _ => by rw [add_right_comm]; exact s ..
    rw [mean_sub, mean_sub, mean_const_mul] at a
    unfold exc
    rw [mean_sub]
    linarith [ev (w + re v) (re 0), ev (w + re v) (re 0 + re v)]
  have t : Tendsto (𝒞.deepGap P y · R w (w + re v)) atTop (𝓝 (mean R fun t => exc (A (w + t)) (A (w + re v + t)))) :=
    tendsto_mean_boundedElementaryDivisorRank R fun t => by simpa using tendsto_boundedElementaryDivisorRank_atTop (P.emb (A (w + t))) (P.emb (A (w + re v + t)))
  filter_upwards [t.eventually_const_lt far, eventually_ge_atTop 0] with a k a0 u
  obtain ⟨n, h⟩ := h P y g (fun j => if j then re v else 0) Y w a a0
  have h (u) : |𝒞.deepGap P y a R (w + re u) (w + re u + re v) + mean R (fun t => rk (A (w + re u + re v + t))) - n| ≤ δ / 16 := by
    rw [deepGap, ← mean_add]
    simpa [deepMean, letterSum, Letter.val, pair a a0, A, add_right_comm _ _ (re v)] using h R l u
  have z := abs_le.1 (h 0)
  rw [map_zero, add_zero] at z
  linarith [(abs_le.1 (h u)).1, z.2, ev (w + re u + re v) (w + re v)]

theorem deep_clear_digits (g : good P y) : ∃ δ > 0, ∀ᶠ R in atTop, ∀ w, ∀ v ∈ shell, ∀ᶠ a in atTop, ∀ u (k : ℤ),
    δ ≤ 𝒞.deepGap P y a R ((w + re u) * (dil ^ k).1.1) ((w + re u) * (dil ^ k).1.1 + re v) := by
  obtain ⟨δ, p, h⟩ := deep_clear al W De g
  refine ⟨δ, p, h.mono fun R h w v m => ?_⟩
  obtain ⟨F, c⟩ := exists_cosets_dil w
  filter_upwards [F.eventually_all.2 fun f _ => h f v m] with a h u k
  obtain ⟨f, i, l⟩ := c k
  have l : (w + re u) * (dil ^ k).1.1 - f ∈ Addr.multiples 1 := by
    rw [add_mul, ← re_dilRe, add_sub_right_comm]; exact add_mem l (re_mem_multiples _ _)
  generalize (w + re u) * (dil ^ k).1.1 = x at l
  refine (h f i (realPart₂ (x - f))).trans_eq (mean_congr fun t _ => ?_)
  congr 2 <;> refine (𝒞.ruler_add _ (addrFinitePart_mem_lattice.2 l) ..).symm.trans (congrArg _ ?_) <;> rw [addrFinitePart_apply] <;> abel

theorem deep_digits (g : good P y) : ∃ C ≥ 0, ∃ r > 0, r ≤ 1 ∧ ∀ (n : ℕ) (p : Fin n → Addr), ∃ a, ∀ N (j J : ℤ), ∀ b ≥ 0,
    De.Deep P y (dilSet j (levelCell N r)) (C * dilRatio ^ J) ((Finset.Icc j J).card * a) b fun u u' =>
      ∃ i v v', u = p i + re v ∧ u' = p i + re v' ∧ ∃ k ∈ Finset.Icc j J, dilRe k (v' - v) ∈ shell := by
  obtain ⟨δ, d, cl⟩ := deep_clear_digits al W De g
  obtain ⟨C, c, r, r0, r1, h⟩ := deep_digit al De (half_pos d)
  obtain ⟨R, cl, h⟩ := (cl.and h).exists
  obtain ⟨ε, e, near⟩ := exists_re_mem (𝒞.continuous 𝒞.ruler (half_pos d))
  obtain ⟨S, s, net⟩ := isCompact_shell.elim_nhds_subcover (Metric.closedBall · ε) fun v _ => Metric.closedBall_mem_nhds v e
  refine ⟨S.card * C * 2, by positivity, r, r0, r1, fun n p => ?_⟩
  obtain ⟨a, a0, cl⟩ := ((eventually_ge_atTop 0).and <| eventually_all.2 fun i => S.eventually_all.2 fun v m => cl (p i) v (s v m)).exists
  refine ⟨S.card * (C * a), fun N j J b b0 => ?_⟩
  have := De.sum (Finset.Icc j J) fun k m => De.sum S fun v _ =>
    De.mono (h P y N (re v) k a a0 b b0) (dilSet_levelCell_mono (Finset.mem_Icc.1 m).1) fun _ _ => id
  simp only [Finset.sum_const, nsmul_eq_mul] at this
  refine De.mono (De.cost this (by grw [← Finset.mul_sum, ← Finset.mul_sum, sum_dilRatio_le]; apply le_of_eq; ring)) le_rfl ?_
  rintro _ _ ⟨i, v, v', rfl, rfl, k, m, sh⟩
  obtain ⟨x, xs, l⟩ := Set.mem_iUnion₂.1 (net sh)
  refine ⟨k, m, x, xs, le_trans (le_sub_iff_add_le.1 (mean_le fun t _ => (boundedDivisorRank_le_excess ..).trans ((excess_le_dist₂ ..).trans ?_))) (cl i x xs v k)⟩
  have q : (p i + re v') * (dil ^ k).1.1 + re t = (p i + re v) * (dil ^ k).1.1 + re x + re t + re (dilRe k (v' - v) - x) := by
    simp only [map_sub, re_dilRe, add_mul]; abel
  rw [q, sub_half]
  exact le_of_eq_of_le (by simp) (near _ (mem_closedBall_iff_norm.1 l) y 0 ((p i + re v) * (dil ^ k).1.1 + re x + re t))

end Coords
end SteinbergRankThree.Separation
