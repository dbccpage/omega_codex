import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Windows.FiniteDepth.DigitsWithDenominators

noncomputable section
namespace SteinbergRankThree.Separation
open GaussianFoundations Lin.Sub Filter Topology MeasureTheory RankTwoForms RankTwoForms.ValuedField Function

variable [Datum] {K : Lin} [Tensor K] {𝒞 : Coords K} {J : Type} [Finite J] {N : ℕ}

theorem exists_many_cosets {𝓕 : Set (Addr → ℝ)} (h : N ≠ 0) (shift : ∀ f ∈ 𝓕, ∀ w, (fun u => f (w + u)) ∈ 𝓕)
    (per : ∀ f ∈ 𝓕, ∀ w ∈ Addr.multiples N, Periodic f w) {f u} (m : f ∈ 𝓕) (ne : f u ≠ f 0) (n) :
    ∃ p : Fin n → Addr, ∀ i j, i ≠ j → ∃ f ∈ 𝓕, f (p j) < f (p i) := by
  let H : AddSubgroup Addr :=
    { carrier := {w | ∀ f ∈ 𝓕, Periodic f w}
      zero_mem' f _ := periodic_with_period_zero f
      add_mem' a b f m := (a f m).add_period (b f m)
      neg_mem' a f m := (a f m).neg }
  have : Infinite (Addr ⧸ H) := AddSubgroup.index_eq_zero_iff_infinite.1 <| by_contra fun i => by
    obtain ⟨v, rfl⟩ := exists_nsmul_eq i u
    exact ne (H.nsmul_index_mem v f m).eq
  obtain ⟨p, k⟩ : ∃ p : ℕ → Addr, Injective fun i => (p i : Addr ⧸ H) :=
    ⟨fun i => (Infinite.natEmbedding (Addr ⧸ H) i).out, by simpa using (Infinite.natEmbedding _).injective⟩
  refine ⟨(p ·), fun i j d => ?_⟩
  contrapose! d
  refine Fin.ext (k (QuotientAddGroup.eq.2 fun f m x => ?_))
  have up (x) : f x ≤ f (x + (-p i + p j)) := by simpa [add_assoc] using d _ (shift f m (x + -p i))
  have mono : Monotone fun k : ℕ => f (x + k • (-p i + p j)) := monotone_nat_of_le_succ fun k => by rw [succ_nsmul, ← add_assoc]; exact up _
  obtain ⟨k, k0, l⟩ := exists_nsmul_mem_multiples h (-p i + p j)
  exact (up x).antisymm' (by simpa only [one_smul, per f m _ l x] using mono (Nat.one_le_iff_ne_zero.2 k0))

theorem exists_card_lt_dilRatio (j : ℤ) (a b : ℝ) : ∃ J : ℕ, (Finset.Icc j J).card * a < dilRatio ^ J ∧ b ≤ dilRatio ^ J := by
  have t := ((tendsto_pow_const_div_const_pow_of_one_lt 1 one_lt_dilRatio).const_mul (2 * |a|)).eventually_lt_const (u := 1) (by simp)
  obtain ⟨J, h, k, l⟩ := (t.and (((tendsto_pow_atTop_atTop_of_one_lt one_lt_dilRatio).eventually_ge_atTop b).and (eventually_gt_atTop j.natAbs))).exists
  have c : ((Finset.Icc j J).card : ℝ) ≤ 2 * J := mod_cast by rw [Int.card_Icc]; omega
  rw [← mul_div_assoc, div_lt_one (pow_pos dilRatio_pos _)] at h
  exact ⟨J, by grw [le_abs_self a, c]; linarith, k⟩

namespace Coords
variable {ch : 𝒞.Charts Unit} {good : Val K → CMPoint → Prop} (al : 𝒞.IsAlgebraic) (W : RealWindows ch good) (De : Denominators ch) {P : Val K} {y : CMPoint}

def Denominators.SeparatesProportionally (P : Val K) (y : CMPoint) (N : ℕ) (p p' : Addr) : Prop := ∃ κ ≥ 0, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ b in atTop,
  De.Deep P y (levelCell N r) (κ * b) 0 b fun u u' => ∃ v v', u = p + re v ∧ u' = p' + re v'

include al W De

theorem separatesProportionally_of_lt (g : good P y) {l : J → 𝒞.Letter Unit} (lv : OfLevel l N) {Y p p' x x'} (t : Tendsto (deepMean P y l Y 0 · p) atTop (𝓝 x))
    (t' : Tendsto (deepMean P y l Y 0 · p') atTop (𝓝 x')) (lt : x' < x) : De.SeparatesProportionally P y N p p' := by
  obtain ⟨ε, e, rfl⟩ : ∃ ε > 0, x = x' + 7 * ε := ⟨(x - x') / 7, by linarith, by ring⟩
  obtain ⟨R₀, flat⟩ := exists_deepMean al W De l e
  obtain ⟨η, q, C, c, V, o, h⟩ := De.test (fun j => (l j).coord) (fun j => (l j).scale) e
  obtain ⟨ρ, big, ev, hi, lo⟩ := ((eventually_ge_atTop R₀).and <| (al.eventually_even_outer (fun j => (l j).coord) (fun j => (l j).isogeny) q).and <|
    (t.eventually_const_lt (sub_lt_self _ e)).and (t'.eventually_lt_const (lt_add_of_pos_right _ e))).exists
  have z : Tendsto (deepMean P y l Y · ρ p') (𝓝[>] 0) (𝓝 (deepMean P y l Y 0 ρ p')) := tendsto_mean_boundedElementaryDivisorRank ρ fun _ => tendsto_boundedElementaryDivisorRank_zero ..
  obtain ⟨d, lo, d0 : 0 < d⟩ := ((z.eventually_lt_const lo).and self_mem_nhdsWithin).exists
  obtain ⟨κ, k⟩ := exists_degreeExpScaleBoundCost l
  refine ⟨C * C * κ / d, by have := k.1; positivity, (lv.suits (y := y) k (ev l _ fun _ => ⟨rfl, rfl⟩) o).mono fun r s => ?_⟩
  filter_upwards [(tendsto_id.const_mul_atTop (div_pos c d0)).eventually_ge_atTop 1] with b b1
  have := h P y _ κ l 0 ρ s (fun _ => rfl) (C / d * b) b1 0 le_rfl d d0.le (fun _ _ => Y) fun _ => continuous_const
  rw [mul_zero, show C / d * b * d / C = b by field_simp] at this
  refine De.mono (De.cost this (le_of_eq (by ring))) le_rfl ?_
  rintro _ _ ⟨v, v', rfl, rfl⟩
  have f (w) {b} (b0 : 0 ≤ b) (v) : |deepMean P y l Y b ρ (w + re v) - deepMean P y l Y b ρ w| ≤ ε + ε := by
    obtain ⟨m, h⟩ := flat P y g (fun j => (l j).shift) Y w b b0
    simpa [Real.dist_eq] using (dist_triangle_right _ _ m).trans (add_le_add (h ρ big v) (h ρ big 0))
  simp only [mean_zero]
  change deepMean P y l Y d ρ _ + ε ≤ deepMean P y l Y 0 ρ _
  linarith [(abs_le.1 (f p le_rfl v)).1, (abs_le.1 (f p' d0.le v')).2]

theorem exists_not_pairwise_separatesProportionally (g : good P y) (N0 : N ≠ 0) : ∃ n, ∀ p : Fin n → Addr, ¬∀ i j, i ≠ j → De.SeparatesProportionally P y N (p i) (p j) := by
  obtain ⟨C, c, r, r0, r1, dig⟩ := deep_digits al W De g
  obtain ⟨B, b0, bez⟩ := De.bezout
  obtain ⟨π, π0, pack⟩ := exists_packing
  have vol := mul_pos π0 (volume_levelCell_pos N0 r0)
  obtain ⟨n, big⟩ := exists_nat_gt (B * (C + 2) ^ 3 / (π * volume.real (levelCell N r)))
  refine ⟨n, fun p h => big.not_ge ((le_div_iff₀ vol).2 ?_)⟩
  obtain ⟨a, dig⟩ := dig n p
  choose κ κ0 h using fun i : {i : Fin n × Fin n // i.1 ≠ i.2} => h _ _ i.2
  obtain ⟨s, h, s0⟩ := ((eventually_all.2 h).and self_mem_nhdsWithin).exists
  obtain ⟨b, h⟩ := eventually_atTop.1 (eventually_all.2 h)
  obtain ⟨j, sub, j0⟩ := ((eventually_dilSet_subset r s0).and (eventually_le_atBot 0)).exists
  obtain ⟨k, k0, kl⟩ := ((eventually_gt_atTop (0 : ℝ)).and (eventually_ge_atTop (∑ i, κ i))).exists
  obtain ⟨J, lt, le⟩ := exists_card_lt_dilRatio j (a * k) (b * k)
  obtain ⟨m, u, -, far, many⟩ := pack j J
  have one : 1 ≤ dilRatio ^ J := one_le_pow₀ one_lt_dilRatio.le
  have dig := dig N j J
  rw [zpow_natCast] at dig many
  generalize dilRatio ^ J = X at *
  have all := De.cost (κ' := (C + 1) * X) (De.add (dig (X / k) (by positivity))
    (De.sum .univ fun i _ => De.mono (h _ ((le_div_iff₀ k0).2 le) i) (sub N) fun _ _ => id))
    (by grw [← Finset.sum_mul, kl, mul_div_cancel₀ _ k0.ne', add_one_mul])
  have := bez all (by simpa only [Finset.sum_const_zero, add_zero, lt_div_iff₀ k0, mul_assoc] using lt)
    ((dilSet_levelCell_mono j0).trans (by simpa using levelCell_subset_unitCell r1)) (isOpen_dilSet _ (isOpen_levelCell N0)) (n * m)
    (fun i => p (finProdFinEquiv.symm i).1 + re (u (finProdFinEquiv.symm i).2)) <| finProdFinEquiv.surjective.forall₂.2 fun ⟨i, x⟩ ⟨i', x'⟩ ne => by
      simp only [Equiv.symm_apply_apply]
      obtain rfl | d := eq_or_ne i i'
      · exact .inl ⟨i, _, _, rfl, rfl, far _ _ fun e => ne (by rw [e])⟩
      · exact .inr ⟨⟨(i, i'), d⟩, Finset.mem_univ _, _, _, rfl, rfl⟩
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < X ^ 3)
  rw [Nat.cast_mul, mul_assoc] at this
  grw [mul_assoc, many, this, mul_assoc, ← mul_pow]
  gcongr
  linarith

theorem tendsto_deepMean (g : good P y) (l : J → 𝒞.Letter Unit) (Y) : ∃ m, ∀ u, Tendsto (deepMean P y l Y 0 · u) atTop (𝓝 m) := by
  obtain ⟨N, N0, lv⟩ := exists_ofLevel l
  choose f t using exists_tendsto_deepMean al W De g l Y
  have t₀ (w) : Tendsto (deepMean P y l Y 0 · w) atTop (𝓝 (f w)) := by simpa using t w 0
  obtain ⟨n, few⟩ := exists_not_pairwise_separatesProportionally al W De g N0
  refine ⟨f 0, fun u => (?_ : f u = f 0) ▸ t₀ u⟩
  by_contra ne
  obtain ⟨p, h⟩ := exists_many_cosets (𝓕 := .range fun w u => f (w + u)) (f := f) N0 (by rintro _ ⟨w, rfl⟩ w'; exact ⟨w + w', by simp [add_assoc]⟩)
    (by
      rintro _ ⟨w, rfl⟩ v m x
      refine tendsto_nhds_unique (t₀ _) ((t (w + x) (realPart₂ v)).congr fun R => ?_)
      rw [← lv.deepMean P y (addrFinitePart_mem_lattice.2 m), add_assoc, realAddress_add_addrFinitePart, add_assoc]) ⟨0, by simp⟩ ne n
  refine few p fun i j d => ?_
  obtain ⟨_, ⟨w, rfl⟩, lt⟩ := h i j d
  exact separatesProportionally_of_lt al W De g (l := movedLetters l w) (Y := Y) lv (by simpa using t₀ _) (by simpa using t₀ _) lt

theorem RealWindows.windows : 𝒞.Windows good := by
  have uniform {J : Type} [Finite J] (a : J → 𝒞.A) {ε : ℝ} (e : 0 < ε) : ∃ R₀, ∀ P y, good P y → ∀ (v : J → Addr) (Y), ∃ r, ∀ R ≥ R₀, ∀ u,
      |mean R (fun t => exc (pi fun j => P.red (𝒞.val (a j) y 0 (u + t + v j))) Y) - r| ≤ ε := by
    refine (exists_deepMean al W De (fun j => ⟨(), a j, 1, 0, 0⟩) (half_pos e)).imp fun R₀ h P y g v Y => ?_
    obtain ⟨Y, rfl⟩ := red_surjective Y
    refine (tendsto_deepMean al W De g (fun j => ⟨(), a j, 1, 0, v j⟩) Y).imp fun r t R l u => ?_
    obtain ⟨m, h⟩ := h P y g v Y u 0 le_rfl
    have h (R l) := h R l 0
    simp only [map_zero, add_zero] at h
    have := (dist_triangle_right _ _ m).trans (add_le_add (h R l) (le_of_tendsto ((t u).sub_const m).abs (eventually_atTop.2 ⟨_, h⟩)))
    simpa [Real.dist_eq, deepMean, letterSum, Letter.val] using this
  refine ⟨?_, uniform, fun l P y g Y => ?_⟩
  · obtain ⟨δ, p, c⟩ := W.clear
    have e : 0 < δ / 8 := by positivity
    obtain ⟨R₀, h⟩ := uniform (fun _ : Bool => 𝒞.ruler) e
    refine ⟨_, e, ?_⟩
    filter_upwards [c, eventually_ge_atTop R₀, al.eventually_rk 𝒞.ruler e] with R c l ev P y g u v m
    obtain ⟨Y, pair⟩ := exists_boundedElementaryDivisorRank_pair (L := P.L) (κ := Unit)
    have pair (X : Bool → K.Sub Unit) : exc (pi fun j => P.red (X j)) (red Y) = (dist (P.red (X false)) (P.red (X true)) + rk (X false) + rk (X true)) / 2 := by
      have := pair 0 le_rfl (P.emb <| X ·)
      rw [dist_eq_two_mul_excess, P.rk_red, P.rk_red]
      simp at this
      linarith
    obtain ⟨r, h⟩ := h P y g (fun j => if j then re v else 0) (red Y)
    have h (u) : |(𝒞.meanGap P R 𝒞.ruler y y u (u + re v) + mean R (fun t => rk (𝒞.val 𝒞.ruler y 0 (u + t))) +
        mean R fun t => rk (𝒞.val 𝒞.ruler y 0 (u + re v + t))) / 2 - r| ≤ δ / 8 := by
      rw [meanGap, ← mean_add, ← mean_add, ← mean_div]
      simpa [pair, gap, add_right_comm _ _ (re v)] using h R l u
    linarith [c P y g 0 v m, (abs_le.1 (h u)).1, (abs_le.1 (h (re 0))).2, ev y 0 u (re 0), ev y 0 (u + re v) (re 0 + re v)]
  · obtain ⟨Y, rfl⟩ := red_surjective Y
    simpa [deepMean, letterSum] using tendsto_deepMean al W De g l Y

end Coords
end SteinbergRankThree.Separation
