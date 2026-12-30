import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Matching.MatchedPairs
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Matching.OffsetDigits

noncomputable section
namespace SteinbergRankThree.Separation.Matching
open GaussianFoundations Filter Topology Coords

variable [Datum] {K : Lin} [Tensor K] {𝒞 : Coords K} {good : Val K → CMPoint → Prop}

def Pair.Fits (ω : Pair 𝒞 good) (R ε : ℝ) (a : 𝒞.A) (μ : Addr) (ρ : ℝ) : Prop := ∀ u, ‖u‖ ≤ ρ → ω.gap R a u (reRight μ u) ≤ ε

namespace Laws
variable (H : Laws 𝒞 good) (ch : 𝒞.Charts (Fin 2))
include H

theorem splits_unmatched {F : Ultrafilter (Pair 𝒞 good)} (c : Collides F.1) {u u' : Pair 𝒞 good → RealAddress} {S : Set RealAddress} (s : IsCompact S)
    (n : ∀ x ∈ S, ¬ Matched F u fun ω => u' ω + x) : ∃ C, ∀ ρ, ∀ᶠ ω in F.1, ∀ z, Splits ch ω.P ![ω.y, ω.y'] C fun p q =>
      ∃ x ∈ S, ∃ a b, ‖a‖ ≤ ρ ∧ ‖b‖ ≤ ρ ∧ p 0 = re (z + u ω + a) ∧ q 0 = re (z + b) ∧ p 1 = q 1 + re (u' ω + a - b + x) := by
  refine s.induction_on (p := fun S => ∃ C, ∀ ρ, ∀ᶠ ω in F.1, ∀ z, Splits ch ω.P ![ω.y, ω.y'] C fun p q =>
    ∃ x ∈ S, ∃ a b, ‖a‖ ≤ ρ ∧ ‖b‖ ≤ ρ ∧ p 0 = re (z + u ω + a) ∧ q 0 = re (z + b) ∧ p 1 = q 1 + re (u' ω + a - b + x)) ?_ ?_ ?_ fun x m => ?_
  · exact ⟨0, fun _ => .of_forall fun _ _ => Eventually.of_forall fun _ => .of_sep (ch.zero ..) (by simp)⟩
  · exact fun _ _ l ⟨C, h⟩ => ⟨C, fun ρ => (h ρ).mono fun _ h z => (h z).mono le_rfl fun _ _ ⟨x, a, b⟩ => ⟨x, l a, b⟩⟩
  · exact fun _ _ ⟨C, h⟩ ⟨D, k⟩ => ⟨C + D, fun ρ => ((h ρ).and (k ρ)).mono fun _ h z =>
      ((h.1 z).or (h.2 z)).mono le_rfl fun _ _ ⟨x, a, b⟩ => Or.imp (⟨x, ·, b⟩) (⟨x, ·, b⟩) a⟩
  specialize n x m
  simp only [Matched, not_forall, not_eventually, Ultrafilter.frequently_iff_eventually, not_le] at n
  obtain ⟨A, l, ε, p, far⟩ := n
  have q : 0 < ε / 4 := by positivity
  obtain ⟨C, -, η, e, k⟩ := H.splits_meanGap ch l q
  obtain ⟨r, r0, near⟩ := exists_gap_le good A q
  refine ⟨_, nhdsWithin_le_nhds (Metric.closedBall_mem_nhds x r0), C, fun ρ => ?_⟩
  obtain ⟨R, far, ⟨_, k⟩, shift⟩ := (far.and_eventually (k.and (𝒞.eventually_meanGap_shift ρ q))).exists
  filter_upwards [far, c.gap_le A R ρ q] with ω far c z
  refine (k ω.P ω.y ω.y' ω.right 0 1 1 (mimics_one e) (mimics_one e) 0 (-re z) fun p => re (u' ω + x - z - u ω) + p 0 - p 1).mono (by simp) ?_
  rintro p q ⟨w, m, a, b, ha, hb, e₁, e₂, e₃⟩
  have : ω.gap R A b (b + (x - w)) + ε / 4 ≤ 𝒞.meanGap ω.P R A ω.y ω.y' (re (u ω) + re a) (re (u' ω + x) + re a) := by
    linarith [abs_le.1 (shift ω.P A ω.y ω.y' (re (u ω)) (re (u' ω + x)) a ha), c b hb, near ω R b (b + (x - w)) b (by simpa using mem_closedBall_iff_norm'.1 m)]
  simp only [e₁, e₂, e₃, zpow_zero, OneMemClass.coe_one, Units.val_one, mul_one, Pair.gap, map_add, map_sub] at this ⊢
  abel_nf at this ⊢; exact this

include ch

theorem exists_multiple : ∃ ε > 0, ∃ l : ℕ, ∀ᶠ R in atTop, ∀ {F : Ultrafilter (Pair 𝒞 good)} {μ ρ} (v : Pair 𝒞 good → RealAddress), Collides F.1 → Tendsto μ F.1 (𝓝 1) →
    Tendsto ρ F.1 atTop → (∀ᶠ ω in F.1, ω.Fits R ε 𝒞.ruler (μ ω) (ρ ω) ∧ l * ‖v ω‖ ≤ ρ ω / 2) →
      ∃ i ∈ Set.Ioc 0 l, ∃ x, ‖x‖ ≤ 2 ∧ Matched F (fun ω => (i : ℝ) • v ω) fun ω => reRight (μ ω) ((i : ℝ) • v ω) + x := by
  obtain ⟨ε, p, C, η, e, k⟩ := H.splits_offset ch
  obtain ⟨I, small⟩ := (eventually_dilRe_le 5 one_pos).exists
  obtain ⟨l, count⟩ := H.few_blocks ch (C * dilRatio ^ I + 1)
  refine ⟨ε, p, l, k.mono fun R ⟨_, k⟩ F μ ρ v c t t' fit => ?_⟩
  by_contra! n
  choose! B apart using fun i m => H.splits_unmatched ch c (isCompact_closedBall 0 2) fun x a => n i m x (mem_closedBall_zero_iff.1 a)
  obtain ⟨J, cost⟩ := pow_unbounded_of_one_lt (∑ i ∈ .Ioc 0 l, ∑ j ∈ .range l, B i) one_lt_dilRatio
  obtain ⟨r, r0, bound⟩ := exists_norm_le_dilRe J
  replace bound a (h : ‖dilRe J a‖ ≤ 1) : ‖a‖ ≤ r := by grw [bound, h, mul_one]
  obtain ⟨ω, ⟨fit, hv⟩, near, wide, apart⟩ := (fit.and <| (eventually_reRight t (r + r) one_pos).and <| (t'.eventually_ge_atTop (2 * r)).and <|
    (Finset.Ioc 0 l).eventually_all.2 fun i m => apart i (Finset.mem_Ioc.1 m) r).exists
  refine count (J := J) ω.left ω.right (((k ω.P ω.y ω.y' ω.right 0 1 1 (mimics_one e) (mimics_one e) (μ ω) 0 (I + J)).or <|
    .sum _ fun i m => .sum (.range l) fun j _ => apart i m ((j : ℝ) • v ω)).mono (by rw [zpow_add₀ dilRatio_pos.ne', zpow_natCast]; linarith) fun _ _ => id)
    (fun i => (i : ℝ) • v ω) (fun i => reRight (μ ω) ((i : ℝ) • v ω)) fun i il j ji a a' b b' ha ha' hb hb' => ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have le (k : ℤ) (h : 0 ≤ k) x : ‖dilRe k x‖ ≤ ‖x‖ := by simpa using norm_dilRe_anti h x
  specialize near _ (norm_sub_le_of_le (bound a ha) (bound b hb))
  by_cases o : ‖a' - b' - (a - b)‖ ≤ 2
  · refine .inr ⟨i - j, by simp; omega, j, by simp; omega, _, mem_closedBall_zero_iff.2 o, a, b, bound a ha, bound b hb, ?_, rfl, ?_⟩ <;>
      simp only [Nat.cast_sub ji.le, sub_smul, map_add, map_sub] <;> abel
  refine .inl ⟨fun k p x e => ?_, a' - b' - (a - b) - (reRight (μ ω) (a - b) - (a - b)), by simp only [map_add, map_sub, re_reRight]; noncomm_ring, ?_, ?_⟩
  · have f i (h : i < l) a (ha : ‖a‖ ≤ r) := fit (dilRe k ((i : ℝ) • v ω + a)) (by grw [le k p.le, norm_add_le, norm_smul, Real.norm_natCast, h]; linarith)
    simp only [Pair.gap, re_reRight, re_dilRe] at f
    obtain rfl | rfl := e <;> rw [mul_one]
    exacts [f i il a (bound a ha), f j (ji.trans il) b (bound b hb)]
  · rw [dilRe_zero]; exact lt_of_lt_of_le (by linarith) (norm_sub_norm_le ..)
  · rw [← dilRe_dilRe]; apply small
    grw [map_sub, norm_sub_le, le J (by simp) (reRight _ _ - _), near]; simp only [map_sub]
    linarith [norm_sub_le_of_le (norm_sub_le_of_le ha' hb') (norm_sub_le_of_le ha hb)]

theorem exists_matched : ∃ ε > 0, ∃ C, ∀ᶠ R in atTop, ∀ {F : Ultrafilter (Pair 𝒞 good)} {μ ρ}, Collides F.1 → Tendsto μ F.1 (𝓝 1) →
    Tendsto ρ F.1 atTop → (∀ᶠ ω in F.1, ω.Fits R ε 𝒞.ruler (μ ω) (ρ ω)) → ∀ u : Pair 𝒞 good → RealAddress, (∀ᶠ ω in F.1, ‖u ω‖ ≤ 2 * ρ ω) →
      ∃ x, ‖x‖ ≤ C ∧ Matched F u fun ω => reRight (μ ω) (u ω) + x := by
  obtain ⟨ε, p, l, k⟩ := H.exists_multiple ch
  have n : (0 : ℝ) < 4 * l.factorial := by positivity
  refine ⟨ε, p, (4 * l.factorial : ℕ) * 2, k.mono fun R k F μ ρ c t t' fit u b => ?_⟩
  obtain ⟨i, m, x, a, h⟩ := k (fun ω => (4 * l.factorial : ℝ)⁻¹ • u ω) c t t' <| fit.and <| b.mono fun ω b => by
    grw [(Nat.cast_le.2 l.self_le_factorial : (l : ℝ) ≤ _), norm_smul_of_nonneg (by positivity), b]; apply le_of_eq; field_simp; ring
  obtain ⟨j, e⟩ := (Nat.dvd_factorial m.1 m.2).mul_left 4
  have f (v : RealAddress) : (j : ℝ) • (i : ℝ) • (4 * l.factorial : ℝ)⁻¹ • v = v := by
    rw [smul_smul, show (j * i : ℝ) = 4 * l.factorial from mod_cast (e.trans (mul_comm ..)).symm, smul_inv_smul₀ n.ne']
  refine ⟨(j : ℝ) • x, ?_, (h.nsmul H c j).congr (fun _ => f _) fun ω => by rw [Pi.smul_apply, smul_add, ← map_smul, f]⟩
  grw [norm_smul, a, Real.norm_natCast, e, ← Nat.le_mul_of_pos_left j m.1]

end Laws
end SteinbergRankThree.Separation.Matching
