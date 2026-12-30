import Gln.GaussianModel.RankTwo.Points.Line.Jets
import Gln.GaussianModel.MaassForms.Variety.Degree.TiltedHeight

noncomputable section
namespace RankTwoForms.Points.Line
open GaussianFoundations Maass Lattices Planes Filter Topology Real Finset
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {Q : Width τ} [Q.Linear] (F : Frame W Q) (κ : Type) [Finite κ] {α : Type}
  {A : Qbar → L.Sub Unit} {N : L.Sub Unit} {S : Finset α} {c : α → Qbar} {ε : α → ℝ} {e δ r M v x Λ d w s n h b : ℝ}

theorem rankOn_le_moved (σ : 0 < Q.scale) (oN : On F.sitesᶜ N) (oA : ∀ z, On F.sitesᶜ (A z)) (J : Jets S c ε e)
    (reg : ∀ j ∈ S, Regular W A (e * Q.scale) δ (c j) ∧ exc N (A (c j)) ≤ r) (hδ : 0 ≤ δ) (hv : 0 ≤ v) (hx : 0 < x) {γ : ℝ} (g : 0 < γ) :
    ∀ᶠ ζ : ℕ in atTop, ∀ X, On F.sitesᶜ X → Bdl X → letI m := ∑ j ∈ S, ε j; letI ℓ := Q.scale * log ζ
      rankOn F.toActs κ v N A S c ε + h0 X ⊤ (-(max (m - (v + x + e)) 0 * ℓ)) / ℓ ≤
        min m (v + x + 2 * e) * r + ht X / ℓ + (m ^ 2 / x + m) * (δ + dist X (A ζ)) + γ := by
  classical
  have he := J.pos
  induction S using Finset.induction_on_min_value ε generalizing γ with
  | empty =>
    refine .of_forall fun ζ X _ b => ?_
    rw [sum_empty, max_eq_right (by linarith), min_eq_left (by positivity)]; simp [h0_top b, g.le]
  | insert a S n least ih =>
    obtain ⟨inj, -, lo, hi⟩ := J
    rw [forall_mem_insert] at reg lo hi
    have inj := inj.mono (coe_subset.2 (subset_insert a S))
    have g' : 0 < γ / 3 := by positivity
    have ih := (ih ⟨inj, he, lo.2, hi.2⟩ reg.2 g').and ((tendsto_log.const_mul_atTop σ).eventually_gt_atTop 0)
    have mass := sum_nonneg lo.2
    have lo := lo.1
    simp only [sum_insert n, rankOn_insert]
    set K := F.polys κ v ⊓ N.pow κ ⊓ conditions F.toActs κ A S c ε
    by_cases! low : ε a ≤ 0 ∨ ∑ j ∈ S, ε j ≤ v + x + e
    · filter_upwards [ih] with ζ ⟨ih, l⟩ X o b
      have ih := ih X o b
      generalize ∑ j ∈ S, ε j = m at *
      have p : (m ^ 2 / x + m) * (δ + dist X (A ζ)) ≤ ((ε a + m) ^ 2 / x + (ε a + m)) * (δ + dist X (A ζ)) := by gcongr <;> linarith
      grw [excess_condition_le_of_le_pow F oN (oA _) lo (inf_le_left.trans inf_le_right), reg.1.2, show min (ε a + m) (v + x + 2 * e) = ε a + min m (v + x + 2 * e) by
        have := hi.1; clear * - this lo low; grind, h0_mono (isSubbundlePair_top b) (show _ ≤ -(max (m - (v + x + e)) 0 * (Q.scale * log ζ)) by gcongr; linarith)]
      linarith
    filter_upwards [ih, posDiv_meet W (c a) (mul_pos two_pos (mul_pos he σ)), reg.1.1, eventually_exc_condition_le F σ K (c a) (oA (c a)) lo (mul_pos two_pos (mul_pos he σ)) g',
      excess_generic_le F (K := K) σ oA inj low.1 hv (fun j m => ⟨least j m, (reg.2 j m).1.mono (mul_pos (low.1.trans_le (least j m)) σ) (by grw [hi.2 j m]) le_rfl⟩)
        (inf_le_inf_right _ inf_le_left) hx g'] with ζ ⟨ih, l⟩ pos near first second X o b
    have ih := ih X o b
    generalize ∑ j ∈ S, ε j = m at *
    generalize Q.scale * log ζ = ℓ at *
    have s := isSubbundlePair_top b
    set t := (ε a + m - (v + x + e)) * ℓ
    have o' := on_step s o (Class.top _) t
    have used : h0 X ⊤ (-t) / ℓ + ε a * exc (step X ⊤ t) X ≤ h0 X ⊤ (-((m - (v + x + e)) * ℓ)) / ℓ := by
      grw [← h0_add_le s (-t) (-((m - (v + x + e)) * ℓ)), neg_neg, excess_of_ge₂ (le_step s t)]; apply le_of_eq; unfold t; field_simp; ring
    rw [max_eq_left (by linarith)] at ih ⊢
    grw [first X o, excess_triangle₄ K (condition F.toActs κ ζ (ε a) (step X ⊤ t)), excess_condition_le F o' o lo,
      second _ o' (bundle_step s t) ((slopesLe_step s t).mono (mul_le_mul_of_nonneg_right (by linarith) l.le)), excess_mono₃ le_rfl (le_step s t) (a := A ζ), excess_le_dist₂ (A ζ),
      distAt_triangle pos _ (A ζ) X, near, distAt_le_dist pos, dist_comm (A ζ)]
    have : min m (v + x + 2 * e) * r ≤ min (ε a + m) (v + x + 2 * e) * r := by have := (exc_nonneg ..).trans reg.1.2; gcongr; linarith
    have p : 0 ≤ ε a ^ 2 / x * (δ + dist X (A ζ)) := by positivity
    linear_combination ih + used + this + p

theorem bezout (σ : 0 < Q.scale) (oN : On F.sitesᶜ N) (oA : ∀ z, On F.sitesᶜ (A z)) (J : Jets S c ε e) (mass : ∑ j ∈ S, ε j ≤ M)
    (reg : ∀ j ∈ S, Regular W A (e * Q.scale) δ (c j) ∧ exc N (A (c j)) ≤ r) (hδ : 0 ≤ δ) (hr : 0 ≤ r) (hv : 0 ≤ v) (hx : 0 < x) (price : M ^ 2 / x + M ≤ Λ)
    (deg : ∃ᶠ ζ : ℕ in atTop, tiltHt (Λ * (Q.scale * log ζ)) (A ζ) ≤ d * (Q.scale * log ζ)) :
    rankOn F.toActs κ v N A S c ε ≤ (v + x + 2 * e) * r + d + Λ * δ := by
  refine le_of_forall_pos_le_add fun γ g => ?_
  obtain ⟨ζ, deg, h, l⟩ := (deg.and_eventually ((rankOn_le_moved F κ σ oN oA J reg hδ hv hx g).and ((tendsto_log.const_mul_atTop σ).eventually_gt_atTop 0))).exists
  have m := sum_nonneg J.nonneg
  grw [← mass] at price
  obtain ⟨X, b, o, k⟩ := exists_tiltHt' (mul_nonneg (le_trans (by positivity) price) l.le) (A ζ)
  have h := h X (o _ (oA _)) b
  grw [price, min_le_right, ← h0_nonneg (isSubbundlePair_top b), zero_div] at h
  linarith [show ht X / (Q.scale * log ζ) ≤ d - Λ * dist X (A ζ) from (div_le_iff₀ l).2 (by linarith)]

theorem bezout_except (σ : 0 < Q.scale) (oN : On F.sitesᶜ N) (oA : ∀ z, On F.sitesᶜ (A z)) (J : Jets S c ε e) (mass : ∑ j ∈ S, ε j ≤ M) (T : Finset Qbar)
    (reg : ∀ z ∉ T, Regular W A (e * Q.scale) δ z ∧ exc N (A z) ≤ r) (bad : ∀ z, exc N (A z) ≤ b) (hδ : 0 ≤ δ) (hv : 0 ≤ v) (hx : 0 < x) (price : M ^ 2 / x + M ≤ Λ)
    (deg : ∃ᶠ ζ : ℕ in atTop, tiltHt (Λ * (Q.scale * log ζ)) (A ζ) ≤ d * (Q.scale * log ζ)) :
    rankOn F.toActs κ v N A S c ε ≤ (v + x + 2 * e) * r + d + Λ * δ + #T * e * b := by
  classical
  obtain ⟨z, m⟩ := T.exists_notMem
  have he := J.pos
  have hb := (exc_nonneg ..).trans (bad z)
  have s := filter_subset (c · ∉ T) S
  grw [← filter_union_filter_not_eq (c · ∈ T) S, union_comm, rankOn_union_le F oN oA fun j m => J.nonneg j (filter_subset _ _ m)]
  refine add_le_add (bezout F κ σ oN oA ⟨J.inj.mono s, he, fun j m => J.nonneg j (s m), fun j m => J.le j (s m)⟩
    ((sum_le_sum_of_subset_of_nonneg s fun j m _ => J.nonneg j m).trans mass) (fun j m => reg _ (mem_filter.1 m).2) hδ ((exc_nonneg ..).trans (reg z m).2) hv hx price deg) ?_
  grw [sum_le_card_nsmul _ _ (e * b) fun j m => mul_le_mul (J.le j (filter_subset _ _ m)) (bad _) (exc_nonneg ..) he.le, nsmul_eq_mul, mul_assoc,
    card_le_card_of_injOn c (s := {j ∈ S | c j ∈ T}) (fun _ m => (mem_filter.1 m).2) (J.inj.mono (filter_subset ..))]

theorem IsRational.bezout (a : IsRational W w s n A) (σ : 0 < Q.scale) (oN : On F.sitesᶜ N) (oA : ∀ z, On F.sitesᶜ (A z)) (le : ∀ z, A z ≤ N) (J : Jets S c ε e)
    (mass : ∑ j ∈ S, ε j ≤ M) (o : h ≤ 1) (thin : e * Q.scale ≤ h * w) (hv : 0 ≤ v) (hx : 0 < x) (price : M ^ 2 / x + M ≤ Λ)
    (deg : ∃ᶠ ζ : ℕ in atTop, tiltHt (Λ * (Q.scale * log ζ)) (A ζ) ≤ d * (Q.scale * log ζ)) :
    rankOn F.toActs κ v N A S c ε ≤ (v + x + 2 * e) * (rk N - limitRk A + n * √h) + d + Λ * (n * √h) + n * (s / w / h ^ 2) * e := by
  have he := mul_pos J.pos σ
  obtain ⟨T, k, reg⟩ := a.exists_regular (pos_of_mul_pos_left (he.trans_le thin) a.pos.le) o
  have := J.pos
  grw [← k, ← mul_one (#T * e)]
  exact bezout_except F κ σ oN oA J mass T (fun z m => ⟨(reg z m).1.mono he thin le_rfl, by linarith [excess_of_ge₂ (le z), abs_le.1 (reg z m).2]⟩)
    (fun _ => (excess_le_rk₂ ..).trans (rk_le_one _)) (mul_nonneg a.nonneg (sqrt_nonneg _)) hv hx price deg

variable (W) in
theorem eventually_bezout (R : ℝ) {γ : ℝ} (g : 0 < γ) : ∀ᶠ Λ in atTop, ∀ n, ∃ h > 0, ∀ {w s d v : ℝ} {A N} {Q : Width τ} [Q.Linear] (F : Frame W Q) (κ : Type) [Finite κ]
    {α : Type} {S : Finset α} {c ε}, IsRational W w s n A → 0 < Q.scale → On F.sitesᶜ N → (∀ z, On F.sitesᶜ (A z)) → (∀ z, A z ≤ N) →
    Jets S c ε (h * w / Q.scale) → ∑ j ∈ S, ε j ≤ R * (s / Q.scale) → 0 ≤ v → v ≤ R * (s / Q.scale) →
    (∃ᶠ ζ : ℕ in atTop, tiltHt (Λ * (s * log ζ)) (A ζ) ≤ d * (s * log ζ)) →
    rankOn F.toActs κ v N A S c ε ≤ v * (rk N - limitRk A) + (d + γ) * (s / Q.scale) := by
  filter_upwards [eventually_ge_atTop (R ^ 2 / (γ / 2) + R), eventually_ge_atTop 0] with Λ price _ n
  obtain ⟨t, small, p, o⟩ : ∃ t, γ / 2 + 2 * t ^ 3 + (R + γ / 2 + 2 * t ^ 3 + Λ) * (n * √t) + n * t < γ ∧ t ∈ Set.Ioc 0 1 :=
    (((Continuous.continuousAt (by fun_prop)).eventually_lt continuousAt_const (by simpa)).filter_mono nhdsWithin_le_nhds |>.and (Ioc_mem_nhdsGT one_pos)).exists
  refine ⟨t ^ 3, by positivity, @fun w s d v A N Q _ F κ _ α S c ε a σ oN oA le J mass hv hR deg => ?_⟩
  have ⟨q, l, _, _, _⟩ := a
  have s0 := q.trans_le l
  have r : rk N - limitRk A ≤ 1 := by linarith [rk_le_one N, ge_of_tendsto' a.tendsto fun _ => rk_nonneg _]
  refine (a.bezout F κ (x := γ / 2 * (s / Q.scale)) (Λ := Λ * (s / Q.scale)) (d := d * (s / Q.scale)) σ oN oA le J mass o ?_ hv (by positivity) ?_ ?_).trans ?_
  · rw [div_mul_cancel₀ _ σ.ne']; gcongr; exact pow_le_of_le_one p.le o (by simp)
  · grw [← price]; field_simp; rfl
  · simpa [mul_assoc, div_eq_mul_inv, σ.ne'] using deg
  rw [show n * (s / w / t ^ 2) * (t ^ 3 * w / Q.scale) = n * t * (s / Q.scale) by field_simp, add_assoc v, add_mul v, mul_add v]
  nth_grw 2 [r, hR]
  grw [l, mul_div_assoc]; linarith [mul_le_mul_of_nonneg_right small.le (div_pos s0 σ).le]

end RankTwoForms.Points.Line
