import Gln.GaussianModel.QuaternionForms.Ramification.LocalFields.Uniformiser

noncomputable section
namespace QuaternionForms.Local.Fields
open WeilGroup Polynomial MulAction Subgroup
variable {p : ℕ} [hp : Fact p.Prime] {x y π : PadicAlgCl p} {v w : WeilGroup p} {H J K : Subgroup (WeilGroup p)} {c i r s : ℝ}

def gauss (J : Subgroup 𝕎) (x : 𝕂) (r : ℝ) : ℝ := ∏ y ∈ conj J x, max r ‖y - x‖

theorem gauss_mono : Monotone (gauss J x) := fun _ _ l => by unfold gauss; gcongr

theorem gauss_le_iff (pos : 0 < s) : gauss J x r ≤ gauss J x s ↔ r ≤ s := by
  refine ⟨fun h => not_lt.1 fun l => h.not_gt ?_, fun l => gauss_mono l⟩
  classical
  simp only [gauss, ← Finset.mul_prod_erase _ _ self_mem_conj]
  exact mul_lt_mul (by simp [l, pos.le]) (by gcongr) (by positivity) (by positivity)

theorem exists_nearest (J : Subgroup 𝕎) (x z : 𝕂) :
    ∃ v ∈ J, ‖v • x - z‖ ≤ ‖x - z‖ ∧ ∀ r, ∏ y ∈ conj J x, max r ‖y - z‖ = gauss J x (max r ‖v • x - z‖) := by
  obtain ⟨y, hy, h⟩ := (conj J x).exists_min_image (‖· - z‖) ⟨x, self_mem_conj⟩
  obtain ⟨v, m, rfl⟩ := mem_conj.1 hy
  refine ⟨v, m, h _ self_mem_conj, fun r => (prod_conj m _).symm.trans (Finset.prod_congr rfl fun y k => ?_)⟩
  have h := h _ (smul_mem_conj m y k)
  rw [max_assoc, ← dist_act v y x]
  exact congrArg _ ((near_le le_sup_right le_sup_left).antisymm (max_le h (near_le le_rfl (rev_le h))))

theorem eval_near {P : Polynomial 𝕂} (h : ∀ n, ‖P.coeff n‖ ≤ c) (a : ‖x‖ ≤ 1) (b : ‖y‖ ≤ 1) : ‖P.eval x - P.eval y‖ ≤ c * ‖x - y‖ := by
  have := (norm_nonneg _).trans (h 0)
  simp only [eval_eq_sum_range, ← Finset.sum_sub_distrib, ← mul_sub]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun n _ => norm_mul_le_of_le (h n) (PadicAbsoluteGaloisGroup.norm_pow_sub_le a b n)

def depth (π : 𝕂) (w : 𝕎) : ℝ := gauss 𝕀 π ‖w • π - π‖

section
variable (j : Inertial J) (u : Uniformiser (fixed J) π) (k : Inertial K) (le : K ≤ J) (h : Uniformiser (fixed K) x)
include j u k le h

theorem tate (m : w ∈ 𝕀) : ‖w • π - π‖ = ∏ y ∈ conj J x, ‖y - w • x‖ := by
  have c := u.of_norm (minimal_mem (x := x) 0) (by rw [norm_minimal, k.card_conj h j.le, j.pow_relIndex u k le h])
  have a (n) : ‖(w • minimal J x - minimal J x).coeff n‖ ≤ ‖w • π - π‖ := by simpa using j.move_le u m (minimal_mem n) (minimal_le h.lt.le n)
  have zero : ‖(w • minimal J x - minimal J x).eval 0‖ = ‖w • π - π‖ := by
    rw [← coeff_zero_eq_eval_zero]; exact (a 0).antisymm (by simpa using j.move_le c m u.mem u.lt.le)
  have near := eval_near a (x := w • x) (y := 0) (by simpa using h.lt.le) (by simp)
  rw [sub_zero, norm_act, ← zero] at near
  trans ‖(w • minimal J x - minimal J x).eval (w • x)‖
  · rw [← zero]
    by_cases z : (w • minimal J x - minimal J x).eval 0 = 0
    · rw [z] at near ⊢; exact le_antisymm (by simp) (by simpa using near)
    · exact (norm_eq_of_near (near.trans_lt (mul_lt_of_lt_one_right (norm_pos_iff.2 z) h.lt))).symm
  rw [eval_sub, smul_eval_smul, minimal, eval_prod, Finset.prod_eq_zero self_mem_conj (by simp)]
  simp [eval_prod, norm_sub_rev]

theorem exists_lift (m : w ∈ 𝕀) : ∃ v ∈ J, ‖(w * v) • x - x‖ ≤ ‖w • x - x‖ ∧ gauss J x ‖(w * v) • x - x‖ = ‖w • π - π‖ ∧
    ∀ r, ∏ y ∈ conj J x, max r ‖w • y - x‖ = max (gauss J x r) ‖w • π - π‖ := by
  have e (x y : 𝕂) : ‖y - w⁻¹ • x‖ = ‖w • y - x‖ := by rw [← dist_act w, smul_inv_smul]
  obtain ⟨v, a, b, c⟩ := exists_nearest J x (w⁻¹ • x)
  have t := tate j u k le h (inv_mem m)
  rw [norm_sub_rev] at t
  simp only [e, ← mul_smul] at b c t
  have : gauss J x ‖(w * v) • x - x‖ = ‖w • π - π‖ := by simpa [t] using (c 0).symm
  exact ⟨v, a, b, this, fun r => by rw [c, gauss_mono.map_max, this]⟩

theorem gauss_gauss (r) : gauss 𝕀 π (gauss J x r) = gauss 𝕀 x r := by
  choose! s m e using fun y => (mem_conj (J := 𝕀) (x := π) (y := y)).1
  have into : ∀ z ∈ conj 𝕀 π ×ˢ conj J x, s z.1 • z.2 ∈ conj 𝕀 x := fun z a => smul_mem_conj (m _ (Finset.mem_product.1 a).1) _ <|
    let ⟨w, m, e⟩ := mem_conj.1 (Finset.mem_product.1 a).2; mem_conj.2 ⟨w, j.le m, e⟩
  have onto : Set.SurjOn (fun z : 𝕂 × 𝕂 => s z.1 • z.2) ↑(conj 𝕀 π ×ˢ conj J x) ↑(conj 𝕀 x) := fun y hy => by
    obtain ⟨w, i, rfl⟩ := mem_conj.1 hy
    have a := smul_mem_conj i π self_mem_conj
    exact ⟨(w • π, ((s (w • π))⁻¹ * w) • x), Finset.mem_product.2 ⟨a, smul_mem_conj ((j.smul_eq_iff u (mul_mem (inv_mem (m _ a)) i)).1
      (by rw [mul_smul, inv_smul_eq_iff, e _ a])) _ self_mem_conj⟩, by simp [mul_smul]⟩
  refine .trans ?_ (Finset.prod_nbij _ into (Finset.injOn_of_surjOn_of_card_le _ into onto ?_) onto fun _ _ => rfl)
  · rw [Finset.prod_product]
    exact Finset.prod_congr rfl fun y a => let ⟨_, _, _, _, c⟩ := exists_lift j u k le h (m y a); by rw [c, e y a]
  · rw [Finset.card_product, j.card_conj u le_rfl, k.card_conj h le_rfl, k.card_conj h j.le, mul_comm, relIndex_mul_relIndex _ _ _ le j.le]

theorem depth_le (m : w ∈ 𝕀) : depth π w ≤ depth x w := by
  obtain ⟨v, -, a, b, -⟩ := exists_lift j u k le h m
  rw [depth, ← b, gauss_gauss j u k le h]; exact gauss_mono a

theorem exists_depth_eq (m : w ∈ 𝕀) : ∃ v ∈ J, depth x (w * v) = depth π w := by
  obtain ⟨v, a, -, b, -⟩ := exists_lift j u k le h m
  exact ⟨v, a, by rw [depth, depth, ← b, gauss_gauss j u k le h]⟩

end

def close (π : 𝕂) (i : ℝ) : Finset 𝕂 := {y ∈ conj 𝕀 π | ‖y - π‖ ≤ ‖π‖ ^ i}

def share (π : 𝕂) (i : ℝ) : ℝ := (close π i).card / (conj 𝕀 π).card

def phi (π : 𝕂) (i : ℝ) : ℝ := ∫ r in 0..i, share π r

theorem card_conj_pos : 0 < ((conj J x).card : ℝ) := mod_cast Finset.card_pos.2 ⟨_, self_mem_conj⟩

theorem le_share : ((conj 𝕀 π).card : ℝ)⁻¹ ≤ share π i := by
  rw [share, ← one_div]; gcongr
  exact Nat.one_le_cast.2 (Finset.card_pos.2 ⟨π, Finset.mem_filter.2 ⟨self_mem_conj, by simp; positivity⟩⟩)

namespace Uniformiser
variable {F : IntermediateField ℚ_[p] (PadicAlgCl p)} (u : Uniformiser F π)
include u

theorem rpow_le_iff : ‖π‖ ^ r ≤ ‖π‖ ^ s ↔ s ≤ r := Real.rpow_le_rpow_left_iff_of_base_lt_one u.pos u.lt
theorem exists_rpow (pos : 0 < c) : ∃ r : ℝ, c = ‖π‖ ^ r := ⟨_, (Real.rpow_logb u.pos u.lt.ne pos).symm⟩

theorem share_anti : Antitone (share π) := fun r s l => div_le_div_of_nonneg_right (Nat.cast_le.2 <| Finset.card_le_card <|
  Finset.monotone_filter_right _ fun _ _ h => h.trans (u.rpow_le_iff.2 l)) card_conj_pos.le

theorem continuous_phi : Continuous (phi π) := intervalIntegral.continuous_primitive (fun _ _ => u.share_anti.intervalIntegrable) _

theorem phi_start (l : i ≤ 1) : phi π i = i := by
  rw [phi, intervalIntegral.integral_congr (g := fun _ => 1) fun r m => ?_]
  · simp
  rw [share, close, Finset.filter_true_of_mem, div_self card_conj_pos.ne']
  exact forall_conj.2 fun w _ => (sub_le (by simp) (by simp)).trans (u.rpow_le_iff.2 (m.2.trans (max_le zero_le_one l)))

theorem le_phi (l : r ≤ s) : (s - r) / (conj 𝕀 π).card ≤ phi π s - phi π r := by
  rw [phi, phi, intervalIntegral.integral_interval_sub_left u.share_anti.intervalIntegrable u.share_anti.intervalIntegrable]
  simpa [div_eq_mul_inv] using intervalIntegral.integral_mono (μ := MeasureTheory.volume) l intervalIntegrable_const u.share_anti.intervalIntegrable
    fun _ => le_share

theorem phi_strictMono : StrictMono (phi π) := fun _ _ l => sub_pos.1 ((div_pos (sub_pos.2 l) card_conj_pos).trans_le (u.le_phi l.le))

theorem phi_surjective : Function.Surjective (phi π) := fun s => by
  obtain l | l := le_total s 1
  · exact ⟨s, u.phi_start l⟩
  refine mem_range_of_exists_le_of_exists_ge u.continuous_phi ⟨1, by rwa [u.phi_start le_rfl]⟩ ⟨s * (conj 𝕀 π).card, ?_⟩
  simpa only [sub_zero, u.phi_start zero_le_one, mul_div_cancel_right₀ _ card_conj_pos.ne'] using
    u.le_phi (show 0 ≤ s * (conj 𝕀 π).card by positivity)

theorem max_rpow (a : 0 ≤ c) (b : c ≤ 1) : Max.max (‖π‖ ^ i) c = ‖π‖ ^ ∫ r in 0..i, if c ≤ ‖π‖ ^ r then (1 : ℝ) else 0 := by
  obtain rfl | pos := a.eq_or_lt
  · simp [Real.rpow_nonneg]
  obtain ⟨s, rfl⟩ := u.exists_rpow pos
  have pos : 0 ≤ s := u.rpow_le_iff.1 (by simpa)
  simp only [u.rpow_le_iff]
  obtain l | l := le_total i s
  · rw [intervalIntegral.integral_congr (g := fun _ => 1) fun r m => by simpa using m.2.trans (max_le pos l)]
    simpa [u.rpow_le_iff]
  · have := intervalIntegral.integral_indicator (f := fun _ => (1 : ℝ)) (μ := MeasureTheory.volume) ⟨pos, l⟩
    simp only [Set.indicator_apply, Set.mem_ofPred_eq] at this
    simpa [this, u.rpow_le_iff]

end Uniformiser

theorem gauss_rpow (j : Inertial J) (u : Uniformiser (fixed J) π) (i : ℝ) : gauss 𝕀 π (‖π‖ ^ i) = (p : ℝ) ^ (-phi π i) := by
  rw [gauss, Finset.prod_congr rfl fun y m => u.max_rpow (norm_nonneg _)
    ((forall_conj (P := (‖· - π‖ ≤ 1))).2 (fun w _ => sub_le (by simpa using u.lt.le) u.lt.le) y m), ← Real.rpow_sum_of_pos u.pos,
    ← intervalIntegral.integral_finsetSum, Real.rpow_neg_eq_inv_rpow, ← norm_p, ← j.pow_index u, ← j.card_conj u le_rfl,
    ← Real.rpow_natCast_mul u.pos.le]
  · simp only [phi, share, intervalIntegral.integral_div, mul_div_cancel₀ _ card_conj_pos.ne', close, Finset.sum_boole]
  refine fun y _ => Antitone.intervalIntegrable fun r s l => ?_
  have := u.rpow_le_iff.2 l
  grind

theorem depth_le_iff (j : Inertial J) (u : Uniformiser (fixed J) π) : depth π w ≤ (p : ℝ) ^ (-phi π i) ↔ ‖w • π - π‖ ≤ ‖π‖ ^ i := by
  rw [← gauss_rpow j u, depth, gauss_le_iff (Real.rpow_pos_of_pos u.pos _)]

end QuaternionForms.Local.Fields
