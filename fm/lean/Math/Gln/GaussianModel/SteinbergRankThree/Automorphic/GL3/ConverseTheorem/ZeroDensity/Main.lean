import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.ZeroDensity.BesselInequality
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.ZeroDensity.ZeroCount
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.ZeroDensity.TaylorCoefficients

namespace AutomorphicGLn.Density
open AutomorphicGLn.Statement AutomorphicGLn.Converse AutomorphicGLn.Converse.Zeros Filter Real Finset
open Complex (I)

variable {k : Type} [Field k] [NumberField k] {F : Forms k} {P : F.ImaginaryQuadraticCuspFormHypotheses} {σ τ : F.Form} {δ t ε B : ℝ}

theorem close {ρ : ℂ} (ε0 : 0 < ε) (ε1 : ε ≤ 1 / 4) (lo : 1 - δ ≤ ρ.re) (hi : ρ.re < 1) (h : 2 * ε * |ρ.im - t| ≤ δ) :
    ε * ‖1 + δ + t * I - ρ‖ ≤ δ := by
  grw [Complex.norm_le_abs_re_add_abs_im, abs_of_pos (by simp; linarith)]
  simp [abs_sub_comm t]; nlinarith

namespace HasModel
variable (h : HasModel P σ τ δ t ε B) (δ0 : 0 < δ) (ε0 : 0 < ε) (ε1 : ε ≤ 1 / 4)
include h δ0 ε0 ε1

theorem sum_le (Z : Finset ℂ) (hZ : ∀ ρ ∈ Z, 1 - δ ≤ ρ.re ∧ ρ.re < 1 ∧ 2 * ε * |ρ.im - t| ≤ δ) :
    ∑ ρ ∈ Z, analyticOrderNatAt (P.L σ τ) ρ ≤ B := by
  obtain ⟨W, N, count⟩ := h
  grw [← N.card, Nat.cast_le, ← sum_count_le (Z.map ⟨_, injective_div δ0 (1 + δ + t * I)⟩), sum_map]
  exact sum_le_sum fun ρ m => have ⟨lo, hi, im⟩ := hZ ρ m; count ρ hi (close ε0 ε1 lo hi im)

theorem norm_le (l : ℕ) : ‖coef σ τ δ t l‖ ≤ 2 * B + 1 := by
  obtain ⟨W, N, -⟩ := h
  have B0 := (Nat.cast_nonneg _).trans N.card
  have sum : ‖(W.map (· ^ (l + 1))).sum‖ ≤ B := by
    refine (norm_multiset_sum_le _).trans ((Multiset.sum_le_card_nsmul _ 1 ?_).trans (by simpa using N.card))
    simpa using fun z m => pow_le_one₀ (n := l + 1) (norm_nonneg z) (N.norm z m)
  refine le_trans (le_of_eq (congrArg _ (by ring))) ((norm_add_le_of_le (norm_sub_le_of_le (N.error l) sum) (norm_pole_le_one σ τ t δ0 (l + 1))).trans ?_)
  grw [pow_le_one₀ ε0.le (by linarith)]; linarith

theorem isNeg (far : τ = σ → δ < 2 * ε * |t|) : ∃ W, IsNeg (2 * ε) 0 (2 * B + 1) (coef σ τ δ t) W ∧
    ∀ ρ : ℂ, 1 - δ ≤ ρ.re → ρ.re < 1 → ρ.im = t → analyticOrderNatAt (P.L σ τ) ρ ≠ 0 → ∃ z ∈ W, 1 / 2 ≤ ‖z‖ := by
  obtain ⟨W, N, count⟩ := h
  have B0 := (Nat.cast_nonneg _).trans N.card
  refine ⟨W, ⟨by linarith [N.card], N.norm, fun l => ?_⟩, fun ρ lo hi im ne =>
    ⟨_, Multiset.count_pos.1 ((Nat.pos_of_ne_zero ne).trans_le (count ρ hi (close ε0 ε1 lo hi (by simp [im, δ0.le])))), ?_⟩⟩
  · have small : ‖pole σ τ * (δ / (δ + t * I)) ^ (l + 1)‖ ≤ (2 * ε) ^ (l + 1) := by
      obtain e | ne := eq_or_ne σ τ
      · exact norm_pole_le σ τ δ0 (by positivity) (by grw [← Complex.abs_im_le_norm]; simpa using (far e.symm).le) _
      · simp [pole_of_ne ne, ε0.le]
    refine le_trans (le_of_eq (congrArg _ (by ring))) ((norm_add_le_of_le (N.error l) small).trans ?_)
    nlinarith [pow_le_pow_left₀ ε0.le (show ε ≤ 2 * ε by linarith) (l + 1), pow_pos ε0 (l + 1)]
  · rw [show 1 + δ + t * I - ρ = (1 + δ - ρ.re : ℝ) by simp [Complex.ext_iff, im], norm_div, Complex.norm_of_nonneg δ0.le,
      Complex.norm_of_nonneg (by linarith), le_div_iff₀] <;> linarith

end HasModel

theorem sum_le_pow {S : Set F.Form} {Y : ℝ} {B : ℕ} (δ0 : 0 < δ) (Y0 : 0 ≤ Y) (hε : ε = (2 ^ 47)⁻¹)
    (H : ∀ σ ∈ S, ∀ τ ∈ S, Conv (naive F σ τ) 1 ∧ ∀ t, |t| ≤ 2 * Y → HasModel P σ τ δ t ε B) (hσ : σ ∈ S) (Z : Finset (F.Form × ℂ))
    (hZ : ∀ z ∈ Z, z.1 ∈ S ∧ 1 - δ ≤ z.2.re ∧ z.2.re < 1 ∧ |z.2.im| ≤ Y) (ne : ∀ z ∈ Z, analyticOrderNatAt (P.L σ z.1) z.2 ≠ 0) :
    ∑ z ∈ Z, analyticOrderNatAt (P.L σ z.1) z.2 ≤ (2 ^ (2 * B + 1)) ^ 47 := by
  classical
  have ε0 : 0 < ε := by rw [hε]; positivity
  have ε1 : ε ≤ 1 / 4 := by rw [hε]; norm_num
  let Z' := insert (σ, 1) Z
  let o : Z' := ⟨_, mem_insert_self _ _⟩
  have mem {i : Z'} (h : i ≠ o) : i.1 ∈ Z := mem_of_mem_insert_of_ne i.2 (Subtype.coe_ne_coe.2 h)
  have good (i : Z') : i.1.1 ∈ S ∧ |i.1.2.im| ≤ Y := by
    obtain rfl | h := eq_or_ne i o
    exacts [⟨hσ, by simpa [o]⟩, ⟨(hZ _ (mem h)).1, (hZ _ (mem h)).2.2.2⟩]
  have model (i j : Z') := (H _ (good i).1 _ (good j).1).2 (j.1.2.im - i.1.2.im) (by linarith [abs_sub j.1.2.im i.1.2.im, (good i).2, (good j).2])
  have row (i : Z') := (H _ hσ _ (good i).1).2 i.1.2.im (by linarith [(good i).2])
  let near (i : Z') : Finset Z' := {j | j ≠ o ∧ j.1.1 = i.1.1 ∧ 2 * ε * |j.1.2.im - i.1.2.im| ≤ δ}
  have card := card_le_pow (B := 2 * B + 1) (ε := 2 * ε) (G := fun i j : Z' => coef i.1.1 j.1.1 δ (j.1.2.im - i.1.2.im)) o
    (fun i => insert o (near i)) (by omega) (by rw [hε]; norm_num) (posSemidef_coef _ _ δ0 fun i j => (H _ (good i).1 _ (good j).1).1)
    (fun i j l => by simpa using (model i j).norm_le δ0 ε0 ε1 l) (fun i => ?_) fun i j h => ?_
  · have order (z) (hz : z ∈ Z) : analyticOrderNatAt (P.L σ z.1) z.2 ≤ B := by
      simpa using (row ⟨z, mem_insert_of_mem hz⟩).sum_le δ0 ε0 ε1 {z.2} fun ρ h => by
        rw [mem_singleton.1 h]; exact ⟨(hZ z hz).2.1, (hZ z hz).2.2.1, by simp [δ0.le]⟩
    rw [Fintype.card_coe] at card
    exact (sum_le_card_nsmul _ _ _ order).trans <| Nat.pow_succ _ 46 ▸
      Nat.mul_le_mul ((card_le_card (subset_insert (σ, 1) Z)).trans (mod_cast card)) (le_trans (by omega) Nat.lt_two_pow_self.le)
  · have key (j) (h : j ∈ near i) := (mem_filter.1 h).2
    have := (row i).sum_le δ0 ε0 ε1 ((near i).image (·.1.2)) <| forall_mem_image.2 fun j h =>
      have := hZ _ (mem (key j h).1); ⟨this.2.1, this.2.2.1, (key j h).2.2⟩
    rw [Nat.cast_le, sum_image fun a ha b hb e => Subtype.ext (Prod.ext ((key a ha).2.1.trans (key b hb).2.1.symm) e)] at this
    replace := (card_nsmul_le_sum _ _ 1 fun j h => Nat.pos_of_ne_zero ((key j h).2.1 ▸ ne _ (mem (key j h).1))).trans this
    grw [card_insert_le]; simp at this; omega
  · simp only [near, mem_insert, mem_filter_univ, not_or, not_and, not_le] at h
    obtain ⟨W, N, big⟩ := (model i j).isNeg δ0 ε0 ε1 (h.2 h.1)
    refine ⟨W, by simpa using N, ?_⟩
    rintro rfl
    exact big j.1.2 (hZ _ (mem h.1)).2.1 (hZ _ (mem h.1)).2.2.1 (by simp [o]) (ne _ (mem h.1))

variable (P) in
theorem _root_.AutomorphicGLn.Statement.Forms.ImaginaryQuadraticCuspFormHypotheses.density [IsImaginaryQuadratic k] (K : ℕ) :
    ∃ c : ℝ, ∀ᶠ Y in atTop, ∀ σ ∈ F.small K Y, ∀ κ ∈ Set.Icc (0 : ℝ) (1 / 2), ∀ Z : Finset (F.Form × ℂ),
    (∀ z ∈ Z, z.1 ∈ F.small K Y ∧ 1 - κ ≤ z.2.re ∧ z.2.re < 1 ∧ |z.2.im| ≤ Y) →
    ∑ z ∈ Z, analyticOrderNatAt (P.L σ z.1) z.2 ≤ c * Y ^ (c * κ) := by
  obtain ⟨δ₀, δ0, C, C0, H⟩ := exists_model P K (ε := (2 ^ 47)⁻¹) (by positivity) (by norm_num)
  obtain ⟨d, d0, all⟩ := count_all P K
  obtain ⟨c, c1, c2, c3, c4⟩ : ∃ c, 1 ≤ c ∧ d / (δ₀ / 2) ≤ c ∧ 94 * C ≤ c ∧ exp (94 * C + 141) ≤ c := by
    simp only [← max_le_iff]; exact ⟨_, le_rfl⟩
  use c
  filter_upwards [H, all, eventually_gt_atTop 1, tendsto_log_atTop.eventually_ge_atTop (δ₀ / 2)⁻¹] with Y H all Y1 big σ hσ κ ⟨κ0, κ1⟩ Z hZ
  have L0 := log_pos Y1
  obtain far | near := le_total (δ₀ / 2) κ
  · refine (all σ hσ Z fun z h => (hZ z h).imp_right (And.imp_left (le_trans (by linarith)))).trans
      (le_trans (rpow_le_rpow_of_exponent_le Y1.le ?_) (le_mul_of_one_le_left (by positivity) c1))
    grw [← far]; exact (div_le_iff₀ (by positivity)).1 c2
  have inv := inv_le_of_inv_le₀ (by positivity) big
  have e : (κ + (log Y)⁻¹) * log Y = κ * log Y + 1 := by field_simp
  have := sum_le_pow (P := P) (δ := κ + (log Y)⁻¹) (Y := Y) (B := ⌈C * (κ * log Y + 1)⌉₊) (by positivity) (by positivity) rfl
    (fun σ hσ τ hτ => (H σ hσ τ hτ).imp_right fun h => h _ ⟨by positivity, by linarith⟩ (by rw [e]; nlinarith) _ (e ▸ Nat.le_ceil _)) hσ
    {z ∈ Z | analyticOrderNatAt (P.L σ z.1) z.2 ≠ 0}
    (fun z h => (hZ z (mem_filter.1 h).1).imp_right (And.imp_left (le_trans (by linarith [inv_pos.2 L0])))) fun z h => (mem_filter.1 h).2
  rw [sum_filter_ne_zero] at this
  refine (Nat.cast_le.2 this).trans (le_trans ?_ (mul_le_mul_of_nonneg_right c4 (by positivity)))
  grw [Nat.cast_pow, Nat.cast_pow, show ((2 : ℕ) : ℝ) ≤ exp 1 by push_cast; linarith [add_one_le_exp 1], ← exp_nat_mul, ← exp_nat_mul,
    rpow_def_of_pos (by positivity), ← exp_add, exp_le_exp, ← c3]
  push_cast; linarith [Nat.ceil_lt_add_one (show 0 ≤ C * (κ * log Y + 1) by positivity)]

end AutomorphicGLn.Density
