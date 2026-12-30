import Gln.GaussianModel.Foundations.Motives.PolynomialValues.Defs

noncomputable section
namespace GaussianFoundations.Motives.Values
open Filter Topology MeasureTheory Places Set Sheaf Lin.Sub
variable {L : Lin} [World L] {ι : Type*} [Fintype ι] {K : ι → L.Sub Unit} {X Y Q Q' : L.Sub Unit} {σ R ε d d' : ℝ}

structure Jets (K : ι → L.Sub Unit) (σ R ε : ℝ) : Prop where
  bdl (g) : Bdl (K g)
  slope_pos : 0 < σ
  rank_pos : 0 < R
  sum_eq : ∑ g, (1 - rk (K g)) = R
  rank_le : R ≤ ε
  le_one : ε ≤ 1
  inter {X : L.Sub Unit} : Bdl X → (∀ g, X ≤ K g) → σ * R * rk X ≤ ht X
  ht_le : ∑ g, ht (K g) ≤ (1 + ε) * σ * R
  slopes (g) {V} : Bdl V → K g ≤ V → (1 - ε) * σ * (1 - rk V) ≤ ht V

theorem exc_le_one_sub_rk (X : L.Sub Unit) (l : Q ≤ Y) : exc X Y ≤ 1 - rk Q := by unfold exc; linarith [rk_le_one (X ⊔ Y), rk_mono l]

namespace Jets
variable (h : Jets K σ R ε)
include h

theorem error_pos : 0 < ε := h.rank_pos.trans_le h.rank_le

theorem nonempty : Nonempty ι := by
  by_contra! n
  exact h.rank_pos.ne (by simpa using h.sum_eq)

theorem sum_excess_kernel_le_bound (X : L.Sub Unit) : ∑ g, exc X (K g) ≤ R := h.sum_eq ▸ Finset.sum_le_sum fun _ _ => exc_le_one_sub_rk X le_rfl

variable [Sheaves L]

theorem count_sheaf (F : L.Sheaf Unit) : ∃ Y : ι → L.Sub Unit, (∀ g, Bdl (Y g)) ∧
    σ * R * (rk (sat F) - ε) ≤ height F + ∑ g, len (F ⊓ sheaf (Y g)) (sheaf (K g)) := by
  classical
  have k (s : Finset ι) : ∃ (N : L.Sub Unit) (Y : ι → L.Sub Unit), Bdl N ∧ (∀ g ∈ s, N ≤ K g) ∧ (∀ g, Bdl (Y g)) ∧
      1 ≤ rk N + ∑ g ∈ s, (1 - rk (K g)) ∧ height (F ⊓ sheaf N) = height F + ∑ g ∈ s, len (F ⊓ sheaf (Y g)) (sheaf (K g)) := by
    induction s using Finset.induction with
    | empty => exact ⟨⊤, fun _ => ⊤, by simp⟩
    | insert g s n ih =>
      obtain ⟨N, Y, b, k, y, r, e⟩ := ih
      refine ⟨N ⊓ K g, Function.update Y g N, Bdl.inf b (h.bdl g),
        (Finset.forall_mem_insert ..).2 ⟨inf_le_right, fun g m => inf_le_of_left_le (k g m)⟩, fun i => ?_, ?_, ?_⟩
      · by_cases e : i = g <;> simp [e, b, y]
      · rw [Finset.sum_insert n]; linarith [rk_sup_add_inf N (K g), rk_le_one (N ⊔ K g)]
      · rw [Finset.sum_insert n, Finset.sum_congr rfl fun i m => by rw [Function.update_of_ne (ne_of_mem_of_not_mem m n)], Function.update_self,
          len_eq, sheaf_inf b (h.bdl g), inf_assoc]
        linarith
  obtain ⟨N, Y, b, k, y, r, e⟩ := k .univ
  refine ⟨Y, y, e ▸ le_trans ?_ (ht_sat_le _)⟩
  rw [Hom.map_inf, sat_sheaf b]
  refine le_trans ?_ (h.inter (Bdl.inf (isBundle_sat F) b) fun g => inf_le_of_right_le (k g (by simp)))
  exact mul_le_mul_of_nonneg_left (by linarith [h.sum_eq, h.rank_le, rk_sup_add_inf (sat F) N, rk_le_one (sat F ⊔ N)])
    (mul_pos h.slope_pos h.rank_pos).le

theorem count (b : Bdl X) : ∃ Y : ι → L.Sub Unit, (∀ g, Bdl (Y g) ∧ Y g ≤ X) ∧ σ * R * (rk X - ε) ≤ ht X + ∑ g, (ht (Y g ⊓ K g) - ht (Y g)) := by
  obtain ⟨Y, y, e⟩ := h.count_sheaf (sheaf X)
  have k g := Bdl.inf b (y g)
  refine ⟨(X ⊓ Y ·), fun g => ⟨k g, inf_le_left⟩, ?_⟩
  simpa only [len_eq, ← sheaf_inf b (y _), ← sheaf_inf (k _) (h.bdl _), height_sheaf, sat_sheaf, b, k, Bdl.inf (k _) (h.bdl _)] using e

variable [Places L] {D : PrimeDivisors L Nat.Primes} {U : Set Nat.Primes}

theorem count_len (F : L.Sheaf Unit) {J : ι → L.Place → ℝ} (i : ∀ g, Integrable (J g)) (l : ∀ g, ∫ v, J g v ≤ (1 - ε) * σ) :
    ∑ g, ((∫ v, J g v) - lenMod (J g) (F ⊔ sheaf (K g))) ≤ σ * R * (1 - rk (sat F) + 2 * ε) + height F := by
  obtain ⟨Y, y, e⟩ := h.count_sheaf F
  have k g (G) (s : G ≤ F) : len G (sheaf (K g)) + ((∫ v, J g v) - lenMod (J g) (F ⊔ sheaf (K g))) ≤ ht (K g) := by
    have h1 := ht_add_le_height (i g) (G ⊔ sheaf (K g))
    rw [Hom.map_sup, sat_sheaf (h.bdl g)] at h1
    have h2 := h.slopes g (Bdl.sup (isBundle_sat G) (h.bdl g)) le_sup_right
    have h3 := lenMod_mono (i g) (sup_le_sup_right s (sheaf (K g)))
    rw [len, height_sheaf (h.bdl g)]
    linarith [mul_le_mul_of_nonneg_right (l g) (sub_nonneg.2 (rk_le_one (sat G ⊔ K g)))]
  have := Finset.sum_le_sum (s := .univ) fun g _ => k g (F ⊓ sheaf (Y g)) inf_le_left
  rw [Finset.sum_add_distrib] at this
  linarith [h.ht_le]

theorem count_sup (z : ∀ g, Vanishes D U d X (K g)) (z' : ∀ g, Vanishes D U d' Q' (K g)) (zQ : ∀ g, Vanishes D U d Q (K g)) (lX : X ≤ Q)
    (lQ : Q' ≤ Q) (l : d ≤ d') (l' : d' ≤ (1 - ε) * σ) :
    R * d' - (d' - d) * ∑ g, exc X (K g) ≤ σ * R * (1 - rk (X ⊔ Q') + 2 * ε) + ht X + ht Q' := by
  have b := (z h.nonempty.some).1
  have b' := (z' h.nonempty.some).1
  have g g : ∃ J : L.Place → ℝ, Integrable J ∧ ∫ v, J v = max d' 0 ∧
      (1 - rk (K g)) * d' - (d' - d) * exc X (K g) ≤ max d' 0 - lenMod J (sheaf X ⊔ sheaf Q' ⊔ sheaf (K g)) := by
    obtain ⟨J, j, e, a⟩ := (zQ g).3.max_zero.exact (le_max_right ..)
    obtain ⟨J', j', e', a'⟩ := (z' g).3.max_zero.exact (le_max_right ..)
    have iE : Integrable fun v => max (J' v - J v) 0 := (j'.2.sub j.2).pos_part
    have lE : max d' 0 - max d 0 ≤ ∫ v, max (J' v - J v) 0 := by
      rw [← e, ← e', ← integral_sub j'.2 j.2]; exact integral_mono (j'.2.sub j.2) iE fun _ => le_max_left ..
    obtain ⟨t, ⟨t0, t1⟩, et⟩ := intermediate_value_Icc zero_le_one (f := (· * ∫ v, max (J' v - J v) 0)) (by fun_prop)
      (a := 0) (show max d' 0 - max d 0 ∈ _ from ⟨by rw [zero_mul, sub_nonneg]; gcongr, by rwa [one_mul]⟩)
    dsimp only at et
    have i : Integrable fun v => J v + t * max (J' v - J v) 0 := j.2.add (iE.const_mul t)
    refine ⟨_, i, by rw [integral_add j.2 (iE.const_mul t), integral_const_mul]; linarith, ?_⟩
    have k : lenMod (fun v => J v + t * max (J' v - J v) 0) (sheaf X ⊔ sheaf Q' ⊔ sheaf (K g)) ≤
        ∫ v, rk (K g) * J v + rk (X ⊔ K g) * (t * max (J' v - J v) 0) := by
      refine integral_mono_ae (integrable_lenTo _ i) ((j.2.const_mul _).add ((iE.const_mul _).const_mul _)) ?_
      filter_upwards [a, a'] with v a a'
      have p : 0 ≤ t * max (J' v - J v) 0 := by positivity
      have s {Y} (l : Y ≤ Q) := (lenTo_mono (sup_le_sup_right (sheaf_mono (zQ g).1 l) (sheaf (K g))) v le_rfl).trans a
      have h1 : lenTo (sheaf Q' ⊔ sheaf (K g)) v (J v + t * max (J' v - J v) 0) ≤ rk (K g) * (J v + t * max (J' v - J v) 0) := by
        rcases le_total (J' v - J v) 0 with n | n
        · simpa [max_eq_right n] using s lQ
        · exact lenTo_le_of_le a' (add_nonneg (j.1 v) p) (by rw [max_eq_left n]; nlinarith)
      have h2 := lenTo_sup_sub_le (le_sup_right (a := sheaf Q') (b := sheaf (K g))) (sheaf X) v (J v + t * max (J' v - J v) 0)
      have h3 := lenTo_sub_le_rk (sheaf X ⊔ sheaf (K g)) v (le_add_of_nonneg_right (a := J v) p)
      rw [lenTo_sheaf (h.bdl g) v (add_nonneg (j.1 v) p), sup_comm _ (sheaf X), sup_comm _ (sheaf X), ← sup_assoc] at h2
      rw [Hom.map_sup, sat_sheaf b, sat_sheaf (h.bdl g)] at h3
      linarith [s lX]
    rw [integral_add (j.2.const_mul _) ((iE.const_mul _).const_mul _)] at k
    simp only [integral_const_mul, e, et] at k
    have h1 := mul_le_mul_of_nonneg_left (le_max_left d 0) (exc_nonneg X (K g))
    have h2 := mul_le_mul_of_nonneg_left (le_max_left d' 0) (sub_nonneg.2 (rk_le_one (X ⊔ K g)))
    unfold exc at *; linarith
  choose J i e k using g
  have h1 := h.count_len (sheaf X ⊔ sheaf Q') i fun g => (e g).trans_le (max_le l' (mul_nonneg (sub_nonneg.2 h.le_one) h.slope_pos.le))
  have h2 := Finset.sum_le_sum (s := .univ) fun g _ => k g
  have h3 := height_sup_le (sheaf X) (sheaf Q')
  simp only [e, Hom.map_sup, sat_sheaf, height_sheaf, b, b'] at h1 h3
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, h.sum_eq] at h2
  linarith

end Jets
end GaussianFoundations.Motives.Values
