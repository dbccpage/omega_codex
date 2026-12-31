import Gln.Reciprocity.AllWeights.AutomorphicForms.AdmissibleFields.ProjectionFormula

noncomputable section

open NumberField IsDedekindDomain Filter
open scoped ComplexConjugate

namespace ReciprocityAllWeights.Setting.Within

variable {S : Setting} {𝒜 : ∀ (K : Type) [Field K] [NumberField K], Prop} (L : S.Within 𝒜) {F : Type} [Field F] [NumberField F] {f f' : ℕ → ℝ} {b b' m : ℝ}
include L

theorem meanLE_of_mean (h : S.Mean f m) (le : ∀ᶠ p in cofinite, p.Prime → f' p ≤ f p) (hb : m ≤ b) : S.MeanLE f' b :=
  ⟨fun p => max (f p) (f' p), m, hb, L.means.congr h (le.mono fun _ k hp => (max_eq_left (k hp)).symm), fun _ => le_max_right ..⟩

theorem le_of_meanLE (h : S.MeanLE f b) (hm : S.Mean f m) : m ≤ b := by
  obtain ⟨g, _, le, mean, bound⟩ := h
  exact (L.means.le hm mean (.of_forall fun p _ => bound p)).trans le

theorem meanLE_pairs {f : Place F × Place F → ℝ} {P : Place F → Prop} {B : ℝ} (hB : 0 ≤ B) (h : ∀ᶠ v in cofinite, P v)
    (le : ∀ u v, P u → P v → f (u, v) ≤ B) :
    S.MeanLE (fun p => ∑ z ∈ S.degreeOne F p ×ˢ S.degreeOne F p, f z) (B * Module.finrank ℚ F) := by
  refine L.meanLE_of_mean (L.means.const_mul (L.field F).mean_card _) ((L.eventually_above h).mono fun p k _ => ?_) (mul_one _).le
  refine (Finset.sum_le_card_nsmul _ _ B fun z hz => le _ _ (k _ (L.mem_degreeOne.1 (Finset.mem_product.1 hz).1).1)
    (k _ (L.mem_degreeOne.1 (Finset.mem_product.1 hz).2).1)).trans ?_
  rw [Finset.card_product, nsmul_eq_mul', Nat.cast_mul, ← mul_assoc]
  gcongr
  exact (L.field F).card_le p

theorem exists_int_inner {x y : Place F → ℂ} (hx : ∃ C, ∀ v, ‖x v‖ ≤ C) (hy : ∃ C, ∀ v, ‖y v‖ ≤ C) {e : ℕ → Place F → ℝ}
    (sign : ∀ k, ∀ᶠ v in cofinite, e k v = 1 ∨ e k v = -1)
    (independent : Pairwise fun j k => S.Mean (fun p => S.inducedTrace (e j * e k) p ^ 2) 1)
    (int : ∀ k, ∃ m : ℤ, S.Mean (fun p => (S.inducedTrace (fun v => x v * e k v) p * conj (S.inducedTrace (fun v => y v * e k v) p)).re) m) :
    ∃ m : ℤ, S.Inner x y m := by
  classical
  let c (z : Place F × Place F) := (x z.1 * conj (y z.2)).re
  obtain ⟨C, C0, hC⟩ : ∃ C ≥ 0, ∀ z, |c z| ≤ C := ⟨max (hx.choose * hy.choose) 0, le_max_right .., fun z => le_max_of_le_left <|
    (Complex.abs_re_le_norm _).trans (norm_mul_le_of_le (hx.choose_spec _) ((Complex.norm_conj _).trans_le (hy.choose_spec _)))⟩
  have square (k) : S.Mean (S.inducedTrace (e k ^ 2)) 1 :=
    L.means.congr (L.field F).mean_card <| (L.eventually_above (sign k)).mono fun p h _ => by
      rw [inducedTrace, Finset.card_eq_sum_ones, Nat.cast_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      rcases h v (L.mem_degreeOne.1 hv).1 with k | k <;> simp [k]
  choose m mean using int
  replace mean (k) : S.Mean (fun p => ∑ z ∈ S.degreeOne F p ×ˢ S.degreeOne F p, c z * (e k z.1 * e k z.2)) (m k) :=
    L.means.congr (mean k) <| .of_forall fun p _ => by
      simp only [inducedTrace, map_sum, Finset.sum_mul_sum, Complex.re_sum, Finset.sum_product]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by simp [c]; ring
  have upper (k) : (m k : ℝ) ≤ C * Module.finrank ℚ F := L.le_of_meanLE (L.meanLE_pairs C0 (sign k) fun u v hu hv => by
    obtain ⟨a, b⟩ := abs_le.1 (hC (u, v))
    rcases hu with hu | hu <;> rcases hv with hv | hv <;> simp only [hu, hv] <;> linarith) (mean k)
  have lower (k) : -1 * (m k : ℝ) ≤ C * Module.finrank ℚ F := L.le_of_meanLE (L.meanLE_pairs (f := fun z => -1 * (c z * (e k z.1 * e k z.2)))
    C0 (sign k) fun u v hu hv => by
      obtain ⟨a, b⟩ := abs_le.1 (hC (u, v))
      rcases hu with hu | hu <;> rcases hv with hv | hv <;> simp only [hu, hv] <;> linarith)
    (L.means.congr (L.means.const_mul (mean k) (-1)) (.of_forall fun p _ => Finset.mul_sum ..))
  obtain ⟨n, -, many⟩ : ∃ n ∈ Finset.Icc ⌈-(C * Module.finrank ℚ F)⌉ ⌊C * Module.finrank ℚ F⌋, ∃ᶠ k in cofinite, m k = n :=
    (Finset.frequently_exists _).1 <| .of_forall fun k =>
      ⟨_, Finset.mem_Icc.2 ⟨Int.ceil_le.2 (by linarith [lower k]), Int.le_floor.2 (upper k)⟩, rfl⟩
  refine ⟨n, L.means.obtuse (c := c) (w := fun k z => e k z.1 * e k z.2 - if z.1 = z.2 then 1 else 0) (B := 4 * Module.finrank ℚ F)
    (frequently_cofinite_iff_infinite.1 many) (L.meanLE_pairs (sq_nonneg C) (sign 0) fun u v _ _ => sq_le_sq.2 ((hC _).trans (le_abs_self C)))
    (fun j k => ?_) fun k (hk : m k = n) => hk ▸ L.means.congr (mean k) (.of_forall fun p _ => ?_)⟩
  · obtain rfl | ne := eq_or_ne j k
    · rw [if_pos rfl]
      refine L.meanLE_pairs (by norm_num) (sign j) fun u v hu hv => ?_
      dsimp only
      rcases hu with hu | hu <;> rcases hv with hv | hv <;> simp only [hu, hv] <;> split_ifs <;> norm_num
    refine L.meanLE_of_mean (L.means.add (L.means.add (independent ne) (L.means.const_mul (L.means.add (square j) (square k)) (-1)))
      (L.field F).mean_card) (.of_forall fun p _ => le_of_eq ?_) (by rw [if_neg ne]; linarith)
    simp +contextual [inducedTrace, sub_mul, mul_sub, Finset.sum_product, sq, Finset.sum_mul_sum, mul_mul_mul_comm (e j _) (e j _), -Finset.sum_boole]
    ring
  · have diagonal : (∑ v ∈ S.degreeOne F p, x v * conj (y v)).re = ∑ v ∈ S.degreeOne F p, c (v, v) := Complex.re_sum ..
    rw [diagonal]
    simp [mul_sub, Finset.sum_product]

end ReciprocityAllWeights.Setting.Within
