import Gln.GaussianModel.RankTwo.Automorphic.Reflection.Continuation

noncomputable section
namespace Automorphic.Reflection
open NumberField Finset ComplexConjugate
variable {F : Type} [Field F] [NumberField F] {a b : Ideal (𝓞 F) → ℂ} {Z t H η κ B : ℝ} {p : ℕ} {𝔮 : Place F} {𝔫 𝔪 : Ideal (𝓞 F)}

attribute [local irreducible] ideals

theorem sum_inv_le {x y : ℝ} (pos : 0 < H) (le : x ≤ y) (s : Finset ℕ) (h : ∀ n ∈ s, H ≤ n ∧ Real.log n ∈ Set.Icc x y) :
    ∑ n ∈ s, (n : ℝ)⁻¹ ≤ H⁻¹ + (y - x) := by
  induction s using Finset.induction_on_max generalizing y with
  | empty => simp; linarith [inv_pos.2 pos]
  | insert n s lt ih =>
    rw [forall_mem_insert] at h
    rw [sum_insert fun m => (lt n m).false]
    obtain rfl | ⟨m, k⟩ := s.eq_empty_or_nonempty
    · simp; linarith [inv_anti₀ pos h.1.1]
    have l (m) (k : m ∈ s) : (m : ℝ) ≤ n - 1 := le_sub_iff_add_le.2 (mod_cast lt m k)
    have l' (m) (k : m ∈ s) := Real.log_le_log (pos.trans_le (h.2 m k).1) (l m k)
    have q := (pos.trans_le (h.2 m k).1).trans_le (l m k)
    have q' := pos.trans_le h.1.1
    have := Real.log_le_sub_one_of_pos (div_pos q q')
    rw [Real.log_div q.ne' q'.ne', sub_div, div_self q'.ne', one_div] at this
    linarith [ih ((h.2 m k).2.1.trans (l' m k)) fun m k => ⟨(h.2 m k).1, (h.2 m k).2.1, l' m k⟩, h.1.2.2]

def wt (𝔫 : Ideal (𝓞 F)) : ℝ := (𝔫.absNorm : ℝ)⁻¹

theorem wt_nonneg (𝔫 : Ideal (𝓞 F)) : 0 ≤ wt 𝔫 := by simp [wt]
theorem wt_mul : wt (𝔫 * 𝔪) = wt 𝔫 * wt 𝔪 := by simp [wt, mul_comm]

structure Small (a b : Ideal (𝓞 F) → ℂ) (Z t : ℝ) : Prop where
  one : 1 ≤ t
  count (n : ℕ) : #{𝔫 ∈ ideals F Z | 𝔫.absNorm = n} ≤ t
  harmonic : ∑ 𝔫 ∈ ideals F Z, wt 𝔫 ≤ t
  le : ∀ 𝔫 ∈ ideals F Z, ‖a 𝔫‖ ≤ t
  second : ∑ 𝔫 ∈ ideals F Z, ‖b 𝔫‖ ^ 2 * wt 𝔫 ≤ t
  fourth : ∑ 𝔪 ∈ ideals F Z, ∑ 𝔤 ∈ ideals F Z, ‖b (𝔤 * 𝔪)‖ ^ 4 * wt (𝔤 * 𝔪) ≤ t

theorem Small.interval (h : Small a b Z t) (pos : 0 < H) (n : 0 ≤ η) (x : ℝ) :
    ∑ 𝔫 ∈ ideals F Z with H ≤ 𝔫.absNorm ∧ |lg 𝔫 - x| ≤ η, wt 𝔫 ≤ t * (H⁻¹ + 2 * η) := by
  set s := {𝔫 ∈ ideals F Z | H ≤ 𝔫.absNorm ∧ |lg 𝔫 - x| ≤ η}
  have := zero_le_one.trans h.one
  grw [show 2 * η = x + η - (x - η) by ring, ← sum_inv_le pos (by linarith) (s.image Ideal.absNorm) (by simp [s, lg, abs_le]; grind), mul_sum]
  refine (sum_comp (fun n : ℕ => (n : ℝ)⁻¹) _).trans_le (sum_le_sum fun n _ => ?_)
  grw [nsmul_eq_mul, ← h.count n]; gcongr; exact filter_subset ..

def Far (p : ℕ) (H η κ : ℝ) : Prop := ∀ n m : ℕ, ¬p ∣ n → ¬p ∣ m → |Real.log m - Real.log n - κ| ≤ η → H ≤ n ∨ H ≤ m

theorem Small.pairs (h : Small a b Z t) (pos : 0 < H) (n : 0 ≤ η) : ∑ 𝔫 ∈ ideals F Z, ∑ 𝔪 ∈ ideals F Z,
    (if |lg 𝔪 - lg 𝔫 - κ| ≤ η ∧ (H ≤ 𝔫.absNorm ∨ H ≤ 𝔪.absNorm) then wt 𝔫 * wt 𝔪 else 0) ≤ 2 * t ^ 2 * (H⁻¹ + 2 * η) := by
  let f (κ) (𝔫 𝔪 : Ideal (𝓞 F)) := wt 𝔫 * if H ≤ 𝔪.absNorm ∧ |lg 𝔪 - (lg 𝔫 + κ)| ≤ η then wt 𝔪 else 0
  have := zero_le_one.trans h.one
  have le (κ) : ∑ 𝔫 ∈ ideals F Z, ∑ 𝔪 ∈ ideals F Z, f κ 𝔫 𝔪 ≤ t * (t * (H⁻¹ + 2 * η)) := by
    simp only [f, ← mul_sum, ← sum_filter]
    grw [sum_le_sum fun 𝔫 _ => mul_le_mul_of_nonneg_left (h.interval pos n (lg 𝔫 + κ)) (wt_nonneg 𝔫), ← sum_mul, h.harmonic]
  refine (sum_le_sum fun 𝔫 _ => sum_le_sum (g := fun 𝔪 => f κ 𝔫 𝔪 + f (-κ) 𝔪 𝔫) fun 𝔪 _ => ?_).trans ?_
  · have := mul_nonneg (wt_nonneg 𝔫) (wt_nonneg 𝔪)
    simp only [f, abs_le]; split_ifs <;> first | linarith | grind
  · simp only [sum_add_distrib]; linarith [le κ, sum_comm.trans_le (le (-κ))]

theorem mem_of_dvd (m : 𝔫 ∈ ideals F Z) (d : 𝔪 ∣ 𝔫) : 𝔪 ∈ ideals F Z := by
  rw [mem_ideals] at *
  exact ⟨ne_zero_of_dvd_ne_zero m.1 d, le_trans (mod_cast Nat.le_of_dvd (mod_cast norm_pos m.1) (map_dvd _ d)) m.2⟩

theorem mul_mem_ideals (n : 𝔫 ∈ ideals F Z) (m : 𝔪 ∈ ideals F Z) : 𝔫 * 𝔪 ∈ ideals F (Z ^ 2) := by
  rw [mem_ideals] at *
  exact ⟨mul_ne_zero n.1 m.1, by simpa [sq] using mul_le_mul n.2 m.2 (by simp) (n.2.trans' (by simp))⟩

theorem norm_char (ψ : Hecke F) (𝔫) : ‖ψ.χ 𝔫‖ ≤ 1 := by
  obtain rfl | n := eq_or_ne 𝔫 0
  · simp only [map_zero, norm_zero, zero_le_one]
  by_cases h : IsCoprime 𝔫 ψ.𝔪
  exacts [(ψ.norm_eq _ n h).le, by simp [ψ.eq_zero _ h]]

theorem total (X : Family 𝔮 B) : ∑ i, X.w i ≤ 2 := by
  have : ideals F 1 = {1} := by
    ext 𝔫; simp only [mem_ideals, Nat.cast_le_one, ne_eq, ← Ideal.absNorm_eq_zero_iff, mem_singleton, Ideal.one_eq_top, ← Ideal.absNorm_eq_one_iff]; omega
  simpa [this, -Ideal.one_eq_top] using X.sieve (Z := 1) 1 (by simpa using (GaussianFoundations.Ideles.one_lt_pnorm 𝔮).le)

theorem bilinear (X : Family 𝔮 B) (le : (Z ^ 2) ^ 2 ≤ pnorm 𝔮) (W : Ideal (𝓞 F) → Ideal (𝓞 F) → ℂ) : letI s := ideals F Z
    ∑ i, X.w i * ‖∑ 𝔫 ∈ s, ∑ 𝔪 ∈ s, W 𝔫 𝔪 * (conj ((X.ψ i).χ 𝔫) * (X.ψ i).χ 𝔪)‖ ^ 2 ≤
      2 * ∑ 𝔫 ∈ s, ∑ 𝔪 ∈ s, (∑ 𝔤 ∈ s, ‖W (𝔤 * 𝔫) (𝔤 * 𝔪)‖) ^ 2 + (∑ 𝔫 ∈ s, ∑ 𝔪 ∈ s, ‖W 𝔫 𝔪‖) ^ 2 / pnorm 𝔮 := by
  classical
  set s := ideals F Z
  simp only [← sum_product']
  have eq : (∑ i, X.w i * ‖∑ x ∈ s ×ˢ s, W x.1 x.2 * (conj ((X.ψ i).χ x.1) * (X.ψ i).χ x.2)‖ ^ 2 : ℝ) = ∑ x ∈ s ×ˢ s, ∑ y ∈ s ×ˢ s,
      W x.1 x.2 * conj (W y.1 y.2) * ∑ i, X.w i * ((X.ψ i).χ (y.1 * x.2) * conj ((X.ψ i).χ (x.1 * y.2))) := by
    push_cast; simp only [← Complex.mul_conj', map_sum, sum_mul_sum]; simp only [mul_sum]
    refine sum_comm.trans (sum_congr rfl fun x _ => sum_comm.trans (sum_congr rfl fun y _ => sum_congr rfl fun i _ => by simp; ring))
  have each (x) (m : x ∈ s ×ˢ s) (y) (n : y ∈ s ×ˢ s) :
      ‖W x.1 x.2 * conj (W y.1 y.2) * ∑ i, X.w i * ((X.ψ i).χ (y.1 * x.2) * conj ((X.ψ i).χ (x.1 * y.2)))‖ ≤
        2 * (if y.1 * x.2 = x.1 * y.2 then ‖W x.1 x.2‖ * ‖W y.1 y.2‖ else 0) + ‖W x.1 x.2‖ * ‖W y.1 y.2‖ / (pnorm 𝔮 : ℝ) := by
    rw [mem_product] at m n
    rw [norm_mul, norm_mul, Complex.norm_conj]; split_ifs with h
    · grw [norm_sum_le_of_le (n := X.w) _ fun i _ => by
        grw [norm_mul, norm_mul, Complex.norm_conj, norm_char, norm_char, Complex.norm_of_nonneg (X.nonneg i)]; simp, total X, mul_comm]
      exact le_add_of_nonneg_right (by positivity)
    · grw [X.orthogonal le (mul_mem_ideals n.1 m.2) (mul_mem_ideals m.1 n.2) h]; simp [div_eq_mul_inv]
  have := norm_sum_le_of_le _ fun x m => norm_sum_le_of_le _ (each x m)
  rw [← eq, Complex.norm_real] at this
  refine (Real.le_norm_self _).trans (this.trans ?_)
  clear this each eq
  simp only [sum_add_distrib, ← mul_sum _ _ (2 : ℝ), ← sum_div, sq, sum_mul_sum]
  gcongr 2 * ?_ + _
  simp only [← sum_product']; rw [← sum_filter]
  have := (sum_image_le_of_nonneg (s := (s ×ˢ s) ×ˢ s ×ˢ s)
    (f := fun x : (_ × _) × _ × _ => ‖W x.1.1 x.1.2‖ * ‖W x.2.1 x.2.2‖)
    (g := fun x => ((x.2.1 * x.1.1, x.2.1 * x.1.2), x.2.2 * x.1.1, x.2.2 * x.1.2)) fun _ _ => by positivity)
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity) (this.trans_eq ?_); swap
  · simp only [sum_product]
  clear this
  rintro ⟨⟨𝔫, 𝔪⟩, 𝔫', 𝔪'⟩ m
  simp only [mem_filter, mem_product] at m
  obtain ⟨n, g, ⟨g', rfl⟩, ⟨k, rfl⟩, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul (Dvd.intro _ m.2.symm)
  obtain rfl : 𝔪' = g' * k := mul_left_cancel₀ (mem_ideals.1 m.1.1.1).1 (by rw [← m.2]; ring)
  refine mem_image.2 ⟨((n, k), g, g'), ?_, by simp [mul_comm]⟩
  simp only [mem_product]
  exact ⟨⟨mem_of_dvd m.1.1.1 (dvd_mul_right ..), mem_of_dvd m.1.1.2 (dvd_mul_left ..)⟩, mem_of_dvd m.1.1.1 (dvd_mul_left ..), mem_of_dvd m.1.2.1 (dvd_mul_left ..)⟩

theorem cauchy {ι} (s : Finset ι) {w : ι → ℝ} (n : ∀ i, 0 ≤ w i) (f : ι → ℝ) : (∑ i ∈ s, w i * f i) ^ 2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, w i * f i ^ 2 :=
  sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun i _ => n i) (fun i _ => mul_nonneg (n i) (sq_nonneg _)) fun i _ => le_of_eq (by ring)

theorem Small.bilinear (h : Small a b Z t) (X : Family 𝔮 B) (one : 1 ≤ Z) (le : t ^ 10 * Z ^ 4 ≤ pnorm 𝔮) (n : 0 ≤ η) (small : η ≤ (t ^ 20)⁻¹)
    (far : Far p (t ^ 20) η κ) {W : Ideal (𝓞 F) → Ideal (𝓞 F) → ℂ} (bound : ∀ 𝔫 𝔪, ‖W 𝔫 𝔪‖ ≤ 2 * t * ‖b 𝔪‖ * √(wt 𝔫 * wt 𝔪))
    (near : ∀ 𝔫 𝔪, W 𝔫 𝔪 ≠ 0 → |lg 𝔪 - lg 𝔫 - κ| ≤ η ∧ ¬p ∣ 𝔫.absNorm ∧ ¬p ∣ 𝔪.absNorm) :
    ∑ i, X.w i * ‖∑ 𝔫 ∈ ideals F Z, ∑ 𝔪 ∈ ideals F Z, W 𝔫 𝔪 * (conj ((X.ψ i).χ 𝔫) * (X.ψ i).χ 𝔪)‖ ≤ 11 / t ^ 2 := by
  have pos := one_pos.trans_le h.one
  have w := wt_nonneg (F := F)
  have each (𝔫) (n : 𝔫 ∈ ideals F Z) (𝔪) (m : 𝔪 ∈ ideals F Z) : (∑ 𝔤 ∈ ideals F Z, ‖W (𝔤 * 𝔫) (𝔤 * 𝔪)‖) ^ 2 ≤
      4 * t ^ 14 * (if |lg 𝔪 - lg 𝔫 - κ| ≤ η ∧ (t ^ 20 ≤ 𝔫.absNorm ∨ t ^ 20 ≤ 𝔪.absNorm) then wt 𝔫 * wt 𝔪 else 0) +
        4 / t ^ 7 * (wt 𝔫 * ∑ 𝔤 ∈ ideals F Z, ‖b (𝔤 * 𝔪)‖ ^ 4 * wt (𝔤 * 𝔪)) := by
    have := w 𝔫; have := w 𝔪
    split_ifs with k
    · have l (𝔤) : ‖W (𝔤 * 𝔫) (𝔤 * 𝔪)‖ ≤ 2 * t * √(wt 𝔫 * wt 𝔪) * (wt 𝔤 * ‖b (𝔤 * 𝔪)‖) := (bound ..).trans_eq <| by
        rw [wt_mul, wt_mul, mul_mul_mul_comm (wt 𝔤), Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self (w 𝔤)]; ring
      have am (x : ℝ) : x ^ 2 ≤ t ^ 10 + x ^ 4 / t ^ 10 := by field_simp; nlinarith [sq_nonneg (x ^ 2 - t ^ 10), sq_nonneg (x * t ^ 5)]
      have l' : ∑ 𝔤 ∈ ideals F Z, wt 𝔤 * ‖b (𝔤 * 𝔪)‖ ^ 2 ≤ t * t ^ 10 + (∑ 𝔤 ∈ ideals F Z, ‖b (𝔤 * 𝔪)‖ ^ 4 * wt 𝔤) / t ^ 10 := by
        nth_grw 1 [← h.harmonic]; rw [sum_mul, sum_div, ← sum_add_distrib]
        exact sum_le_sum fun 𝔤 _ => (mul_le_mul_of_nonneg_left (am _) (w 𝔤)).trans_eq (by ring)
      have nn := (sum_nonneg fun 𝔤 _ => mul_nonneg (w 𝔤) (sq_nonneg _)).trans l'
      grw [sum_le_sum fun 𝔤 _ => l 𝔤, ← mul_sum, mul_pow, cauchy _ w, mul_le_mul_of_nonneg_left l' (sum_nonneg fun _ _ => w _), mul_le_mul_of_nonneg_right h.harmonic nn,
        mul_pow, Real.sq_sqrt (by positivity)]
      simp only [wt_mul, ← mul_assoc, ← sum_mul]; apply le_of_eq; field_simp; ring
    · rw [sum_eq_zero fun 𝔤 g => norm_eq_zero.2 (not_not.1 fun z => k ?_)]
      · rw [zero_pow two_ne_zero, mul_zero, zero_add]
        exact mul_nonneg (by positivity) (mul_nonneg (w _) (sum_nonneg fun _ _ => mul_nonneg (by positivity) (w _)))
      obtain ⟨l, c, d⟩ := near _ _ z
      rw [mem_ideals] at g n m
      rw [logAbsNorm_mul g.1 n.1, logAbsNorm_mul g.1 m.1, add_sub_add_left_eq_sub] at l
      exact ⟨l, far _ _ (fun x => c (by simpa using x.mul_left _)) (fun x => d (by simpa using x.mul_left _)) l⟩
  have s₀ : 0 ≤ ∑ i ∈ ideals F Z, wt i := sum_nonneg fun _ _ => w _
  have main := sum_le_sum fun 𝔫 n => sum_le_sum (each 𝔫 n)
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul] at main
  grw [h.pairs (by positivity) n, h.fourth, h.harmonic, small] at main
  have first : ∑ 𝔪 ∈ ideals F Z, wt 𝔪 * ‖b 𝔪‖ ≤ t := le_of_pow_le_pow_left₀ two_ne_zero pos.le <| by
    grw [cauchy _ w]; simp only [mul_comm (wt _)]; grw [h.second, h.harmonic, sq]
  have crude : ∑ 𝔫 ∈ ideals F Z, ∑ 𝔪 ∈ ideals F Z, ‖W 𝔫 𝔪‖ ≤ 2 * t * Z ^ 2 * (t * t) := by
    have l (𝔫) (m : 𝔫 ∈ ideals F Z) : √(wt 𝔫) ≤ Z * wt 𝔫 := by
      rw [mem_ideals] at m
      have := norm_pos m.1
      rw [wt, Real.sqrt_le_left (by positivity)]; field_simp; nlinarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg' h.harmonic first (sum_nonneg fun _ _ => mul_nonneg (w _) (norm_nonneg _)) pos.le) (by positivity))
    rw [sum_mul_sum]; simp only [mul_sum]; gcongr with 𝔫 n 𝔪 m
    have := w 𝔫
    grw [bound, Real.sqrt_mul this, l _ n, l _ m]; linarith
  have l : (Z ^ 2) ^ 2 ≤ pnorm 𝔮 := by grw [← le, ← h.one]; linarith
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ((cauchy _ X.nonneg _).trans ?_)
  grw [mul_le_mul_of_nonneg_right (total X) (sum_nonneg fun i _ => mul_nonneg (X.nonneg i) (sq_nonneg _)), Reflection.bilinear X l, main, crude, ← le]
  field_simp; linarith [h.one]

end Automorphic.Reflection
