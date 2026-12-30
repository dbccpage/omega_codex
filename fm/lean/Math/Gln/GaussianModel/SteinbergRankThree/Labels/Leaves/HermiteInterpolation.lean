import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.CoefficientFields
import Mathlib.Algebra.Polynomial.Taylor

noncomputable section

namespace SteinbergRankThree.Hermite
open Half Polynomial Finset

variable {β : Type} [Fintype β] {s : Finset β} {R : Type} [CommRing R] [IsDomain R]

omit [Fintype β] in
theorem exists_pow_mem [DecidableEq β] (n : s.Nonempty) {x : β → R} (i : x.Injective) :
    ∃ D ≠ (0 : R), ∀ k, C (D ^ k) ∈ Ideal.span ((fun b => (∏ c ∈ s.erase b, (X - C (x c))) ^ k) '' s) := by
  let G b : R[X] := ∏ c ∈ s.erase b, (X - C (x c))
  have m {b} (h : b ∈ s) : G b ∈ Ideal.span (G '' s) := Ideal.subset_span ⟨b, h, rfl⟩
  obtain ⟨b, hb⟩ := n
  have h : C (∏ b ∈ s, (G b).eval (x b)) ∈ Ideal.span (G '' s) := by
    have d : G b ∣ ∏ b ∈ s, (C ((G b).eval (x b)) - G b) :=
      (prod_dvd_prod_of_subset _ _ _ (erase_subset ..)).trans (prod_dvd_prod_of_dvd _ _ fun _ _ => dvd_sub_comm.1 X_sub_C_dvd_sub_C_eval)
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_of_dvd _ d (m hb)), map_prod, map_prod, map_prod]
    exact prod_congr rfl fun c h => by rw [map_sub, Ideal.Quotient.eq_zero_iff_mem.2 (m h), sub_zero]
  obtain ⟨c, e⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' _).1 h
  refine ⟨(∏ b ∈ s, (G b).eval (x b)) ^ (#s + 1), pow_ne_zero _ (prod_ne_zero_iff.2 fun b _ => ?_), fun k => ?_⟩
  · simp [G, eval_prod, prod_eq_zero_iff, sub_eq_zero, i.eq_iff]
  obtain _ | k := k
  · exact Ideal.subset_span ⟨b, hb, by simp⟩
  rw [← pow_mul, map_pow, ← e]
  refine Ideal.pow_mem_of_pow_mem _ (Ideal.span_le.2 ?_ (Ideal.sum_pow_mem_span_pow s _ k)) (by nlinarith)
  rintro _ ⟨b, h, rfl⟩
  simp only [smul_eq_mul, mul_pow]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨b, h, rfl⟩)

theorem exists_combination (n : s.Nonempty) {x : β → R} (i : x.Injective) : ∃ D ≠ (0 : R), ∀ (k) (L : R[X] →ₗ[R] R),
    (∀ p, (∏ b ∈ s, (X - C (x b))) ^ k ∣ p → L p = 0) →
      ∃ u : β → Fin k → R, (∀ b ∉ s, u b = 0) ∧ ∀ p, D ^ k * L p = ∑ b, ∑ e, u b e * (taylor (x b) p).coeff e := by
  classical
  obtain ⟨D, z, h⟩ := exists_pow_mem n i
  refine ⟨D, z, fun k L l => ?_⟩
  suffices ∀ q, ∃ u : β → Fin k → R, (∀ b ∉ s, u b = 0) ∧ ∀ p, L (q * C (D ^ k) * p) = ∑ b, ∑ e, u b e * (taylor (x b) p).coeff e by
    simpa only [one_mul, ← smul_eq_C_mul, map_smul, smul_eq_mul] using this 1
  replace h := h k
  generalize C (D ^ k) = g at h
  induction h using Submodule.span_induction with
  | zero => exact fun _ => ⟨0, by simp⟩
  | smul a g _ h => exact fun q => by simpa only [smul_eq_mul, mul_assoc] using h (q * a)
  | add f g _ _ a b =>
    intro q
    obtain ⟨⟨u, z, a⟩, v, z', b⟩ := And.intro (a q) (b q)
    exact ⟨u + v, fun b h => by simp [z b h, z' b h], by simp [mul_add, add_mul, a, b, sum_add_distrib]⟩
  | mem g m =>
    obtain ⟨b, m, e⟩ := m
    refine fun q => ⟨Pi.single b fun e => L (q * g * (X - C (x b)) ^ e.1), fun c h => Pi.single_eq_of_ne (by grind) _, fun p => ?_⟩
    rw [sum_eq_single b (by simp +contextual) (by simp), Pi.single_eq_same]
    have d : X ^ k ∣ taylor (x b) p - ∑ e ∈ range k, (taylor (x b) p).coeff e • X ^ e := X_pow_dvd_iff.2 fun d l => by simp [l]
    replace d := map_dvd (aeval (X - C (x b))) d
    simp only [map_sub, map_sum, map_smul, map_pow, aeval_X] at d
    rw [show aeval (X - C (x b)) (taylor (x b) p) = p by simp [← comp_eq_aeval, taylor_apply, comp_assoc]] at d
    have z := l _ (.trans (by rw [← e, ← mul_pow, prod_erase_mul _ _ m]) (mul_dvd_mul (dvd_mul_left g q) d))
    simp only [mul_sub, mul_sum, map_sub, map_sum, sub_eq_zero, mul_smul_comm, map_smul] at z
    rw [z, sum_range]; simp only [smul_eq_mul, mul_comm]

variable [Datum]

theorem exists_weights {𝕜 : Coef} {x : β → Cl} {π : Cl} {r τ : ℝ} (n : s.Nonempty) (i : x.Injective) (hx : ∀ b, x b ∈ 𝕜 ∧ ‖x b‖ ≤ ‖π‖)
    (hπ : π ∈ 𝕜.int) (e : ‖π‖ = r * τ) (hr : 0 < r) (p : 0 < τ) (l : τ ≤ 1) : ∃ C : ℝ, 0 ≤ C ∧ ∀ k w d, 0 < w → d + w ≤ #s * k →
      ∃ u : β → Fin k → Cl, (∀ b e, u b e ∈ 𝕜 ∧ ‖u b e‖ ≤ C ^ k) ∧ (∀ b ∉ s, u b = 0) ∧
        letI Λ (a : ℕ) := ∑ b, ∑ e, u b e * (x b ^ (a - e) * a.choose e)
        Λ d = 1 ∧ ∀ a ≠ d, ‖Λ a‖ ≤ r ^ a / r ^ d * τ ^ w := by
  have pos : 0 < ‖π‖ := by rw [e]; positivity
  have z := norm_pos_iff.1 pos
  have one : ‖π‖ ≤ 1 := hπ.2
  let y b : 𝕜.int := ⟨x b / π, div_mem (hx b).1 hπ.1, show ‖x b / π‖ ≤ 1 by rw [norm_div, div_le_one pos]; exact (hx b).2⟩
  obtain ⟨D, z', h⟩ := exists_combination n (x := y) fun a b e => i ((div_left_inj' z).1 (congrArg Subtype.val e))
  replace z' : (D : Cl) ≠ 0 := by simpa using z'
  refine ⟨(‖(D : Cl)‖ * ‖π‖ ^ #s)⁻¹, by positivity, fun k w d hw hd => ?_⟩
  let g := (∏ b ∈ s, (X - C (y b))) ^ k
  have m : g.Monic := (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _).pow k
  obtain ⟨u, o, h⟩ := h k (lcoeff _ d ∘ₗ modByMonicHom g) fun p d => by simp [(modByMonic_eq_zero_iff_dvd m).2 d]
  have low {a} (l : a < d + w) : X ^ a %ₘ g = X ^ a := (modByMonic_eq_self_iff m).2 <| degree_lt_degree <| by
    simp only [g, natDegree_pow, natDegree_X, natDegree_finsetProd_X_sub_C_eq_card]; linarith
  have key (a : ℕ) : ∑ b, ∑ e, u b e * π ^ e.1 / (D ^ k * π ^ d) * (x b ^ (a - e) * a.choose e) = π ^ a / π ^ d * (X ^ a %ₘ g).coeff d := by
    have c := congrArg Subtype.val (h (X ^ a))
    simp only [LinearMap.comp_apply, modByMonicHom_apply, lcoeff_apply, taylor_X_pow, coeff_X_add_C_pow] at c
    push_cast at c
    rw [← mul_div_cancel_left₀ ((X ^ a %ₘ g).coeff d : Cl) (pow_ne_zero k z'), c]
    simp only [sum_div, mul_sum]
    refine sum_congr rfl fun b _ => sum_congr rfl fun e _ => ?_
    obtain l | l := lt_or_ge a e
    · simp [Nat.choose_eq_zero_of_lt l]
    · rw [← pow_sub_mul_pow π l]; simp only [y, div_pow]; field_simp
  refine ⟨fun b e => u b e * π ^ e.1 / (D ^ k * π ^ d), fun b e => ⟨?_, ?_⟩, fun b h => by ext; simp [o b h], ?_, fun a ne => ?_⟩
  · exact div_mem (mul_mem (u b e).2.1 (pow_mem hπ.1 _)) (mul_mem (pow_mem D.2.1 _) (pow_mem hπ.1 _))
  · simp only [norm_div, norm_mul, norm_pow]
    rw [inv_pow, ← one_div, mul_pow, ← pow_mul]
    refine div_le_div₀ zero_le_one ((mul_le_of_le_one_left (by positivity) (show ‖(u b e : Cl)‖ ≤ 1 from (u b e).2.2)).trans
      (pow_le_one₀ pos.le one)) (by positivity) ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one pos.le one (by omega)) (by positivity)
  · simp [key, low (Nat.lt_add_of_pos_right hw), z]
  simp only [key]
  obtain k | k := lt_or_ge a (d + w)
  · simp only [low k, coeff_X_pow, ne.symm, ↓reduceIte]; simp; positivity
  rw [norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) ((X ^ a %ₘ g).coeff d).2.2).trans ?_
  rw [norm_div, norm_pow, norm_pow, e, mul_pow, mul_pow, mul_div_mul_comm]
  gcongr
  rw [div_le_iff₀' (by positivity), ← pow_add]; exact pow_le_pow_of_le_one p.le l k

end SteinbergRankThree.Hermite
