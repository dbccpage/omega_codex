import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.ThickBoxes.Defs

namespace SteinbergRankThree.Coordinates.Many.Thick
open MvPowerSeries Finset NumberField

variable {R S P : Type} [CommRing R] {g : R →+* ℂ} {r a b : ℝ} {f f' : Series R}

variable (g r) in
def Grows (f : Series R) (a : ℝ) : Prop :=
  ∀ (ψ : Series R) (c : ℝ), (∀ n, ‖g (coeff n ψ)‖ ≤ c * r ^ n.degree) → ∀ n, ‖g (coeff n (f * ψ))‖ ≤ a * c * r ^ n.degree

theorem Grows.one : Grows g r 1 1 := fun _ _ h => by simpa using h

theorem Grows.mul (h : Grows g r f a) (k : Grows g r f' b) : Grows g r (f * f') (a * b) := fun ψ c l => by
  simpa only [mul_assoc] using h _ _ (k ψ c l)

theorem Grows.prod {ι : Type} {f : ι → Series R} {a : ι → ℝ} (s : Finset ι) (h : ∀ i, Grows g r (f i) (a i)) : Grows g r (∏ i ∈ s, f i) (∏ i ∈ s, a i) :=
  prod_hom_rel .one fun i _ _ => (h i).mul

theorem Grows.pow (h : Grows g r f a) (n : ℕ) : Grows g r (f ^ n) (a ^ n) := by simpa using Grows.prod (range n) fun _ => h

theorem norm_coeff_X_mul (hr : 0 < r) (ha : 0 ≤ a) {n} (h : ∀ k, k.degree < n.degree → ‖g (coeff k f)‖ ≤ a * r ^ k.degree) (i) :
    ‖g (coeff n (X i * f))‖ ≤ a * r ^ n.degree / r := by
  rw [X, coeff_monomial_mul]; split_ifs with l
  · obtain ⟨k, rfl⟩ := exists_add_of_le l
    simp only [add_tsub_cancel_left, one_mul, map_add, Finsupp.degree_single]
    exact (h k (by simp)).trans_eq (by field_simp; ring)
  · simp only [map_zero, norm_zero]; positivity

theorem Grows.X (hr : 1 ≤ r) (i) : Grows g r (X i) 1 := fun ψ c h n => by
  have p : 0 ≤ c := by simpa using (norm_nonneg _).trans (h 0)
  rw [one_mul]; exact (norm_coeff_X_mul (by positivity) p (fun k _ => h k) i).trans (div_le_self (by positivity) hr)

theorem Grid.grows (𝒢 : Grid R S) {s j u} {U B : ℝ} (e : f = C u * (1 - 𝒢.slide s j * f)) (pU : 0 < U) (hu : ‖g u‖ ≤ U)
    (hB : ∀ k, ‖g (𝒢.vel s k j)‖ ≤ B) : Grows g (2 * U * (1 + 3 * B)) f (2 * U) := fun ψ c h n => by
  have p : 0 ≤ c := by simpa using (norm_nonneg _).trans (h 0)
  have q := (norm_nonneg _).trans (hB 0)
  have e : f * ψ = C u * (ψ - 𝒢.slide s j * (f * ψ)) := by linear_combination ψ * e
  generalize f * ψ = χ at e
  induction n using (measure Finsupp.degree).wf.induction with | _ n ih
  have k := norm_coeff_X_mul (n := n) (by positivity) (by positivity) ih
  rw [e, coeff_C_mul, Grid.slide, add_mul, sum_mul]
  simp only [mul_assoc (C _), map_sub, map_add, map_sum, coeff_C_mul, map_mul, norm_mul]
  grw [hu, norm_sub_le, norm_add_le, h, k, norm_sum_le_of_le _ fun i _ => norm_mul_le_of_le (hB i) (k _)]
  apply le_of_eq; simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp; ring

theorem house_fractions_le {F : Type} [Field F] [NumberField F] (𝒢 : Grid (𝓞 F) S) {φ : S → Fin 3 → P → Series (𝓞 F)} {U B : ℝ} (hU : 1 ≤ U)
    (e : ∀ s j p, ∃ u : 𝓞 F, house (u : F) ≤ U ∧ φ s j p = C u * (1 - 𝒢.slide s j * φ s j p)) (hB : ∀ s k j, house (𝒢.vel s k j : F) ≤ B) (n H T s r u) :
    house (fractions φ n H T s r u : F) ≤ (2 * U * (1 + 3 * B)) ^ (3 * (n + H + T)) := by
  have q := (house_nonneg _).trans (hB s 0 0)
  have l : 2 * U ≤ 2 * U * (1 + 3 * B) := by nlinarith
  have o : 1 ≤ 2 * U := by linarith
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun g => ?_
  have k (j p) : Grows (g.comp (algebraMap (𝓞 F) F)) (2 * U * (1 + 3 * B)) (φ s j p) (2 * U) :=
    let ⟨u, a, b⟩ := e s j p
    𝒢.grows b (by positivity) ((norm_embedding_le_house _ g).trans a) fun k => (norm_embedding_le_house _ g).trans (hB s k j)
  have := ((Grows.prod univ fun k => (Grows.X (o.trans l) (.inr k)).pow (u.2 k)).mul (.prod univ fun j => (k j (u.1 j).1).pow ((u.1 j).2 + 1))) 1 1
    (fun n => by rw [coeff_one, one_mul]; refine le_trans ?_ (one_le_pow₀ (o.trans l)); split_ifs <;> simp) (exps r)
  simp only [mul_one, one_pow, prod_const_one, one_mul, prod_pow_eq_pow_sum] at this
  refine this.trans (le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) l _) (by positivity)) ?_)
  rw [← pow_add]; refine pow_le_pow_right₀ (o.trans l) ?_
  simp only [Finsupp.degree_eq_sum, Fintype.sum_sum_type, Fin.sum_univ_three, exps_inl, exps_inr]; omega

end SteinbergRankThree.Coordinates.Many.Thick
