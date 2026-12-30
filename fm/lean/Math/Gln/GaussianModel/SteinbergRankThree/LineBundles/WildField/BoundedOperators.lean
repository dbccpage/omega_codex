import Gln.GaussianModel.SteinbergRankThree.LineBundles.WildField.FactorExchanges.ExchangesEmbeddings

noncomputable section

namespace SteinbergRankThree.Bundles

open GaussianFoundations Maass RankTwoForms Equiv Set

variable {K : Lin} [Tensor K] [ValuedField K] [Datum] {θ a : Bop K} {g : Perm Site} {H U : Set Site}

def Exchanges (θ : Bop K) (g : Perm Site) (a : Bop K) (H U : Set Site) : Prop := ∀ k k' : Perm Site,
  (∀ s ∈ U, k s = s ∧ k' s = g s) → (∀ s ∈ H, k s = k' s) → θ.On (k '' H)ᶜ → θ * k • a = k' • a * θ

theorem exists_exchanges [SaturatedField K] (g : Perm Site) {R : Set Site} (c : R.Countable) (f : ∀ s ∈ R, g s = s) {α : Type} [Finite α]
    (a : α → Bop K) {H U : α → Set Site} (h : ∀ i, (H i).Countable) (u : ∀ i, (U i).Countable) (d : ∀ i, Disjoint (H i) (U i))
    (o : ∀ i, (a i).On (H i ∪ U i)) : ∃ θ : (Bop K)ˣ, ‖θ.1‖ ≤ 1 ∧ θ.1.On Rᶜ ∧ ∀ i, Exchanges θ g (a i) (H i) (U i) := by
  have v := c.union (countable_iUnion u)
  set V := R ∪ ⋃ i, U i
  have l (i) : U i ⊆ V := (subset_iUnion U i).trans subset_union_right
  choose p fix off using fun i => exists_copy (u i) (h i) (v.union (v.image g)) (d i).symm
  have w := countable_iUnion fun i => (h i).image (p i)
  have ⟨x, y⟩ := disjoint_union_left.1 (disjoint_iUnion_right.2 off)
  obtain ⟨q, qV, qW⟩ := Site.exists_glue₂ v w g 1 x (by rwa [Perm.coe_one, image_id])
  obtain ⟨θ, n, -, o', e⟩ := exists_integral_swap (g := q) (c.union w) (fun s m => m.elim (fun m => (qV s (.inl m)).trans (f s m)) (qW s)) fun i => p i • a i
  refine ⟨θ, n, o'.mono (by simp), fun i k k' hU hH o'' => ?_⟩
  obtain ⟨T, sub, t, oT⟩ := (o'.inter o'').exists_countable
  have mW {s} (m : s ∈ H i) : p i s ∈ ⋃ i, p i '' H i := mem_iUnion.2 ⟨i, s, m, rfl⟩
  obtain ⟨m, m₁, m₂⟩ := Site.exists_glue₂ ((h i).image (p i)) (t.union ((u i).union ((u i).image g))) (k * (p i)⁻¹) 1
    (disjoint_union_right.2 ⟨disjoint_left.2 fun _ ⟨s, m, e⟩ n => (sub n).1 (.inr (e ▸ mW m)),
      (off i).symm.mono_right (union_subset_union (l i) (image_mono (l i)))⟩) (disjoint_left.2 <| by
        rintro _ ⟨_, ⟨s, m, rfl⟩, rfl⟩ ⟨x, n | n | ⟨x, n, rfl⟩, e⟩ <;> simp at e
        · exact (sub n).2 ⟨s, m, e.symm⟩
        · exact disjoint_left.1 (d i) m (k.injective ((hU x n).1.trans e) ▸ n)
        · exact disjoint_left.1 (d i) m (k'.injective ((hU x n).2.trans (e.trans (hH s m))) ▸ n))
  have := congrArg (m • ·) (e i)
  simp only [smul_mul', oT.fixed fun s n => m₂ s (.inl n), smul_smul] at this
  convert this using 2 <;> refine (o i).congr ?_ <;> rintro s (n | n)
  · simp [m₁ _ ⟨s, n, rfl⟩]
  · simp [fix i s n, m₂ s (.inr (.inl n)), hU s n]
  · simp [qW _ (mW n), m₁ _ ⟨s, n, rfl⟩, hH s n]
  · simp [fix i s n, qV s (l i n), m₂ _ (.inr (.inr ⟨s, n, rfl⟩)), hU s n]

open Bop (power) in
theorem eventually_integral (a : Bop K) : ∀ᶠ n : ℕ in Filter.atTop, ‖(power K 1).1 ^ n * a‖ ≤ 1 :=
  ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (power K 1).1) (by
    simpa [Real.rpow_neg_one] using inv_lt_one_of_one_lt₀ Bop.one_lt)).mul_const a).norm.eventually_le_const (by simp)

theorem norm_power_le (n : ℕ) : ‖(Bop.power K 1).1 ^ n‖ ≤ 1 :=
  (norm_pow_le ..).trans (pow_le_one₀ (norm_nonneg _) (by simpa [Real.rpow_neg_one] using inv_le_one_of_one_le₀ Bop.one_lt.le))

theorem exists_extend {R : Type*} [Ring R] (κ : Bop K → R) (one : κ 1 = 1) (add : ∀ {a b}, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → κ (a + b) = κ a + κ b)
    (mul : ∀ {a b}, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → κ (a * b) = κ a * κ b) (u : IsUnit (κ (Bop.power K 1))) : ∃ φ : Bop K →+* R, ∀ a, ‖a‖ ≤ 1 → φ a = κ a := by
  have int := norm_power_le (K := K)
  have ev := eventually_integral (K := K)
  have c (n : ℕ) (a) := ((Bop.on_power (K := K) ∅ 1).central a).pow_left n
  generalize (Bop.power K 1).1 = z at *
  replace u (n : ℕ) : IsUnit (κ (z ^ n)) := by
    induction n with
    | zero => simp [one]
    | succ n h => rw [pow_add, mul (int _) (int _)]; exact h.mul (by simpa)
  have (a : Bop K) : ∃ r, ∀ n, ‖z ^ n * a‖ ≤ 1 → κ (z ^ n) * r = κ (z ^ n * a) := by
    obtain ⟨m, h⟩ := (ev a).exists
    refine ⟨(u m).unit⁻¹ * κ (z ^ m * a), fun n k => (u m).mul_right_injective ?_⟩
    beta_reduce
    rw [← mul_assoc, ← mul (int _) (int _), c m, mul (int _) (int _), mul_assoc, ← mul_assoc (κ (z ^ m)), IsUnit.mul_val_inv, one_mul,
      ← mul (int _) h, ← mul (int _) k, (c n _).left_comm]
  choose φ e using this
  have same (a : Bop K) (h : ‖a‖ ≤ 1) : φ a = κ a := by simpa [one, h] using e a 0
  refine ⟨.mk' ⟨⟨φ, by simp [same, one]⟩, fun a b => ?_⟩ fun a b => ?_, same⟩
  · obtain ⟨n, x, y⟩ := ((ev a).and (ev b)).exists
    have q : z ^ (n + n) * (a * b) = z ^ n * a * (z ^ n * b) := by rw [pow_add, (c n a).mul_mul_mul_comm]
    refine (u (n + n)).mul_right_injective ?_
    dsimp
    rw [e _ _ (by grw [q, norm_mul_le, x, y, one_mul]), q, mul x y, ← e b n y, ← mul_assoc, ← mul x (int _), ← c n, mul (int _) x, ← e a n x,
      pow_add, mul (int _) (int _)]; simp only [mul_assoc]
  · obtain ⟨n, x, y, w⟩ := ((ev a).and ((ev b).and (ev (a + b)))).exists
    exact (u n).mul_right_injective (by dsimp; rw [e _ n w, mul_add, mul_add, e _ n x, e _ n y, add x y])

end SteinbergRankThree.Bundles
