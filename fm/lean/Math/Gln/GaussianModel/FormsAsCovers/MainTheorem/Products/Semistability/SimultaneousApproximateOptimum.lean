import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Semistability.ConvexMinimiser

namespace FormsAsCovers.Summit.Products.Profiles

variable {B γ ρ : ℝ}

theorem exists_flat {Z : Type*} {f b : Z → ℝ} {n : ℕ} {z₀ : Z} (big : 1 ≤ ρ) (hn : B + γ < n * γ) (low : ∀ z, 0 ≤ f z) (small : ρ ^ n * f z₀ ≤ γ)
    (range : ∀ z, b z₀ ≤ b z + B) : ∃ i < n, ∀ m, (∀ z, m ≤ ρ ^ (i + 1) * f z + b z) → ∀ z, m ≤ ρ ^ i * f z + b z + γ := by
  by_contra! h
  have k i : i ≤ n → ∃ z, ρ ^ (n - i) * f z + b z + i * γ ≤ b z₀ + γ := by
    induction i with
    | zero => exact fun _ => ⟨z₀, by simp; linarith⟩
    | succ i ih =>
      intro l
      obtain ⟨z, k⟩ := ih (by omega)
      obtain ⟨m, a, y, c⟩ := h (n - (i + 1)) (by omega)
      rw [show n - (i + 1) + 1 = n - i by omega] at a
      exact ⟨y, by push_cast; linarith [a z]⟩
  obtain ⟨z, l⟩ := k n le_rfl
  linarith [range z, mul_nonneg (pow_nonneg (zero_le_one.trans big) (n - n)) (low z)]

theorem exists_slice {𝓢 : Profiles} {C : Type*} [Nonempty C] [Nonempty 𝓢.Ψ] {g : C → 𝓢.Ψ → ℝ} {t β : ℝ} (h : ∀ x, 𝓢.Concave (g x)) (low : ∀ x ψ, B ≤ g x ψ)
    (tp : 0 < t) (βp : 0 < β) : ∃ x, 𝓢.Slice β fun χ => ∀ y ψ, g x χ ≤ g y ψ + t := by
  have least (z : C × 𝓢.Ψ) := ciInf_le (f := g.uncurry) ⟨B, Set.forall_mem_range.2 fun _ => low ..⟩ z
  obtain ⟨⟨x, ψ⟩, near⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ z, g.uncurry z) (mul_pos tp βp))
  change ∀ z, ⨅ z, g.uncurry z ≤ _ at least
  generalize ⨅ z, g.uncurry z = m at least near
  simp only [Function.uncurry, Prod.forall] at least near
  exact ⟨x, _, ((h x).add (.const (-m))).mul (inv_nonneg.2 tp.le), fun χ => mul_nonneg (by positivity) (by linarith [least x χ]),
    ⟨ψ, (inv_mul_le_iff₀ tp).2 (by linarith)⟩, fun χ u y ψ => by linarith [(inv_mul_le_iff₀ tp).1 u, least y ψ]⟩

theorem exists_plateau.{u} (B : ℝ) (pos : 0 < γ) (big : 1 ≤ ρ) : ∃ K ≥ 1, ∀ {𝓢 : Profiles} {q} {C : Type u} [Nonempty C] {a : C → 𝓢.Ψ → ℝ} {b : C → ℝ} {A : ℝ},
    𝓢.Slice (1 / 2) q → (∀ x, 𝓢.Concave (a x)) → (∀ x ψ, |a x ψ| ≤ A) → (∀ x y, b x ≤ b y + B) → ∃ M ∈ Set.Icc 1 K, ∀ {p : C → 𝓢.Ψ → ℝ}, (∀ x, 𝓢.Concave (p x)) →
    (∀ x ψ, |p x ψ| ≤ γ) → ∀ t ∈ Set.Ioc 0 γ, ∀ β > 0, ∃ x, 𝓢.Slice β fun χ =>
      q χ ∧ ∀ y, ρ * M * a x χ + b x + p x χ ≤ ρ * M * a y χ + b y + p y χ + t ∧ M * a x χ + b x ≤ M * a y χ + b y + 4 * γ := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((B + γ) / γ)
  refine ⟨ρ ^ n, one_le_pow₀ big, fun {𝓢 q C ne a b A} s h bound range => ?_⟩
  obtain ⟨e, k, nonneg, ⟨ψ, start⟩, good⟩ := s
  have : Nonempty 𝓢.Ψ := ⟨ψ⟩
  have x₀ := ne.some
  obtain ⟨Λ, eq⟩ : ∃ Λ, Λ = 4 * A + 2 * B + 10 * γ := ⟨_, rfl⟩
  have Λp : 0 < Λ := by linarith [(abs_nonneg _).trans (bound x₀ ψ), range x₀ x₀]
  obtain ⟨c, f, hf, low, z₀, small⟩ : ∃ (c : ℝ) (f : C × 𝓢.Ψ → ℝ), (∀ x χ, f (x, χ) = a x χ + Λ * e χ + -c) ∧ (∀ z, 0 ≤ f z) ∧ ∃ z, ρ ^ n * f z ≤ γ := by
    let f (z : C × 𝓢.Ψ) := a z.1 z.2 + Λ * e z.2
    exact ⟨⨅ z, f z, fun z => f z - ⨅ z, f z, fun _ _ => sub_eq_add_neg .., fun z => sub_nonneg.2 (ciInf_le ⟨-A, Set.forall_mem_range.2 fun z =>
      le_add_of_le_of_nonneg (abs_le.1 (bound ..)).1 (mul_nonneg Λp.le (nonneg _))⟩ z),
      (exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ z, f z) (show 0 < γ / ρ ^ n by positivity))).imp fun _ l => (le_div_iff₀' (by positivity)).1 (by linarith)⟩
  obtain ⟨i, l, flat⟩ := exists_flat (b := (b ·.1)) big ((div_lt_iff₀ pos).1 hn) low small fun _ => range ..
  have one := one_le_pow₀ (n := i) big
  have top := pow_le_pow_right₀ big l.le
  rw [pow_succ'] at flat
  generalize ρ ^ i = M at *
  refine ⟨M, ⟨one, top⟩, fun {p} cp tiny t ht β βp => ?_⟩
  have Mp : 0 ≤ ρ * M := by positivity
  refine (exists_slice (g := fun x χ => ρ * M * f (x, χ) + b x + p x χ) (B := b x₀ - B - γ) (fun x => ?_) (fun x χ => ?_) ht.1 βp).imp fun x s => s.mono fun χ u => ?_
  · simp only [hf]; exact (((((h x).add (k.mul Λp.le)).add (.const (-c))).mul Mp).add (.const (b x))).add (cp x)
  · linarith [mul_nonneg Mp (low (x, χ)), range x₀ x, (abs_le.1 (tiny x χ)).1]
  have key z : M * f (x, χ) + b x ≤ M * f z + b z.1 + 4 * γ := by
    linarith [flat (ρ * M * f (x, χ) + b x - 3 * γ) (fun ⟨y, ψ⟩ => by linarith [u y ψ, abs_le.1 (tiny x χ), abs_le.1 (tiny y ψ), ht.2]) z,
      le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans one) (low (x, χ))) big]
  refine ⟨good χ (le_of_mul_le_mul_left ?_ Λp), fun y => ⟨?_, ?_⟩⟩
  · linarith [key z₀, le_mul_of_one_le_left (low (x, χ)) one, mul_le_mul_of_nonneg_right top (low z₀), low (x₀, ψ), range z₀.1 x, hf x χ, hf x₀ ψ,
      abs_le.1 (bound x₀ ψ), abs_le.1 (bound x χ), mul_le_mul_of_nonneg_left start Λp.le]
  · have := u y χ; simp only [hf] at this; linarith only [this]
  · have := key (y, χ); simp only [hf] at this; linarith only [this]

end FormsAsCovers.Summit.Products.Profiles
