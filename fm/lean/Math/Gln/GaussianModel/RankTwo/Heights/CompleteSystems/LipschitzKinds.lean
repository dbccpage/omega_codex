import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.Dimension

noncomputable section
namespace RankTwoForms.Heights.Complete
open GaussianFoundations Lattices Component Filter MeasureTheory Set

structure Centred (B : ℝ) (φ : Level) : Prop where
  le (x) : |φ x| ≤ B
  mean : ∫ x, φ x = 0

variable {r lo hi lo' hi' C₁ C₂ C₁' C₂' B C n θ ζ h : ℝ} {φ φ' : Level} {τ τ' : Kind}

theorem Centred.nonneg (c : Centred B φ) : 0 ≤ B := (abs_nonneg _).trans (c.le ((1 : G) : Lattices.Lat))

theorem Centred.mono (c : Centred B φ) (l : B ≤ C) : Centred C φ := ⟨fun x => (c.le x).trans l, c.mean⟩

theorem Centred.sub (c' : Centred B φ') (c : Centred B φ) : Centred (2 * B) (φ' - φ) :=
  ⟨fun x => (abs_sub ..).trans (by linarith [c.le x, c'.le x]), by simp [integral_sub φ'.integrable φ.integrable, c.mean, c'.mean]⟩

theorem exists_level {f : Lattices.Lat → ℝ} (m : Measurable f) (b : ∀ x, |f x| ≤ B) (z : ∫ x, f x = 0) (p : 0 < h) : ∃ φ : Level, ∫ x, φ x = 0 ∧ ∀ x, |φ x - f x| ≤ h := by
  have q := half_pos p
  let s : SimpleFunc Lattices.Lat ℤ := ⟨fun x => ⌊f x / (h / 2)⌋, fun _ => (m.div_const _).floor (.singleton _),
    (finite_Icc ⌊-B / (h / 2)⌋ ⌊B / (h / 2)⌋).subset (range_subset_iff.2 fun x => by have := abs_le.1 (b x); constructor <;> gcongr; exacts [this.1, this.2])⟩
  let ψ : Level := s.map fun n : ℤ => n * (h / 2)
  have near (x) : |ψ x - f x| ≤ h / 2 := abs_sub_comm (f x) _ ▸ (abs_of_nonneg (Int.sub_floor_div_mul_nonneg _ q)).trans_le (Int.sub_floor_div_mul_lt _ q).le
  have mean : |∫ x, ψ x| ≤ h / 2 := by
    simpa [integral_sub ψ.integrable (.of_bound m.aestronglyMeasurable B (.of_forall b)), z] using
      norm_integral_le_of_norm_le_const (μ := volume) (f := fun x => ψ x - f x) (.of_forall near)
  refine ⟨ψ.map (· - ∫ x, ψ x), by simp [integral_sub ψ.integrable], fun x => ?_⟩
  rw [SimpleFunc.map_apply, sub_right_comm]; linarith [abs_sub (ψ x - f x) (∫ x, ψ x), near x]

structure Kind.Near (τ : Kind) (r lo hi C₁ C₂ : ℝ) (φ : Level) : Prop where
  m : ∃ n ∈ Icc lo hi, ∀ x, τ.m x = τ.k - n - r * φ x
  a : τ.a ∈ Icc (lo * r ^ 2) (hi * r ^ 2)
  b : τ.b ∈ Icc (C₁ * r) (C₂ * r)
  k : τ.k ∈ Icc (C₁ * r) (C₂ * r)

theorem Kind.near_far (r C n φ) : (far r C n φ).Near r n n C C φ := ⟨⟨n, by simp, fun _ => rfl⟩, by simp, by simp, by simp⟩

theorem Kind.Near.mono (t : τ.Near r lo hi C₁ C₂ φ) (p : 1 ≤ r) (a : lo' ≤ lo := by linarith) (b : hi ≤ hi' := by linarith) (c : C₁' ≤ C₁ := by linarith)
    (d : C₂ ≤ C₂' := by linarith) : τ.Near r lo' hi' C₁' C₂' φ :=
  have : Icc (C₁ * r) (C₂ * r) ⊆ Icc (C₁' * r) (C₂' * r) := by gcongr
  ⟨t.m.imp fun _ => .imp_left (Icc_subset_Icc a b ·), Icc_subset_Icc (by gcongr) (by gcongr) t.a, this t.b, this t.k⟩

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {𝓢 : Surface K P} (𝓕 : Frames 𝓢) [Counted 𝓢]

namespace Kind.Near
variable (t : τ.Near r lo hi C₁ C₂ φ) (r1 : 1 ≤ r)
include t r1

protected theorem raise (p : 0 ≤ θ) : (τ.raise θ).Near r lo (hi + θ) C₁ (C₂ + θ) φ := by
  obtain ⟨⟨n, ⟨_, _⟩, m⟩, ⟨_, _⟩, ⟨_, _⟩, _, _⟩ := t
  have := le_mul_of_one_le_right p r1; have := mul_nonneg p (sq_nonneg r)
  refine ⟨⟨n + θ, ⟨?_, ?_⟩, fun x => (m x).trans ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> (try dsimp only [raise]) <;> linarith

protected theorem lower {x} (h : x ∈ Icc (-θ) 0) : (τ.raise x).Near r (lo - θ) hi (C₁ - θ) C₂ φ := by
  obtain ⟨⟨n, ⟨_, _⟩, m⟩, ⟨_, _⟩, ⟨_, _⟩, _, _⟩ := t; obtain ⟨_, _⟩ := h
  have p : 0 ≤ θ := by linarith
  have := le_mul_of_one_le_right p r1; have := mul_nonneg p (sq_nonneg r)
  refine ⟨⟨n + x, ⟨?_, ?_⟩, fun x => (m x).trans ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> (try dsimp only [raise]) <;> linarith

protected theorem add (p : 0 ≤ ζ) : (τ + ⟨ζ * r ^ 2, ζ, 0, ζ⟩).Near r lo (hi + ζ) C₁ (C₂ + ζ) φ := by
  obtain ⟨⟨n, ⟨_, _⟩, m⟩, ⟨_, _⟩, ⟨_, _⟩, _, _⟩ := t
  have := le_mul_of_one_le_right p r1; have := mul_nonneg p (sq_nonneg r)
  refine ⟨⟨n + ζ, ⟨?_, ?_⟩, fun x => ((add_zero _).trans (m x)).trans ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> (try simp only [add_a, add_b, add_k]) <;> linarith

variable (c : Centred B φ) (p : 0 < lo) (o : hi ≤ 1) (big : 1 + B ≤ C₁)
include c p o big

theorem valid : τ.Valid := by
  obtain ⟨⟨n, ⟨_, _⟩, m⟩, ⟨a, _⟩, ⟨b, _⟩, k, _⟩ := t
  have : 0 < C₁ := by linarith [c.nonneg]
  exact ⟨a.trans_lt' (by positivity), b.trans_lt' (by positivity), fun x => (m x).ge.trans' (show 0 ≤ _ by nlinarith [le_of_abs_le (c.le x)]), k.trans' (by positivity)⟩

variable (large : 1 + B ≤ lo * r)
include large

omit p in
theorem le_m (x) : τ.k - min τ.a τ.b ≤ τ.m x := by
  obtain ⟨⟨n, ⟨_, _⟩, m⟩, ⟨a, _⟩, ⟨b, _⟩, -⟩ := t
  have : n + r * φ x ≤ (1 + B) * r := by nlinarith [le_of_abs_le (c.le x)]
  rw [m, sub_sub, sub_le_sub_iff_left, le_min_iff]; constructor <;> nlinarith

theorem le_vol : (lo ^ 2 - ∫ x, φ x ^ 2) * r ^ 2 ≤ 𝓕.vol τ := by
  refine le_trans ?_ (𝓕.le_vol (t.valid r1 c p o big))
  have le := t.le_m r1 c o big large
  obtain ⟨⟨n, ⟨n₁, n₂⟩, m⟩, ⟨a, _⟩, ⟨b, _⟩, -⟩ := t
  have e (x) : density τ.a τ.b τ.k (τ.m x) = (τ.a - n) * (τ.b - n) + (r * (2 * n - τ.a - τ.b) * φ x + r ^ 2 * φ x ^ 2) := by
    rw [density, posPart_of_nonneg (by linarith [le x, min_le_left τ.a τ.b]), posPart_of_nonneg (by linarith [le x, min_le_right τ.a τ.b]), m]; ring
  have i := φ.integrable.const_mul (r * (2 * n - τ.a - τ.b)); have j := (φ.integrable_comp (· ^ 2)).const_mul (r ^ 2)
  simp only [e]; rw [integral_add (integrable_const _) (by exact i.add j), integral_add i j, integral_const_mul, integral_const_mul, integral_const_mul, c.mean]
  have : n ≤ τ.b := by nlinarith [c.nonneg]
  simp only [integral_const, probReal_univ, one_smul]
  nlinarith [mul_le_mul_of_nonneg_left this (p.le.trans n₁), mul_le_mul a n₁ p.le (a.trans' (by positivity))]

theorem vol_le (huge : 2 * C₂ + 4 + 4 * B ≤ r) : 𝓕.vol τ ≤ 2 * r ^ 2 := by
  have v := t.valid r1 c p o big; have le := t.le_m r1 c o big large; have B0 := c.nonneg
  obtain ⟨⟨n, ⟨n₁, n₂⟩, m⟩, ⟨-, a⟩, ⟨b₁, b₂⟩, -⟩ := t
  have mean : ∫ x, τ.m x = τ.k - n := by simp [m, integral_sub (integrable_const _) (φ.integrable.const_mul r), integral_const_mul, c.mean]
  refine (𝓕.vol_le v (θ := 1 / 4) (by norm_num)).trans <| (𝓕.dim_le v (t := τ.k + r * B) (by norm_num) (by nlinarith)
    (fun x => ⟨le x, by nlinarith [m x, (abs_le.1 (c.le x)).1]⟩) (by linarith)).trans ?_
  rw [mean, max_eq_left (le_add_of_nonneg_right (by positivity))]
  exact (mul_le_mul_of_nonneg_left (by nlinarith : _ ≤ 3 / 2 * r ^ 2) (by linarith)).trans (by nlinarith [sq_nonneg r])

omit p o big large in
theorem exists_add (t' : τ'.Near r lo' hi' C₁' C₂' φ') (c' : Centred B φ') (p : 0 < h) (gap : hi + h ≤ lo') (o : hi' ≤ lo + 1) (big : C₂ + (1 + 2 * B) ≤ C₁')
    (large : 1 + 2 * B ≤ h * r) (near : ∫ x, (φ' x - φ x) ^ 2 < h ^ 2) : ∃ σ : Kind, σ.Valid ∧ 0 < 𝓕.vol σ ∧ τ' = σ + τ := by
  have s : Near ⟨τ'.a - τ.a, τ'.b - τ.b, τ'.m - τ.m, τ'.k - τ.k⟩ r h (hi' - lo) (1 + 2 * B) (C₂' - C₁) (φ' - φ) := by
    obtain ⟨⟨n, ⟨_, _⟩, m⟩, ⟨_, _⟩, ⟨_, _⟩, _, _⟩ := t; obtain ⟨⟨n', ⟨_, _⟩, m'⟩, ⟨_, _⟩, ⟨_, _⟩, _, _⟩ := t'
    have := mul_le_mul_of_nonneg_right gap (sq_nonneg r); have := mul_le_mul_of_nonneg_right big (zero_le_one.trans r1)
    refine ⟨⟨n' - n, ⟨?_, ?_⟩, fun x => ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> (try simp only [SimpleFunc.sub_apply, m, m']) <;> linarith
  exact ⟨_, s.valid r1 (c'.sub c) p (by linarith) le_rfl,
    (mul_pos (sub_pos.2 near) (by positivity)).trans_le (s.le_vol 𝓕 r1 (c'.sub c) p (by linarith) le_rfl large), by ext <;> simp⟩

end Kind.Near

theorem exists_lipschitz {a : ℕ → ℝ} {M : ℕ} (p : 0 < M) (h : ∀ i ≤ 4 * M, a i ∈ Icc 0 2) : ∃ j ≤ M, ∀ D ≤ 3 * M, a (j + D) ≤ a j + 2 * D / M := by
  obtain ⟨j, m, max⟩ := (Finset.Iic (4 * M)).exists_max_image (fun j => a j - 2 * j / M) ⟨0, by simp⟩
  simp only [Finset.mem_Iic] at m max
  have le : j ≤ M := by
    have := max 0 (by simp); rw [Nat.cast_zero, mul_zero, zero_div, mul_div_assoc] at this
    exact_mod_cast (div_le_one (by positivity)).1 (by linarith [(h 0 (by simp)).1, (h j m).2] : (j / M : ℝ) ≤ 1)
  refine ⟨j, le, fun D l => ?_⟩
  have := max (j + D) (by omega); rw [Nat.cast_add, mul_add, add_div] at this; linarith

end RankTwoForms.Heights.Complete
