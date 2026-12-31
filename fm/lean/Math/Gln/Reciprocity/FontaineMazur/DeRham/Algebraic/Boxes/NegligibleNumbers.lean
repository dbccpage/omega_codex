import Gln.Reciprocity.FontaineMazur.DeRham.Algebraic.Boxes.RelativeDimension
import Gln.Reciprocity.FontaineMazur.Traces.Readings.Boxes

noncomputable section

open Filter Real FontaineMazurTheory.Traces FontaineMazurTheory.Fine FontaineMazurTheory.Fine.Scale

namespace FontaineMazurTheory.DeRham.Algebraic

theorem exists_firstPower (R : Rep) : ∃ k : ℕ, 2 ≤ k ∧ ∀ n : ℕ, 2 ≤ n → R.copyLevel ≤ n →
    ∃ (γ : ℝ) (M : R.Level (R.level n) γ), γ ≤ n ^ k ∧ ∀ ε, (n : ℝ)⁻¹ ≤ ε → ε ≤ 1 → R.Precise M ε (n ^ k) := by
  obtain ⟨a, level⟩ := R.exists_level
  obtain ⟨b, one, precise⟩ := R.exists_precise
  refine ⟨(a + 2) * b, by nlinarith, fun n two le => ?_⟩
  have hn : (1 : ℝ) ≤ n := mod_cast one_le_two.trans two
  have hγ : (a * (n + 1) : ℝ) ≤ n ^ (a + 2) := by
    norm_cast
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.lt_pow_self two).le (by nlinarith)
  exact ⟨_, (level n).some.mono inf_le_left, hγ.trans (pow_le_pow_right₀ hn (by nlinarith)), fun ε ge le' =>
    precise _ le le' hγ ((inv_anti₀ (by positivity) (le_self_pow₀ hn (by simp))).trans ge) (pow_mul ..).ge⟩

def firstPower (R : Rep) : ℕ := (exists_firstPower R).choose

theorem two_le_firstPower (R : Rep) : 2 ≤ firstPower R := (exists_firstPower R).choose_spec.1

def firstConstant (R : Rep) : ℕ := 4 * R.copyLevel + 2 * firstPower R + 4

structure Setting (R : Rep) where
  n : ℕ → ℕ
  Λ : ℕ → ℝ
  C : ℕ → ℕ
  le_C : ∀ i, i + firstConstant R ≤ C i
  large : ∀ i, C i + 2 ≤ Λ i
  pow_le : ∀ i, Λ i ^ C i ≤ n i

namespace Setting

variable {R : Rep} (s : Setting R) (i : ℕ) {f g : ℕ → ℝ}

theorem le_C' : i + (4 * R.copyLevel + 2 * firstPower R + 4) ≤ s.C i := s.le_C i

theorem four_le : 4 ≤ s.Λ i := le_trans (by norm_cast; have := s.le_C' i; omega) (s.large i)

theorem Λ_pos : 0 < s.Λ i := by linarith [s.four_le i]

theorem one_le : 1 ≤ s.Λ i := by linarith [s.four_le i]

theorem Λ_le : s.Λ i ≤ s.n i := (le_self_pow₀ (s.one_le i) (by have := s.le_C' i; omega)).trans (s.pow_le i)

theorem le_n : 4 * R.copyLevel + 4 ≤ s.n i := by
  have : s.C i + 2 ≤ s.n i := mod_cast (s.large i).trans (s.Λ_le i)
  have := s.le_C' i
  omega

theorem four_le_n : (4 : ℝ) ≤ s.n i := (s.four_le i).trans (s.Λ_le i)

theorem one_le_n : (1 : ℝ) ≤ s.n i := (s.one_le i).trans (s.Λ_le i)

theorem eventually_le_C (c : ℝ) : ∀ᶠ i in atTop, c ≤ s.C i :=
  (tendsto_natCast_atTop_atTop.eventually_ge_atTop c).mono fun i h => h.trans (mod_cast le_self_add.trans (s.le_C i))

theorem eventually_pow_le (k : ℕ) : ∀ᶠ i in atTop, s.Λ i ^ k ≤ s.Λ i ^ s.C i :=
  (s.eventually_le_C k).mono fun i h => pow_le_pow_right₀ (s.one_le i) (mod_cast h)

@[simps size] def scale : Scale ℕ where
  size i := s.n i
  size_nonneg _ := by positivity
  Small f := ∀ k : ℕ, ∀ᶠ i in atTop, f i ≤ s.n i / s.Λ i ^ k
  small_one k := (s.eventually_pow_le k).mono fun i h => (one_le_div (pow_pos (s.Λ_pos i) _)).2 (h.trans (s.pow_le i))
  add' hf hg k := by
    filter_upwards [hf (k + 1), hg (k + 1)] with i hf hg
    have := s.Λ_pos i
    have le : s.n i / s.Λ i ^ (k + 1) ≤ s.n i / s.Λ i ^ k / 2 := by
      rw [pow_succ, ← div_div]; gcongr; linarith [s.four_le i]
    linarith
  mono' h le k := (h k).mono fun i => (le i).trans
  max_zero' h k := (h k).mono fun i h => max_le h (by have := s.Λ_pos i; positivity)
  sqrt' _ h k := (h (k * 2)).mono fun i h => by
    have := s.Λ_pos i
    grw [sqrt_le_left (by positivity), h, pow_mul, div_pow, ← mul_div_assoc, ← sq]

theorem small_iff : s.scale.Small f ↔ ∀ k : ℕ, ∀ᶠ i in atTop, f i ≤ s.n i / s.Λ i ^ k := .rfl

theorem small_slack : s.scale.Small fun i => s.n i / s.Λ i ^ s.C i := fun k =>
  (s.eventually_pow_le k).mono fun i h => div_le_div_of_nonneg_left (by positivity) (pow_pos (s.Λ_pos i) _) h

theorem eventually_le (h : s.scale.Small f) : ∀ᶠ i in atTop, f i ≤ s.n i / s.Λ i := by simpa using h 1

theorem small_pow_mul (h : s.scale.Small f) (m : ℕ) : s.scale.Small fun i => s.Λ i ^ m * f i := fun k =>
  (h (k + m)).mono fun i h => by rwa [pow_add, ← div_div, le_div_iff₀' (pow_pos (s.Λ_pos i) _)] at h

theorem small_of_forall {X : ℕ → Type*} [∀ i, Nonempty (X i)] (f : ∀ i, X i → ℝ) (m : ℕ)
    (h : ∀ x : ∀ i, X i, s.scale.Small fun i => f i (x i))
    (le : ∀ i b, 0 ≤ b → (∀ x, f i x ≤ b) → g i ≤ s.Λ i ^ m * b) : s.scale.Small g := by
  have worst i : ∃ x, g i ≤ s.Λ i ^ m * (max (f i x) 0 + 1) := by
    have pos := pow_pos (s.Λ_pos i) m
    by_contra! lt
    simp only [← lt_div_iff₀' pos, ← lt_sub_iff_add_lt, max_lt_iff] at lt
    have := (div_le_iff₀' pos).2 (le i _ (lt (Classical.arbitrary _)).2.le fun x => (lt x).1.le)
    linarith
  choose x hx using worst
  exact (s.small_pow_mul ((s.scale.max_zero' (h x)).add (small_const _ 1)) m).mono hx

def X₁ : ℝ := s.n i ^ firstPower R

theorem four_le_X₁ : 4 ≤ s.X₁ i :=
  (s.four_le_n i).trans (le_self_pow₀ (s.one_le_n i) (by have := two_le_firstPower R; omega))

theorem X₁_pos : 0 < s.X₁ i := by linarith [s.four_le_X₁ i]

theorem one_le_X₁ : 1 ≤ s.X₁ i := by linarith [s.four_le_X₁ i]

theorem sq_X₁_le : 9 * s.X₁ i ^ 2 ≤ s.n i ^ s.C i := by
  refine le_trans ?_ (pow_le_pow_right₀ (s.one_le_n i) (m := 2 + firstPower R * 2) (by have := s.le_C' i; omega))
  rw [pow_add, pow_mul, X₁]
  gcongr
  nlinarith [s.four_le_n i]

theorem exists_model : ∃ (γ : ℝ) (M : R.Level (R.level (s.n i)) γ), γ ≤ s.X₁ i ∧
    ∀ ε, (s.n i : ℝ)⁻¹ ≤ ε → ε ≤ 1 → R.Precise M ε (s.X₁ i) :=
  have := s.le_n i
  (exists_firstPower R).choose_spec.2 _ (by omega) (by omega)

def γ : ℝ := (s.exists_model i).choose

def M : R.Level (R.level (s.n i)) (s.γ i) := (s.exists_model i).choose_spec.choose

theorem γ_le : s.γ i ≤ s.X₁ i := (s.exists_model i).choose_spec.choose_spec.1

theorem precise {ε : ℝ} : (s.n i : ℝ)⁻¹ ≤ ε → ε ≤ 1 → R.Precise (s.M i) ε (s.X₁ i) :=
  (s.exists_model i).choose_spec.choose_spec.2 ε

theorem finest : R.Precise (s.M i) (s.n i : ℝ)⁻¹ (s.X₁ i) := s.precise i le_rfl (inv_le_one_of_one_le₀ (s.one_le_n i))

theorem good_of_mem {i p : ℕ} {X : ℝ} (le : s.X₁ i ≤ X) (h : p ∈ window 1 X) : R.Good p :=
  ⟨(mem_window.1 h).1, mod_cast (s.finest i).first_le.trans (le.trans (mem_window.1 h).2.1)⟩

theorem small_unit : s.scale.Small fun i => (s.n i : ℝ)⁻¹ * R.unit (s.n i) ^ 2 :=
  (small_const _ (R.copies * R.dim * log R.ℓ)).mono fun i => by
    have := s.one_le_n i
    rw [R.unit_sq]; field_simp; rfl

instance : s.scale.Moderate fun i => ZMod (R.ℓ ^ s.n i) :=
  ⟨inferInstance, bounded_of_le (log R.ℓ) fun i => by simp [mul_comm]⟩

instance : s.scale.Moderate fun i => R.Sample (s.n i) :=
  Moderate.of_injective (B := fun i => R.Copy × R.Index → ZMod (R.ℓ ^ s.n i)) inferInstance _
    fun i => R.coordinates_injective (s.n i)

instance : BoundedPrimes fun i => R.Sample (s.n i) :=
  (boundedPrimes_zmod (ℓ := R.ℓ) (n := fun _ => 1)).of_dvd fun i =>
    (R.card_sample (s.n i)).imp fun e h => by rw [h.2, Nat.card_zmod, pow_one]

end Setting

end FontaineMazurTheory.DeRham.Algebraic
