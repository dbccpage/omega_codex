import Gln.Reciprocity.FontaineMazur.FineMarks.Noise.BalancedWeights
import Gln.Reciprocity.FontaineMazur.FineMarks.ApproximateSubgroup.Barycentre
import Gln.Reciprocity.FontaineMazur.FineMarks.ApproximateSubgroup.FloorMultiplication

noncomputable section

open Function Set Real Filter CatZeroCone EuclideanCone FontaineMazurTheory.Traces FontaineMazurTheory.Boxes
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Fine.FibrePointBoxesNoise

variable {Γ : Type} [Group Γ] {B : Base} {W : FrobeniusSetting Γ} {T : Member B W}

variable (W) in
structure IsLarge (X : ℝ) : Prop where
  one_le : 1 ≤ X
  bad : ∀ p ∈ W.bad, p < X

variable (W) in
theorem eventually_isLarge : ∀ᶠ X in atTop, IsLarge W X :=
  ((eventually_ge_atTop 1).and (W.bad.eventually_all.2 fun _ _ => eventually_gt_atTop _)).mono fun _ h => ⟨h.1, h.2⟩

theorem IsLarge.pos {X : ℝ} (h : IsLarge W X) : 0 < X := one_pos.trans_le h.one_le

theorem IsLarge.good {X : ℝ} (h : IsLarge W X) {p : ℕ} (hp : p ∈ window 1 X) : p ∉ W.bad :=
  fun bad => (h.bad p bad).not_ge (mem_window.1 hp).2.1

theorem IsLarge.isFrob {X : ℝ} (h : IsLarge W X) {p : ℕ} (hp : p ∈ window 1 X) {S : W.Stage} (v : S.Place p) :
    W.IsFrob p (S.frob v) := S.isFrob (mem_window.1 hp).1 (h.good hp) v

theorem IsLarge.le_three_mul {X : ℝ} (h : IsLarge W X) {p : ℕ} (hp : p ∈ window 1 X) : p ≤ 3 * X := by
  nlinarith [(mem_window.1 hp).2.2, exp_one_lt_d9, h.pos]

variable (T) in
structure Case where
  S : W.Stage
  k : ℕ
  (b X : ℝ)
  γ : Γ
  k_pos : 1 ≤ k
  k_le : k ≤ log X ^ 3
  b_pos : 0 < b
  large : IsLarge W X
  sees : T.Sees S X

theorem Case.one_le (c : Case T) : (1 : ℝ) ≤ c.k := mod_cast c.k_pos

variable (T) in
def scale : Scale (Case T) := .power (comap Case.X atTop) (fun c => c.k) Case.one_le

variable {f g : Case T → ℝ}

theorem eventually_case {Q : ℝ → Prop} (h : ∀ᶠ X in atTop, Q X) : ∀ᶠ c : Case T in comap Case.X atTop, Q c.X :=
  h.comap _

variable (T) in
theorem eventually_size_pow_le (a m : ℕ) : ∀ᶠ c : Case T in comap Case.X atTop, (a * c.k : ℝ) ^ m ≤ c.X :=
  (eventually_case (eventually_log_pow_le a m)).mono fun c h => le_trans (by grw [c.k_le]) h

theorem small_of_le (h : (scale T).Small g) (le : ∀ᶠ c in comap Case.X atTop, f c ≤ g c) : (scale T).Small f :=
  let ⟨a, C, a0, a1, C0, h⟩ := h
  ⟨a, C, a0, a1, C0, (le.and h).mono fun _ h => h.1.trans h.2⟩

theorem small_rpow (C : ℝ) {a : ℝ} (lt : a < 1) : (scale T).Small fun c => C * (c.k : ℝ) ^ a :=
  Scale.small_power lt (.of_forall fun _ => le_rfl)

theorem exists_of_small (h : (scale T).Small f) : ∃ a C : ℝ, 0 ≤ a ∧ a < 1 ∧ 0 ≤ C ∧
    ∀ᶠ X in atTop, ∀ c : Case T, c.X = X → f c ≤ C * (c.k : ℝ) ^ a := by
  simpa only [eventually_comap] using Scale.power_small.1 h

theorem bounded_mul (C : ℝ) : (scale T).Bounded fun c => C * c.k := Scale.bounded_of_le C fun _ => le_rfl

theorem small_log : (scale T).Small fun c => log c.k := (scale T).bounded_size.small_log (scale T).size_nonneg

variable (T) in
theorem exists_weight_near : ∃ C, ∀ c : Case T,
    |(c.S.integral (window 1 c.X) fun _ v => T.elementNoiseWeight (c.S.frob v)) - T.rank| * (c.k + 1) ≤ C := by
  obtain ⟨X₀, h⟩ := eventually_atTop.1 (eventually_isBalanced T two_pos)
  refine ⟨max 1 ((4 * T.coarse.index + T.rank) * (log X₀ ^ 3 + 1)), fun c => le_max_iff.2 ?_⟩
  refine (le_total X₀ c.X).imp (fun le => ?_) fun le => ?_
  · obtain ⟨a, ha⟩ := h _ le _ c.sees
    have := c.one_le.trans c.k_le
    refine le_trans (mul_le_mul (le_trans ?_ ha.near) (by linarith [c.k_le]) (by positivity) (by positivity))
      inv_mul_le_one
    rw [← ha.total, ← c.S.integral_sub, abs_le', ← c.S.integral_neg]
    exact ⟨c.S.integral_mono fun _ _ _ => le_abs_self _, c.S.integral_mono fun _ _ _ => neg_le_abs _⟩
  · have := c.large.pos
    have := log_nonneg c.large.one_le
    gcongr
    · grw [abs_sub, Nat.abs_cast, abs_of_nonneg (c.S.integral_nonneg fun _ _ _ => NNReal.coe_nonneg _),
        c.S.integral_le fun _ _ _ => T.elementNoiseWeight_le_index _, Window.weight_le_four le_rfl c.large.pos]
    · exact c.k_le.trans (by gcongr)

variable (T) in
theorem small_weight : (scale T).Small fun c =>
    T.rank * B.unit * c.k - (c.S.integral (window 1 c.X) fun _ v => T.elementNoiseWeight (c.S.frob v)) * (c.k * B.unit) := by
  obtain ⟨C, h⟩ := exists_weight_near T
  refine ((scale T).small_const (C * B.unit)).mono fun c => ?_
  have := (mul_le_mul (neg_le_abs _) (lt_add_one (c.k : ℝ)).le (by positivity) (by positivity)).trans (h c)
  nlinarith [B.unit_pos]

variable (T) in
def marked : (scale T).Marked fun c => c.S.toModel where
  primes c := window 1 c.X
  depth c := c.b * c.X
  weight c _ v := T.elementNoiseWeight (c.S.frob v)
  total := T.rank
  nonempty c := by
    obtain ⟨p, hp, lt, le⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊c.X⌋₊ (Nat.floor_pos.2 c.large.one_le).ne'
    have le : (p : ℝ) ≤ 2 * ⌊c.X⌋₊ := mod_cast le
    exact ⟨p, mem_window.2 ⟨hp, (Nat.lt_of_floor_lt lt).le, by
      nlinarith [Nat.floor_le c.large.pos.le, exp_one_gt_d9, c.large.pos]⟩⟩
  prime _ _ h := (mem_window.1 h).1
  pos c := mul_pos c.b_pos c.large.pos
  near := exists_weight_near T

variable {A : Case T → Type} [∀ c, AddCommGroup (A c)] [∀ c, Finite (A c)]

abbrev Case.lower (c : Case T) {Ω : Type} [Finite Ω] [Nonempty Ω] (z : ℕ → Γ → c.S.Point Ω) := lowerAt T c.S c.b c.X z

theorem Case.isBarycentre (c : Case T) {Ω : Type} [Finite Ω] [Nonempty Ω] (z : ℕ → Γ → c.S.Point Ω) :
    c.S.IsBarycentre (window 1 c.X) (c.b * c.X) (fun p v => T.elementNoiseWeight (c.S.frob v) • z p (c.S.frob v))
      (c.lower z) := c.S.isBarycentre _ 1 c.b_pos c.large.pos

theorem Case.mass_lower (c : Case T) {Ω : Type} [Finite Ω] [Nonempty Ω] {z : ℕ → Γ → c.S.Point Ω} {μ : ℝ}
    (h : ∀ p g, c.S.mass (z p g) = μ) :
    c.S.mass (c.lower z) = (c.S.integral (window 1 c.X) fun _ v => T.elementNoiseWeight (c.S.frob v)) * μ := by
  simp only [(c.isBarycentre z).mass_eq, Points.mass_smul, h, c.S.integral_mul_const]

theorem small_norm_sq {f : ∀ c, A c →+ T.Reg c.k} {z : ∀ c : Case T, ℕ → Γ → c.S.Point (A c)}
    (hz : ∀ c, IsOver T c.S (f c) (z c)) :
    (scale T).Small fun c => ‖c.lower (z c)‖ ^ 2 - T.rank * B.unit * c.k := by
  obtain ⟨C, h⟩ := eventually_norm_sq_le T
  refine small_of_le (small_rpow C one_half_lt_one) ((eventually_case h).mono fun c h => ?_)
  rw [← T.log_card_reg, sub_le_iff_le_add']
  exact h _ c.sees c.k_pos c.k_le (hz c) _ c.b_pos

theorem isLower_line {M : Type} [AddCommGroup M] [Module B.Adic M] [Module.Finite B.Adic M] {ψ : Γ → M}
    {l : Γ → M →ₗ[B.Adic] B.Adic} (one : ∀ g, l g (ψ g) = 1) (n : Case T → ℕ) (le : ∀ c, c.k ≤ n c) :
    (marked T).IsLower (fun c => c.lower fun _ g => lineNoiseFibrePoint c.S.toPoints c.k (n c) (ψ g) (l g))
      fun c _ v => range fun a => B.along (n c) (ψ (c.S.frob v)) (B.mul 1 c.k (n c) a) := by
  refine (marked T).isLower (x := fun c _ v => lineNoiseFibrePoint c.S.toPoints c.k (n c) (ψ (c.S.frob v)) (l (c.S.frob v)))
    (fun c => c.isBarycentre fun _ g => lineNoiseFibrePoint c.S.toPoints c.k (n c) (ψ g) (l g)) fun x => ?_
  have hom := ((scale T).isAlmostHom fun c => B.along (n c) (ψ (c.S.frob (x.v c)))).comp
    (Scale.isAlmostHom_mul (fun _ => (1 : B.Space)) Case.k n)
  have := hom.represents_range (P := fun c => c.S.toPoints)
    (fun c => (B.shift (n c) c.k).comp (B.atLevel (n c) (l (c.S.frob (x.v c))))) fun c => coord_line (one _) (le c)
  simpa only [lineNoiseFibrePoint, AddMonoidHom.comp_apply] using this

theorem represents_graph {I : Type*} {S : Scale I} (P : I → Points) {A : I → Type} [∀ i, AddCommGroup (A i)]
    [∀ i, Finite (A i)] {n : I → ℕ} (g : I → Γ) {h : ∀ i, B.Digits (n i) → A i} (hom : S.IsAlmostHom h) :
    S.Represents (fun i => graphNoiseFibrePoint (P i) (n i) (T.ρ (g i) T.vec) (T.coord (g i)) (h i))
      fun i => range fun a => (B.along (n i) (T.ρ (g i) T.vec) a, h i a) :=
  ((Scale.isAlmostHom fun i => B.along (n i) (T.ρ (g i) T.vec)).prod hom).represents_range
    (fun i => (B.atLevel (n i) (T.coord (g i))).comp (.fst _ _)) (by simp)

theorem isLower_graph (n : Case T → ℕ) (h : ∀ c, ℕ → Γ → B.Digits (n c) → A c)
    (hom : ∀ (p : Case T → ℕ) (g : Case T → Γ), (scale T).IsAlmostHom fun c => h c (p c) (g c)) :
    (marked T).IsLower (fun c => c.lower fun p g => graphNoiseFibrePoint c.S.toPoints (n c) (T.ρ g T.vec) (T.coord g) (h c p g))
      fun c p v => range fun a => (B.along (n c) (T.ρ (c.S.frob v) T.vec) a, h c p (c.S.frob v) a) :=
  (marked T).isLower (fun c => c.isBarycentre _) fun x => represents_graph _ _ (hom x.p fun c => c.S.frob (x.v c))

end FontaineMazurTheory.Fine.FibrePointBoxesNoise
