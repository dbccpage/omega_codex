import Gln.GaussianModel.LanglandsGroup.Profiles.Energy

namespace LanglandsGroupTheory.Profiles
open GaussianFoundations GaussianFoundations.Rules MeasureTheory Set
open Zeros (haar Energy Spectrum)
noncomputable section

variable {Z : Flow} {𝓔 : Energy Z} {S : Spectrum Z} {n i : ℕ} {z : Z}

def arch (t : ℝ) : ℝ := max (1 - t ^ 2) 0

@[fun_prop] theorem continuous_arch : Continuous arch := by unfold arch; fun_prop

theorem arch_mem (t) : arch t ∈ Icc 0 1 := ⟨le_max_right .., max_le (by nlinarith) zero_le_one⟩

theorem of_arch {t} (h : arch t ≠ 0) : t ∈ Ioo (-1) 1 := abs_lt.1 (by simpa [arch] using h)

theorem integral_arch_pos : 0 < ∫ t, arch t :=
  continuous_arch.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0)
    (.intro isCompact_Icc fun _ => not_imp_comm.1 fun h => Ioo_subset_Icc_self (of_arch h)) (fun t => (arch_mem t).1) (by simp [arch])

theorem arch_le (s t) : arch t ≤ arch (s + t) + 2 * |s| := by
  have n := (arch_mem (s + t)).1
  have m : 1 - (s + t) ^ 2 ≤ arch (s + t) := le_max_left ..
  refine max_le ?_ (by positivity)
  rw [← sq_abs] at m ⊢
  have := abs_add_le s t
  obtain h | h := le_total |s + t| 1 <;> nlinarith [abs_nonneg s, abs_nonneg (s + t), sq_nonneg (|s + t| - |t|), sq_nonneg (1 - |t|)]

theorem fin_sum {ι : Type} (s : Finset ι) {ψ : ι → Z → ℝ} {c : ℝ} (zero : 𝓔.Fin 0) (h : ∀ i, 𝓔.Fin (ψ i) ∧ √(𝓔.E (ψ i)) ≤ c) :
    𝓔.Fin (∑ i ∈ s, ψ i) ∧ √(𝓔.E (∑ i ∈ s, ψ i)) ≤ s.card * c := by
  induction s using Finset.cons_induction with
  | empty => simp [zero, show 𝓔.E 0 = 0 by simpa using (𝓔.smul zero le_rfl).2]
  | cons i s m k =>
    rw [Finset.sum_cons, Finset.card_cons, Nat.cast_succ]
    exact (𝓔.add (h i).1 k.1).imp_right fun j => by linarith [(h i).2]

namespace Gauge
variable (Q : Gauge Z)

def centralPeakFunction (z : Z) : ℝ := 2 - Q.q z ^ 2

@[fun_prop] theorem continuous_invariantFactor : Continuous Q.centralPeakFunction := continuous_const.sub (Q.continuous.pow 2)

theorem invariantFactor_mem_Ioc (z) : Q.centralPeakFunction z ∈ Ioc 0 2 := by constructor <;> unfold centralPeakFunction <;> nlinarith [Q.nonneg z, Q.le_one z]

theorem invariantFactor_real_mul (t z) : Q.centralPeakFunction (Z.real t * z) = Q.centralPeakFunction z := by simp [centralPeakFunction, Q.real]

theorem centralPeakFunction_le (u z) : Q.centralPeakFunction z ≤ Q.centralPeakFunction (u * z) + 2 * Q.q u := by
  unfold centralPeakFunction; nlinarith [Q.mul_le u z, Q.nonneg u, Q.nonneg (u * z), Q.le_one (u * z), sq_nonneg (Q.q (u * z) - Q.q z)]

def mean : ℝ := ∫ g, Q.centralPeakFunction g ∂haar Z

theorem mean_pos : 0 < Q.mean :=
  Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1) (by fun_prop) (.of_compactSpace _) (fun _ => (Q.invariantFactor_mem_Ioc _).1.le) (Q.invariantFactor_mem_Ioc _).1.ne'

def factor : ℝ := 4 / ((∫ t, arch t) * Q.mean)

theorem factor_pos : 0 < Q.factor := div_pos four_pos (mul_pos integral_arch_pos Q.mean_pos)

def intervalArch (n i : ℕ) (t : ℝ) : ℝ := Q.factor * arch (4 * n * t - (2 * i + 1))

theorem intervalArch_nonneg (n i t) : 0 ≤ Q.intervalArch n i t := mul_nonneg Q.factor_pos.le (arch_mem _).1

theorem integral_arch_eq_one_div_div_mean : ∫ t, Q.intervalArch n i t = 1 / n / Q.mean := by
  have := integral_arch_pos
  simp only [intervalArch]
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun t => arch (t - (2 * i + 1))), integral_sub_right_eq_self, abs_of_nonneg (by positivity),
    smul_eq_mul, factor]
  field_simp

def letter (n i : ℕ) (z : Z) : ℝ := Q.intervalArch n i (Z.pos z) * Q.centralPeakFunction z

theorem of_letter (h : Q.letter n i z ≠ 0) : i < 2 * n * Z.pos z ∧ 2 * n * Z.pos z < i + 1 := by
  obtain ⟨a, b⟩ := of_arch (right_ne_zero_of_mul (left_ne_zero_of_mul h))
  constructor <;> linarith

theorem gentle_letter (l : i < 2 * n) : Q.Gentle (16 * Q.factor * n) (Q.letter n i) := by
  have c := Q.factor_pos
  have one : (1 : ℝ) ≤ n := by norm_cast; omega
  have pos z (h : Q.letter n i z ≠ 0) : Z.pos z ∈ Ioo 0 1 := by
    have : (i + 1 : ℝ) ≤ 2 * n := by norm_cast
    obtain ⟨a, b⟩ := Q.of_letter h
    constructor <;> nlinarith [i.cast_nonneg (α := ℝ)]
  refine ⟨isBump_of_support_pos_mem_Ioo (fun z => mul_nonneg (Q.intervalArch_nonneg ..) (Q.invariantFactor_mem_Ioc z).1.le) (by unfold letter intervalArch; fun_prop) pos, pos _,
    fun z u => by simp only [letter, centralPeakFunction, Q.central z, Z.pos_mul, add_comm], fun z => ?_, fun u z => ?_⟩
  · have := (Q.invariantFactor_mem_Ioc z).1
    grw [letter, intervalArch, (arch_mem _).2, (Q.invariantFactor_mem_Ioc z).2]; nlinarith
  · simp only [letter, intervalArch, Z.pos_mul, mul_add (4 * (n : ℝ)), add_sub_assoc]
    generalize 4 * n * Z.pos z - (2 * i + 1) = t
    have a := arch_le (4 * n * Z.pos u) t
    rw [abs_mul, abs_of_nonneg (by positivity)] at a
    obtain ⟨b, b'⟩ := arch_mem (4 * n * Z.pos u + t)
    generalize arch (4 * n * Z.pos u + t) = x at *
    have : arch t * Q.centralPeakFunction z ≤ x * Q.centralPeakFunction (u * z) + 16 * n * (|Z.pos u| + Q.q u) := by
      linarith [mul_le_mul_of_nonneg_right a (Q.invariantFactor_mem_Ioc z).1.le, mul_le_mul_of_nonneg_left (Q.centralPeakFunction_le u z) b, Q.nonneg u,
        mul_le_mul_of_nonneg_right b' (Q.nonneg u), mul_le_mul_of_nonneg_right one (Q.nonneg u),
        mul_le_mul_of_nonneg_left (Q.invariantFactor_mem_Ioc z).2 (show 0 ≤ n * |Z.pos u| by positivity)]
    linarith [mul_le_mul_of_nonneg_left this c.le]

theorem energy_letter (G : S.Gives 𝓔) : ∃ K : ℝ, ∀ n i, i < 2 * n → 𝓔.Fin (Q.letter n i) ∧ √(𝓔.E (Q.letter n i)) ≤ K * n ^ 2 := by
  have s : Smooth Q.centralPeakFunction := (Smooth.const 2).sub Q.smooth
  have nn z := (Q.invariantFactor_mem_Ioc z).1.le
  have c := Q.factor_pos
  obtain ⟨K, H⟩ := exists_energy_le G s s.sq_mul nn fun z => mul_nonneg (sq_nonneg _) (nn z)
  refine ⟨16 * Q.factor * √(Real.exp 1 * K), fun n i l => ?_⟩
  have one : (1 : ℝ) ≤ 4 * n := by norm_cast; omega
  have p : (0 : ℝ) < n := by linarith
  let ψ z := (4 * n : ℝ)⁻¹ ^ 2 * arch (4 * n * Z.pos z) * Q.centralPeakFunction z
  have pos z (h : ψ z ≠ 0) : Z.pos z ∈ Ioo (-1) 1 := by
    obtain ⟨a, b⟩ := of_arch (right_ne_zero_of_mul (left_ne_zero_of_mul h))
    constructor <;> nlinarith
  obtain ⟨f, e⟩ := H ((4 * n : ℝ)⁻¹ ^ 2) ⟨by positivity, pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ one)⟩ ψ
    (isBump_of_support_pos_mem_Ioo (fun z => mul_nonneg (mul_nonneg (sq_nonneg _) (arch_mem _).1) (nn z)) (by fun_prop) pos) (fun z h => (abs_lt.2 (pos z h)).le) fun z => by
      simp only [ψ, arch, mul_max_of_nonneg _ _ (sq_nonneg _), max_mul_of_nonneg _ _ (nn z), mul_zero, zero_mul]; congr 1; field_simp
  obtain ⟨f₁, e₁⟩ := 𝓔.shift (Z.real ((2 * i + 1) / (4 * n))) f
  obtain ⟨f₂, e₂⟩ := 𝓔.smul f₁ (t := 16 * Q.factor * n ^ 2) (by positivity)
  have eq : Q.letter n i = (16 * Q.factor * n ^ 2) • Zeros.shift (Z.real ((2 * i + 1) / (4 * n))) ψ := by
    ext z
    simp only [letter, intervalArch, Pi.smul_apply, smul_eq_mul, Zeros.shift, ψ, ← Z.real_neg, ← Z.real_comm, invariantFactor_real_mul, Z.pos_mul, Z.pos_real, neg_add_eq_sub,
      mul_sub, mul_div_cancel₀ _ (one_pos.trans_le one).ne']
    generalize arch _ = x
    field_simp; ring
  have le : (2 * i + 1 : ℝ) / (4 * n) ≤ 1 := div_le_one_of_le₀ (by norm_cast; omega) (by positivity)
  have := 𝓔.nonneg f
  refine ⟨eq ▸ f₂, ?_⟩
  grw [eq, e₂, e₁, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Z.exp_real, le, e, mul_right_comm]

theorem _root_.LanglandsGroupTheory.Profiles.index_lt (l : Fin n) (b : Bool) : 2 * l + b.toNat < 2 * n := by have := b.toNat_le; omega

def letters : Letters Z where
  ψ n l b := Q.letter n (2 * l + b.toNat)
  bump _ l b := (Q.gentle_letter (index_lt l b)).bump
  central _ l b := (Q.gentle_letter (index_lt l b)).central
  mass_eq n l b := (Zeros.integral_pos_mul _ Q.invariantFactor_real_mul).trans (by rw [integral_arch_eq_one_div_div_mean]; exact div_mul_cancel₀ _ Q.mean_pos.ne')
  pos_mem := (Q.gentle_letter (index_lt _ _)).pos
  disjoint {n l l' b b' z z'} h k e := by
    have a := (Q.of_letter h).1.trans (e ▸ (Q.of_letter k).2)
    have c := (Q.of_letter k).1.trans (e ▸ (Q.of_letter h).2)
    norm_cast at a c
    cases b <;> cases b' <;> simp at a c ⊢ <;> omega
  ρ g := (∫ h, Q.centralPeakFunction h - min (Q.centralPeakFunction h) (Q.centralPeakFunction (g * h)) ∂haar Z) / Q.mean
  continuous_ρ := (Zeros.continuous_mean (by fun_prop)).div_const _
  ρ_pos {g} z h := div_pos (Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1) (by fun_prop) (.of_compactSpace _)
    (fun _ => sub_nonneg.2 (min_le_left ..)) (sub_pos.2 (min_lt_of_right_lt (by simpa [centralPeakFunction, Q.one, sq_pos_iff] using mt (Q.eq_one z) h))).ne') Q.mean_pos
  mass_inf n l b g z := by
    have := Q.mean_pos
    simp only [mass, Pi.inf_apply, letter, Z.pos_mul, z, zero_add, ← mul_min_of_nonneg _ _ (Q.intervalArch_nonneg ..)]
    rw [Zeros.integral_pos_mul _ fun t z => by rw [← mul_assoc, ← Z.real_comm, mul_assoc, invariantFactor_real_mul, invariantFactor_real_mul], integral_arch_eq_one_div_div_mean,
      integral_sub (Zeros.integrable_haar (by fun_prop)) (Zeros.integrable_haar (by fun_prop)), ← mean]
    field_simp; ring

theorem gentle_word (y : Fin n → Bool) : Q.Gentle (n * (16 * Q.factor * n)) (Q.letters.word y) := by
  have h l : Q.Gentle _ (Q.letters.ψ n l (y l)) := Q.gentle_letter (index_lt l (y l))
  refine ⟨Q.letters.bump_word y, Q.letters.pos_word y, fun z u => ?_, fun z => ?_, fun u z => ?_⟩ <;> simp only [Letters.word_apply]
  · simp only [(h _).central z]
  · exact (Finset.sum_le_sum fun l _ => (h l).le z).trans (by simp)
  · exact (Finset.sum_le_sum fun l _ => (h l).lipschitz u z).trans (by simp [Finset.sum_add_distrib, mul_assoc])

theorem exists_word_le (G : S.Gives 𝓔) : ∃ K : ℝ, ∀ n > 0, ∀ (y : Fin n → Bool) A, K * n ^ 6 ≤ A →
    Q.Gentle A (Q.letters.word y) ∧ 𝓔.Fin (Q.letters.word y) ∧ 𝓔.E (Q.letters.word y) ≤ A := by
  obtain ⟨K, H⟩ := Q.energy_letter G
  refine ⟨max (16 * Q.factor) (K ^ 2), fun n p y A l => ⟨(Q.gentle_word y).mono ?_, ?_⟩⟩
  · have := Q.factor_pos
    grw [← l, ← le_max_left, ← pow_le_pow_right₀ (Nat.one_le_cast.2 p) (show 2 ≤ 6 by decide)]; linarith
  refine (fin_sum .univ (G.of_test (zero_mem _) le_rfl).1 fun l => H n _ (index_lt l (y l))).imp_right fun h => (Real.sqrt_le_iff.1 h).2.trans ?_
  grw [← l, ← le_max_right, Finset.card_fin]; linarith

end Gauge
end
end LanglandsGroupTheory.Profiles
