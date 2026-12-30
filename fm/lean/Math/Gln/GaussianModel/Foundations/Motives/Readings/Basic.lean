import Gln.GaussianModel.Foundations.Motives.Readings.Probabilities
import Gln.GaussianModel.Foundations.Motives.Reductions.Automorphisms
import Gln.GaussianModel.Foundations.Motives.FlagGeometry.TensorFactors

noncomputable section
namespace GaussianFoundations.Motives
open Set Function MeasureTheory ProbabilityTheory GaussianFoundations.Flag
variable {L : Lin} [World L] {ℓ n n' : ℕ} {I α β : Type} {S T : Finset I} {k : (I → Fin ℓ) → α} {k' : (I → Fin ℓ) → β} {γ δ : Gate I (Fin ℓ)}

theorem ones_apply [DecidableEq I] (T : Finset I) (i) : ones T i = if i ∈ T then 1 else 0 := by simp [ones]
@[simp] theorem ones_of_mem {i} (m : i ∈ T) : ones T i = 1 := by classical simp [ones_apply, m]
@[simp] theorem ones_of_notMem {i} (m : i ∉ T) : ones T i = 0 := by classical simp [ones_apply, m]
@[simp] theorem ones_empty : ones (∅ : Finset I) = 0 := by ext; simp
@[simp] theorem support_ones (T : Finset I) : (ones T).support = T := by classical ext; simp [ones_apply]

theorem ones_union [DecidableEq I] (d : Disjoint S T) : ones (S ∪ T) = ones S + ones T := by
  ext i; simp only [Finsupp.add_apply, ones_apply]; grind [Finset.disjoint_left]

@[simp] theorem sum_ones (T : Finset I) (f : I → ℝ → ℝ) : (ones T).sum f = ∑ i ∈ T, f i 1 := by simp +contextual [Finsupp.sum]

theorem ones_level (T : Finset I) (τ : ℝ) : {i | τ ≤ ones T i} = if τ ≤ 0 then univ else if τ ≤ 1 then ↑T else ∅ := by
  classical
  simp only [ones_apply]; grind

namespace Charts
variable (R : Charts L ℓ I) (c c' : I →₀ ℝ)

theorem additive : Additive R.q := additive_of_pair fun _ _ _ => by simp [R.pair_q, mul_add]
theorem q_add : R.q (c + c') = R.q c + R.q c' := R.additive c c'
@[simp] theorem q_zero : R.q 0 = 0 := R.additive.zero
theorem q_add_neg : R.q c + R.q (-c) = 0 := R.additive.add_neg c
@[simp] theorem mean_q : (R.q c).mean = 0 := by simp [mean, R.law_q]
theorem norm_q_sq : ‖R.q c‖ ^ 2 = c.sum fun _ a => a ^ 2 := by rw [← pair_self, R.pair_q]; simp [Finsupp.sum, sq]
theorem d2_q : d2 (R.q c) (R.q c') = ‖R.q (c - c')‖ := by rw [← d2_add_self (R.q c'), ← q_add, add_sub_cancel]

theorem q_smul {t : ℝ} (p : 0 ≤ t) : R.q (t • c) = t • R.q c := by
  have e c' : pair (R.q c') (R.q (t • c)) = t * pair (R.q c') (R.q c) := by simp [R.pair_q, Finsupp.mul_sum, mul_left_comm]
  refine eq_of_le_pair ?_
  rw [← pair_self, ← pair_self, pair_smul_right _ _ p, pair_smul_right _ _ p, pair_smul_left _ _ p, e, Flag.pair_comm, e]; linarith

theorem pair_ones (T : Finset I) : pair (R.q (ones T)) (R.q c) = ∑ i ∈ T, c i := by simp [R.pair_q]
theorem law_ones (T : Finset I) : (R.q (ones T)).law = gaussianReal 0 T.card := by simp [R.law_q]
theorem norm_ones (T : Finset I) : ‖R.q (ones T)‖ = √T.card := by rw [← Real.sqrt_sq (Flag.norm_nonneg _), norm_q_sq]; simp

variable {c c'}

theorem gate_inv_smul_q_eq_of_eqOn_iff (e : ∀ τ x y, EqOn (γ.1 x) (γ.1 y) {i | τ ≤ c i} ↔ EqOn (δ.1 x) (δ.1 y) {i | τ ≤ c' i}) :
    R.gate γ⁻¹ • R.q c = R.gate δ⁻¹ • R.q c' := by
  rw [← R.gate_q (γ := δ * γ⁻¹) (c := c) (c' := c') fun τ x y => by simpa using e τ (γ⁻¹.1 x) (γ⁻¹.1 y), smul_smul]; simp

theorem gate_smul_q_of_const_on {T : Set I} (g : GateOn T γ.1) (e : ∀ i ∈ T, ∀ j ∈ T, c i = c j) : R.gate γ • R.q c = R.q c := R.gate_q fun τ x y => by
  by_cases h : ∃ i ∈ T, τ ≤ c i
  · exact (g.mono (by grind)).eqOn.symm
  · exact forall₂_congr fun i m => by rw [g.writes x i fun t => h ⟨i, t, m⟩, g.writes y i fun t => h ⟨i, t, m⟩]

theorem flag_eq (e : ∀ x y, k x = k y ↔ EqOn (γ.1 x) (γ.1 y) T) : R.flag k = R.gate γ⁻¹ • R.q (ones T) := by
  obtain ⟨δ, S, e', h⟩ := Classical.epsilon_spec (p := fun z => ∃ (γ : Gate I (Fin ℓ)) (T : Finset I),
    (∀ x y, k x = k y ↔ EqOn (γ.1 x) (γ.1 y) T) ∧ z = R.gate γ⁻¹ • R.q (ones T)) ⟨_, γ, T, e, rfl⟩
  refine h.trans (R.gate_inv_smul_q_eq_of_eqOn_iff fun τ x y => ?_)
  simp only [ones_level]; split_ifs <;> simp [← e, ← e']

theorem flag_of_digits (e : ∀ x y, k x = k y ↔ EqOn x y T) : R.flag k = R.q (ones T) := by simpa using R.flag_eq (γ := 1) e
@[simp] theorem flag_digits (T : Finset I) : R.flag T.restrict = R.q (ones T) := R.flag_of_digits fun _ _ => restrict_eq_iff_eqOn
theorem flag_congr (e : ∀ x y, k x = k y ↔ k' x = k' y) : R.flag k = R.flag k' := by simp only [flag, e]

theorem gate_smul_q_ones (e : ∀ x y, EqOn x y S ↔ EqOn (γ.1 x) (γ.1 y) T) : R.gate γ • R.q (ones S) = R.q (ones T) := by
  rw [← flag_digits, R.flag_eq fun x y => restrict_eq_iff_eqOn.trans (e x y)]; simp

variable [l : Fact (1 < ℓ)]

instance : Nontrivial (Fin ℓ) := Fin.nontrivial_iff_two_le.2 l.out

theorem exists_flag (h : Reads k n) : ∃ (γ : Gate I (Fin ℓ)) (T : Finset I), T.card = n ∧ R.flag k = R.gate γ • R.q (ones T) :=
  let ⟨_, T, _, _, c, e⟩ := h.exists_chart h.finitary.choose_spec; ⟨_, T, c, R.flag_eq e⟩

theorem gate_smul_flag_of_reads (h : Reads k n) (γ : Gate I (Fin ℓ)) : R.gate γ • R.flag k = R.flag fun x => k (γ⁻¹.1 x) := by
  obtain ⟨δ, T, -, -, -, e⟩ := h.exists_chart h.finitary.choose_spec
  rw [R.flag_eq e, R.flag_eq (k := fun x => k (γ⁻¹.1 x)) (γ := δ * γ⁻¹) fun _ _ => e .., smul_smul]; simp

theorem flag_comp_eq_gate_inv_smul (h : Reads k n) (γ : Gate I (Fin ℓ)) : (R.flag fun x => k (γ.1 x)) = R.gate γ⁻¹ • R.flag k := by rw [R.gate_smul_flag_of_reads h, inv_inv]

theorem law_flag (h : Reads k n) : (R.flag k).law = gaussianReal 0 n := by obtain ⟨_, _, c, e⟩ := R.exists_flag h; simp [e, law_ones, c]
theorem mean_flag (h : Reads k n) : (R.flag k).mean = 0 := by simp [mean, R.law_flag h]
theorem norm_flag (h : Reads k n) : ‖R.flag k‖ = √n := by obtain ⟨_, _, c, e⟩ := R.exists_flag h; simp [e, norm_ones, c]

theorem neutral_flag (h : Reads k n) : (R.flag k).In (Neutral ·) := by
  obtain ⟨_, _, c, e⟩ := R.exists_flag h; exact fun t => by simpa [e] using R.neutral_q _ t

theorem flag_indep (h : Reads k n) (h' : Reads k' n') (H : Reads (fun x => (k x, k' x)) (n + n')) :
    (R.flag fun x => (k x, k' x)) = R.flag k + R.flag k' ∧ pair (R.flag k) (R.flag k') = 0 := by
  classical
  obtain ⟨-, U, c, -⟩ := R.exists_flag H
  obtain ⟨S, s, rfl⟩ := U.exists_subset_card_eq (n := n) (by omega)
  obtain rfl : (U \ S).card = n' := by grind
  obtain ⟨γ, e⟩ := h.exists_chart₂ h' H Finset.disjoint_sdiff
  rw [R.flag_eq fun x y => (e x y).1, R.flag_eq fun x y => (e x y).2, R.flag_eq (γ := γ) (T := S ∪ U \ S)
    (by simp only [Prod.mk.injEq, e, Finset.coe_union, eqOn_union, implies_true]), ones_union Finset.disjoint_sdiff, q_add, Aut.pair_smul, pair_ones]
  exact ⟨Aut.smul_add .., Finset.sum_eq_zero (by simp +contextual)⟩

theorem pair_flag_of_factors (h : Reads k n) (h' : Reads k' n') (f : k.FactorsThrough k') : pair (R.flag k) (R.flag k') = n := by
  obtain ⟨γ, S, T, s, rfl, -, e⟩ := h.exists_nested h' f
  rw [R.flag_eq fun x y => (e x y).1, R.flag_eq fun x y => (e x y).2, Aut.pair_smul, pair_ones, Finset.sum_congr rfl fun _ m => ones_of_mem (s m)]; simp

theorem d2_flag_of_factors (h : Reads k n) (h' : Reads k' n') (f : k.FactorsThrough k') : d2 (R.flag k) (R.flag k') ^ 2 = n' - n := by
  simp [d2_sq, R.pair_flag_of_factors h h' f, R.norm_flag h, R.norm_flag h']; ring

theorem pair_flag_q (h : Reads k n) (d : DependsOn k T) {t : ℝ} (e : ∀ i ∈ T, c i = t) : pair (R.flag k) (R.q c) = n * t := by
  obtain ⟨γ, U, g, u, rfl, E⟩ := h.exists_chart d
  rw [R.flag_eq E, ← R.gate_smul_q_of_const_on (γ := γ⁻¹) (c := c) g.inv (by simp +contextual [e]), Aut.pair_smul, pair_ones,
    Finset.sum_congr rfl fun i m => e i (u m)]; simp

end Charts
end GaussianFoundations.Motives
