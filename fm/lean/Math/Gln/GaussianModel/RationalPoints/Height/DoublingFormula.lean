import Gln.GaussianModel.RationalPoints.Statement.Points

noncomputable section
namespace GaussianFoundations.Points.Height
open Submodule
variable {k : Type} [Field k]

def s : M k → k | .zero => 0 | .some .. => 1
def t : M k → k | .zero => 1 | .some x .. => x
def y : M k → k | .zero => 0 | .some _ y _ => y

theorem coord_eq (p : M k) : coord p = ![s p ^ 2, s p * t p, t p ^ 2, y p] := by cases p <;> simp [coord, s, t, y]

theorem s_or_t (p : M k) : s p ≠ 0 ∨ t p ≠ 0 := by cases p <;> simp [s, t]

theorem y_sq : (y * y : M k → k) = s * t * (t * t - s * s) := by
  ext p; simp only [Pi.mul_apply, Pi.sub_apply]; rcases p with _ | ⟨a, b, h⟩
  · simp [s, t, y]
  · have := (WeierstrassCurve.Affine.equation_iff ..).1 h.1
    simp only [curve] at this; simp only [s, t, y]; linear_combination this

variable (k) in
def binary (j : ℕ) : Submodule k (M k → k) := span k {s, t} ^ j

variable (k) in
def sections : ℕ → Submodule k (M k → k)
  | j + 2 => binary k (j + 2) ⊔ (k ∙ y) * binary k j
  | j => binary k j

variable {f g : M k → k} {i j n : ℕ}

theorem s_mem : s ∈ binary k 1 := by rw [binary, pow_one]; exact subset_span (by simp)
theorem t_mem : t ∈ binary k 1 := by rw [binary, pow_one]; exact subset_span (by simp)
theorem one_mem : 1 ∈ binary k 0 := one_le.1 le_rfl

theorem binary_mul (hf : f ∈ binary k i) (hg : g ∈ binary k j) (e : i + j = n := by omega) : f * g ∈ binary k n := by
  rw [← e, binary, pow_add]; exact mul_mem_mul hf hg

theorem binary_le : ∀ j, binary k j ≤ sections k j | 0 | 1 => le_rfl | _ + 2 => le_sup_left

theorem y_mul_mem (h : g ∈ binary k j) : y * g ∈ sections k (j + 2) := mem_sup_right (mul_mem_mul (mem_span_singleton_self _) h)

theorem mem_sections (h : f ∈ sections k n) : f ∈ binary k n ∨ ∃ j, n = j + 2 ∧ ∃ a ∈ binary k n, ∃ b ∈ binary k j, f = a + y * b := by
  match n with
  | 0 | 1 => exact .inl h
  | j + 2 =>
    obtain ⟨a, ha, _, h', rfl⟩ := mem_sup.1 h
    obtain ⟨b, hb, rfl⟩ := mem_span_singleton_mul.1 h'
    exact .inr ⟨j, rfl, a, ha, b, hb, rfl⟩

theorem sections_mul (hf : f ∈ sections k i) (hg : g ∈ sections k j) (e : i + j = n := by omega) : f * g ∈ sections k n := by
  have key {f g i j n} (hf : f ∈ sections k i) (hg : g ∈ binary k j) (e : i + j = n) : f * g ∈ sections k n := by
    obtain hf | ⟨i, rfl, a, ha, b, hb, rfl⟩ := mem_sections hf
    · exact binary_le _ (binary_mul hf hg)
    · obtain rfl : n = i + j + 2 := by omega
      rw [add_mul, mul_assoc]; exact add_mem (binary_le _ (binary_mul ha hg)) (y_mul_mem (binary_mul hb hg))
  obtain hg | ⟨j, rfl, c, hc, d, hd, rfl⟩ := mem_sections hg
  · exact key hf hg e
  rw [mul_add, ← mul_assoc]; refine add_mem (key hf hc e) (key (i := i + 2) ?_ hd (by omega))
  obtain hf | ⟨i, rfl, a, ha, b, hb, rfl⟩ := mem_sections hf
  · exact mul_comm y f ▸ y_mul_mem hf
  · have : y * y ∈ binary k 4 := y_sq (k := k) ▸
      binary_mul (i := 2) (j := 2) (binary_mul s_mem t_mem) (sub_mem (binary_mul t_mem t_mem) (binary_mul s_mem s_mem))
    convert add_mem (y_mul_mem ha) (binary_le _ (binary_mul hb this)) using 1; ring

theorem coord_mem (a) : (coord · a) ∈ sections k 2 := by
  simp only [coord_eq, sq]; fin_cases a
  · exact binary_le _ (binary_mul s_mem s_mem)
  · exact binary_le _ (binary_mul s_mem t_mem)
  · exact binary_le _ (binary_mul t_mem t_mem)
  · simpa using y_mul_mem (k := k) one_mem

theorem eval_mem {A : MvPolynomial (Fin 4) k} (h : A.IsHomogeneous n) : (fun p => MvPolynomial.eval (coord p) A) ∈ sections k (2 * n) := by
  rw [← MvPolynomial.mem_homogeneousSubmodule, ← MvPolynomial.homogeneousSubmodule_one_pow, MvPolynomial.homogeneousSubmodule_one_eq_span_X] at h
  induction h using Submodule.pow_induction_on_left' with
  | algebraMap r => convert smul_mem _ r (binary_le _ (one_mem (k := k))); simp
  | add a b _ _ _ ha hb => simp only [map_add]; exact add_mem ha hb
  | mem_mul a ha n b _ hb =>
    obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun k).1 ha
    convert sections_mul (n := 2 * n.succ) (sum_mem (t := .univ) fun a _ => smul_mem _ (c a) (coord_mem a)) hb; simp

def HasForms (φ : M k → M k) (n : ℕ) : Prop := ∃ S ∈ binary k (n + 1), ∃ T ∈ binary k (n + 1), ∃ g ∈ binary k (2 * n),
  ∀ p, ∃ c ≠ 0, S p = c * s (φ p) ∧ T p = c * t (φ p) ∧ y p * g p = c ^ 2 * y (φ p)

theorem hasForms_id : HasForms (fun p : M k => p) 0 := ⟨s, s_mem, t, t_mem, 1, one_mem, fun _ => ⟨1, by simp⟩⟩

variable [Ground k]

open Classical WeierstrassCurve.Affine in
theorem double (p : M k) : ∃ c ≠ 0, 4 * s p * t p * (t p ^ 2 - s p ^ 2) = c * s (p + p) ∧ (t p ^ 2 + s p ^ 2) ^ 2 = c * t (p + p) ∧
    y p * (2 * (t p ^ 2 + s p ^ 2) * ((t p ^ 2 + s p ^ 2) ^ 2 - 8 * (s p * t p) ^ 2)) = c ^ 2 * y (p + p) := by
  have two := Ground.two_ne (k := k)
  rcases p with _ | ⟨a, b, h⟩
  · refine ⟨1, one_ne_zero, ?_⟩
    change _ = _ * (0 : k) ∧ _ = _ * (1 : k) ∧ _ = _ * (0 : k); simp [s, t, y]
  have e : b ^ 2 = a ^ 3 - a := by have := (equation_iff ..).1 h.1; simp only [curve] at this; linear_combination this
  by_cases hb : b = 0
  · have z : @HAdd.hAdd (M k) (M k) (M k) _ (.some a b h) (.some a b h) = .zero := Point.add_self_of_Y_eq (by simp [curve, hb])
    rw [z]; simp only [s, t, y]; subst hb
    exact ⟨(a ^ 2 + 1) ^ 2, pow_ne_zero _ fun z => two (by linear_combination (2 - a ^ 2) * z - a * e), by grind⟩
  · have n : b ≠ (curve k).negY a b := by simp only [negY, curve]; grind
    have z : @HAdd.hAdd (M k) (M k) (M k) _ (.some a b h) (.some a b h) = _ := Point.add_self_of_Y_ne n
    have l : (curve k).slope a a b b * (2 * b) = 3 * a ^ 2 - 1 := by
      rw [slope_of_Y_ne rfl n]; simp only [negY, curve]; grind
    rw [z]; simp only [s, t, y, addY, negAddY, addX, negY]
    generalize (curve k).slope a a b b = m at l
    simp only [curve]; clear z n
    exact ⟨(2 * b) ^ 2, by simp [two, hb], by grind, by grind, by grind⟩

theorem HasForms.double {φ : M k → M k} (h : HasForms φ n) : HasForms (fun p => φ p + φ p) (4 * n + 3) := by
  obtain ⟨S, hS, T, hT, g, hg, h⟩ := h
  have a : T * T + S * S ∈ binary k (2 * n + 2) := add_mem (binary_mul hT hT) (binary_mul hS hS)
  have b : T * T - S * S ∈ binary k (2 * n + 2) := sub_mem (binary_mul hT hT) (binary_mul hS hS)
  have c : S * T ∈ binary k (2 * n + 2) := binary_mul hS hT
  refine ⟨_, smul_mem _ 4 (binary_mul c b), _, binary_mul a a, _, smul_mem _ 2 (binary_mul (binary_mul hg a rfl)
    (sub_mem (binary_mul a a rfl) (smul_mem _ 8 (binary_mul c c)))), fun p => ?_⟩
  obtain ⟨u, hu, e₁, e₂, e₃⟩ := h p
  obtain ⟨v, hv, f₁, f₂, f₃⟩ := Height.double (φ p)
  simp only [Pi.smul_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, e₁, e₂]
  refine ⟨u ^ 4 * v, by simp [hu, hv], by linear_combination u ^ 4 * f₁, by linear_combination u ^ 4 * f₂, ?_⟩
  linear_combination u ^ 8 * f₃ + 2 * u ^ 6 * (t (φ p) ^ 2 + s (φ p) ^ 2) * ((t (φ p) ^ 2 + s (φ p) ^ 2) ^ 2 - 8 * (s (φ p) * t (φ p)) ^ 2) * e₃

theorem hasForms_pow (r : ℕ) : ∃ n, n + 1 = 4 ^ r ∧ HasForms (fun p : M k => 2 ^ r • p) n := by
  induction r with
  | zero => exact ⟨0, rfl, by simpa using hasForms_id⟩
  | succ r ih => obtain ⟨n, e, h⟩ := ih; exact ⟨4 * n + 3, by omega, by simpa only [pow_succ, mul_two, add_smul] using h.double⟩

end GaussianFoundations.Points.Height
