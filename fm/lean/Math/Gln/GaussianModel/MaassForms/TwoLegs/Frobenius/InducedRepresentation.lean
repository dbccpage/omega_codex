import Gln.GaussianModel.MaassForms.TwoLegs.Frobenius.IdeleClassCharacters
import Gln.GaussianModel.Foundations.Zeros.HarmonicAnalysis.CompleteReducibility

noncomputable section
namespace Maass.Legs.Frobenius
open GaussianFoundations GaussianFoundations.Integers Filter Topology GaussianFoundations.HeckeCharacters₂ ComplexConjugate
open GaussianFoundations.Ideles (U pos)

variable {F : Type} [Field F] [NumberField F] {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {ℓ : ℕ}
  (A : Artin F N ℓ) {χ : Cl F →ₜ* Circle} {z w g : Z} {c c' : Cl F}

theorem div_mem_units (h : (z, c) ∈ A.rel) (k : (z, c') ∈ A.rel) : c / c' ∈ units F ℓ := A.ker.1 (by simpa using div_mem h k)

theorem rel_conj (m : g ∈ A.group) (h : (z, c) ∈ A.rel) : (g * z * g⁻¹, c) ∈ A.rel := by
  obtain ⟨d, k⟩ := A.mem_group.1 m
  simpa using mul_mem (mul_mem k h) (inv_mem k)

theorem mul_mem_group : z * w ∈ A.group ↔ (z ∈ A.group ↔ w ∈ A.group) := Subgroup.mul_mem_iff_of_index_two A.index

theorem conj_mem_group : g * z * g⁻¹ ∈ A.group ↔ z ∈ A.group := by simp only [mul_mem_group, inv_mem_iff]; tauto

theorem real_mem_group (t) : Z.real t ∈ A.group := by rw [← add_halves t, Z.real_add, mul_mem_group]

theorem isClosed_rel {C : Set (Cl F)} (h : IsClosed C) : IsClosed {z | ∃ c ∈ C, (z, c) ∈ A.rel} := IsSeqClosed.isClosed fun x z m t => by
  choose c mc m using m
  obtain ⟨d, -, φ, mono, lim⟩ := (Ideles.Facts.isCompact_preimage_pos (K := F) (t.isCompact_insert_range.image Z.continuous_pos)).tendsto_subseq
    (x := c) fun n => ⟨x n, by simp, A.pos_eq (m n)⟩
  exact ⟨d, h.mem_of_tendsto lim (.of_forall fun _ => mc _), A.closed.mem_of_tendsto ((t.comp mono.tendsto_atTop).prodMk_nhds lim) (.of_forall fun _ => m _)⟩

theorem isClopen_group : IsClopen (A.group : Set Z) :=
  have c : IsClosed (A.group : Set Z) := by convert isClosed_rel A isClosed_univ; ext; simp [A.mem_group]
  have : A.group.FiniteIndex := ⟨by simp [A.index]⟩
  ⟨c, Subgroup.isOpen_of_isClosed_of_finiteIndex _ c⟩

theorem eventually_rel {G : Type} [Group G] [TopologicalSpace G] (f : Cl F →ₜ* G) (k : ∀ u ∈ units F ℓ, f u = 1) (h : (z, c) ∈ A.rel) {V}
    (n : V ∈ 𝓝 (f c)) : ∀ᶠ w in 𝓝 z, ∃ c, (w, c) ∈ A.rel ∧ f c ∈ V := by
  obtain ⟨O, sub, o, m⟩ := mem_nhds_iff.1 n
  filter_upwards [(isClopen_group A).2.mem_nhds (A.mem_group.2 ⟨c, h⟩), (isClosed_rel A (o.preimage (map_continuous f)).isClosed_compl).compl_mem_nhds (x := z)
    fun ⟨d, no, r⟩ => no (by have := k _ (div_mem_units A r h); rw [map_div, div_eq_one] at this; simpa [this])] with w m no
  exact (A.mem_group.1 m).imp fun d r => ⟨r, sub (by_contra fun n => no ⟨d, n, r⟩)⟩

theorem exists_small {M} (n : M ≠ 0) : ∃ V ∈ 𝓝 (1 : Z), ∀ I : Subgroup Z, (I : Set Z) ⊆ V → ∀ z ∈ I, ∃ c ∈ U F M, (z, c) ∈ A.rel := by
  have closed : IsClosed ((U F M ⊔ units F ℓ : Subgroup (Cl F)) : Set (Cl F)) := by
    rw [Subgroup.mul_normal]; exact (Ideles.isCompact_U.mul isCompact_units).isClosed
  have zero c (m : c ∈ U F M ⊔ units F ℓ) : pos c = 0 := Ideles.pos_of_U (sup_le (Ideles.U_le (one_dvd M)) units_le m)
  let f := (Ideles.toQuotient _ closed zero).map
  obtain ⟨V, nhds, small⟩ := Ideles.lie_quotient (closed := closed) (zero := zero) n le_sup_left
  have k u (m : u ∈ units F ℓ) : f u = 1 := Ideles.toQuotient_eq_one.2 (Subgroup.mem_sup_right m)
  refine ⟨_, eventually_rel A f k (z := 1) (c := 1) (V := V) (one_mem _) (by rwa [map_one]), fun I sub z m => ?_⟩
  obtain ⟨c, r, -⟩ := sub m
  have : f c = 1 := Subgroup.zpowers_eq_bot.1 (small _ (Subgroup.forall_mem_zpowers.2 fun j => by
    obtain ⟨d, s, v⟩ := sub (zpow_mem m j)
    have := k _ (div_mem_units A (c' := c ^ j) s (zpow_mem r j))
    rw [map_div, div_eq_one, map_zpow] at this
    rwa [← this]))
  obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup.1 (Ideles.toQuotient_eq_one.1 this)
  exact ⟨a, ha, by simpa using div_mem r (A.ker.2 hb)⟩

def Adapted (χ : Cl F →ₜ* Circle) : Prop := ∀ t c, (Z.real t, c) ∈ A.rel → χ c = 1

theorem exists_adapted (k : ∀ u ∈ units F ℓ, χ u = 1) : ∃ η, Adapted A η ∧ ∀ c, pos c = 0 → η c = χ c := by
  choose c r using fun t => A.mem_group.1 (real_mem_group A t)
  have eq {t d} (h : (Z.real t, d) ∈ A.rel) : χ (c t) = χ d := div_eq_one.1 (by simpa using k _ (div_mem_units A (r t) h))
  obtain ⟨l, e⟩ := exists_linear ⟨fun t : ℝ => χ (c t), (eq (d := 1) (by rw [Z.real_zero]; exact one_mem _)).trans (map_one χ),
    fun s t => (eq (by rw [Z.real_add]; exact mul_mem (r s) (r t))).trans (map_mul χ (c s) (c t))⟩ (continuous_iff_continuousAt.2 fun t V n =>
      ((Z.continuous_real.tendsto t).eventually (eventually_rel A χ k (r t) n)).mono fun s ⟨d, h, m⟩ => show χ (c s) ∈ V from eq h ▸ m)
  have apply d : (χ * normChar F (-l 1)) d = χ d * Circle.exp (-l 1 * pos d) := rfl
  refine ⟨χ * normChar F (-l 1), fun t d h => ?_, fun d z => by rw [apply, z]; simp⟩
  rw [apply, ← A.pos_eq h, ← eq h, show χ (c t) = _ from e t, show l t = t * l 1 by simpa using l.map_smul t 1, ← Circle.exp_add]
  simp [mul_comm]

open Classical in
def value (P : Cl F → ℂ) (z : Z) : ℂ := if h : ∃ c, (z, c) ∈ A.rel then P h.choose else 0

theorem value_off (P) (h : z ∉ A.group) : value A P z = 0 := by simp only [value, ← A.mem_group, h, dite_false]

theorem exists_flip : ∃ g, g ∉ A.group := by
  by_contra! h
  simpa [(Subgroup.eq_top_iff' _).2 h] using A.index

def flip : Z := (exists_flip A).choose

@[simp] theorem flip_notMem : flip A ∉ A.group := (exists_flip A).choose_spec

def ind (P : Cl F → ℂ) (z : Z) : ℂ := value A P z + value A P (flip A * z * (flip A)⁻¹)

theorem ind_off (P) (h : z ∉ A.group) : ind A P z = 0 := by simp [ind, value_off A P h, value_off A P (mt (conj_mem_group A).1 h)]

namespace Adapted
variable {A} (h : Adapted A χ)
include h

theorem units (u) (m : u ∈ units F ℓ) : χ u = 1 := h 0 u (by simpa using A.ker.2 m)

theorem eq_zero (τ : ℝ) (e : ∀ c, χ c = normChar F τ c) : τ = 0 := by_contra fun n => by
  obtain ⟨c, r⟩ := A.mem_group.1 (real_mem_group A (Real.pi / τ))
  have : Circle.exp (τ * pos c) = 1 := (e c).symm.trans (h _ _ r)
  rw [← A.pos_eq r, Z.pos_real, mul_div_cancel₀ _ n] at this
  exact Circle.exp_pi_ne_one this

theorem value_eq (r : (z, c) ∈ A.rel) : value A (χ ·) z = χ c := by
  have ex : ∃ c, (z, c) ∈ A.rel := ⟨c, r⟩
  have := h.units _ (div_mem_units A ex.choose_spec r)
  rw [map_div, div_eq_one] at this
  simp only [value, ex, dite_true, this]

theorem value_mul (m : z ∈ A.group) : value A (χ ·) (z * w) = value A (χ ·) z * value A (χ ·) w := by
  by_cases k : w ∈ A.group
  · obtain ⟨c, r⟩ := A.mem_group.1 m; obtain ⟨d, s⟩ := A.mem_group.1 k
    simp [h.value_eq r, h.value_eq s, h.value_eq (z := z * w) (c := c * d) (mul_mem r s)]
  · simp [value_off, mul_mem_group, m, k]

theorem value_inv : value A (χ ·) z⁻¹ = conj (value A (χ ·) z) := by
  by_cases k : z ∈ A.group
  · obtain ⟨c, r⟩ := A.mem_group.1 k
    rw [h.value_eq r, h.value_eq (z := z⁻¹) (c := c⁻¹) (inv_mem r), map_inv, Circle.coe_inv_eq_conj]
  · simp [value_off, k]

theorem continuous_value : Continuous (value A (χ ·)) := continuous_iff_continuousAt.2 fun z => by
  by_cases k : z ∈ A.group
  · obtain ⟨c, r⟩ := A.mem_group.1 k
    intro V n
    rw [h.value_eq r] at n
    exact (eventually_rel A χ h.units r (continuous_subtype_val.continuousAt n)).mono fun w ⟨d, s, m⟩ => show _ ∈ V from h.value_eq s ▸ m
  · exact EventuallyEq.continuousAt (y := 0) (eventually_of_mem ((isClopen_group A).1.compl_mem_nhds k) fun _ => value_off A _)

omit h in
variable (A χ) in
def matrix (z : Z) : Matrix (Fin 2) (Fin 2) ℂ := .of fun i j => value A (χ ·) (![1, flip A] i * z * (![1, flip A] j)⁻¹)

theorem matrix_eq_one (k : ∀ g, ∃ c, (g * z * g⁻¹, c) ∈ A.rel ∧ χ c = 1) : matrix A χ z = 1 := by
  choose c r e using k
  have m : z ∈ A.group := (conj_mem_group A).1 (A.mem_group.2 ⟨_, r 1⟩)
  ext i j
  obtain rfl | n := eq_or_ne i j
  · simp [matrix, h.value_eq (r _), e]
  · rw [Matrix.one_apply_ne n, matrix, Matrix.of_apply]
    exact value_off A _ (by fin_cases i <;> fin_cases j <;> simp_all [mul_mem_group])

theorem matrix_mul (z w : Z) : matrix A χ (z * w) = matrix A χ z * matrix A χ w := by
  ext i j
  simp only [matrix, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  generalize ![1, flip A] i = a; generalize ![1, flip A] j = b
  by_cases m : a * z ∈ A.group
  · rw [← h.value_mul (by simpa), value_off A (z := a * z * (flip A)⁻¹) _ (by simp [mul_mem_group A (z := a * z), m])]; simp [mul_assoc]
  · rw [← h.value_mul (z := a * z * (flip A)⁻¹) (by simp [mul_mem_group A (z := a * z), m]), value_off A (z := a * z * 1⁻¹) _ (by simpa)]; simp [mul_assoc]

abbrev rep : Zeros.URep Z where
  ι := Fin 2
  hom := ⟨⟨matrix A χ, h.matrix_eq_one fun _ => ⟨1, by rw [mul_one, mul_inv_cancel]; exact one_mem _, map_one χ⟩⟩, h.matrix_mul⟩
  continuous := continuous_matrix fun _ _ => h.continuous_value.comp (by fun_prop)
  unitary z := by ext i j; simp [matrix, ← h.value_inv, mul_assoc]
  real t := h.matrix_eq_one fun g => (A.mem_group.1 (real_mem_group A t)).imp fun c r => ⟨by rwa [← Z.real_comm, mul_inv_cancel_right], h t c r⟩

theorem char_rep : h.rep.char = ind A (χ ·) := by ext z; simp [Zeros.URep.char, matrix, ind, Matrix.trace]

theorem ind_conj (g z : Z) : ind A (χ ·) (g * z * g⁻¹) = ind A (χ ·) z := by
  rw [← h.char_rep, Zeros.URep.char, map_mul, Matrix.trace_mul_comm, ← map_mul, inv_mul_cancel_left]; rfl

theorem ind_mul (k : ∀ g, ∃ c, (g * w * g⁻¹, c) ∈ A.rel ∧ χ c = 1) (z) : ind A (χ ·) (z * w) = ind A (χ ·) z := by
  rw [← h.char_rep, Zeros.URep.char, map_mul, show h.rep.hom w = 1 from h.matrix_eq_one k, mul_one]; rfl

theorem ind_eq (n : g ∉ A.group) (r : (z, c) ∈ A.rel) (s : (g * z * g⁻¹, c') ∈ A.rel) : ind A (χ ·) z = χ c + χ c' := by
  rw [ind, h.value_eq r, h.value_eq (c := c') (by simpa [mul_assoc] using rel_conj A (g := flip A * g⁻¹) (by simp [mul_mem_group, n]) s)]

end Adapted
end Maass.Legs.Frobenius
