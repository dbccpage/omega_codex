import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Complex.HermitianForms

noncomputable section
namespace SteinbergForms.Abelian
open Matrix Module Filter Topology
open scoped ComplexOrder ComplexConjugate Real
set_option linter.unusedSectionVars false

variable {V ι : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] {H H' : Matrix ι ι ℂ}

section
variable (Λ Λ' : Submodule ℤ V) [Λ.IsLattice ℚ]

theorem exists_nsmul_mem (a : V) : ∃ k : ℕ, 0 < k ∧ k • a ∈ Λ := by
  have m : a ∈ Submodule.span ℚ (Λ : Set V) := by simp [Submodule.IsLattice.span_eq_top]
  induction m using Submodule.span_induction with
  | mem a m => exact ⟨1, one_pos, by simpa using m⟩
  | zero => exact ⟨1, by simp⟩
  | add a b _ _ u v =>
    obtain ⟨k, p, u⟩ := u; obtain ⟨l, q, v⟩ := v
    exact ⟨k * l, by positivity, by rw [nsmul_add, mul_nsmul, mul_nsmul']; exact add_mem (nsmul_mem u _) (nsmul_mem v _)⟩
  | smul q a _ u =>
    obtain ⟨k, p, u⟩ := u
    refine ⟨q.den * k, by positivity, ?_⟩
    rw [mul_nsmul', smul_comm k, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Rat.den_mul_eq_num, Int.cast_smul_eq_zsmul]; exact zsmul_mem u _

theorem exists_nsmul_le [Λ'.IsLattice ℚ] : ∃ k : ℕ, 0 < k ∧ ∀ a ∈ Λ', k • a ∈ Λ := by
  obtain ⟨s, e⟩ := Submodule.IsLattice.fg (M := Λ')
  choose k p m using exists_nsmul_mem Λ
  refine ⟨∏ a ∈ s, k a, Finset.prod_pos fun a _ => p a, show Λ' ≤ Λ.comap ((∏ a ∈ s, k a) • .id) from e ▸ Submodule.span_le.2 fun a h => ?_⟩
  obtain ⟨l, e⟩ := Finset.dvd_prod_of_mem k h
  change (_ : ℕ) • a ∈ Λ; rw [e, mul_nsmul]; exact nsmul_mem (m a) l

theorem isLattice_of_nsmul (f : Λ'.FG) (h : ∀ a, ∃ k : ℕ, 0 < k ∧ k • a ∈ Λ') : Λ'.IsLattice ℚ := ⟨f, top_unique fun a _ => by
  obtain ⟨k, p, m⟩ := h a
  rw [← Submodule.smul_mem_iff _ (s := (k : ℚ)) (by positivity), Nat.cast_smul_eq_nsmul]; exact Submodule.subset_span m⟩

theorem isLattice_inf_comap {W : Type} [AddCommGroup W] [Module ℚ W] (L : Submodule ℤ W) [L.IsLattice ℚ] (u : V →ₗ[ℚ] W) :
    (Λ ⊓ L.comap (u.restrictScalars ℤ)).IsLattice ℚ :=
  isLattice_of_nsmul _ ((Submodule.IsLattice.fg (M := Λ)).of_le inf_le_left) fun a => by
    obtain ⟨k, p, m⟩ := exists_nsmul_mem Λ a
    obtain ⟨l, q, n⟩ := exists_nsmul_mem L (u (k • a))
    exact ⟨k * l, by positivity, by rw [mul_nsmul]; exact ⟨nsmul_mem m l, by simpa using n⟩⟩

theorem isLattice_comap {W : Type} [AddCommGroup W] [Module ℚ W] (u : W ≃ₗ[ℚ] V) : (Λ.comap (u.restrictScalars ℤ).toLinearMap).IsLattice ℚ :=
  isLattice_of_nsmul _ (by rw [Submodule.comap_equiv_eq_map_symm]; exact (Submodule.IsLattice.fg (M := Λ)).map _) fun a => by
    simpa using exists_nsmul_mem Λ (u a)

theorem exists_lattice_smul {q : ℚ} (n : q ≠ 0) : ∃ L : Submodule ℤ V, L.IsLattice ℚ ∧ ∀ a, a ∈ L ↔ q • a ∈ Λ :=
  ⟨_, isLattice_comap Λ (.smulOfNeZero ℚ V q n), fun _ => Iff.rfl⟩

end

namespace Torus
variable (A : Torus V ι) (Λ Λ' : Submodule ℤ V)

theorem emb_rat (q : ℚ) (a) : A.emb (q • a) = (q : ℝ) • A.emb a := by rw [map_smul, Rat.cast_smul_eq_qsmul]

def realBasis {α : Type*} [Fintype α] (b : Basis α ℚ V) : Basis α ℝ (ι → ℂ) :=
  basisOfTopLeSpanOfCardEqFinrank (fun i => A.emb (b i)) (A.span_eq.ge.trans <| Submodule.span_le.2 <| Set.range_subset_iff.2 fun a => by
    rw [← b.sum_repr a, map_sum]; exact Submodule.sum_mem _ fun i _ => by rw [emb_rat]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    (by simp [← finrank_eq_card_basis b, A.finrank_eq, finrank_pi_fintype, mul_comm])

@[simp] theorem realBasis_apply {α : Type*} [Fintype α] (b : Basis α ℚ V) (i) : A.realBasis b i = A.emb (b i) := by simp [realBasis]

@[simp] theorem realBasis_repr {α : Type*} [Fintype α] (b : Basis α ℚ V) (a i) : (A.realBasis b).repr (A.emb a) i = b.repr a i := by
  conv_lhs => rw [← b.sum_repr a, map_sum]; simp only [emb_rat, ← realBasis_apply, Basis.repr_sum_self]

theorem emb_injective : Function.Injective A.emb := fun a b e =>
  have := A.finite
  (finBasis ℚ V).ext_elem fun i => by simpa using congr((A.realBasis (finBasis ℚ V)).repr $e i)

abbrev lattice : Submodule ℤ (ι → ℂ) := Λ.map (A.emb.restrictScalars ℤ)

theorem emb_mem_lattice {a} : A.emb a ∈ A.lattice Λ ↔ a ∈ Λ := A.emb_injective.mem_set_image

theorem exists_basis [Λ.IsLattice ℚ] : ∃ (n : ℕ) (b : Basis (Fin n) ℚ V), Λ = .span ℤ (Set.range b) ∧ A.lattice Λ = .span ℤ (Set.range (A.realBasis b)) := by
  let b := (finBasis ℤ Λ).extendOfIsLattice ℚ
  have e : Λ = .span ℤ (Set.range b) := by
    rw [show ⇑b = Λ.subtype ∘ finBasis ℤ Λ by ext; simp [b], Set.range_comp, ← Submodule.map_span, Basis.span_eq]; simp
  refine ⟨_, b, e, (congrArg A.lattice e).trans ?_⟩
  rw [lattice, Submodule.map_span, ← Set.range_comp]; congr 2; ext1; simp

instance [Λ.IsLattice ℚ] : DiscreteTopology (A.lattice Λ) := by obtain ⟨n, b, -, e⟩ := A.exists_basis Λ; rw [e]; infer_instance
instance [Λ.IsLattice ℚ] : IsZLattice ℝ (A.lattice Λ) := ⟨by obtain ⟨n, b, -, e⟩ := A.exists_basis Λ; rw [e]; exact ZSpan.span_top _⟩

theorem exists_near [Λ.IsLattice ℚ] : ∃ r, ∀ z, ∃ a ∈ Λ, ‖z - A.emb a‖ ≤ r := by
  obtain ⟨n, b, -, e⟩ := A.exists_basis Λ
  refine ⟨∑ i, ‖A.realBasis b i‖, fun z => ?_⟩
  obtain ⟨a, m, h : A.emb a = _⟩ := e.ge (ZSpan.floor (A.realBasis b) z).2
  exact ⟨a, m, h ▸ ZSpan.norm_fract_le _ z⟩

theorem dense_pow [Λ.IsLattice ℚ] {q : ℕ} (h : 1 < q) : Dense (A.emb '' {a | ∃ j : ℕ, q ^ j • a ∈ Λ}) := fun z => Metric.mem_closure_iff.2 fun ε p => by
  obtain ⟨r, b⟩ := A.exists_near Λ
  obtain ⟨j, l⟩ := pow_unbounded_of_one_lt (r / ε) (Nat.one_lt_cast.2 h)
  obtain ⟨a, m, b⟩ := b ((q : ℝ) ^ j • z)
  have n : (0 : ℝ) < q ^ j := by positivity
  refine ⟨_, ⟨((q : ℚ) ^ j)⁻¹ • a, ⟨j, by rwa [← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_pow, smul_inv_smul₀ (by positivity)]⟩, rfl⟩, ?_⟩
  rw [emb_rat, ← inv_smul_smul₀ n.ne' z]; push_cast
  rw [dist_smul₀, norm_inv, Real.norm_of_nonneg n.le, inv_mul_lt_iff₀ n, dist_eq_norm]
  exact b.trans_lt ((div_lt_iff₀ p).1 l)

include A in
theorem exists_isLattice : ∃ Λ : Submodule ℤ V, Λ.IsLattice ℚ :=
  have := A.finite
  ⟨.span ℤ (Set.range (finBasis ℚ V)), Submodule.fg_span (Set.finite_range _), by simp⟩

theorem denseRange_emb : DenseRange A.emb := let ⟨Λ, _⟩ := A.exists_isLattice; (A.dense_pow Λ one_lt_two).mono (Set.image_subset_range ..)

theorem matrix_ext {κ : Type} {P Q : Matrix κ ι ℂ} (h : ∀ a, P *ᵥ A.emb a = Q *ᵥ A.emb a) : P = Q :=
  mulVec_injective (A.denseRange_emb.equalizer (g := (P *ᵥ ·)) (h := (Q *ᵥ ·)) (by fun_prop) (by fun_prop) (funext h))

variable {A Λ Λ'} {a b c : V} {d : ℕ}

@[simp] theorem form_add_left : A.form H (a + b) c = A.form H a c + A.form H b c := by simp [form]
@[simp] theorem form_add_right : A.form H c (a + b) = A.form H c a + A.form H c b := by simp [form]
@[simp] theorem form_neg_left : A.form H (-a) b = -A.form H a b := by simp [form]
@[simp] theorem form_neg_right : A.form H a (-b) = -A.form H a b := by simp [form]
@[simp] theorem form_sub_left : A.form H (a - b) c = A.form H a c - A.form H b c := by simp [form]
@[simp] theorem form_sub_right : A.form H c (a - b) = A.form H c a - A.form H c b := by simp [form]
@[simp] theorem form_zero_left : A.form H 0 b = 0 := by simp [form]
@[simp] theorem form_zero_right : A.form H a 0 = 0 := by simp [form]
@[simp] theorem form_rat_left (q : ℚ) : A.form H (q • a) b = q * A.form H a b := by rw [form, emb_rat, herm_real_left]; simp [form]
@[simp] theorem form_rat_right (q : ℚ) : A.form H a (q • b) = q * A.form H a b := by rw [form, emb_rat, herm_real_right]; simp [form]
@[simp] theorem form_nsmul_left (k : ℕ) : A.form H (k • a) b = k * A.form H a b := by simp [← Nat.cast_smul_eq_nsmul ℚ k a]
@[simp] theorem form_nsmul_right (k : ℕ) : A.form H a (k • b) = k * A.form H a b := by simp [← Nat.cast_smul_eq_nsmul ℚ k b]
@[simp] theorem form_zsmul_left (k : ℤ) : A.form H (k • a) b = k * A.form H a b := by simp [← Int.cast_smul_eq_zsmul ℚ k a]
@[simp] theorem form_zsmul_right (k : ℤ) : A.form H a (k • b) = k * A.form H a b := by simp [← Int.cast_smul_eq_zsmul ℚ k b]
@[simp] theorem add_form : A.form (H + H') a b = A.form H a b + A.form H' a b := by simp [form]
@[simp] theorem sub_form : A.form (H - H') a b = A.form H a b - A.form H' a b := by simp [form]
@[simp] theorem neg_form : A.form (-H) a b = -A.form H a b := by simp [form]
@[simp] theorem zero_form : A.form 0 a b = 0 := by simp [form]
@[simp] theorem real_form (t : ℝ) : A.form (t • H) a b = t * A.form H a b := by simp [form]
@[simp] theorem nsmul_form (k : ℕ) : A.form (k • H) a b = k * A.form H a b := by simp [form]
theorem form_comm (h : H.IsHermitian) (a b) : A.form H a b = -A.form H b a := im_herm_comm h ..
theorem form_self (h : H.IsHermitian) (a) : A.form H a a = 0 := im_herm_self h _

theorem Rational.zero : A.Rational 0 := ⟨isHermitian_zero, fun _ _ => ⟨0, by simp⟩⟩

theorem Rational.add (r : A.Rational H) (s : A.Rational H') : A.Rational (H + H') :=
  ⟨r.1.add s.1, fun a b => let ⟨p, e⟩ := r.2 a b; let ⟨q, f⟩ := s.2 a b; ⟨p + q, by simp [e, f]⟩⟩

theorem Rational.smul (r : A.Rational H) (q : ℚ) : A.Rational ((q : ℝ) • H) :=
  ⟨r.1.smul (.all _), fun a b => let ⟨p, e⟩ := r.2 a b; ⟨q * p, by rw [real_form, e]; simp⟩⟩

theorem Rational.nsmul (r : A.Rational H) (k : ℕ) : A.Rational (k • H) := by simpa only [Rat.cast_natCast, Nat.cast_smul_eq_nsmul] using r.smul k
theorem Rational.sub (r : A.Rational H) (s : A.Rational H') : A.Rational (H - H') := by simpa [sub_eq_add_neg] using r.add (s.smul (-1))

theorem Divisible.add (r : A.Divisible Λ H d) (s : A.Divisible Λ H' d) : A.Divisible Λ (H + H') d := fun a m b n =>
  let ⟨p, e⟩ := r a m b n; let ⟨q, f⟩ := s a m b n; ⟨p + q, by simp [e, f, mul_add]⟩

theorem Divisible.sub (r : A.Divisible Λ H d) (s : A.Divisible Λ H' d) : A.Divisible Λ (H - H') d := fun a m b n =>
  let ⟨p, e⟩ := r a m b n; let ⟨q, f⟩ := s a m b n; ⟨p - q, by simp [e, f, mul_sub]⟩

theorem Divisible.nsmul (r : A.Divisible Λ H d) (k : ℕ) : A.Divisible Λ (k • H) d := fun a m b n =>
  let ⟨p, e⟩ := r a m b n; ⟨k * p, by simp [e, mul_left_comm]⟩

theorem Divisible.of_dvd {e : ℕ} (r : A.Divisible Λ H d) (h : e ∣ d) : A.Divisible Λ H e := fun a m b n =>
  let ⟨p, e⟩ := r a m b n; let ⟨k, f⟩ := h; ⟨k * p, by simp [e, f, mul_assoc]⟩

theorem Divisible.div {k : ℕ} (r : A.Divisible Λ H (k * d)) (p : 0 < k) : A.Divisible Λ ((k : ℝ)⁻¹ • H) d := fun a m b n =>
  let ⟨j, e⟩ := r a m b n; ⟨j, by simp [e, mul_assoc, p.ne']⟩

theorem Divisible.mono (r : A.Divisible Λ H d) (l : Λ' ≤ Λ) : A.Divisible Λ' H d := fun a m b n => r a (l m) b (l n)

theorem Divisible.int (r : A.Divisible Λ H d) (m : a ∈ Λ) (n : b ∈ Λ) : ∃ k : ℤ, A.form H a b = k := by simpa using r.of_dvd (one_dvd d) a m b n

theorem Divisible.rational [Λ.IsLattice ℚ] (r : A.Divisible Λ H d) (h : H.IsHermitian) : A.Rational H := ⟨h, fun a b => by
  obtain ⟨k, p, m⟩ := exists_nsmul_mem Λ a
  obtain ⟨l, q, n⟩ := exists_nsmul_mem Λ b
  obtain ⟨j, e⟩ := r.int m n
  exact ⟨j / k / l, by push_cast; rw [← e, form_nsmul_left, form_nsmul_right]; field_simp⟩⟩

theorem Ample.rational [Λ.IsLattice ℚ] (h : A.Ample Λ H) : A.Rational H := h.2.rational h.1.1
theorem Ample.add (a : A.Ample Λ H) (b : A.Ample Λ H') : A.Ample Λ (H + H') := ⟨a.1.add b.1, a.2.add b.2⟩
theorem Ample.nsmul (a : A.Ample Λ H) {k : ℕ} (p : 0 < k) : A.Ample Λ (k • H) :=
  ⟨by rw [← Nat.cast_smul_eq_nsmul ℝ]; exact a.1.smul (Nat.cast_pos.2 p), a.2.nsmul k⟩
theorem Ample.mono (a : A.Ample Λ H) (l : Λ' ≤ Λ) : A.Ample Λ' H := ⟨a.1, a.2.mono l⟩
theorem Ample.even (a : A.Ample Λ H) : A.Divisible Λ H 2 := a.2.of_dvd (by decide)

theorem Ample.eventually_sub (a : A.Ample Λ H) (h : H'.IsHermitian) (d : A.Divisible Λ H' 24) : ∀ᶠ k : ℕ in .atTop, A.Ample Λ (k • H - H') := by
  obtain ⟨c, p, l⟩ := exists_le_re_herm a.1
  obtain ⟨e, -, u⟩ := exists_norm_herm_le H'
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const p).eventually_gt_atTop e] with k b
  refine ⟨posDef_of_herm ((a.1.1.smul (.all k)).sub h) fun x n => ?_, (a.2.nsmul k).sub d⟩
  have := (Complex.re_le_norm _).trans (u x x)
  have := mul_le_mul_of_nonneg_left (l x) k.cast_nonneg
  have := mul_lt_mul_of_pos_right b (by positivity : 0 < ‖x‖ ^ 2)
  simp; linarith

theorem Rational.exists_divisible (r : A.Rational H) (Λ : Submodule ℤ V) [Λ.IsLattice ℚ] (d : ℕ) (p : 0 < d) : ∃ k : ℕ, 0 < k ∧ A.Divisible Λ (k • H) d := by
  obtain ⟨s, e⟩ := Submodule.IsLattice.fg (M := Λ)
  choose q h using r.2
  refine ⟨d * ∏ x ∈ s ×ˢ s, (q x.1 x.2).den, by positivity, fun a m b n => ?_⟩
  rw [← e] at m n
  induction m, n using Submodule.span_induction₂ with
  | mem_mem a b m n =>
    obtain ⟨l, e⟩ := Finset.dvd_prod_of_mem (fun x => (q x.1 x.2).den) (Finset.mk_mem_product m n)
    exact ⟨l * (q a b).num, by rw [nsmul_form, e, h, Rat.cast_def]; push_cast; field_simp⟩
  | zero_left | zero_right => exact ⟨0, by simp⟩
  | add_left _ _ _ _ _ _ u v | add_right _ _ _ _ _ _ u v =>
    obtain ⟨k, u⟩ := u; obtain ⟨l, v⟩ := v; exact ⟨k + l, by simp only [form_add_left, form_add_right, u, v, Int.cast_add, mul_add]⟩
  | smul_left j _ _ _ _ u | smul_right j _ _ _ _ u =>
    obtain ⟨k, u⟩ := u; exact ⟨j * k, by simp only [form_zsmul_left, form_zsmul_right, u, Int.cast_mul, mul_left_comm]⟩

theorem Rational.exists_sublattice (r : A.Rational H) (Λ : Submodule ℤ V) [Λ.IsLattice ℚ] (d : ℕ) (p : 0 < d) : ∃ Λ' ≤ Λ, Λ'.IsLattice ℚ ∧ A.Divisible Λ' H d := by
  obtain ⟨k, p, h⟩ := r.exists_divisible Λ d p
  refine ⟨_, inf_le_left, isLattice_inf_comap Λ Λ ((k : ℚ)⁻¹ • .id), fun a m b n => ?_⟩
  simpa [p.ne'] using h ((k : ℚ)⁻¹ • a) m.2 b n.1

theorem Rational.exists_lattice (r : A.Rational H) (p : H.PosDef) (Λ : Submodule ℤ V) [Λ.IsLattice ℚ] : ∃ Λ' ≤ Λ, Λ'.IsLattice ℚ ∧ A.Ample Λ' H :=
  let ⟨L, l, i, d⟩ := r.exists_sublattice Λ 24 (by decide); ⟨L, l, i, p, d⟩

theorem Rational.exists_even (r : A.Rational H) (Λ : Submodule ℤ V) [Λ.IsLattice ℚ] (b) :
    ∃ Λ' ≤ Λ, Λ'.IsLattice ℚ ∧ ∀ a ∈ Λ', ∃ k : ℤ, A.form H b a = 2 * k := by
  have := Submodule.IsLattice.of_le_of_isLattice_of_fg ℚ (M := Λ) le_sup_left ((Submodule.IsLattice.fg (M := Λ)).sup (Submodule.fg_span_singleton b))
  obtain ⟨k, p, h⟩ := r.exists_divisible (Λ ⊔ .span ℤ {b}) 2 two_pos
  refine ⟨_, inf_le_left, isLattice_inf_comap Λ Λ ((k : ℚ)⁻¹ • .id), fun a m => ?_⟩
  simpa [p.ne'] using h b (Submodule.mem_sup_right (Submodule.mem_span_singleton_self b)) ((k : ℚ)⁻¹ • a) (Submodule.mem_sup_left m.2)

theorem exists_ample (A : Torus V ι) [A.HasCM] (Λ : Submodule ℤ V) [Λ.IsLattice ℚ] : ∃ H, A.Ample Λ H := by
  obtain ⟨H, -, p, r⟩ := HasCM.exists_class (A := A)
  obtain ⟨k, q, d⟩ := r.exists_divisible Λ 24 (by decide)
  exact ⟨k • H, by rw [← Nat.cast_smul_eq_nsmul ℝ]; exact p.smul (Nat.cast_pos.2 q), d⟩

theorem covol_pos [Λ.IsLattice ℚ] : 0 < A.covol Λ := ZLattice.covolume_pos (A.lattice Λ) _

theorem vol_pos [Λ.IsLattice ℚ] (p : H.PosDef) : 0 < A.vol Λ H := by classical exact mul_pos covol_pos (Complex.pos_iff.1 p.det_pos).1

theorem vol_smul (c : ℝ) : A.vol Λ (c • H) = c ^ Fintype.card ι * A.vol Λ H := by
  simp only [vol, det_smul_of_tower, Complex.smul_re, smul_eq_mul, mul_left_comm]

theorem vol_nsmul (k : ℕ) : A.vol Λ (k • H) = k ^ Fintype.card ι * A.vol Λ H := by rw [← vol_smul, Nat.cast_smul_eq_nsmul]

theorem covol_of_le [Λ.IsLattice ℚ] [Λ'.IsLattice ℚ] (l : Λ' ≤ Λ) : A.covol Λ' = Λ'.toAddSubgroup.relIndex Λ.toAddSubgroup * A.covol Λ := by
  let b := finBasisOfFinrankEq ℤ _ (ZLattice.rank ℝ (A.lattice Λ))
  let c := finBasisOfFinrankEq ℤ _ (ZLattice.rank ℝ (A.lattice Λ'))
  have l' : A.lattice Λ' ≤ A.lattice Λ := Submodule.map_mono l
  have i := AddSubgroup.relIndex_eq_natAbs_det (A.lattice Λ').toAddSubgroup (A.lattice Λ).toAddSubgroup l' c b
  have j := AddSubgroup.relIndex_map_map_of_injective (f := A.emb.toAddMonoidHom) Λ'.toAddSubgroup Λ.toAddSubgroup A.emb_injective
  rw [← j.symm.trans i |>.symm, covol, covol, ZLattice.covolume_eq_det_mul_measureReal _ _ c (b.ofZLatticeBasis ℝ),
    ZLattice.covolume_eq_measure_fundamentalDomain _ _ (ZLattice.isAddFundamentalDomain b _), Nat.cast_natAbs, Int.cast_abs]
  congr 2
  change _ = ((b.det fun i => (⟨c i, l' (c i).2⟩ : A.lattice Λ) : ℤ) : ℝ)
  rw [Basis.det_apply, Basis.det_apply, Int.cast_det]; congr 1; ext i j
  exact b.ofZLatticeBasis_repr_apply ℝ _ ⟨_, l' (c j).2⟩ i

theorem exists_dual (p : H.PosDef) (r : A.Rational H) {n : ℕ} (b : Basis (Fin n) ℚ V) : ∃ c : Fin n → V, ∀ i z, (herm H (A.emb (c i)) z).im = (A.realBasis b).repr z i := by
  have := A.finite
  choose q h using r.2
  let E : LinearMap.BilinForm ℚ V := by refine .mk₂ ℚ q ?_ ?_ ?_ ?_ <;> intros <;> apply Rat.cast_injective (α := ℝ) <;> simp [← h]
  have k (a) (φ : Dual ℝ (ι → ℂ)) (e : ∀ i, E a (b i) = φ (A.emb (b i))) : imForm H (A.emb a) = φ :=
    (A.realBasis b).ext fun i => by rw [realBasis_apply, ← e]; exact h ..
  have i : Function.Injective E := (injective_iff_map_eq_zero _).2 fun a e => by_contra fun n =>
    (re_herm_pos p ((map_ne_zero_iff _ A.emb_injective).2 n)).ne' (by simpa using congr($(k a 0 (by simp [e])) (Complex.I • A.emb a)))
  choose c e using fun j => (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 i (b.coord j)
  exact ⟨c, fun i z => congr($(k (c i) ((A.realBasis b).coord i) (by simp [e])) z)⟩

theorem mem_lattice_of_form [Λ.IsLattice ℚ] (p : H.PosDef) (r : A.Rational H) {z : ι → ℂ}
    (h : ∀ b, (∀ a ∈ Λ, ∃ k : ℤ, A.form H b a = k) → ∃ k : ℤ, (herm H (A.emb b) z).im = k) : z ∈ A.lattice Λ := by
  obtain ⟨n, b, -, e⟩ := A.exists_basis Λ
  obtain ⟨c, d⟩ := exists_dual p r b
  have k (z) : z ∈ A.lattice Λ ↔ ∀ i, ∃ k : ℤ, (herm H (A.emb (c i)) z).im = k := by rw [e, Basis.mem_span_iff_repr_mem]; simp [d, eq_comm]
  exact (k z).2 fun i => h _ fun a m => (k _).1 ⟨a, m, rfl⟩ i

end Torus
end SteinbergForms.Abelian
