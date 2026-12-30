import Gln.GaussianModel.Ramanujan.BaseChange.ConstantTerm.DoubleSeries

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change.Constant
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp Automorphic.Tate Matrix Filter Topology
open scoped ENNReal NNReal
variable {n a b d d' : ℕ} {E : Type} [Field E] [NumberField E] {p : Place E} {e : E} {h : Hecke a} {h' : Hecke b} {m m' : ℤ}
  {Φ Y Y' : Levi a b E → ℂ} {s X X' : ℝ}

variable (a b E) in
abbrev vol₂ : Measure (Levi a b E) := (vol a E).prod (vol b E)

variable (p h m h' m') in
def hecke₂ (Y : Levi a b E → ℂ) (g : Levi a b E) : ℂ := hecke p h m (fun x => hecke p h' m' (fun y => Y (x, y)) g.2) g.1

variable (p h m h' m') in
theorem exists_sum₂ : ∃ (s : Finset _) (c : _ → ℂ), ∀ Y g, hecke₂ p h h' m m' Y g = ∑ x ∈ s, c x * Y (g * leviAt p x) := by
  obtain ⟨⟨s, c, e, -⟩, s', c', e', -⟩ := exists_sum h m (LocalIntegers₂ p) (Loc p), exists_sum h' m' (LocalIntegers₂ p) (Loc p)
  exact ⟨s ×ˢ s', fun x => c x.1 * c' x.2, fun Y g => by simp only [hecke₂, hecke, e, e', Finset.sum_product, Finset.mul_sum, mul_assoc]; rfl⟩

theorem eLpNorm_sq {α : Type} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ} (m : Measurable f) : eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (p := 2) (μ := μ) two_ne_zero m.aestronglyMeasurable

theorem lintegral_hecke_le (t : Tempered a p) (ne : e ≠ 0) {φ} (k : φ ∈ generic a p e) (l : Small d h) :
    ∫⁻ g, ‖hecke p h m φ g‖ₑ ^ 2 ∂vol a E ≤ ∫⁻ g, ‖φ g‖ₑ ^ 2 ∂vol a E := by
  obtain ⟨⟨F, s, u, rfl⟩, _, c, eq, -⟩ := k, exists_sum h m (LocalIntegers₂ p) (Loc p)
  have := s.measurable_series
  grw [← eLpNorm_sq this, ← eLpNorm_sq, t e F ne s u d h m l]
  unfold hecke; simp only [eq]; fun_prop

theorem IsGeneric.hecke_le (k : IsGeneric p e Y) (t : Tempered a p) (t' : Tempered b p) (ne : e ≠ 0) (l : Small d h) (l' : Small d' h') :
    eLpNorm (hecke₂ p h h' m m' Y) 2 (vol₂ a b E) ≤ eLpNorm Y 2 (vol₂ a b E) := by
  obtain ⟨⟨_, _, eq⟩, s, c, eq', -⟩ := exists_sum₂ p h h' m m', exists_sum h' m' (LocalIntegers₂ p) (Loc p)
  have := k.1
  have q : Measurable (hecke₂ p h h' m m' Y) := by rw [funext (eq Y)]; fun_prop
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, eLpNorm_sq q, eLpNorm_sq this, lintegral_prod_symm _ (by fun_prop), lintegral_prod _ (by fun_prop)]
  refine (lintegral_mono fun g' => lintegral_hecke_le (φ := fun x => hecke p h' m' (fun y => Y (x, y)) g') t ne ?_ l).trans
    ((lintegral_lintegral_swap ?_).trans_le (lintegral_mono fun g => lintegral_hecke_le t' ne (k.snd g) l'))
  · convert Submodule.sum_mem _ fun x (_ : x ∈ s) => Submodule.smul_mem _ (c x) (k.fst (g' * matrixAt p x))
    simp [hecke, eq']
  · simp only [hecke, eq', Function.uncurry_def]; fun_prop

def weight (s X t : ℝ) : ℂ := if t ≤ X then (-s * t).exp else 0

@[fun_prop] theorem measurable_weight : Measurable (weight s X) := .ite measurableSet_Iic (by fun_prop) measurable_const

theorem norm_weight_le (t) : ‖weight s X t‖ ≤ (-s * t).exp := by
  unfold weight; split_ifs <;> simp [-Complex.ofReal_exp, Real.exp_nonneg]

def mass (s X : ℝ) (Y : Levi a b E → ℂ) : ℝ≥0∞ := eLpNorm (fun m => weight s X (detPos m.1) * Y m) 2 (vol₂ a b E)

theorem measurable_weighted (k : Measurable Y) : Measurable fun m : Levi a b E => weight s X (detPos m.1) * Y m :=
  (measurable_weight.comp (continuous_detPos.measurable.comp measurable_fst)).mul k

theorem mass_mono (k : Measurable Y) (l : X ≤ X') (le : ∀ m, detPos m.1 ≤ X → ‖Y m‖ ≤ ‖Y' m‖) : mass s X Y ≤ mass s X' Y' :=
  eLpNorm_mono (measurable_weighted k).aestronglyMeasurable fun m => by
    by_cases h : detPos m.1 ≤ X
    · simp only [weight, h, h.trans l, norm_mul]; gcongr; exact le m h
    · simp [weight, h, -norm_mul]

theorem mass_add : mass s X (Y + Y') ≤ mass s X Y + mass s X Y' := by
  simp only [mass, Pi.add_apply, mul_add]; exact eLpNorm_add_le one_le_two

theorem mass_smul (z : ℂ) : mass s X (z • Y) = ‖z‖ₑ * mass s X Y := by
  simp only [mass, Pi.smul_apply, mul_smul_comm]; exact eLpNorm_const_smul z (F := ℂ) ..

theorem mass_sum {ι : Type} (S : Finset ι) (Y : ι → Levi a b E → ℂ) : mass s X (∑ i ∈ S, Y i) ≤ ∑ i ∈ S, mass s X (Y i) :=
  Finset.le_sum_of_subadditive _ (by simp [mass]) (fun _ _ => mass_add) ..

theorem IsGeneric.mass_le (k : IsGeneric p e Y) (t : Tempered a p) (t' : Tempered b p) (ne : e ≠ 0) (l : Small d h) (l' : Small d' h') (pos : 0 ≤ s)
    {σ : ℝ} (le : (d - a * m) * gap p ≤ σ) (le' : X + σ ≤ X') : mass s X (hecke₂ p h h' m m' Y) ≤ .ofReal (s * σ).exp * mass s X' Y := by
  set τ := (d - a * m) * gap p
  have : IsGeneric p e fun g => weight s (X + τ) (detPos g.1) * Y g :=
    ⟨measurable_weighted k.1, fun g' => weight_mem (k.fst g') measurable_weight (by fun_prop) norm_weight_le, fun g => Submodule.smul_mem _ (weight s (X + τ) (detPos g)) (k.snd g)⟩
  grw [← le, ← mass_mono k.1 (show X + τ ≤ X' by linarith) fun _ _ => le_rfl, mass, mass, ← this.hecke_le (m := m) (m' := m') t t' ne l l',
    ← Real.enorm_of_nonneg (by positivity), ← eLpNorm_const_smul]
  refine le_of_eq (eLpNorm_congr_ae (.of_forall fun g => ?_))
  simp only [Pi.smul_apply, hecke₂, hecke_const_mul, hecke_weight l.1, Complex.real_smul, ← mul_assoc]
  congr 1
  simp only [weight, τ, add_le_add_iff_right, mul_ite, mul_zero, ← Complex.ofReal_mul, ← Real.exp_add]
  ring_nf

end RamanujanBound.Change.Constant
