import Gln.GaussianModel.Ramanujan.BaseChange.ConstantTerm.RadicalOrbits
import Gln.GaussianModel.Ramanujan.BaseChange.ConstantTerm.Modulus
import Gln.GaussianModel.Ramanujan.BaseChange.PoincareSeries.WhittakerRepresentation
import Gln.GaussianModel.Ramanujan.Automorphic.Generic.WhittakerCoefficient

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change.Constant
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp Automorphic.Tate Matrix Filter Topology
open scoped ENNReal NNReal
variable {n a b : ℕ} {E : Type} [Field E] [NumberField E] {e : E} {F : GA (a + b) E → ℂ}

def const (φ : GA (a + b) E → ℂ) (g : GA (a + b) E) : ℂ := ∫ x, φ (radical x * g) ∂cell E (Fin a × Fin b)

def along (F : GA (a + b) E → ℂ) (g : GA (a + b) E) : ℂ := ∫ x, F (weyl a b _ * radical x * g)

def res (φ : GA (a + b) E → ℂ) (m : Levi a b E) : ℂ := (-rho m).exp * φ (levi m)

def rep (c : Coset a E × Coset b E) : Levi a b E := (global c.1.out⁻¹, global c.2.out⁻¹)

def double {M : Type} [AddCommMonoid M] [TopologicalSpace M] (Φ : Levi a b E → M) (m : Levi a b E) : M := ∑' c, Φ (rep c * m)

@[simp] theorem rho_rep (c : Coset a E × Coset b E) : rho (rep c) = 0 := rho_global ..

theorem global_radical (x : Fin a × Fin b → E) : global (radical x) = radical (rat x) := map_radical ..

theorem const_radical {φ : GA (a + b) E → ℂ} (left : ∀ γ g, φ (global γ * g) = φ g) (y g) : const φ (radical y * g) = const φ g := by
  simpa only [radical_add, mul_assoc] using! integral_cell_add (f := fun x => φ (radical x * g)) (fun γ x => by
    rw [radical_add, mul_assoc, ← global_radical, left]) y

theorem tsum_subtype_ne_top {I : Type} {f : I → ℝ≥0∞} (fin : ∑' i, f i ≠ ⊤) (s : Set I) : ∑' i : s, f i ≠ ⊤ :=
  ne_top_of_le_ne_top fin (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective f)

theorem tsum_cell_eq_zero {I ι : Type} [Countable I] [Fintype ι] {f : I → (ι → Adele E) → ℂ} (m : ∀ i, Measurable (f i))
    (fin : ∑' i, ∫⁻ x, ‖f i x‖ₑ ∂cell E ι ≠ ⊤) (perm : ∀ ξ, ∃ σ : Equiv.Perm I, ∀ i x, f (σ i) x = f i (rat ξ + x)) {z : ℂ} (ne : z ≠ 1)
    (bad : ∀ i, ∃ y, ∀ x, f i (x + y) = z * f i x) : ∑' i, ∫ x, f i x ∂cell E ι = 0 := by
  by_cases s : Summable fun i => ∫ x, f i x ∂cell E ι
  swap; · exact tsum_eq_zero_of_not_summable s
  let κ (i) := Classical.epsilon fun y => ∀ x, f i (x + y) = z * f i x
  refine (s.hasSum.tsum_fiberwise κ).unique (hasSum_zero.congr_fun fun y => ?_)
  rw [← integral_tsum (fun _ => (m _).aestronglyMeasurable) (tsum_subtype_ne_top fin _)]
  refine eq_zero_of_mul_eq_self_left ne (.trans ?_ (integral_cell_add (fun ξ x => ?_) y))
  · simp only [← integral_const_mul, ← tsum_mul_left]
    refine integral_congr_ae (.of_forall fun x => tsum_congr ?_)
    rintro ⟨i, rfl⟩
    exact (Classical.epsilon_spec (bad i) x).symm
  obtain ⟨σ, h⟩ := perm ξ
  have inv (i) : κ (σ i) = κ i := congrArg Classical.epsilon (funext fun y => propext (by
    simp only [h, ← add_assoc]
    exact (Equiv.addLeft (rat ξ)).forall_congr_right (q := fun x => f i (x + y) = z * f i x)))
  simp only [← h]
  exact (σ.subtypePerm (p := (· ∈ κ ⁻¹' {y})) (by simp [inv])).tsum_eq fun i => f i x

theorem exists_stabiliser_adelic {γ : GL (Fin (a + b)) E} (z : minor γ = 0) (t : Adele E) :
    ∃ x y, simple y = t ∧ global γ * radical x = upper y * global γ := by
  obtain ⟨x, y, ne, e⟩ := exists_stabiliser z
  have p (t : Adele E) (x : Rad a b E) : (radical (t • x)).1 = 1 + t • ((radical x).1 - 1) := by
    rw [← blocks_one]; ext i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp
  have q (t : Adele E) (y : Above (a + b) → Adele E) : (upper (t • y)).1 = 1 + t • ((upper y).1 - 1) := by
    ext i j
    by_cases l : i < j
    · simp [upper_apply, l, l.ne]
    · simp [upper_apply, l, one_apply]
  refine ⟨(t * algebraMap E _ (simple y)⁻¹) • rat x, (t * algebraMap E _ (simple y)⁻¹) • rat y, .trans (Finset.mul_sum ..).symm ?_, Units.ext ?_⟩
  · rw [← simple, simple_rat, mul_assoc, ← map_mul, inv_mul_cancel₀ ne, map_one, mul_one]
  replace e := congr((algebraMap E (Adele E)).mapMatrix $e)
  simp only [map_mul, map_sub, map_one] at e
  rw [Units.val_mul, Units.val_mul, p, q, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul, ← global_radical, ← global_upper]
  congr 2

theorem seed_out {F : GA n E → ℂ} (s : IsSeed e F) (γ : GL (Fin n) E) (g) : F (global ((γ⁻¹ : GL _ E) : Coset n E).out⁻¹ * g) = F (global γ * g) := by
  rw [(out_mk_inv γ).choose_spec, map_mul, mul_assoc, global_upper, s.left, simple_rat, addChar_algebraMap_eq_one, one_mul]

variable (s : IsSeed e F)
include s

theorem seed_regular (c : Coset a E × Coset b E) (ξ x g) :
    F (global (regular (c, ξ)).out⁻¹ * (radical x * g)) = F (weyl a b _ * radical (rep c • (rat ξ + x)) * (levi (rep c) * g)) := by
  rw [regular, seed_out s, mul_assoc (weyl ..) (radical _), ← mul_assoc (radical (_ • _)), ← levi_radical]
  simp only [map_mul, map_weyl, global_radical, map_levi, radical_add, mul_assoc]; rfl

theorem measurable_term (γ g : GA (a + b) E) : Measurable fun x : Rad a b E => F (γ * (radical x * g)) := s.measurable.comp (by fun_prop)

theorem terms_le {C} (l : ∀ g, series (‖F ·‖ₑ) g ≤ C) (g) :
    ∑' c : Coset (a + b) E, ∫⁻ x, ‖F (global c.out⁻¹ * (radical x * g))‖ₑ ∂cell E _ ≤ C := by
  rw [← lintegral_tsum fun _ => (measurable_term s ..).enorm.aemeasurable]
  exact lintegral_le_const (.of_forall fun _ => l _)

theorem along_le {C} (l : ∀ g, series (‖F ·‖ₑ) g ≤ C) (g) : ∑' c, ∫⁻ x, ‖F (weyl a b _ * radical x * (levi (rep c) * g))‖ₑ ≤ C := by
  refine .trans (.trans (le_of_eq ?_) (ENNReal.tsum_comp_le_tsum_of_injective regular_injective _)) (terms_le s l g)
  refine .trans (tsum_congr fun c => ?_) ENNReal.tsum_prod'.symm
  simp only [seed_regular s]
  rw [tsum_lintegral_cell fun x => ‖F (weyl a b _ * radical (rep c • x) * (levi (rep c) * g))‖ₑ,
    lintegral_levi _ fun x => ‖F (weyl a b _ * radical x * (levi (rep c) * g))‖ₑ]
  simp

theorem const_series (ne : e ≠ 0) (g) : const (series F) g = ∑' c, along F (levi (rep c) * g) := by
  obtain ⟨C, l⟩ := s.bounded
  have fin := ne_top_of_le_ne_top ENNReal.coe_ne_top (terms_le s l g)
  have sum : Summable fun c : Coset (a + b) E => ∫ x, F (global c.out⁻¹ * (radical x * g)) ∂cell E _ :=
    .of_enorm (ne_top_of_le_ne_top fin (ENNReal.tsum_le_tsum fun _ => enorm_integral_le_lintegral_enorm _))
  obtain ⟨v⟩ := (IsDedekindDomain.HeightOneSpectrum.equivMaximalSpectrum (RingOfIntegers.not_isField E)).nonempty
  obtain ⟨t, ht⟩ := localAdditiveCharacter₂_ne_one (v := v) ne
  refine (integral_tsum (fun _ => (measurable_term s ..).aestronglyMeasurable) fin).trans ?_
  rw [← sum.tsum_subtype_add_tsum_subtype_compl (.range regular), add_comm, tsum_cell_eq_zero (fun _ => measurable_term s ..)
    (tsum_subtype_ne_top fin _) (fun ξ => ?_) ht fun c => ?_, zero_add]
  · refine (tsum_range (fun c : Coset (a + b) E => ∫ x, F (global c.out⁻¹ * (radical x * g)) ∂cell E _) regular_injective).trans
      ((sum.comp_injective regular_injective).tsum_prod.trans (tsum_congr fun c => ?_))
    simp only [Function.comp, seed_regular s]
    rw [tsum_integral_cell (f := fun x => F (weyl a b _ * radical (rep c • x) * (levi (rep c) * g))),
      integral_levi _ fun x => F (weyl a b _ * radical x * (levi (rep c) * g))]
    · simp [along]
    refine ⟨(s.measurable.comp (by fun_prop)).aestronglyMeasurable, ?_⟩
    refine (lintegral_levi _ fun x => ‖F (weyl a b _ * radical x * (levi (rep c) * g))‖ₑ).trans_lt ?_
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (((ENNReal.le_tsum c).trans (along_le s l g)).trans_lt ENNReal.coe_lt_top)
  · have h (c : Coset (a + b) E) : (radical ξ)⁻¹ • c = ((c.out⁻¹ * radical ξ)⁻¹ : GL _ E) := by
      simpa using (MulAction.Quotient.mk_smul_out _ (radical ξ)⁻¹ c).symm
    refine ⟨(MulAction.toPerm (radical ξ)⁻¹).subtypePerm fun c => ?_, fun c x => ?_⟩
    · rw [Set.mem_compl_iff, Set.mem_compl_iff, mem_regular, mem_regular, MulAction.toPerm_apply, h, (out_mk_inv _).choose_spec, minor_upper, minor_radical]
    · simp only [Equiv.Perm.subtypePerm_apply, MulAction.toPerm_apply, h, seed_out s, map_mul, global_radical, radical_add, mul_assoc]
  obtain ⟨x, y, p, q⟩ := exists_stabiliser_adelic (not_not.1 (mem_regular.not.1 c.2)) (adeleAt v t)
  exact ⟨x, fun x' => by rw [add_comm x', radical_add, mul_assoc, ← mul_assoc, q, mul_assoc, s.left, p]; rfl⟩

theorem res_const (ne : e ≠ 0) : res (const (series F)) = double (res (along F)) := by
  ext m
  simp [res, double, const_series s ne, tsum_mul_left]

end RamanujanBound.Change.Constant
