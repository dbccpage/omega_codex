import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Frobenius.Primality
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Kakutani
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Density

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

namespace LocalStep

variable {Λ : DepthSpace} {G : Ground Λ} {e : Λ}

structure Spectrum (e : Λ) where
  X : Type
  [measurableSpace : MeasurableSpace X]
  μ : Measure X
  [finite : IsFiniteMeasure μ]
  chart : Chart Λ μ
  one : chart 1 = e
  onto : ∀ (a b : ℝ) (δ : Λ), a • e ≤ δ → δ ≤ b • e → ∃ f, Measurable f ∧ (∀ x, f x ∈ Icc a b) ∧ chart f = δ

attribute [instance] Spectrum.measurableSpace Spectrum.finite

theorem nonempty_spectrum (h : 0 ≤ e) : Nonempty (Spectrum e) :=
  have ⟨X, _, μ, c, _, one, onto⟩ := Depth.exists_chart h
  ⟨{ X, μ, chart := c, one, onto }⟩

namespace Spectrum

variable (V : Spectrum e) {A : Set V.X} {t t' : ℝ} (S T S' T' : G.Sub)

def part (A : Set V.X) : Λ := V.chart (A.indicator 1)

theorem part_univ : V.part univ = e := by simp [part, V.one]

theorem part_nonneg (m : MeasurableSet A) : 0 ≤ V.part A := V.chart.indicator_nonneg (integrable_const _) zero_le_one m

theorem size_part (m : MeasurableSet A) : size (V.part A) = V.μ.real A := by
  rw [part, V.chart.size_indicator (f := 1) (integrable_const _) m]; simp

theorem real_univ : V.μ.real univ = size e := by rw [← V.size_part .univ, part_univ]

theorem smul_part (m : MeasurableSet A) (t : ℝ) : t • V.part A = V.chart (A.indicator fun _ => t) :=
  (V.chart.indicator_const m (measure_ne_top _ _) t).symm

theorem exists_dens (t : ℝ) : ∃ φ : V.X → ℝ, Measurable φ ∧ Integrable φ V.μ ∧
    (0 < t → ∀ A, MeasurableSet A → lengthMod (t • V.part A) S T = t * ∫ x in A, φ x ∂V.μ) := by
  by_cases pos : 0 < t
  · obtain ⟨φ, m, int, eq⟩ := (V.chart.isPlacewise_lengthMod S T).exists_density (integrable_const t) fun _ => pos.le
    refine ⟨(φ · / t), m.div_const t, int.div_const t, fun _ A m => ?_⟩
    rw [V.smul_part m, eq A m, integral_div, mul_div_cancel₀ _ pos.ne']
  · exact ⟨0, measurable_const, integrable_const _, fun h => (pos h).elim⟩

def dens (t : ℝ) (S T : G.Sub) : V.X → ℝ := (V.exists_dens S T t).choose

theorem measurable_dens : Measurable (V.dens t S T) := (V.exists_dens S T t).choose_spec.1

@[fun_prop] theorem integrable_dens : Integrable (V.dens t S T) V.μ := (V.exists_dens S T t).choose_spec.2.1

theorem lengthMod_part (pos : 0 < t) (m : MeasurableSet A) : lengthMod (t • V.part A) S T = t * ∫ x in A, V.dens t S T x ∂V.μ :=
  (V.exists_dens S T t).choose_spec.2.2 pos A m

def IsDensity (t : ℝ) (F : Λ → ℝ) (f : V.X → ℝ) : Prop :=
  Integrable f V.μ ∧ ∀ A, MeasurableSet A → F (t • V.part A) = t * ∫ x in A, f x ∂V.μ

section

variable {V} {F F' : Λ → ℝ} {f f' : V.X → ℝ}

theorem IsDensity.add (h : V.IsDensity t F f) (h' : V.IsDensity t F' f') : V.IsDensity t (fun δ => F δ + F' δ) fun x => f x + f' x :=
  ⟨h.1.add h'.1, fun A m => by simp only [h.2 A m, h'.2 A m, integral_add h.1.restrict h'.1.restrict, mul_add]⟩

theorem IsDensity.sub (h : V.IsDensity t F f) (h' : V.IsDensity t F' f') : V.IsDensity t (fun δ => F δ - F' δ) fun x => f x - f' x :=
  ⟨h.1.sub h'.1, fun A m => by simp only [h.2 A m, h'.2 A m, integral_sub h.1.restrict h'.1.restrict, mul_sub]⟩

theorem IsDensity.ae_le (h : V.IsDensity t F f) (h' : V.IsDensity t F' f') (pos : 0 < t) (le : ∀ δ, 0 ≤ δ → F δ ≤ F' δ) :
    ∀ᵐ x ∂V.μ, f x ≤ f' x := ae_le_of_forall_setIntegral_le h.1 h'.1 fun A m _ =>
  le_of_mul_le_mul_left (h.2 A m ▸ h'.2 A m ▸ le _ (smul_nonneg pos.le (V.part_nonneg m))) pos

theorem IsDensity.total (h : V.IsDensity t F f) : F (t • e) = t * ∫ x, f x ∂V.μ := by simpa [part_univ] using h.2 univ .univ

end

theorem isDensity_const (a : ℝ) : V.IsDensity t (fun δ => size δ * a) fun _ => a :=
  ⟨integrable_const a, fun A m => by simp [V.size_part m, mul_assoc]⟩

variable (pos : 0 < t)
include pos

theorem isDensity_dens : V.IsDensity t (lengthMod · S T) (V.dens t S T) := ⟨V.integrable_dens S T, fun _ => V.lengthMod_part S T pos⟩

theorem isDensity_contact : V.IsDensity t (contact · S T) fun x => relVal S T - V.dens t S T x :=
  (V.isDensity_const _).sub (V.isDensity_dens S T pos)

theorem dens_nonneg : ∀ᵐ x ∂V.μ, 0 ≤ V.dens t S T x :=
  (V.isDensity_const 0).ae_le (V.isDensity_dens S T pos) pos fun _ _ => by simpa using lengthMod_nonneg ..

theorem dens_le : ∀ᵐ x ∂V.μ, V.dens t S T x ≤ relVal S T :=
  (V.isDensity_dens S T pos).ae_le (V.isDensity_const _) pos fun _ h => lengthMod_le h S T

theorem le_dens : ∀ᵐ x ∂V.μ, val S - val T ≤ V.dens t S T x :=
  (V.isDensity_const _).ae_le (V.isDensity_dens S T pos) pos fun _ h => le_lengthMod h S T

theorem dens_le_add : ∀ᵐ x ∂V.μ, V.dens t S T x ≤ V.dens t S' T' x + (relVal S S' + relVal T' T) :=
  (V.isDensity_dens S T pos).ae_le ((V.isDensity_dens S' T' pos).add (V.isDensity_const _)) pos fun _ h => lengthMod_le_add h ..

theorem dens_sup_le : ∀ᵐ x ∂V.μ, V.dens t (S ⊔ S') T x ≤ V.dens t S T x + V.dens t S' T x + (relVal S S' - V.dens t S S' x) :=
  (V.isDensity_dens _ _ pos).ae_le (((V.isDensity_dens _ _ pos).add (V.isDensity_dens _ _ pos)).add (V.isDensity_contact _ _ pos))
    pos fun _ h => lengthMod_sup_le h ..

theorem dens_inf_le : ∀ᵐ x ∂V.μ, V.dens t S (T ⊓ T') x ≤ V.dens t S T x + V.dens t S T' x + (relVal T T' - V.dens t T T' x) :=
  (V.isDensity_dens _ _ pos).ae_le (((V.isDensity_dens _ _ pos).add (V.isDensity_dens _ _ pos)).add (V.isDensity_contact _ _ pos))
    pos fun _ h => lengthMod_inf_le h ..

theorem dens_mono (le : t ≤ t') : ∀ᵐ x ∂V.μ, V.dens t S T x ≤ V.dens t' S T x :=
  ae_le_of_forall_setIntegral_le (V.integrable_dens ..) (V.integrable_dens ..) fun A m _ => by
    have := mul_lengthMod_smul_le (V.part_nonneg m) pos.le le S T
    rw [V.lengthMod_part S T pos m, V.lengthMod_part S T (pos.trans_le le) m] at this
    exact le_of_mul_le_mul_left (by linarith) (mul_pos pos (pos.trans_le le))

theorem le_lengthMod_part {b : ℝ} (m : MeasurableSet A) (h : ∀ x ∈ A, b ≤ V.dens t S T x) :
    b * (t * V.μ.real A) ≤ lengthMod (t • V.part A) S T := by
  rw [V.lengthMod_part S T pos m, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (setIntegral_ge_of_const_le_real m (measure_ne_top _ _) h (V.integrable_dens ..).restrict) pos.le

theorem measure_both_le [G.SplitPlaces] {b : ℝ} (hb : 0 ≤ b) :
    b * (b * (t * V.μ.real {x | b ≤ V.dens t S S' x ∧ b ≤ V.dens t T T' x})) ≤
      lengthMod ((2 * t) • e) (G.tensor.left S ⊓ G.tensor.right T) (G.tensor.left S' ⊔ G.tensor.right T') := by
  set A := {x | b ≤ V.dens t S S' x ∧ b ≤ V.dens t T T' x}
  have m : MeasurableSet A :=
    (measurableSet_le measurable_const (V.measurable_dens ..)).inter (measurableSet_le measurable_const (V.measurable_dens ..))
  have double : t • V.part A + t • V.part A = (2 * t) • V.part A := by rw [two_mul, add_smul]
  have below : (2 * t) • V.part A ≤ (2 * t) • e :=
    smul_le_smul_of_nonneg_left ((V.chart.indicator_le (f := 1) (integrable_const _) zero_le_one m).trans_eq V.one) (by positivity)
  refine (mul_le_mul_of_nonneg_left (V.le_lengthMod_part S S' pos m fun _ h => h.1) hb).trans
    ((primality (smul_nonneg pos.le (V.part_nonneg m)) S S' T T' fun w nonneg le => ?_).trans
      (lengthMod_mono (double.trans_le below) le_rfl le_rfl))
  rw [double] at le
  obtain ⟨f, mf, range, rfl⟩ := V.onto 0 (2 * t) w (by simpa) (le.trans below)
  have int : Integrable f V.μ := .of_mem_Icc _ _ mf.aemeasurable (.of_forall range)
  have ind {B : Set V.X} (m : MeasurableSet B) (t : ℝ) : Integrable (B.indicator fun _ => t) V.μ := (integrable_const t).indicator m
  have mB : MeasurableSet (A ∩ {x | t ≤ f x}) := m.inter (measurableSet_le measurable_const mf)
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hb)
    ((V.le_lengthMod_part T T' pos mB fun _ h => h.1.2).trans (lengthMod_mono ?_ le_rfl le_rfl))
  · rw [← V.size_part mB, ← size_smul]
    refine size_mono (sub_le_iff_le_add.2 (sup_le ?_ (le_add_of_nonneg_left (smul_nonneg pos.le (V.part_nonneg mB)))))
    rw [V.smul_part m, V.chart.le_iff int (ind m _)] at le
    rw [V.smul_part m, V.smul_part mB, ← V.chart.map_add (ind mB t) (ind m t)]
    refine V.chart.mono_ae int ((ind mB t).add (ind m t)) (le.mono fun x le => ?_)
    by_cases a : x ∈ A <;> by_cases c : t ≤ f x <;> simp [a, c] at le ⊢ <;> linarith
  · rw [V.smul_part mB]
    exact V.chart.mono (ind mB t) int (indicator_le' (fun _ h => h.2) fun x _ => (range x).1)

end Spectrum

end LocalStep

end FontaineMazurTheory.Monodromy
