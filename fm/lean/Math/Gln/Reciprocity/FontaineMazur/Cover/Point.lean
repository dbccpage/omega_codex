import Gln.Reciprocity.FontaineMazur.WeilPairing.Defs

noncomputable section

open MeasureTheory Real Set
open scoped ContDiff Matrix

namespace FontaineMazurTheory

class SheetGroup (K : Type) [Group K] extends MetricSpace K, MeasureSpace K where
  [compactSpace : CompactSpace K]
  [borelSpace : BorelSpace K]
  [isTopologicalGroup : IsTopologicalGroup K]
  [isometricLeft : IsIsometricSMul K K]
  [isometricRight : IsIsometricSMul Kᵐᵒᵖ K]
  [isProbabilityMeasure : IsProbabilityMeasure (volume : Measure K)]
  [isHaarMeasure : (volume : Measure K).IsHaarMeasure]
  [isInvInvariant : (volume : Measure K).IsInvInvariant]
  rank : ℕ
  rep : K →* Matrix (Fin rank) (Fin rank) ℝ
  rep_inv : ∀ k, rep k⁻¹ = (rep k)ᵀ
  continuous_rep : Continuous rep
  injective_rep : Function.Injective rep

attribute [instance 50] SheetGroup.toMetricSpace SheetGroup.toMeasureSpace SheetGroup.compactSpace
  SheetGroup.borelSpace SheetGroup.isTopologicalGroup SheetGroup.isometricLeft SheetGroup.isometricRight
  SheetGroup.isProbabilityMeasure SheetGroup.isHaarMeasure SheetGroup.isInvInvariant

instance (priority := 50) instIsMulRightInvariantVolume_reciprocity {K : Type} [Group K] [SheetGroup K] : (volume : Measure K).IsMulRightInvariant := by
  rw [← Measure.inv_eq_self (volume : Measure K)]; infer_instance

@[ext] structure Pt (K : Type) where
  u : ℝ
  sheet : K

variable {K : Type}

namespace Pt

@[simps] def equivProd : Pt K ≃ ℝ × K := ⟨fun x => (x.u, x.sheet), fun x => ⟨x.1, x.2⟩, fun _ => rfl, fun _ => rfl⟩

def freq (x : Pt K) : ℝ := exp x.u

theorem frequency_pos₂ (x : Pt K) : 0 < x.freq := exp_pos _

@[simp] theorem frequency_mk (u : ℝ) (κ : K) : (mk u κ).freq = exp u := rfl

open Lean Meta Qq Mathlib.Meta.Positivity in
@[positivity Pt.freq _] def evalFrequencyPositivity : PositivityExt where
  eval {u α} _ pα? e := match pα? with | none => pure .none | some _ => do
    match u, α, e with
    | 0, ~q(ℝ), ~q(@Pt.freq $K $x) => assertInstancesCommute; return .positive q(Pt.frequency_pos₂ $x)
    | _, _, _ => throwError "not a frequency"

variable [Group K] (x y : Pt K)

instance instGroup : Group (Pt K) where
  mul x y := ⟨x.u + y.u, x.sheet * y.sheet⟩
  one := ⟨0, 1⟩
  inv x := ⟨-x.u, x.sheet⁻¹⟩
  mul_assoc _ _ _ := Pt.ext (add_assoc ..) (mul_assoc ..)
  one_mul _ := Pt.ext (zero_add _) (one_mul _)
  mul_one _ := Pt.ext (add_zero _) (mul_one _)
  inv_mul_cancel _ := Pt.ext (neg_add_cancel _) (inv_mul_cancel _)

@[simp] theorem mul_u : (x * y).u = x.u + y.u := rfl
@[simp] theorem mul_sheet : (x * y).sheet = x.sheet * y.sheet := rfl
@[simp] theorem one_u : (1 : Pt K).u = 0 := rfl
@[simp] theorem one_sheet : (1 : Pt K).sheet = 1 := rfl
@[simp] theorem inv_u : x⁻¹.u = -x.u := rfl
@[simp] theorem inv_sheet : x⁻¹.sheet = x.sheet⁻¹ := rfl
@[simp] theorem pow_u (n : ℕ) : (x ^ n).u = n * x.u := by induction n <;> simp [pow_succ, add_mul, *]
@[simp] theorem pow_sheet (n : ℕ) : (x ^ n).sheet = x.sheet ^ n := by induction n <;> simp [pow_succ, *]
@[simp] theorem zpow_u (n : ℤ) : (x ^ n).u = n * x.u := by cases n <;> simp; ring
@[simp] theorem zpow_sheet (n : ℤ) : (x ^ n).sheet = x.sheet ^ n := by cases n <;> simp
@[simp] theorem frequency_mul : (x * y).freq = x.freq * y.freq := exp_add ..
@[simp] theorem frequency_one : (1 : Pt K).freq = 1 := exp_zero
@[simp] theorem frequency_inv : x⁻¹.freq = x.freq⁻¹ := exp_neg _

@[simps] def central (u : ℝ) : Pt K := ⟨u, 1⟩

@[simp] theorem frequency_central (u : ℝ) : (central u : Pt K).freq = exp u := rfl

theorem central_mul_comm (u : ℝ) : central u * x = x * central u := by ext <;> simp [add_comm]

@[simps] def frob (p : ℕ) (g : K) : Pt K := ⟨log p, g⟩

omit [Group K] in
theorem frequency_frobenius {p : ℕ} (hp : 0 < p) (g : K) : (frob p g).freq = p := exp_log (by positivity)

variable [SheetGroup K]

instance instMetricSpace : MetricSpace (Pt K) := .induced equivProd equivProd.injective inferInstance

theorem dist_eq : dist x y = max |x.u - y.u| (dist x.sheet y.sheet) := rfl

def isometryProd : Pt K ≃ᵢ ℝ × K := ⟨equivProd, fun _ _ => rfl⟩

@[fun_prop] theorem continuous_u : Continuous (u : Pt K → ℝ) := isometryProd.continuous.fst
@[fun_prop] theorem continuous_sheet : Continuous (sheet : Pt K → K) := isometryProd.continuous.snd
@[fun_prop] theorem continuous_frequency : Continuous (freq : Pt K → ℝ) := continuous_u.rexp

@[fun_prop] theorem continuous_mk {X : Type*} [TopologicalSpace X] {f : X → ℝ} {g : X → K} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun a => mk (f a) (g a) := isometryProd.symm.continuous.comp (hf.prodMk hg)

@[fun_prop] theorem continuous_central : Continuous (central : ℝ → Pt K) := continuous_mk continuous_id continuous_const
@[fun_prop] theorem continuous_frob (p : ℕ) : Continuous (frob p : K → Pt K) := continuous_mk continuous_const continuous_id

instance instIsTopologicalGroup : IsTopologicalGroup (Pt K) where
  continuous_mul := continuous_mk (by fun_prop) (by fun_prop)
  continuous_inv := continuous_mk (by fun_prop) (by fun_prop)

instance : IsIsometricSMul (Pt K) (Pt K) := ⟨fun _ => .of_dist_eq fun _ _ => by simp [dist_eq]⟩
instance : IsIsometricSMul (Pt K)ᵐᵒᵖ (Pt K) := ⟨fun _ => .of_dist_eq fun _ _ => by simp [dist_eq]⟩

instance : ProperSpace (Pt K) :=
  isometryProd.symm.isometry.antilipschitz.properSpace isometryProd.symm.continuous isometryProd.symm.surjective

instance : MeasureSpace (Pt K) :=
  letI := borel (Pt K)
  ⟨(volume : Measure (ℝ × K)).map equivProd.symm⟩

instance instBorelSpace : BorelSpace (Pt K) := ⟨rfl⟩

def measurableProd : ℝ × K ≃ᵐ Pt K := isometryProd.symm.toHomeomorph.toMeasurableEquiv

theorem measurePreserving : MeasurePreserving (measurableProd : ℝ × K → Pt K) := ⟨measurableProd.measurable, rfl⟩

theorem measurePreserving_mk {f : ℝ → ℝ} {g : K → K} (hf : MeasurePreserving f) (hg : MeasurePreserving g) :
    MeasurePreserving fun x : Pt K => mk (f x.u) (g x.sheet) :=
  (measurePreserving.comp (hf.prod hg)).comp (measurePreserving.symm measurableProd)

instance : (volume : Measure (Pt K)).IsMulRightInvariant :=
  ⟨fun x => (measurePreserving_mk (measurePreserving_add_right _ x.u) (measurePreserving_mul_right _ x.sheet)).map_eq⟩

instance : (volume : Measure (Pt K)).IsInvInvariant :=
  ⟨(measurePreserving_mk (K := K) (Measure.measurePreserving_neg _) (Measure.measurePreserving_inv _)).map_eq⟩

instance : (volume : Measure (Pt K)).IsHaarMeasure where
  map_mul_left_eq_self x :=
    (measurePreserving_mk (measurePreserving_add_left _ x.u) (measurePreserving_mul_left _ x.sheet)).map_eq
  toIsFiniteMeasureOnCompacts := Measure.IsFiniteMeasureOnCompacts.map volume (isometryProd (K := K)).symm.toHomeomorph
  toIsOpenPosMeasure := (isometryProd (K := K)).symm.continuous.isOpenPosMeasure_map isometryProd.symm.surjective

theorem integrable_iff {E : Type*} [NormedAddCommGroup E] {f : Pt K → E} :
    Integrable f ↔ Integrable fun x : ℝ × K => f ⟨x.1, x.2⟩ :=
  (measurePreserving.integrable_comp_emb measurableProd.measurableEmbedding).symm

theorem integral_eq_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Pt K → E) :
    ∫ x, f x = ∫ x : ℝ × K, f ⟨x.1, x.2⟩ := (measurePreserving.integral_comp' f).symm

theorem integral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Pt K → E} (h : Integrable f) :
    ∫ x, f x = ∫ u, ∫ κ, f ⟨u, κ⟩ := (integral_eq_prod f).trans (integral_prod _ (integrable_iff.1 h))

theorem integral_mul (f : ℝ → ℝ) (g : K → ℝ) : ∫ x : Pt K, f x.u * g x.sheet = (∫ u, f u) * ∫ κ, g κ :=
  (integral_eq_prod _).trans (integral_prod_mul f g)

variable (K) in
abbrev Ambient := ℝ × (Fin (SheetGroup.rank K) → Fin (SheetGroup.rank K) → ℝ)

def coord : Ambient K := (x.u, fun i j => SheetGroup.rep x.sheet i j)

end Pt

namespace Cover

def base (D : ℝ → ℝ) (x : Pt K) : ℝ := D x.u

def Admissible (d : ℝ) (D : Pt K → ℝ) : Prop := ∃ c : ℝ → ℝ, Integrable c ∧ D ≤ base c ∧ Weil.deg c < d

variable [Group K]

def left (x : Pt K) (D : Pt K → ℝ) (y : Pt K) : ℝ := D (x⁻¹ * y)

def right (k : Pt K) (D : Pt K → ℝ) (y : Pt K) : ℝ := k.freq * D (y * k)

def reflect (D : Pt K → ℝ) (y : Pt K) : ℝ := y.freq⁻¹ * D y⁻¹

variable [SheetGroup K]

def deg (D : Pt K → ℝ) : ℝ := ∫ x, D x

def wt (D : Pt K → ℝ) : ℝ := ∫ x, x.freq * D x

structure IsDivisor (D : Pt K → ℝ) : Prop where
  nonneg : 0 ≤ D
  integrable : Integrable D

structure IsTest (D : Pt K → ℝ) : Prop where
  smooth : ∃ f : Pt.Ambient K → ℝ, ContDiff ℝ ∞ f ∧ ∀ x, D x = f x.coord
  hasCompactSupport : HasCompactSupport D

structure IsTestDivisor (D : Pt K → ℝ) : Prop extends IsTest D where
  nonneg : 0 ≤ D

end Cover

end FontaineMazurTheory
