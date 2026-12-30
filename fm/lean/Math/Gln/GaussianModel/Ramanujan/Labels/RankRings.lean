import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.RingTheory.TwoSidedIdeal.Basic
import Mathlib.RingTheory.Congruence.Hom

noncomputable section

namespace RamanujanBound.Labels

open MeasureTheory Filter Topology

structure RankFn (A : Type) [Ring A] where
  toFun : A → ℝ
  zero : toFun 0 = 0
  add_le (x y) : toFun (x + y) ≤ toFun x + toFun y
  mul_le_left (x y) : toFun (x * y) ≤ toFun x
  mul_le_right (x y) : toFun (x * y) ≤ toFun y

variable {A B Ω Γ : Type} [Ring A] [Ring B] [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

theorem integrable_step {α : Type*} (s : SimpleFunc Ω α) (F : α → ℝ) : Integrable (fun ω => F (s ω)) μ :=
  (s.map F).integrable_of_isFiniteMeasure

namespace RankFn

instance : CoeFun (RankFn A) fun _ => A → ℝ := ⟨toFun⟩

attribute [simp] zero

variable (ν : RankFn A) (x y : A)

@[simp] theorem nonneg : 0 ≤ ν x := by simpa using ν.mul_le_left x 0

@[simp] theorem neg : ν (-x) = ν x :=
  le_antisymm (by simpa using ν.mul_le_left x (-1)) (by simpa using ν.mul_le_left (-x) (-1))

theorem sub_comm : ν (x - y) = ν (y - x) := by rw [← ν.neg, neg_sub]

theorem le_add_sub : ν x ≤ ν y + ν (x - y) := by simpa using ν.add_le y (x - y)

def comap (f : B →+* A) : RankFn B :=
  ⟨fun x => ν (f x), by simp, by simp [ν.add_le], by simp [ν.mul_le_left], by simp [ν.mul_le_right]⟩

@[simp] theorem comap_apply (f : B →+* A) (x) : ν.comap f x = ν (f x) := rfl

def mean : RankFn (SimpleFunc Ω A) where
  toFun x := ∫ ω, ν (x ω) ∂μ
  zero := by simp
  add_le x y := by
    rw [← integral_add (integrable_step ..) (integrable_step ..)]
    exact integral_mono (integrable_step ..) ((integrable_step ..).add (integrable_step ..)) fun _ => ν.add_le ..
  mul_le_left x y := integral_mono (integrable_step ..) (integrable_step ..) fun _ => ν.mul_le_left ..
  mul_le_right x y := integral_mono (integrable_step ..) (integrable_step ..) fun _ => ν.mul_le_right ..

theorem mean_apply (x : SimpleFunc Ω A) : ν.mean μ x = ∫ ω, ν (x ω) ∂μ := rfl

end RankFn

section

variable {I : Type} {A : I → Type} [∀ i, Ring (A i)] (l : Filter I) (ν : ∀ i, RankFn (A i))

def null : TwoSidedIdeal (∀ i, A i) :=
  .mk' {x | Tendsto (fun i => ν i (x i)) l (𝓝 0)} (by simp [tendsto_const_nhds])
    (fun h k => squeeze_zero (by simp) (fun i => (ν i).add_le ..) (by simpa using Tendsto.add h k)) (by simp)
    (squeeze_zero (by simp) fun i => (ν i).mul_le_right ..) (squeeze_zero (by simp) fun i => (ν i).mul_le_left ..)

def RingLim : Type := (null l ν).ringCon.Quotient

namespace RingLim

instance instRing : Ring (RingLim l ν) := inferInstanceAs (Ring (RingCon.Quotient _))

instance instAlgebra {F : Type} [CommRing F] [∀ i, Algebra F (A i)] : Algebra F (RingLim l ν) := inferInstanceAs (Algebra F (RingCon.Quotient _))

def mk : (∀ i, A i) →+* RingLim l ν := RingCon.mk' _

theorem mk_surjective : Function.Surjective (mk l ν) := Quotient.mk_surjective

def mkₐ (F : Type) [CommRing F] [∀ i, Algebra F (A i)] : (∀ i, A i) →ₐ[F] RingLim l ν := ⟨mk l ν, fun _ => rfl⟩

@[simp] theorem mkₐ_apply (F : Type) [CommRing F] [∀ i, Algebra F (A i)] (x) : mkₐ l ν F x = mk l ν x := rfl

variable {l ν} {x y : ∀ i, A i}

theorem mk_eq_mk : mk l ν x = mk l ν y ↔ Tendsto (fun i => ν i (x i - y i)) l (𝓝 0) :=
  (RingCon.eq _).trans ((TwoSidedIdeal.rel_iff ..).trans (TwoSidedIdeal.mem_mk' ..))

theorem mk_eq_zero : mk l ν x = 0 ↔ Tendsto (fun i => ν i (x i)) l (𝓝 0) := by simpa using mk_eq_mk (l := l) (ν := ν) (x := x) (y := 0)

def lift (f : (∀ i, A i) →+* B) (h : ∀ x, Tendsto (fun i => ν i (x i)) l (𝓝 0) → f x = 0) : RingLim l ν →+* B :=
  RingCon.lift _ f fun x y r => sub_eq_zero.1 ((map_sub f x y).symm.trans (h _ (mk_eq_mk.1 ((RingCon.eq _).2 r))))

@[simp] theorem lift_mk (f : (∀ i, A i) →+* B) (h) : lift f h (mk l ν x) = f x := rfl

end RingLim

abbrev Random : Type := RingLim l fun i => (ν i).mean μ

namespace Random

abbrev mk : (∀ i, SimpleFunc Ω (A i)) →+* Random μ l ν := RingLim.mk ..

variable {μ l ν}

def colour (S : Set Ω) : Random μ l ν := mk μ l ν fun _ => SimpleFunc.restrict 1 S

theorem commute_colour (S : Set Ω) (x : Random μ l ν) : Commute (colour S) x := by
  obtain ⟨x, rfl⟩ := RingLim.mk_surjective _ _ x
  refine Commute.map (funext fun i => SimpleFunc.ext fun ω => ?_) _
  by_cases h : MeasurableSet S
  · by_cases m : ω ∈ S <;> simp [h, m]
  · simp [SimpleFunc.restrict_of_not_measurable h]

@[simp] theorem colour_empty : (colour ∅ : Random μ l ν) = 0 := by simp only [colour, SimpleFunc.restrict_empty]; rfl

@[simp] theorem colour_univ : (colour .univ : Random μ l ν) = 1 := by simp only [colour, SimpleFunc.restrict_univ]; rfl

theorem colour_inter {S T : Set Ω} (h : MeasurableSet S) (k : MeasurableSet T) : (colour (S ∩ T) : Random μ l ν) = colour S * colour T := by
  simp only [colour, ← map_mul]; congr 1; ext i ω
  by_cases a : ω ∈ S <;> by_cases b : ω ∈ T <;> simp [h, k, a, b]

theorem colour_union {S T : Set Ω} (h : MeasurableSet S) (k : MeasurableSet T) (d : Disjoint S T) :
    (colour (S ∪ T) : Random μ l ν) = colour S + colour T := by
  simp only [colour, ← map_add]; congr 1; ext i ω
  simp [h, k, Set.indicator_union_of_disjoint d]

variable [Group Γ] [MulAction Γ Ω] [MeasurableConstSMul Γ Ω] [SMulInvariantMeasure Γ Ω μ]

def pull (γ : Γ) : Random μ l ν →+* Random μ l ν :=
  RingLim.lift ((mk μ l ν).comp (.mk' ⟨⟨fun x i => (x i).comp (γ • ·) (measurable_const_smul γ), rfl⟩, fun _ _ => rfl⟩ fun _ _ => rfl))
    fun x h => RingLim.mk_eq_zero.2 (h.congr fun i => (integral_smul_eq_self (g := γ) fun ω => ν i (x i ω)).symm)

theorem pull_mk (γ : Γ) (x) : pull γ (mk μ l ν x) = mk μ l ν fun i => (x i).comp (γ • ·) (measurable_const_smul γ) := rfl

@[simp] theorem pull_one (x : Random μ l ν) : pull (1 : Γ) x = x := by
  obtain ⟨x, rfl⟩ := RingLim.mk_surjective _ _ x
  rw [pull_mk]; congr 1; ext; simp

theorem pull_mul (γ δ : Γ) (x : Random μ l ν) : pull (γ * δ) x = pull δ (pull γ x) := by
  obtain ⟨x, rfl⟩ := RingLim.mk_surjective _ _ x
  simp only [pull_mk]; congr 1; ext; simp [mul_smul]

theorem pull_colour (γ : Γ) {S : Set Ω} (h : MeasurableSet S) : pull γ (colour S : Random μ l ν) = colour ((γ • ·) ⁻¹' S) := by
  rw [colour, pull_mk, colour]; congr 1; ext i ω
  by_cases m : γ • ω ∈ S <;> simp [h, measurable_const_smul γ h, m]

end Random

end

end RamanujanBound.Labels
