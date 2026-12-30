import Gln.GaussianModel.Foundations.Slopes.TensorSlopes02

noncomputable section
namespace GaussianFoundations.Splitting
open Lin.Sub MeasureTheory NNReal

inductive Tilt (α : Type)
  | nil
  | cons (a : ℝ≥0) (Z : α) (t : Tilt α)

namespace Tilt
section
variable {α β γ : Type} {p q : α → Prop} {f g : α → ℝ}

@[simp] def All (p : α → Prop) : Tilt α → Prop | nil => True | cons _ Z t => p Z ∧ t.All p
@[simp] protected def map (f : α → β) : Tilt α → Tilt β | nil => nil | cons a Z t => cons a (f Z) (t.map f)
@[simp] def append : Tilt α → Tilt α → Tilt α | nil, s => s | cons a Z t, s => cons a Z (t.append s)
@[simp] def sum (f : α → ℝ) : Tilt α → ℝ | nil => 0 | cons a Z t => a * f Z + t.sum f
def weight (t : Tilt α) : ℝ := t.sum fun _ => 1

variable (t : Tilt α) {s : Tilt α}

@[simp] theorem all_map {f : α → β} {p} : (t.map f).All p ↔ t.All fun Z => p (f Z) := by induction t <;> simp [*]
@[simp] theorem all_append : (t.append s).All p ↔ t.All p ∧ s.All p := by induction t <;> simp [*, and_assoc]
@[simp] theorem sum_map {f : α → β} {g} : (t.map f).sum g = t.sum fun Z => g (f Z) := by induction t <;> simp [*]
@[simp] theorem sum_append : (t.append s).sum f = t.sum f + s.sum f := by induction t <;> simp [*, add_assoc]
@[simp] protected theorem map_map {f : α → β} {g : β → γ} : (t.map f).map g = t.map fun Z => g (f Z) := by induction t <;> simp [*]
@[simp] theorem map_append {f : α → β} : (t.append s).map f = (t.map f).append (s.map f) := by induction t <;> simp [*]
@[simp] theorem map_id : (t.map fun Z => Z) = t := by induction t <;> simp [*]
theorem all (h : ∀ Z, p Z) : t.All p := by induction t <;> simp [*]
theorem sum_add : (t.sum fun Z => f Z + g Z) = t.sum f + t.sum g := by induction t <;> grind [sum]
theorem sum_mul (c : ℝ) : (t.sum fun Z => c * f Z) = c * t.sum f := by induction t <;> grind [sum]
@[simp] theorem sum_const (c : ℝ) : (t.sum fun _ => c) = t.weight * c := by unfold weight; induction t <;> grind [sum]

variable {t}

theorem All.imp (h : t.All p) (k : ∀ Z, p Z → q Z) : t.All q := by induction t <;> simp_all
theorem All.and (h : t.All p) (k : t.All q) : t.All fun Z => p Z ∧ q Z := by induction t <;> simp_all
theorem All.map_eq {f g : α → β} (h : t.All fun Z => f Z = g Z) : t.map f = t.map g := by induction t <;> simp_all
theorem All.sum_eq (h : t.All fun Z => f Z = g Z) : t.sum f = t.sum g := by induction t <;> simp_all

theorem All.sum_le (h : t.All fun Z => f Z ≤ g Z) : t.sum f ≤ t.sum g := by
  induction t with
  | nil => rfl
  | cons a Z t ih => exact add_le_add (mul_le_mul_of_nonneg_left h.1 a.2) (ih h.2)

theorem All.eventually {σ : Type*} {l : Filter σ} {p : σ → α → Prop} (h : t.All fun Z => ∀ᶠ n in l, p n Z) : ∀ᶠ n in l, t.All (p n) := by
  induction t <;> simp_all

theorem All.abs_sub_le {ε : ℝ} (h : t.All fun Z => |f Z - g Z| ≤ ε) : |t.sum f - t.sum g| ≤ t.weight * ε := by
  simp only [abs_sub_le_iff, sub_le_iff_le_add, ← sum_const, ← sum_add] at *
  exact ⟨(h.imp fun _ h => h.1).sum_le, (h.imp fun _ h => h.2).sum_le⟩

theorem weight_nonneg (t : Tilt α) : 0 ≤ t.weight := by simpa using (t.all fun _ => zero_le_one).sum_le

end

variable {L : Lin} {ι κ : Type} [Finite ι] [Finite κ] (t : Tilt (L.Sub ι)) (t' : Tilt (L.Sub κ))

protected def tens : Tilt (L.Sub (ι × κ)) := (t.map (left κ)).append (t'.map (right ι))

variable [Ranked L] [Degrees L] (D : ι → L.Div) (E : κ → L.Div)

protected def deg (X : L.Sub ι) : ℝ := deg D X + t.sum fun Z => rk (X ⊓ Z)

@[simp] protected theorem deg_bot : t.deg D ⊥ = 0 := by simp [Tilt.deg]

omit [Degrees L] in
theorem sum_supermodular (X Y : L.Sub ι) :
    (t.sum fun Z => rk (X ⊓ Z)) + (t.sum fun Z => rk (Y ⊓ Z)) ≤ (t.sum fun Z => rk ((X ⊔ Y) ⊓ Z)) + t.sum fun Z => rk (X ⊓ Y ⊓ Z) := by
  simp only [← sum_add]; exact (t.all fun Z => by rw [← rk_sup_add_inf, ← inf_inf_distrib_right]; gcongr; order).sum_le

protected def hn : HarderNarasimhanLattice (Bdl (L := L)).Mem rk (t.deg D) :=
  .ofRank (fun {X Y} x y => ⟨Bdl.sup x y, Bdl.inf x y, by unfold Tilt.deg; linarith [deg_sup_add_inf D x y, t.sum_supermodular X Y]⟩) <|
    let ⟨_, h⟩ := (hn D).bounded (b := ⊤) Bdl.top
    ⟨_, fun X x => add_le_add (h X x le_top) (t.all fun Z => rk_mono (inf_le_right (a := X) (b := Z))).sum_le⟩

omit [Degrees L] in
theorem continuous_sum : Continuous fun X => t.sum fun Z => rk (X ⊓ Z) := by induction t <;> simp only [sum] <;> fun_prop

theorem isClosed (c : ℝ) : IsClosed {X | Bdl X ∧ c ≤ t.deg D X} := isClosed_iff_frequently.2 fun X h =>
  (bdl_and_height_le_of_tendsto Filter.tendsto_id ((((continuous_vol D).add t.continuous_sum).tendsto X).sub_const c)
    (h.mono fun _ h => h.imp_right fun h => by simp [Tilt.deg, deg] at *; linarith)).imp_right fun h => by simp [Tilt.deg, deg] at *; linarith

instance [Complete L] : (t.hn D).IsComplete := HarderNarasimhanLattice.isComplete_of_closed _ (t.isClosed D)

protected abbrev h0 : ℝ → ℝ := (t.hn D).h0 ⊥ ⊤
protected abbrev step : ℝ → L.Sub ι := (t.hn D).step ⊥ ⊤
abbrev law : Measure ℝ := (t.hn D).law ⊥ ⊤

structure HasSlopes (μ : Measure ℝ) : Prop where
  finite : IsFiniteMeasure μ
  integrable : Integrable (fun x => x) μ
  h0_eq (w) : t.h0 D w = ∫ x, max (x + w) 0 ∂μ

protected abbrev Adds : Prop := HarderNarasimhanLattice.Adds (t.hn D) (t'.hn E) ((t.tens t').hn fun p => D p.1 + E p.2) ⊥ ⊤ ⊥ ⊤ ⊥ ⊤

end Tilt

variable (L : Lin) [Sited L] [Degrees L]

def C4 : Prop := ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (D E) ⦃S : Set Site⦄ ⦃t : Tilt (L.Sub ι)⦄ ⦃t' : Tilt (L.Sub κ)⦄,
  t.All (On S).Mem → t'.All (On Sᶜ).Mem → ∀ ⦃X' X Y' Y⦄, On S X' → On S X → On Sᶜ Y' → On Sᶜ Y → IsSubbundlePair X' X → IsSubbundlePair Y' Y →
    HarderNarasimhanLattice.Adds (t.hn D) (t'.hn E) ((t.tens t').hn fun p => D p.1 + E p.2) X' X Y' Y (X'.tens Y ⊔ X.tens Y') (X.tens Y)

def FreeC4 : Prop := ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (D E) ⦃S : Set Site⦄ ⦃t : Tilt (L.Sub ι)⦄ ⦃t' : Tilt (L.Sub κ)⦄,
  t.All (On S).Mem → t'.All (On Sᶜ).Mem →
    ∃ μ ν, t.HasSlopes D μ ∧ t'.HasSlopes E ν ∧ (t.tens t').HasSlopes (fun p => D p.1 + E p.2) (μ ∗ ν)

end GaussianFoundations.Splitting
