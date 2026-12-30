import Gln.GaussianModel.MaassForms.Curve.Group
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.AdelesAwayFromPrime
import Gln.GaussianModel.Foundations.Ideles.SiteEquidistribution

noncomputable section
namespace SteinbergRankThree.Line
open Maass GaussianFoundations.Ideles MeasureTheory Filter Topology

variable {F : Type} [Field F] [NumberField F] (v : Place F)

instance : MeasureSpace (Away v) := ⟨(volume.restrict {z : Adele F | ‖ev v z‖ ≤ 1}).map (Away.proj v)⟩

variable {v} in
theorem volume_apply {s : Set (Away v)} (m : MeasurableSet s) : volume s = volume {z | Away.proj v z ∈ s ∧ ‖ev v z‖ ≤ 1} :=
  (Measure.map_apply Away.continuous_proj.measurable m).trans (Measure.restrict_apply (Away.continuous_proj.measurable m))

variable {v} in
open Classical in
theorem isCompact_lift {s : Set (Away v)} (c : IsCompact s) : IsCompact {z | Away.proj v z ∈ s ∧ ‖ev v z‖ ≤ 1} := by
  refine ((c.image Away.continuous_adele).add (isCompact_cube (r := 0))).of_isClosed_subset
    ((c.isClosed.preimage Away.continuous_proj).inter (isClosed_le (continuous_ev v).norm continuous_const))
    fun z m => ⟨_, ⟨_, m.1, rfl⟩, _, ⟨by simp, fun w => ?_⟩, add_sub_cancel _ z⟩
  obtain rfl | n := eq_or_ne w v
  exacts [by simpa using m.2, by simp [Away.ev_proj n]]

instance : (volume : Measure (Away v)).IsAddHaarMeasure where
  lt_top_of_isCompact _ c := (volume_apply c.measurableSet).trans_lt (isCompact_lift c).measure_lt_top
  map_add_left_eq_self u := Measure.ext fun s m => by
    rw [Measure.map_apply (measurable_const_add u) m, volume_apply (measurable_const_add u m), volume_apply m, eq_comm,
      ← measure_preimage_add _ (Away.adele u)]
    congr 1; ext z; simp
  open_pos s o := fun ⟨u, m⟩ => (volume_apply o.measurableSet).trans_ne <| IsOpen.measure_ne_zero _ ((o.preimage Away.continuous_proj).and
    (by simpa [Metric.closedBall] using (IsUltrametricDist.isOpen_closedBall 0 one_ne_zero).preimage (continuous_ev v))) ⟨Away.adele u, by simpa⟩

open Classical in
instance : NoncompactSpace (Away v) := not_compactSpace_iff.1 fun _ => not_compactSpace_iff.2 inferInstance <|
  Function.Surjective.compactSpace (Away.continuous_inf (v := v)) fun y => ⟨Away.proj v (withArch y 0), by simp⟩

instance : MeasureSpace (Multiplicative (Away v)) := inferInstanceAs (MeasureSpace (Away v))

def Shift : HaarGroup where
  carrier := Multiplicative (Away v)
  locallyCompact := inferInstanceAs (LocallyCompactSpace (Away v))
  secondCountable := inferInstanceAs (SecondCountableTopology (Away v))
  t2 := inferInstanceAs (T2Space (Away v))
  borel := inferInstanceAs (BorelSpace (Away v))
  haar :=
    { lt_top_of_isCompact := (inferInstance : IsFiniteMeasureOnCompacts (volume : Measure (Away v))).1
      map_mul_left_eq_self := map_add_left_eq_self (volume : Measure (Away v))
      open_pos := (inferInstance : (volume : Measure (Away v)).IsOpenPosMeasure).1 }
  right := ⟨map_add_right_eq_self (volume : Measure (Away v))⟩

instance : MulAction (Shift v) (Away v) := Monoid.toMulAction (Shift v)
instance : IsMulCommutative (Shift v) := ⟨⟨add_comm (G := Away v)⟩⟩

abbrev Div := Divisor (Shift v) (Away v)

def disc (r : ℤ) : AddSubgroup F where
  carrier := {a | v.valuation F a ≤ WithZero.exp r}
  zero_mem' := by simp
  add_mem' := (v.valuation F).map_add_le
  neg_mem' := by simp

abbrev addr : F →+* Away v := algebraMap F (Away v)

variable {v}

theorem mem_disc {r a} : a ∈ disc v r ↔ v.valuation F a ≤ WithZero.exp r := .rfl

def shift : Away v ≃ₜ Shift v := .refl _

@[simp] theorem shift_smul (x u : Away v) : shift x • u = x + u := rfl
@[simp] theorem shift_zero : shift (0 : Away v) = 1 := rfl
@[simp] theorem shift_mul (x u : Away v) : shift x * shift u = shift (x + u) := rfl
@[simp] theorem shift_inv (u : Away v) : (shift u)⁻¹ = shift (-u) := rfl

def modulus : (Away v)ˣ →* ℝ := NNReal.toRealHom.toMonoidHom.comp (distribHaarChar (Away v))

theorem far_plane : far (Shift v) (Away v) = cocompact _ := far_self (G := Shift v)

instance : Points (Shift v) (Away v) where
  free := .of_forall fun g x h => (add_eq_right (a := shift.symm g)).1 h
  nonempty := ⟨0⟩
  unbounded x := by rw [far_plane]; exact .of_forall fun y => ⟨shift (y - x), sub_add_cancel y x⟩

def divisor (f : Away v → ℝ) (n : ∀ u, 0 ≤ f u) (c : Continuous f) (s : HasCompactSupport f) : Div v := Divisor.ofFun (G := Shift v) f n c s

@[simp] theorem coe_divisor (f : Away v → ℝ) (n c s) : ⇑(divisor f n c s) = f := rfl
@[fun_prop] theorem continuous_div (A : Div v) : Continuous A := Divisor.continuous (G := Shift v) A
theorem hasCompactSupport_div (A : Div v) : HasCompactSupport A := Divisor.hasCompactSupport (G := Shift v) A

def pull (t : (Away v)ˣ) (A : Div v) : Div v :=
  divisor (fun u => A (t • u)) (by simp) (by fun_prop) ((hasCompactSupport_div A).comp_homeomorph (.smul t))

@[simp] theorem pull_apply (t) (A : Div v) (u) : pull t A u = A (t • u) := rfl

def pullProfile (t : (Away v)ˣ) (α : Profile (Shift v)) : Profile (Shift v) := pull t α

@[simp] theorem pullProfile_apply (t) (α : Profile (Shift v)) (u) : pullProfile t α (shift u) = α (shift (t • u)) := rfl

@[simp] theorem about_apply (α : Profile (Shift v)) (u x : Away v) : α.about u x = α (shift (x - u)) := by
  have (g : Shift v) : g • u = x ↔ g = shift (x - u) := (eq_sub_iff_add_eq (a := shift.symm g)).symm
  simp only [Divisor.about_apply, this, finsum_cond_eq_left]

variable (v) in
structure Embedding (K : Type) [NormedField K] where
  pos : F →+* K
  base : ℝ
  one_lt : 1 < base
  norm_eq {a r} : v.valuation F a = WithZero.exp r → ‖pos a‖ = base ^ r

end SteinbergRankThree.Line
