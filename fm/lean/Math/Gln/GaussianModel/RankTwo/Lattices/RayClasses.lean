import Gln.GaussianModel.RankTwo.Lattices.BaseField

noncomputable section
namespace RankTwoForms
open NumberField IsDedekindDomain Filter Topology MeasureTheory

instance (i) : NeZero (datum.ord i) := .of_pos (datum.ord_pos i)

def RayClass : Type := ∀ i, ZMod (datum.ord i)
instance : Fintype RayClass := inferInstanceAs (Fintype (∀ i, ZMod (datum.ord i)))
instance : DecidableEq RayClass := inferInstanceAs (DecidableEq (∀ i, ZMod (datum.ord i)))
instance : NormedAddCommGroup RayClass :=
  letI : AddCommGroup RayClass := inferInstanceAs (AddCommGroup (∀ i, ZMod (datum.ord i)))
  AddGroupNorm.toNormedAddCommGroup ⟨⟨fun c => if c = 0 then 0 else 4⁻¹, by simp, fun a b => by split_ifs <;> simp_all, by simp⟩, by simp⟩
instance : DiscreteTopology RayClass := Finite.instDiscreteTopology
instance : MeasureSpace RayClass := letI : MeasurableSpace RayClass := ⊤; ⟨(Fintype.card RayClass : ENNReal)⁻¹ • .count⟩
instance : BorelSpace RayClass := ⟨borel_eq_top_of_discrete.symm⟩
theorem RayClass.volume_eq : volume = (Fintype.card RayClass : ENNReal)⁻¹ • Measure.count (α := RayClass) := rfl
theorem RayClass.norm_eq (c : RayClass) : ‖c‖ = if c = 0 then 0 else 4⁻¹ := rfl
theorem RayClass.card_eq : Fintype.card RayClass = ∏ i, datum.ord i := (Fintype.card_pi (α := fun i => ZMod (datum.ord i))).trans (by simp)
instance : IsProbabilityMeasure (volume : Measure RayClass) := ⟨by simp [RayClass.volume_eq, ENNReal.inv_mul_cancel]⟩
instance : (volume : Measure RayClass).IsAddHaarMeasure :=
  have : (Measure.count : Measure RayClass).IsOpenPosMeasure := ⟨fun _ _ n => Measure.count_ne_zero n⟩
  have : (Measure.count : Measure RayClass).IsAddHaarMeasure := ⟨⟩
  .smul _ (by simp) (by simp)
def RayClass.equiv : RayClass ≃+ ∀ i, ZMod (datum.ord i) := .refl _
def rayClass : Cls →+ RayClass := .mk' (fun c => RayClass.equiv.symm fun i => c i) fun _ _ => funext fun _ => Int.cast_add ..
def RayClass.lift (c : RayClass) : Cls := fun i => (RayClass.equiv c i).val
@[simp] theorem rayClass_lift (c : RayClass) : rayClass c.lift = c := funext fun _ => (Int.cast_natCast _).trans (ZMod.natCast_zmod_val _)

abbrev LegTurn : Type := (Fin datum.d → ℝ) × Cls
abbrev PositionAngleClass : Type := (Fin datum.d → UnitAddCircle) × RayClass
abbrev LogLeg : Type := ℝ × LegTurn
abbrev Posn : Type := ℝ × PositionAngleClass
instance : (volume : Measure PositionAngleClass).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure ..

@[simps] def posn : LogLeg →+ Posn :=
  ⟨⟨fun x => (x.1, fun i => x.2.1 i, rayClass x.2.2), Prod.ext rfl (Prod.ext rfl (map_zero _))⟩, fun _ _ => Prod.ext rfl (Prod.ext rfl (map_add ..))⟩
@[fun_prop] theorem continuous_toLogPosition : Continuous posn := continuous_fst.prodMk
  ((continuous_pi fun i => continuous_quot_mk.comp (by fun_prop)).prodMk ((continuous_of_discreteTopology (f := rayClass)).comp continuous_snd.snd))
@[simps] def Posn.lift (z : Posn) : LogLeg := (z.1, fun i => (AddCircle.equivIco 1 (-2⁻¹ : ℝ) (z.2.1 i)).1, z.2.2.lift)
@[simp] theorem position_lift (z : Posn) : posn z.lift = z :=
  Prod.ext rfl (Prod.ext (funext fun i => (AddCircle.equivIco 1 _).left_inv (z.2.1 i)) (rayClass_lift _))

abbrev MainLog : Type := ℝ × (Fin datum.d → ℝ)
@[simps] def LogLeg.ofMain : MainLog →+ LogLeg := ⟨⟨fun x => (x.1, x.2, 0), rfl⟩, fun _ _ => rfl⟩
@[simps] def LogLeg.main : LogLeg →+ MainLog := ⟨⟨fun x => (x.1, x.2.1), rfl⟩, fun _ _ => rfl⟩
@[fun_prop] theorem LogLeg.continuous_ofMain : Continuous ofMain := continuous_fst.prodMk (by fun_prop)
@[fun_prop] theorem LogLeg.continuous_main : Continuous main := continuous_fst.prodMk (by fun_prop)
def archLog : LogLeg →+ Arch := .mk' (fun x => datum.log (LogLeg.main x) + ∑ i, x.2.2 i • datum.logRoot i) fun _ _ => by
  simp only [map_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel
theorem archLog_apply (x) : archLog x = datum.log (x.1, x.2.1) + ∑ i, x.2.2 i • datum.logRoot i := rfl
@[fun_prop] theorem continuous_archLog : Continuous archLog := by rw [funext archLog_apply]; fun_prop

def Leg : Type := Multiplicative LogLeg
instance : NormedCommGroup Leg := inferInstanceAs (NormedCommGroup (Multiplicative LogLeg))
instance : ProperSpace Leg := inferInstanceAs (ProperSpace LogLeg)
instance : Inhabited Leg := ⟨1⟩

abbrev fldRoot (r : ℝ) : ℝ := Real.exp (Real.log r / (2 * fldDeg))

namespace Leg
variable (s w : Leg) (x y : LogLeg) {r : ℝ}

protected def log : LogLeg := Multiplicative.toAdd s
protected def exp : Leg := Multiplicative.ofAdd x
@[ext] theorem ext {s w : Leg} (h : s.log = w.log) : s = w := h
@[simp] theorem log_exp : (Leg.exp x).log = x := rfl
@[simp] theorem exp_log : .exp s.log = s := rfl
@[simp] theorem log_one : (1 : Leg).log = 0 := rfl
@[simp] theorem log_mul : (s * w).log = s.log + w.log := rfl
@[simp] theorem log_inv : s⁻¹.log = -s.log := rfl
@[simp] theorem log_div : (s / w).log = s.log - w.log := rfl
@[simp] theorem log_pow (n : ℕ) : (s ^ n).log = n • s.log := rfl
@[simp] theorem exp_zero : Leg.exp 0 = 1 := rfl
theorem exp_add : Leg.exp (x + y) = .exp x * .exp y := rfl
theorem exp_neg : Leg.exp (-x) = (Leg.exp x)⁻¹ := rfl
theorem exp_sub : Leg.exp (x - y) = .exp x / .exp y := rfl
theorem norm_eq : ‖s‖ = ‖s.log‖ := rfl
@[fun_prop] theorem continuous_log : Continuous Leg.log := continuous_id
@[fun_prop] theorem continuous_exp : Continuous Leg.exp := continuous_id

@[coe] abbrev toReal : ℝ := Real.exp s.log.1
instance : Coe Leg ℝ := ⟨toReal⟩
@[simp] theorem pos : (0 : ℝ) < s := by positivity
@[simp, norm_cast] theorem coe_one : ((1 : Leg) : ℝ) = 1 := Real.exp_zero
@[simp, norm_cast] theorem coe_mul : ((s * w : Leg) : ℝ) = s * w := Real.exp_add ..
@[simp, norm_cast] theorem coe_inv : ((s⁻¹ : Leg) : ℝ) = (s : ℝ)⁻¹ := Real.exp_neg _
@[simp, norm_cast] theorem coe_div : ((s / w : Leg) : ℝ) = s / w := Real.exp_sub ..
@[simp, norm_cast] theorem coe_pow (n : ℕ) : ((s ^ n : Leg) : ℝ) = (s : ℝ) ^ n := Real.exp_nsmul ..
@[simp] theorem coe_exp : (Leg.exp x : ℝ) = Real.exp x.1 := rfl

def real (r : ℝ) : Leg := .exp (Real.log r, 0)
@[simp] theorem coe_real (p : 0 < r) : (real r : ℝ) = r := Real.exp_log p
@[simp] theorem log_real (r) : (real r).log = (Real.log r, 0) := rfl
@[simp] theorem real_one : real 1 = 1 := by ext : 1; simp
theorem real_mul {t : ℝ} (p : 0 < r) (q : 0 < t) : real (r * t) = real r * real t := by ext : 1; simp [Real.log_mul, p.ne', q.ne']
theorem real_inv (r : ℝ) : real r⁻¹ = (real r)⁻¹ := by ext : 1; simp

abbrev cls : Cls := s.log.2.2

def val : Adele := ((archLog s.log).exp, 1)
@[simp] theorem val_one : val 1 = 1 := by ext <;> simp [val]
theorem val_mul : (s * w).val = s.val * w.val := by ext <;> simp [val, Complex.exp_add]
@[simp] theorem val_mul_inv : s.val * s⁻¹.val = 1 := by simp [← val_mul]
@[simp] theorem val_inv_mul : s⁻¹.val * s.val = 1 := by simp [← val_mul]
@[fun_prop] theorem continuous_val : Continuous val := by unfold val; fun_prop

def root : Adele := (((2⁻¹ : ℝ) • archLog s.log).exp, 1)
@[simp] theorem root_one : root 1 = 1 := by ext <;> simp [root]
theorem root_mul : (s * w).root = s.root * w.root := by ext <;> simp [root, Complex.exp_add]
@[simp] theorem root_mul_inv : s.root * s⁻¹.root = 1 := by simp [← root_mul]
@[simp] theorem root_inv_mul : s⁻¹.root * s.root = 1 := by simp [← root_mul]
@[simp] theorem root_mul_self : s.root * s.root = s.val := by ext <;> simp [root, val, ← Complex.exp_add]; ring_nf
theorem root_sq : s.root ^ 2 = s.val := by rw [sq, root_mul_self]
@[simp] theorem root_snd : s.root.2 = 1 := rfl
theorem isUnit_root : IsUnit s.root := .of_mul_eq_one _ s.root_mul_inv
@[fun_prop] theorem continuous_root : Continuous root := by unfold root; fun_prop

def half : Leg := .exp (2⁻¹ * s.log.1, (2⁻¹ : ℝ) • s.log.2.1, 0)
theorem half_mul_self {s : Leg} (z : s.cls = 0) : s.half * s.half = s := by ext <;> simp [half, z] <;> ring
theorem val_half {s : Leg} (z : s.cls = 0) : s.half.val = s.root := by rw [← root_mul_self, ← root_mul, half_mul_self z]

def unit (k : (Fin datum.d → ℤ) × Cls) : Leg := .exp (0, fun i => k.1 i, fun i => datum.ord i * k.2 i)
@[simp] theorem coe_unit (k) : (unit k : ℝ) = 1 := Real.exp_zero

theorem val_eq {s : Leg} {a : FldInt} (d : a - 1 ∈ datum.N) (e : ∀ v, (archLog s.log v).exp = v.embedding a) : s.val = a :=
  Prod.ext (ArchOf.ext e) (Ideal.Quotient.eq.2 d).symm
theorem exists_unit (k) : ∃ u : FldIntˣ, (unit (k, 0)).val = (u : FldInt) :=
  (datum.unit k).imp fun _ h => val_eq h.1 (by simpa [archLog_apply, unit] using h.2)

def mu : Leg := .exp (LogLeg.ofMain datum.logMu)
@[simp] theorem cls_mu : mu.cls = 0 := rfl
@[simp] theorem val_mu : mu.val = auxMu := val_eq datum.mu_mem (by simpa [archLog_apply, mu, auxMu] using datum.exp_logMu)

end Leg

abbrev ClassFld : Type := Fld
abbrev classDeg : ℕ := Module.finrank ℚ ClassFld
theorem classDeg_pos : 0 < classDeg := Module.finrank_pos

structure RayPrime where
  val : ℕ
  prop : val.Prime
  out : datum.primes
  norm_eq : out.1.asIdeal.absNorm = val

namespace RayPrime
attribute [coe] val
instance : CoeOut RayPrime ℕ := ⟨val⟩
instance instMeasurableSpace : MeasurableSpace RayPrime := ⊤
variable (p : RayPrime)
instance : Fact p.1.Prime := ⟨p.2⟩

def equiv : RayPrime ≃ datum.primes := ⟨out, fun p => ⟨_, datum.prime p, p, rfl⟩, by rintro ⟨_, _, _, rfl⟩; rfl, fun _ => rfl⟩

def ideal : HeightOneSpectrum FldInt := p.out
abbrev asIdeal : Ideal FldInt := p.ideal.asIdeal
def gen : FldInt := datum.gen p.out
def natCls : Fin datum.k → ℕ := datum.cls p.out
def leg : Leg := .exp (Real.log p.1, datum.turn p.out, fun i => p.natCls i)
abbrev cls : Cls := p.leg.cls
def frob : Posn := posn p.leg.log
class Principal : Prop where
  cls_eq : p.cls = 0

theorem cls_apply (i) : p.cls i = p.natCls i := rfl
theorem natCls_lt (i) : p.natCls i < datum.ord i := datum.cls_lt ..
theorem ideal_injective : Function.Injective ideal := Subtype.val_injective.comp equiv.injective
abbrev above : HeightOneSpectrum (𝓞 ClassFld) := p.ideal
theorem above_injective : Function.Injective above := ideal_injective
theorem absNorm_above : p.above.asIdeal.absNorm = p.1 := p.norm_eq
theorem span_gen_eq : Ideal.span {p.gen} = p.asIdeal * ∏ i, (datum.aux (some i)).asIdeal ^ p.natCls i := datum.span_gen _
theorem span_gen [h : p.Principal] : Ideal.span {p.gen} = p.ideal.asIdeal := by
  simp [span_gen_eq, Ideal.top_pow, show ∀ i, p.natCls i = 0 from fun i => Int.natCast_eq_zero.1 (congrFun h.1 i)]
theorem gen_mem : p.gen ∈ p.asIdeal := (Ideal.span_singleton_le_iff_mem _).1 (Ideal.le_of_dvd ⟨_, p.span_gen_eq⟩)
theorem mu_notMem : auxMu ∉ p.asIdeal := datum.mu_notMem _
@[simp] theorem absNorm_ideal : p.ideal.asIdeal.absNorm = p.1 := p.norm_eq
@[simp] theorem coe_leg : (p.leg : ℝ) = p.1 := Real.exp_log (mod_cast p.2.pos)
@[simp] theorem log_leg_fst : p.leg.log.1 = Real.log p.1 := rfl
@[simp] theorem frob_fst : p.frob.1 = Real.log p.1 := rfl
@[simp] theorem val_leg : p.leg.val = p.gen := Leg.val_eq (datum.dvd_gen _) (by simpa [p.norm_eq, leg, gen, natCls, archLog_apply] using datum.exp_turn p.out)

end RayPrime
end RankTwoForms
