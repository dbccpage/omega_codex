import WitnessedDifference.ActivationScore

/-! F2 for curves defined only on the closed unit interval. The scalar host is
still a supplied decidably linearly ordered field, not a constructed real host.
All extensions below are explicit functions; no choice principle is used. -/
namespace F2IntervalDomain
open Lean.Grind Std WitnessedDifference.LocalCalculus
open WitnessedDifference.ConstructiveOrderedField
open Preorder OrderedAdd
universe u
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [DecidableLE R]
set_option linter.unusedSectionVars false
attribute [local instance] Semiring.natCast Ring.intCast

def InUnit (x : R) : Prop := 0 ≤ x ∧ x ≤ 1
instance (x : R) : Decidable (InUnit x) := inferInstanceAs (Decidable (0 ≤ x ∧ x ≤ 1))
abbrev UnitPoint (R : Type u) [Field R] [LE R] := {x : R // InUnit x}

def Extends (g : R → R) (f : UnitPoint R → R) : Prop := ∀ x, g x.val = f x

/-- A concrete extension, never a claim about behavior outside the domain. -/
def extend (f : UnitPoint R → R) (x : R) : R :=
  if hx : InUnit x then f ⟨x,hx⟩ else 0

theorem extend_agrees (f : UnitPoint R → R) : Extends (extend f) f := by
  intro x
  simp only [extend, dif_pos x.property]

/-- Punctured derivative using only points in the curve's own domain. -/
def HasUnitDerivAt (f : UnitPoint R → R) (a : UnitPoint R) (v : R) : Prop :=
  ∀ e, 0 < e → ∃ d, 0 < d ∧ ∀ x : UnitPoint R,
    x.val ≠ a.val → mag (x.val-a.val) < d →
    mag ((f x-f a)/(x.val-a.val)-v) < e

def UnitMax (f : UnitPoint R → R) (a : UnitPoint R) : Prop :=
  ∃ r, 0 < r ∧ ∀ x : UnitPoint R, mag (x.val-a.val) < r → f x ≤ f a

theorem small_increment_in_unit {a h : R}
    (hb : mag h < meet a (1-a)) : InUnit (a+h) := by
  have hlo := (mag_lt_iff _ _).mp (Preorder.lt_of_lt_of_le hb (meet_le_left a (1-a)))
  have hhi := (mag_lt_iff _ _).mp (Preorder.lt_of_lt_of_le hb (meet_le_right a (1-a)))
  constructor
  · apply Preorder.le_of_lt
    simpa only [AddCommGroup.add_neg_cancel] using add_lt_right a hlo.1
  · apply Preorder.le_of_lt
    have hh := add_lt_left hhi.2 a
    rw [AddCommGroup.sub_add_cancel, AddCommMonoid.add_comm h a] at hh
    exact hh

/-- Restriction of a two-sided derivative is valid even at an endpoint. -/
theorem restrict_derivative {f : UnitPoint R → R} {g : R → R}
    (hg : Extends g f) {a : UnitPoint R} {v : R} (hd : HasDerivAt g a.val v) :
    HasUnitDerivAt f a v := by
  intro e he
  obtain ⟨d,hp,hh⟩ := hd e he
  refine ⟨d,hp,fun x hn hb => ?_⟩
  have hn' : x.val-a.val ≠ 0 := fun h => hn (AddCommGroup.sub_eq_zero_iff.mp h)
  have eqx : a.val+(x.val-a.val)=x.val := by
    rw [AddCommMonoid.add_comm, AddCommGroup.sub_add_cancel]
  simpa only [eqx,hg x,hg a] using hh (x.val-a.val) hn' hb

/-- Only at interior points does a domain derivative control both sides. -/
theorem derivative_of_extension {f : UnitPoint R → R} {g : R → R}
    (hg : Extends g f) {a : UnitPoint R} {v : R}
    (ha : 0 < a.val) (ha1 : a.val < 1) (hd : HasUnitDerivAt f a v) :
    HasDerivAt g a.val v := by
  intro e he
  obtain ⟨d,hp,hh⟩ := hd e he
  have hr : 0 < meet a.val (1-a.val) := meet_pos ha (sub_pos_iff.mpr ha1)
  refine ⟨meet d (meet a.val (1-a.val)),meet_pos hp hr,fun h hn hb => ?_⟩
  have hin := small_increment_in_unit (Preorder.lt_of_lt_of_le hb (meet_le_right d _))
  let x : UnitPoint R := ⟨a.val+h,hin⟩
  have eqh : x.val-a.val=h := by
    change a.val+h-a.val=h
    rw [AddCommMonoid.add_comm a.val h, AddCommGroup.add_sub_cancel]
  have hn' : x.val ≠ a.val := by
    intro hx
    have hz : x.val-a.val=0 := AddCommGroup.sub_eq_zero_iff.mpr hx
    exact hn (eqh.symm.trans hz)
  have hx := hh x hn' (by rw [eqh]; exact Preorder.lt_of_lt_of_le hb (meet_le_left d _))
  rw [eqh, ← hg x, ← hg a] at hx
  exact hx

theorem derivative_iff_extension {f : UnitPoint R → R} {g : R → R}
    (hg : Extends g f) {a : UnitPoint R} {v : R} (ha : 0 < a.val) (ha1 : a.val < 1) :
    HasUnitDerivAt f a v ↔ HasDerivAt g a.val v :=
  ⟨derivative_of_extension hg ha ha1, restrict_derivative hg⟩

theorem extension_independent {f : UnitPoint R → R} {g k : R → R}
    (hg : Extends g f) (hk : Extends k f) {a : UnitPoint R} {v : R}
    (ha : 0 < a.val) (ha1 : a.val < 1) :
    HasDerivAt g a.val v ↔ HasDerivAt k a.val v :=
  (derivative_iff_extension hg ha ha1).symm.trans (derivative_iff_extension hk ha ha1)

theorem max_iff_extension {f : UnitPoint R → R} {g : R → R}
    (hg : Extends g f) (a : UnitPoint R) : UnitMax f a ↔ UnitLocalMax g a.val := by
  constructor
  · rintro ⟨r,hr,hh⟩
    refine ⟨r,hr,fun x hl hu hb => ?_⟩
    simpa only [hg ⟨x,hl,hu⟩, hg a] using hh ⟨x,hl,hu⟩ hb
  · rintro ⟨r,hr,hh⟩
    refine ⟨r,hr,fun x hb => ?_⟩
    simpa only [hg x,hg a] using hh x.val x.property.1 x.property.2 hb

def score (C D : UnitPoint R → R) (x : UnitPoint R) : R := C x*(1-D x)

theorem score_extension (C D : UnitPoint R → R) :
    Extends (WitnessedDifference.ActivationScore.score (extend C) (extend D)) (score C D) := by
  intro x
  simp only [WitnessedDifference.ActivationScore.score, score, extend_agrees C x, extend_agrees D x]

theorem activation_derivative {C D : UnitPoint R → R} {a : UnitPoint R} {c d : R}
    (ha : 0 < a.val) (ha1 : a.val < 1)
    (hC : HasUnitDerivAt C a c) (hD : HasUnitDerivAt D a d) :
    HasUnitDerivAt (score C D) a (c*(1-D a)-C a*d) := by
  have hd := WitnessedDifference.ActivationScore.activation_derivative
    (derivative_of_extension (extend_agrees C) ha ha1 hC)
    (derivative_of_extension (extend_agrees D) ha ha1 hD)
  have hr := restrict_derivative (score_extension C D) hd
  simpa only [WitnessedDifference.ActivationScore.slope,extend_agrees C a,extend_agrees D a] using hr

theorem activation_interior_condition {C D : UnitPoint R → R} {a : UnitPoint R} {c d : R}
    (ha : 0 < a.val) (ha1 : a.val < 1)
    (hC : HasUnitDerivAt C a c) (hD : HasUnitDerivAt D a d) (hm : UnitMax (score C D) a) :
    c*(1-D a)=C a*d := by
  have hr := WitnessedDifference.ActivationScore.activation_interior_condition ha ha1
    (derivative_of_extension (extend_agrees C) ha ha1 hC)
    (derivative_of_extension (extend_agrees D) ha ha1 hD)
    ((max_iff_extension (score_extension C D) a).mp hm)
  simpa only [extend_agrees C a,extend_agrees D a] using hr

open WitnessedDifference.FiniteHermitianization
open WitnessedDifference.ActivationScore (mid mid_interior peak bowl cusp)

def midpoint : UnitPoint Q := ⟨mid,Preorder.le_of_lt mid_interior.1,Preorder.le_of_lt mid_interior.2⟩
def leftEnd : UnitPoint Q := ⟨0,by decide,by decide⟩
def rightEnd : UnitPoint Q := ⟨1,by decide,by decide⟩
def unitId (x : UnitPoint Q) : Q := x.val

theorem id_extends : Extends (fun x : Q => x) unitId := fun _ => rfl
theorem mag_extends : Extends (mag (R := Q)) unitId := fun x => mag_of_nonneg x.property.1
theorem id_unit_derivative (a : UnitPoint Q) : HasUnitDerivAt unitId a 1 :=
  restrict_derivative id_extends (deriv_id a.val)

theorem peak_unit_maximum : UnitMax (score unitId unitId) midpoint :=
  (max_iff_extension (g := peak) (fun _ => rfl) midpoint).mpr
    WitnessedDifference.ActivationScore.peak_maximum

theorem peak_unit_balance : (1:Q)*(1-unitId midpoint)=unitId midpoint*1 :=
  activation_interior_condition mid_interior.1 mid_interior.2
    (id_unit_derivative midpoint) (id_unit_derivative midpoint) peak_unit_maximum

theorem peak_unit_derivative : HasUnitDerivAt (score unitId unitId) midpoint 0 :=
  restrict_derivative (g := peak) (a := midpoint) (fun _ => rfl) WitnessedDifference.ActivationScore.peak_stationary

theorem bowl_unit_stationary : HasUnitDerivAt (fun x : UnitPoint Q => bowl x.val) midpoint 0 :=
  restrict_derivative (fun _ => rfl) WitnessedDifference.ActivationScore.bowl_stationary

theorem bowl_unit_not_maximum : ¬ UnitMax (fun x : UnitPoint Q => bowl x.val) midpoint := by
  intro hm
  exact WitnessedDifference.ActivationScore.bowl_not_maximum
    ((max_iff_extension (fun _ => rfl) midpoint).mp hm)

theorem cusp_unit_maximum : UnitMax (fun x : UnitPoint Q => cusp x.val) midpoint :=
  (max_iff_extension (fun _ => rfl) midpoint).mpr WitnessedDifference.ActivationScore.cusp_maximum

theorem cusp_unit_no_derivative : ¬ ∃ v : Q,
    HasUnitDerivAt (fun x : UnitPoint Q => cusp x.val) midpoint v := by
  rintro ⟨v,hv⟩
  exact WitnessedDifference.ActivationScore.cusp_no_derivative
    ⟨v,derivative_of_extension (g := cusp) (a := midpoint) (fun _ => rfl) mid_interior.1 mid_interior.2 hv⟩

/-- The upper endpoint is a relative maximum with nonzero domain derivative. -/
theorem boundary_maximum_nonstationary : UnitMax unitId rightEnd ∧
    HasUnitDerivAt unitId rightEnd 1 ∧ (1:Q) ≠ 0 :=
  ⟨⟨1,by decide,fun x _ => x.property.2⟩,id_unit_derivative rightEnd,by decide⟩

theorem mag_no_derivative_zero : ¬ ∃ v : Q, HasDerivAt (mag (R := Q)) 0 v := by
  rintro ⟨v,hv⟩
  have hm : LocalMax (fun x : Q => -mag x) 0 := by
    refine ⟨1,by decide,fun x _ => ?_⟩
    simp only [Q.zero_add,mag_zero,Q.neg_zero]
    have hp := mag_nonneg x
    simpa only [Q.neg_zero] using (OrderedAdd.neg_le_iff.mpr hp)
  have hz := local_max_deriv_zero (deriv_neg hv) hm
  have hv0 : v=0 := by
    have he := congrArg (fun x : Q => -x) hz
    simpa only [Q.neg_neg,Q.neg_zero] using he
  subst v
  obtain ⟨d,hd,hh⟩ := hv 1 (by decide)
  let h := half d
  have hp : (0:Q) < h := half_pos hd
  have hb : mag h < d := by rw [mag_of_nonneg (Preorder.le_of_lt hp)]; exact half_lt hd
  have err := hh h (Preorder.ne_of_gt hp) hb
  have he : h/h=(1:Q) := by rw [Q.div_def,Q.mul_inv_cancel h (Preorder.ne_of_gt hp)]
  simp only [Q.zero_add,mag_zero,mag_of_nonneg (Preorder.le_of_lt hp),Q.sub_eq_add_neg,Q.neg_zero,Q.add_zero,he,
    mag_of_nonneg (show (0:Q) ≤ 1 by decide)] at err
  exact Preorder.lt_irrefl _ err

/-- Agreement on [0,1] does not transfer a two-sided endpoint derivative. -/
theorem boundary_extension_counterexample :
    Extends (fun x : Q => x) unitId ∧ Extends (mag (R := Q)) unitId ∧
    HasDerivAt (fun x : Q => x) 0 1 ∧ ¬ ∃ v : Q, HasDerivAt (mag (R := Q)) 0 v :=
  ⟨id_extends,mag_extends,deriv_id 0,mag_no_derivative_zero⟩

theorem extensions_differ_outside : (fun x : Q => x) (-1) ≠ mag (-1:Q) := by decide

end F2IntervalDomain
