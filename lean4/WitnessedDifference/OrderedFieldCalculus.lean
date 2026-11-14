import WitnessedDifference.ConstructiveOrderedField
import WitnessedDifference.ConstructiveRationalHost

/-!
Epsilon-delta calculus over an explicitly admitted linearly ordered field.
No completeness, product-rule axiom, derivative oracle, or real-number
implementation is assumed. Theorems quantify over the host and its laws.
The rational instance below establishes that the assumptions are inhabited;
it does not identify the rationals with the reals.
-/
namespace WitnessedDifference.OrderedFieldCalculus
open Lean.Grind Std
universe u
set_option linter.unusedSectionVars false
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [DecidableLE R]

def abs (x : R) : R := if 0 ≤ x then x else -x

theorem abs_nonneg (x : R) : 0 ≤ abs x := by
  unfold abs
  split
  · assumption
  · rename_i hx
    exact OrderedAdd.neg_nonneg_iff.mpr
      (WitnessedDifference.ConstructiveOrderedField.le_of_not_le hx)

theorem abs_zero : abs (0 : R) = 0 := by
  simp only [abs,le_refl,ite_true]

theorem abs_eq_self {x : R} (h : 0 ≤ x) : abs x = x := by
  simp only [abs,h,ite_true]

theorem le_abs (x : R) : x ≤ abs x := by
  unfold abs
  split
  · exact le_refl x
  · rename_i hx
    have hn := WitnessedDifference.ConstructiveOrderedField.le_of_not_le hx
    exact le_trans hn (OrderedAdd.neg_nonneg_iff.mpr hn)

theorem neg_abs_le (x : R) : -abs x ≤ x := by
  unfold abs
  split
  · rename_i hx
    have hn : -x ≤ 0 := (OrderedAdd.neg_le_iff).mpr (by simpa only [AddCommGroup.neg_zero] using hx)
    exact le_trans hn hx
  · simpa only [AddCommGroup.neg_neg] using (le_refl x)

theorem abs_neg (x : R) : abs (-x) = abs x := by
  by_cases hx : 0 ≤ x
  · rw [abs_eq_self hx]
    unfold abs
    split
    · rename_i hn
      have hx0 : x=0 := le_antisymm (OrderedAdd.neg_nonneg_iff.mp hn) hx
      simp only [hx0,AddCommGroup.neg_zero]
    · exact AddCommGroup.neg_neg x
  · have hn := WitnessedDifference.ConstructiveOrderedField.le_of_not_le hx
    rw [abs_eq_self (OrderedAdd.neg_nonneg_iff.mpr hn)]
    simp only [abs,hx,ite_false]

theorem abs_pos {x : R} (h : x ≠ 0) : 0 < abs x := by
  by_cases hx : 0 ≤ x
  · rw [abs_eq_self hx]
    exact WitnessedDifference.ConstructiveOrderedField.lt_of_le_of_ne hx (Ne.symm h)
  · have hn := WitnessedDifference.ConstructiveOrderedField.lt_of_not_le hx
    simp only [abs,hx,ite_false]
    exact OrderedAdd.neg_pos_iff.mpr hn

theorem ne_zero_of_abs_pos {x : R} (h : 0 < abs x) : x ≠ 0 := by
  intro hx
  rw [hx,abs_zero] at h
  exact Preorder.lt_irrefl 0 h

theorem abs_add (x y : R) : abs (x+y) ≤ abs x + abs y := by
  unfold abs at ⊢
  split
  · exact OrderedAdd.add_le_add (le_abs x) (le_abs y)
  · have ht := OrderedAdd.add_le_add (neg_abs_le x) (neg_abs_le y)
    apply OrderedAdd.neg_le_iff.mpr
    simpa only [AddCommGroup.neg_add, abs] using ht

theorem abs_eq_neg {x : R} (hx : x ≤ 0) : abs x = -x := by
  by_cases hp : 0 ≤ x
  · have he := le_antisymm hx hp
    rw [he,abs_zero,AddCommGroup.neg_zero]
  · simp only [abs,hp,ite_false]

theorem abs_mul (x y : R) : abs (x*y) = abs x * abs y := by
  by_cases hx : 0 ≤ x
  · by_cases hy : 0 ≤ y
    · rw [abs_eq_self (WitnessedDifference.ConstructiveOrderedField.mul_nonneg hx hy),
        abs_eq_self hx,abs_eq_self hy]
    · have hn := WitnessedDifference.ConstructiveOrderedField.le_of_not_le hy
      rw [abs_eq_neg (WitnessedDifference.ConstructiveOrderedField.mul_nonpos_of_nonneg_of_nonpos hx hn),
        abs_eq_self hx,abs_eq_neg hn,Ring.mul_neg]
  · have hn := WitnessedDifference.ConstructiveOrderedField.le_of_not_le hx
    by_cases hy : 0 ≤ y
    · rw [abs_eq_neg (WitnessedDifference.ConstructiveOrderedField.mul_nonpos_of_nonpos_of_nonneg hn hy),
        abs_eq_neg hn,abs_eq_self hy,Ring.neg_mul]
    · have hm := WitnessedDifference.ConstructiveOrderedField.le_of_not_le hy
      rw [abs_eq_self (WitnessedDifference.ConstructiveOrderedField.mul_nonneg_of_nonpos_of_nonpos hn hm),
        abs_eq_neg hn,abs_eq_neg hm,Ring.neg_mul,Ring.mul_neg,AddCommGroup.neg_neg]


/-- Strict punctured epsilon-delta limit at zero, in the host order. -/
def TendsTo (f : R → R) (a : R) : Prop :=
  ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧
    ∀ h, 0 < abs h → abs h < δ → abs (f h - a) < ε

/-- The ordinary difference-quotient definition, with a two-sided neighborhood. -/
def HasDerivAt (f : R → R) (a d : R) : Prop :=
  TendsTo (fun h => (f (a+h) - f a) / h) d

/-- A two-sided local maximum. This is stronger than an endpoint optimum. -/
def IsLocalMax (f : R → R) (a : R) : Prop :=
  ∃ δ, 0 < δ ∧ ∀ h, abs h < δ → f (a+h) ≤ f a

/-- A two-sided local minimum. -/
def IsLocalMin (f : R → R) (a : R) : Prop :=
  ∃ δ, 0 < δ ∧ ∀ h, abs h < δ → f a ≤ f (a+h)

theorem common_radius {a b : R} (ha : 0 < a) (hb : 0 < b) :
    ∃ δ, 0 < δ ∧ δ ≤ a ∧ δ ≤ b := by
  by_cases h : a ≤ b
  · exact ⟨a, ha, le_refl a, h⟩
  · exact ⟨b, hb, ConstructiveOrderedField.le_of_not_le h, le_refl b⟩

theorem half_positive {ε : R} (hε : 0 < ε) :
    ∃ η, 0 < η ∧ η + η = ε := by
  have two : (2:R)=1+1 := Semiring.ofNat_succ 1
  have h2 : (0:R) < 2 := by
    have ht := OrderedAdd.add_lt_add (OrderedRing.zero_lt_one (R:=R)) OrderedRing.zero_lt_one
    simpa only [AddCommMonoid.zero_add,← two] using ht
  have hi := ConstructiveOrderedField.inv_pos h2
  have hc := Field.mul_inv_cancel (a:=(2:R)) (Preorder.ne_of_gt h2)
  refine ⟨ε*(2:R)⁻¹,OrderedRing.mul_pos hε hi,?_⟩
  calc
    ε*(2:R)⁻¹+ε*(2:R)⁻¹ = (1+1)*(ε*(2:R)⁻¹) := by
      rw [Semiring.right_distrib,Semiring.one_mul]
    _ = ε*(2*(2:R)⁻¹) := by rw [← two,CommSemiring.mul_left_comm]
    _ = ε := by rw [hc,Semiring.mul_one]

theorem scale_positive {ε b : R} (hε : 0 < ε) (hb : 0 < b) :
    ∃ η, 0 < η ∧ b * η = ε := by
  have hi := ConstructiveOrderedField.inv_pos hb
  have hc := Field.mul_inv_cancel (a:=b) (Preorder.ne_of_gt hb)
  refine ⟨ε*b⁻¹,OrderedRing.mul_pos hε hi,?_⟩
  rw [CommSemiring.mul_left_comm,hc,Semiring.mul_one]

theorem tends_const (a : R) : TendsTo (fun _ => a) a := by
  intro ε hε
  refine ⟨1,OrderedRing.zero_lt_one,?_⟩
  intro h _ _
  simpa only [AddCommGroup.sub_self,abs_zero] using hε

theorem tends_id : TendsTo (fun h : R => h) 0 := by
  intro ε hε
  refine ⟨ε,hε,?_⟩
  intro h _ hh
  simpa only [Ring.sub_eq_add_neg,AddCommGroup.neg_zero,Semiring.add_zero] using hh

theorem tends_congr {f g : R → R} {a : R} (hf : TendsTo f a)
    (he : ∀ h, h ≠ 0 → f h = g h) : TendsTo g a := by
  intro ε hε
  obtain ⟨δ,hδ,hfδ⟩ := hf ε hε
  refine ⟨δ,hδ,?_⟩
  intro h hh hδh
  rw [← he h (ne_zero_of_abs_pos hh)]
  exact hfδ h hh hδh

theorem tends_zero_add {f g : R → R} (hf : TendsTo f 0) (hg : TendsTo g 0) :
    TendsTo (fun h => f h + g h) 0 := by
  intro ε hε
  obtain ⟨η,hη,hηε⟩ := half_positive hε
  obtain ⟨δf,hδf,hfδ⟩ := hf η hη
  obtain ⟨δg,hδg,hgδ⟩ := hg η hη
  obtain ⟨δ,hδ,hδf',hδg'⟩ := common_radius hδf hδg
  refine ⟨δ,hδ,?_⟩
  intro h hh hsmall
  have hf' := hfδ h hh (Preorder.lt_of_lt_of_le hsmall hδf')
  have hg' := hgδ h hh (Preorder.lt_of_lt_of_le hsmall hδg')
  simp only [Ring.sub_eq_add_neg,AddCommGroup.neg_zero,Semiring.add_zero] at hf' hg' ⊢
  have hs := OrderedAdd.add_lt_add hf' hg'
  rw [hηε] at hs
  exact Preorder.lt_of_le_of_lt (abs_add (f h) (g h)) hs

theorem tends_zero_mul_const {f : R → R} (hf : TendsTo f 0) (c : R) :
    TendsTo (fun h => f h * c) 0 := by
  intro ε hε
  have hc := abs_nonneg c
  have hcs : abs c < abs c+1 := by
    simpa only [Semiring.add_zero] using
      (OrderedAdd.add_lt_right (abs c) (OrderedRing.zero_lt_one (R:=R)))
  have hc1 : 0 < abs c+1 := Preorder.lt_of_le_of_lt hc hcs
  obtain ⟨η,hη,hηε⟩ := scale_positive hε hc1
  obtain ⟨δ,hδ,hfδ⟩ := hf η hη
  refine ⟨δ,hδ,?_⟩
  intro h hh hsmall
  have hf' := hfδ h hh hsmall
  simp only [Ring.sub_eq_add_neg,AddCommGroup.neg_zero,Semiring.add_zero] at hf' ⊢
  rw [abs_mul]
  have hm := ConstructiveOrderedField.mul_le_right (Preorder.le_of_lt hf') hc
  have hs := OrderedRing.mul_lt_mul_of_pos_left hcs hη
  have he : η*(abs c+1)=ε := (CommRing.mul_comm _ _).trans hηε
  rw [he] at hs
  exact Preorder.lt_of_le_of_lt hm hs

theorem tends_zero_mul {f g : R → R} (hf : TendsTo f 0) (hg : TendsTo g 0) :
    TendsTo (fun h => f h * g h) 0 := by
  intro ε hε
  obtain ⟨δf,hδf,hfδ⟩ := hf 1 OrderedRing.zero_lt_one
  obtain ⟨δg,hδg,hgδ⟩ := hg ε hε
  obtain ⟨δ,hδ,hδf',hδg'⟩ := common_radius hδf hδg
  refine ⟨δ,hδ,?_⟩
  intro h hh hsmall
  have hf' := hfδ h hh (Preorder.lt_of_lt_of_le hsmall hδf')
  have hg' := hgδ h hh (Preorder.lt_of_lt_of_le hsmall hδg')
  simp only [Ring.sub_eq_add_neg,AddCommGroup.neg_zero,Semiring.add_zero] at hf' hg' ⊢
  rw [abs_mul]
  have hm := ConstructiveOrderedField.mul_le_right (Preorder.le_of_lt hf') (abs_nonneg (g h))
  rw [Semiring.one_mul] at hm
  exact Preorder.lt_of_le_of_lt hm hg'

theorem sub_zero (a : R) : a-0 = a := by
  simp only [Ring.sub_eq_add_neg,AddCommGroup.neg_zero,Semiring.add_zero]

theorem tends_iff_zero {f : R → R} {a : R} :
    TendsTo f a ↔ TendsTo (fun h => f h-a) 0 := by
  simp only [TendsTo, sub_zero]

theorem tends_add {f g : R → R} {a b : R} (hf : TendsTo f a) (hg : TendsTo g b) :
    TendsTo (fun h => f h + g h) (a+b) := by
  apply tends_iff_zero.mpr
  apply tends_congr (tends_zero_add (tends_iff_zero.mp hf) (tends_iff_zero.mp hg))
  intro h _
  exact ConstructiveOrderedField.add_sub_add _ _ _ _

theorem tends_mul {f g : R → R} {a b : R} (hf : TendsTo f a) (hg : TendsTo g b) :
    TendsTo (fun h => f h * g h) (a*b) := by
  have h0f := tends_iff_zero.mp hf
  have h0g := tends_iff_zero.mp hg
  have ht := tends_zero_add
    (tends_zero_add (tends_zero_mul h0f h0g) (tends_zero_mul_const h0f b))
    (tends_zero_mul_const h0g a)
  apply tends_iff_zero.mpr
  apply tends_congr ht
  intro h _
  exact ConstructiveOrderedField.product_error _ _ _ _

theorem tends_neg {f : R → R} {a : R} (hf : TendsTo f a) :
    TendsTo (fun h => -f h) (-a) := by
  have ht := tends_mul hf (tends_const (-1))
  have he : a * (-1) = -a := by rw [Ring.mul_neg,Semiring.mul_one]
  rw [he] at ht
  apply tends_congr ht
  intro h _
  exact by simp only [Ring.mul_neg,Semiring.mul_one]

theorem tends_sub {f g : R → R} {a b : R} (hf : TendsTo f a) (hg : TendsTo g b) :
    TendsTo (fun h => f h - g h) (a-b) := by
  have ht := tends_add hf (tends_neg hg)
  rw [← Ring.sub_eq_add_neg] at ht
  apply tends_congr ht
  intro h _
  exact (Ring.sub_eq_add_neg _ _).symm

theorem quotient_cancel (v h : R) (hh : h ≠ 0) : (v/h)*h = v := by
  rw [Field.div_eq_mul_inv,Semiring.mul_assoc,Field.inv_mul_cancel hh,Semiring.mul_one]

theorem deriv_const (c a : R) : HasDerivAt (fun _ => c) a 0 := by
  apply tends_congr (tends_const 0)
  intro h _
  simp only [AddCommGroup.sub_self,Field.div_eq_mul_inv,Semiring.zero_mul]

theorem deriv_id (a : R) : HasDerivAt (fun x => x) a 1 := by
  apply tends_congr (tends_const 1)
  intro h hh
  have he : a+h-a=h := AddCommGroup.sub_eq_iff.mpr (Semiring.add_comm a h)
  dsimp
  rw [he,Field.div_eq_mul_inv,Field.mul_inv_cancel hh]

theorem deriv_add {f g : R → R} {a df dg : R}
    (hf : HasDerivAt f a df) (hg : HasDerivAt g a dg) :
    HasDerivAt (fun x => f x + g x) a (df+dg) := by
  apply tends_congr (tends_add hf hg)
  intro h _
  dsimp
  rw [ConstructiveOrderedField.quotient_add,ConstructiveOrderedField.add_sub_add]

theorem deriv_neg {f : R → R} {a d : R} (hf : HasDerivAt f a d) :
    HasDerivAt (fun x => -f x) a (-d) := by
  apply tends_congr (tends_neg hf)
  intro h _
  dsimp
  simp only [Field.div_eq_mul_inv,Ring.sub_eq_add_neg,Semiring.right_distrib,
    AddCommGroup.neg_add,AddCommGroup.neg_neg,Ring.neg_mul]

theorem deriv_sub {f g : R → R} {a df dg : R}
    (hf : HasDerivAt f a df) (hg : HasDerivAt g a dg) :
    HasDerivAt (fun x => f x - g x) a (df-dg) := by
  have ht := deriv_add hf (deriv_neg hg)
  rw [← Ring.sub_eq_add_neg] at ht
  apply tends_congr ht
  intro h _
  dsimp
  simp only [Ring.sub_eq_add_neg]

theorem deriv_continuous {f : R → R} {a d : R} (hf : HasDerivAt f a d) :
    TendsTo (fun h => f (a+h)) (f a) := by
  have ht := tends_add (tends_mul tends_id hf) (tends_const (f a))
  simp only [Semiring.zero_mul,AddCommMonoid.zero_add] at ht
  apply tends_congr ht
  intro h hh
  rw [CommRing.mul_comm h,quotient_cancel _ _ hh,AddCommGroup.sub_add_cancel]

theorem deriv_mul {f g : R → R} {a df dg : R}
    (hf : HasDerivAt f a df) (hg : HasDerivAt g a dg) :
    HasDerivAt (fun x => f x * g x) a (df*g a + f a*dg) := by
  have ht := tends_add (tends_mul hf (deriv_continuous hg))
    (tends_mul (tends_const (f a)) hg)
  apply tends_congr ht
  intro h _
  exact ConstructiveOrderedField.quotient_product_sub _ _ _ _ _

theorem abs_lt_bounds {x r : R} (h : abs x < r) : -r < x ∧ x < r :=
  ⟨Preorder.lt_of_lt_of_le (ConstructiveOrderedField.neg_lt_neg h) (neg_abs_le x),
    Preorder.lt_of_le_of_lt (le_abs x) h⟩

theorem fermat_max {f : R → R} {a d : R}
    (hf : HasDerivAt f a d) (hm : IsLocalMax f a) : d = 0 := by
  by_cases hd : d = 0
  · exact hd
  exfalso
  obtain ⟨δd,hδd,hqd⟩ := hf (abs d) (abs_pos hd)
  obtain ⟨δm,hδm,hmax⟩ := hm
  obtain ⟨δ,hδ,hδd',hδm'⟩ := common_radius hδd hδm
  obtain ⟨t,ht,htδ⟩ := half_positive hδ
  have htlt : t < δ := by
    have hx := OrderedAdd.add_lt_right t ht
    simpa only [Semiring.add_zero,htδ] using hx
  by_cases hp : 0 < d
  · have hat : abs t = t := abs_eq_self (Preorder.le_of_lt ht)
    have hq := hqd t (by rwa [hat]) (by rw [hat]; exact Preorder.lt_of_lt_of_le htlt hδd')
    have hm' := hmax t (by rw [hat]; exact Preorder.lt_of_lt_of_le htlt hδm')
    rw [abs_eq_self (Preorder.le_of_lt hp)] at hq
    have hlow := (abs_lt_bounds hq).1
    have hqp : 0 < (f (a+t)-f a)/t := by
      have hx := OrderedAdd.add_lt_left hlow d
      simpa only [AddCommGroup.neg_add_cancel,AddCommGroup.sub_add_cancel] using hx
    have hprod := OrderedRing.mul_pos hqp ht
    rw [quotient_cancel _ _ (Preorder.ne_of_gt ht)] at hprod
    exact ConstructiveOrderedField.not_lt_of_le (ConstructiveOrderedField.sub_nonpos hm') hprod
  · have hdn : d < 0 := ConstructiveOrderedField.lt_of_le_of_ne
      (ConstructiveOrderedField.le_of_not_lt hp) hd
    have hnt : -t < 0 := OrderedAdd.neg_lt_iff.mpr
      (by simpa only [AddCommGroup.neg_zero] using ht)
    have hat : abs (-t) = t := by rw [abs_neg,abs_eq_self (Preorder.le_of_lt ht)]
    have hq := hqd (-t) (by rwa [hat]) (by rw [hat]; exact Preorder.lt_of_lt_of_le htlt hδd')
    have hm' := hmax (-t) (by rw [hat]; exact Preorder.lt_of_lt_of_le htlt hδm')
    rw [abs_eq_neg (Preorder.le_of_lt hdn)] at hq
    have hhigh := (abs_lt_bounds hq).2
    have hqn : (f (a+(-t))-f a)/(-t) < 0 := by
      have hx := OrderedAdd.add_lt_left hhigh d
      simpa only [AddCommGroup.neg_add_cancel,AddCommGroup.sub_add_cancel] using hx
    have hprod := OrderedRing.mul_pos_of_neg_of_neg hqn hnt
    rw [quotient_cancel _ _ (Preorder.ne_of_lt hnt)] at hprod
    exact ConstructiveOrderedField.not_lt_of_le (ConstructiveOrderedField.sub_nonpos hm') hprod

theorem fermat_min {f : R → R} {a d : R}
    (hf : HasDerivAt f a d) (hm : IsLocalMin f a) : d = 0 := by
  have hn := deriv_neg hf
  have hm' : IsLocalMax (fun x => -f x) a := by
    obtain ⟨δ,hδ,hmin⟩ := hm
    refine ⟨δ,hδ,?_⟩
    intro h hh
    apply OrderedAdd.neg_le_iff.mpr
    simpa only [AddCommGroup.neg_neg] using hmin h hh
  exact (AddCommGroup.neg_eq_zero d).mp (fermat_max hn hm')

/-- Derivative relative to the paper's closed parameter interval. -/
def HasDerivWithinUnit (f : R → R) (a d : R) : Prop :=
  ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ h,
    0 < abs h → abs h < δ → 0 ≤ a+h → a+h ≤ 1 →
    abs ((f (a+h)-f a)/h-d) < ε

def IsLocalMaxOnUnit (f : R → R) (a : R) : Prop :=
  ∃ δ, 0 < δ ∧ ∀ h, abs h < δ → 0 ≤ a+h → a+h ≤ 1 → f (a+h) ≤ f a

def IsLocalMinOnUnit (f : R → R) (a : R) : Prop :=
  ∃ δ, 0 < δ ∧ ∀ h, abs h < δ → 0 ≤ a+h → a+h ≤ 1 → f a ≤ f (a+h)

theorem interior_radius {a : R} (ha : 0 < a) (ha1 : a < 1) :
    ∃ δ, 0 < δ ∧ ∀ h, abs h < δ → 0 < a+h ∧ a+h < 1 := by
  obtain ⟨δ,hδ,hδa,hδ1⟩ := common_radius ha (OrderedAdd.sub_pos_iff.mpr ha1)
  refine ⟨δ,hδ,?_⟩
  intro h hh
  have hlo := (abs_lt_bounds (Preorder.lt_of_lt_of_le hh hδa)).1
  have hhi := (abs_lt_bounds (Preorder.lt_of_lt_of_le hh hδ1)).2
  constructor
  · have ht := OrderedAdd.add_lt_right a hlo
    simpa only [AddCommGroup.add_neg_cancel] using ht
  · have ht := OrderedAdd.add_lt_left hhi a
    rw [AddCommGroup.sub_add_cancel] at ht
    simpa only [Semiring.add_comm h a] using ht

theorem deriv_within_unit {f : R → R} {a d : R} (hf : HasDerivAt f a d) :
    HasDerivWithinUnit f a d := by
  intro ε hε
  obtain ⟨δ,hδ,hfδ⟩ := hf ε hε
  exact ⟨δ,hδ,fun h hh hs _ _ => hfδ h hh hs⟩

theorem interior_deriv {f : R → R} {a d : R}
    (ha : 0 < a) (ha1 : a < 1) (hf : HasDerivWithinUnit f a d) :
    HasDerivAt f a d := by
  intro ε hε
  obtain ⟨δf,hδf,hfδ⟩ := hf ε hε
  obtain ⟨δi,hδi,hiδ⟩ := interior_radius ha ha1
  obtain ⟨δ,hδ,hδf',hδi'⟩ := common_radius hδf hδi
  refine ⟨δ,hδ,?_⟩
  intro h hh hs
  have hi := hiδ h (Preorder.lt_of_lt_of_le hs hδi')
  exact hfδ h hh (Preorder.lt_of_lt_of_le hs hδf') (Preorder.le_of_lt hi.1) (Preorder.le_of_lt hi.2)

theorem interior_max {f : R → R} {a : R}
    (ha : 0 < a) (ha1 : a < 1) (hf : IsLocalMaxOnUnit f a) : IsLocalMax f a := by
  obtain ⟨δf,hδf,hfδ⟩ := hf
  obtain ⟨δi,hδi,hiδ⟩ := interior_radius ha ha1
  obtain ⟨δ,hδ,hδf',hδi'⟩ := common_radius hδf hδi
  refine ⟨δ,hδ,?_⟩
  intro h hs
  have hi := hiδ h (Preorder.lt_of_lt_of_le hs hδi')
  exact hfδ h (Preorder.lt_of_lt_of_le hs hδf') (Preorder.le_of_lt hi.1) (Preorder.le_of_lt hi.2)

theorem interior_min {f : R → R} {a : R}
    (ha : 0 < a) (ha1 : a < 1) (hf : IsLocalMinOnUnit f a) : IsLocalMin f a := by
  obtain ⟨δf,hδf,hfδ⟩ := hf
  obtain ⟨δi,hδi,hiδ⟩ := interior_radius ha ha1
  obtain ⟨δ,hδ,hδf',hδi'⟩ := common_radius hδf hδi
  refine ⟨δ,hδ,?_⟩
  intro h hs
  have hi := hiδ h (Preorder.lt_of_lt_of_le hs hδi')
  exact hfδ h (Preorder.lt_of_lt_of_le hs hδf') (Preorder.le_of_lt hi.1) (Preorder.le_of_lt hi.2)

theorem endpoint_max_nonstationary :
    HasDerivWithinUnit (fun x : R => x) 1 1 ∧
    IsLocalMaxOnUnit (fun x : R => x) 1 ∧ (1:R) ≠ 0 := by
  refine ⟨deriv_within_unit (deriv_id 1), ?_, ?_⟩
  · exact ⟨1,OrderedRing.zero_lt_one,fun _ _ _ h => h⟩
  · exact Preorder.ne_of_gt OrderedRing.zero_lt_one

/-- Explicit inhabited host: Omega's exact rational quotient. No real completion is asserted. -/
theorem rational_host_example : HasDerivAt (fun x : FiniteHermitianization.Q => x*x) 1 2 := by
  have ht := deriv_mul (deriv_id (1:FiniteHermitianization.Q)) (deriv_id (1:FiniteHermitianization.Q))
  have he : (1:FiniteHermitianization.Q)*1+1*1 = 2 := by
    rw [Semiring.mul_one]
    exact (Semiring.ofNat_succ 1).symm
  rw [he] at ht
  exact ht

/-- Horner evaluation, used only to provide exact finite examples of the theorem. -/
def polynomial : List R → R → R
  | [], _ => 0
  | c::cs, x => c + x * polynomial cs x

def polynomialDerivative : List R → R → R
  | [], _ => 0
  | _::cs, x => polynomial cs x + x * polynomialDerivative cs x

theorem polynomial_derivative (cs : List R) (a : R) :
    HasDerivAt (polynomial cs) a (polynomialDerivative cs a) := by
  induction cs with
  | nil => exact deriv_const 0 a
  | cons c cs ih =>
      have ht := deriv_add (deriv_const c a) (deriv_mul (deriv_id a) ih)
      have he : 0+(1*polynomial cs a+a*polynomialDerivative cs a) =
          polynomialDerivative (c::cs) a := by
        simp only [polynomialDerivative,Semiring.one_mul,AddCommMonoid.zero_add]
      rw [he] at ht
      exact ht


end WitnessedDifference.OrderedFieldCalculus
