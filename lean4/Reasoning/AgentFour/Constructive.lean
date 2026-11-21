import Reasoning.AgentFour.Order
import Reasoning.AgentFour.ReportCalculus

namespace Reasoning.AgentFour.Constructive
open WitnessedDifference.FiniteHermitianization
open WitnessedDifference.ConstructiveRationalHost
open Lean.Grind

private def absQ (x : Q) := if 0 ≤ x then x else -x
private theorem abs_nonneg (x : Q) : 0 ≤ absQ x := by
  unfold absQ
  split
  next h => exact h
  next h =>
    have hx := Std.le_of_lt (Std.not_le.mp h)
    have eq : 0 - x = -x := by rat_ring
    exact eq ▸ (Q.le_iff_sub_nonneg x 0).mp hx

private theorem signed_le_abs (x : Q) : x ≤ absQ x := by
  unfold absQ
  split
  next => exact Std.le_refl _
  next h =>
    have hx := Std.le_of_lt (Std.not_le.mp h)
    have hneg := abs_nonneg x
    rw [absQ,if_neg h] at hneg
    exact Std.le_trans hx hneg

-- OWE-4981
theorem calibrated_margins (c t : Q) (h : c*t = 1/4) :
    1/2-c*t = 1/4 ∧ 1/2-c*(3*t/2) = 1/8 ∧ 1/2-c*(2*t) = 0 ∧
    ∃ a : Q, 1/2-c*(2*t) ≤ a ∧ a ≠ 0 := by
  have mid : c*(3*t/2) = (3*(c*t))/2 := by simp only [Q.div_def]; rat_ring
  have last : c*(2*t) = 2*(c*t) := by rat_ring
  rw [mid,last,h]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,1,by decide +kernel,by decide +kernel⟩

def projection (x : Q × Q) : Q × Q := (x.1+x.2,0)
def distance (x y : Q × Q) := absQ (x.1-y.1) + absQ (x.2-y.2)

-- OWE-4991
theorem projection_distance :
    (∀ x, projection (projection x) = projection x) ∧ distance (0,1) (projection (0,1)) = 2 ∧
    distance (0,1) (projection (0,0)) = 1 ∧ ∀ x, 1 ≤ distance (0,1) (projection x) := by
  refine ⟨fun _ => Prod.ext (Q.add_zero _) rfl,by decide +kernel,by decide +kernel,?_⟩
  intro x
  have h := OrderedAdd.add_le_add (abs_nonneg (0-(x.1+x.2))) (Std.le_refl (1:Q))
  rw [Q.zero_add] at h
  change 1 ≤ absQ (0-(x.1+x.2)) + absQ (1-0)
  have one : absQ (1-0) = 1 := by decide +kernel
  rwa [one]

def MinAt (f : A → Q) (m : Q) := (∃ a, f a = m) ∧ ∀ a, m ≤ f a

-- OWE-4992
theorem gauge_minimum (f : (V → Q) → Q) (φ : V → Q) (m n : Q)
    (h : MinAt f m) (k : MinAt (fun (p : V → Q) => f (fun v => p v+φ v)) n) :
    m=n ∧ ¬ n<m := by
  obtain ⟨⟨p,hp⟩,low⟩ := h
  obtain ⟨⟨q,hq⟩,low'⟩ := k
  have mn := low (fun v => q v+φ v)
  dsimp only at hq
  rw [hq] at mn
  have nm := low' (fun v => p v-φ v)
  have undo : (fun v => (p v-φ v)+φ v) = p := funext (fun _ => by rat_ring)
  dsimp only at nm
  rw [undo,hp] at nm
  exact ⟨Std.le_antisymm mn nm,Order.notLt.mpr mn⟩

theorem cut_equation (c : Q) (φ p : V → Q) (u v : V) :
    c-(φ v-φ u)-(p v-p u) = c-((p v+φ v)-(p u+φ u)) := by rat_ring

abbrev Triple := Q × Q × Q
def period (x : Triple) := x.1+x.2.1+x.2.2
def cut (a b c : Q) : Triple := (b-a,c-b,a-c)
def equivalent (x y : Triple) :=
  ∃ a b c, cut a b c = (x.1-y.1,x.2.1-y.2.1,x.2.2-y.2.2)

-- OWE-4993
theorem class_by_period (x y : Triple) : equivalent x y ↔ period x = period y := by
  constructor
  · rintro ⟨a,b,c,h⟩
    have z : period (cut a b c) = 0 := by dsimp [period,cut]; rat_ring
    rw [h] at z
    calc
      period x = period (x.1-y.1,x.2.1-y.2.1,x.2.2-y.2.2) + period y := by dsimp [period]; rat_ring
      _ = period y := by rw [z,Q.zero_add]
  · intro h
    refine ⟨0,x.1-y.1,x.1-y.1+(x.2.1-y.2.1),Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · dsimp [cut]; rat_ring
    · dsimp [cut]; rat_ring
    · change 0-(x.1-y.1+(x.2.1-y.2.1)) = x.2.2-y.2.2
      calc
        _ = x.2.2-y.2.2+(period y-period x) := by dsimp [period]; rat_ring
        _ = _ := by rw [h]; rat_ring

theorem independent_survivors :
    period (1,0,0) ≠ 0 ∧ period (0,1,0) ≠ 0 ∧ period (0,0,1) ≠ 0 ∧
    (∀ t, period (t,0,0) = t) ∧ ∀ a b c : Q,
      (a*1+b*0+c*0,a*0+b*1+c*0,a*0+b*0+c*1) = (a,b,c) := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => by dsimp [period]; rat_ring,
    fun _ _ _ => Prod.ext (by rat_ring) (Prod.ext (by rat_ring) (by rat_ring))⟩

-- OWE-4994
theorem consistent_prefix (step : S → S → Prop) (tip : S) (xs ys : List S) :
    (ReportCalculus.Valid step tip (xs ++ ys) → ReportCalculus.Valid step tip xs) ∧
    (ys ≠ [] → xs.length ≠ (xs ++ ys).length) := by
  constructor
  · induction xs generalizing tip with
    | nil => exact fun _ => trivial
    | cons x xs ih => exact fun h => ⟨h.1,ih x h.2⟩
  · cases ys with
    | nil => exact fun h => False.elim (h rfl)
    | cons y ys =>
      intro _ eq
      simp only [List.length_append,List.length_cons] at eq
      omega

theorem anchor_distinguishes : type_of% @ReportCalculus.anchor_distinguishes :=
  @ReportCalculus.anchor_distinguishes

-- OWE-6000
theorem guard_cost (n h v g start : Int) :
    n*v-(start+n*g+(n-h)*v)=h*v-n*g-start ∧
    (start+n*g+(n-h)*v < n*v ↔ 0 < h*v-n*g-start) := by
  have eq : n*v-(start+n*g+(n-h)*v)=h*v-n*g-start := by int_ring
  refine ⟨eq,?_⟩
  rw [←eq]
  exact ⟨Int.sub_pos_of_lt,Int.lt_of_sub_pos⟩

-- OWE-6007
theorem cycle_witness :
    cut 0 1 0 = (1,-1,0) ∧ ¬ equivalent (1,0,0) (0,0,0) ∧
    ¬ (∀ a b c, (cut a b c).1*1+(cut a b c).2.1*0+(cut a b c).2.2*0 = 0) := by
  refine ⟨by decide +kernel,fun h => (by decide +kernel : period (1,0,0) ≠ period (0,0,0)) ((class_by_period _ _).mp h),?_⟩
  exact fun h => (by decide +kernel : (cut 0 1 0).1*1+(cut 0 1 0).2.1*0+(cut 0 1 0).2.2*0 ≠ 0) (h 0 1 0)

-- OWE-6014
theorem deletion_at_positive_cap (cap : Q) (pos : 0 < cap) :
    let guard := fun (geom cand curv cap : Q) =>
      decide (cand ≤ geom) && !(decide (cand < 0) || decide (curv < 0) || decide (cap ≤ 0)) &&
      (if cand = 0 then decide (curv=0) else decide (curv ≤ cap*cand))
    guard 3 0 0 cap = true ∧ guard 0 0 0 cap = true := by
  have refused : ¬ cap ≤ 0 := Std.not_le.mpr pos
  dsimp only
  simp only [decide_eq_false refused, if_true]
  decide +kernel

-- OWE-6024
theorem epsilon_ceiling :
    let p : Q := 1/4000
    let g : Q := 1/2000
    let policy := if p ≤ 1/1000 ∧ g ≤ 1/1000 then 0 else g/p
    policy = 0 ∧ g/p = 2 ∧ policy ≤ 1 ∧ ¬ g/p ≤ 1 := by decide +kernel

-- OWE-6026
theorem one_edge (w : Q) :
    absQ (w-(w-0))=0 ∧ (∀ a b : Q, 0 ≤ absQ (w-(b-a))) ∧
    ∀ cap : Q, ∃ t : Q, cap<t ∧ absQ (t-(t-0))=0 := by
  have fit (t : Q) : absQ (t-(t-0)) = 0 := by
    have eq : t-(t-0)=0 := by rat_ring
    rw [eq]; decide +kernel
  refine ⟨fit w,fun _ _ => abs_nonneg _,fun cap => ⟨cap+1,?_,fit _⟩⟩
  apply (lt_iff_sub_pos _ _).mpr
  have eq : cap+1-cap=1 := by rat_ring
  rw [eq]; decide +kernel

-- OWE-6029
theorem changed_fit (a b c : Q) :
    (∃ x y z, cut a b c = cut x y z) ∧ ¬ ∃ x y z, cut x y z = (1,1,1) := by
  refine ⟨⟨a,b,c,rfl⟩,?_⟩
  rintro ⟨x,y,z,h⟩
  have q : period (cut x y z) = 0 := by dsimp [period,cut]; rat_ring
  rw [h] at q; exact (by decide +kernel : period (1,1,1) ≠ 0) q

-- OWE-6035
theorem reversal :
    let p := cut 0 (1/3) (2/3)
    let s : Triple := (-p.1,-p.2.1,-p.2.2)
    s ≠ p ∧ period s = 0 ∧ (1/3-s.1)+(1/3-s.2.1)+(1/3-s.2.2) = 1 := by decide +kernel

-- OWE-6397
theorem loop_reversal (p : V → Int) (u v : V) :
    (∀ w, w=p u-p u ↔ w=0) ∧ p u-p v = -(p v-p u) :=
  ⟨fun _ => by rw [Int.sub_self],by int_ring⟩

-- OWE-6003
theorem no_fixed_positive (a C : Q) (all : ∀ g : Q, 0<g → a ≤ C*(g*g)) : a ≤ 0 := by
  apply Order.notLt.mp
  intro ha
  have aC := all 1 (by decide +kernel)
  simp only [Q.mul_one] at aC
  have hC := Std.lt_of_lt_of_le ha aC
  have two : (0:Q)<2 := by decide +kernel
  have den := Q.mul_pos two hC
  let g := a/(2*C)
  have hg : 0<g := Q.mul_pos ha (Q.inv_pos.mpr den)
  have C2 : C < 1*(2*C) := by
    apply (lt_iff_sub_pos _ _).mpr
    have he : 1*(2*C)-C=C := by rat_ring
    rwa [he]
  have cancel : g*(2*C) = a := Q.div_mul_cancel (Q.ne_of_gt den)
  have small : g < 1 := by
    if hs : g < 1 then exact hs else
      have both := Order.mulLe (Order.notLt.mp hs) (Std.le_of_lt den)
      rw [Q.one_mul, cancel] at both
      rw [Q.one_mul] at C2
      exact False.elim ((Order.notLt.mpr both) (Std.lt_of_le_of_lt aC C2))
  have Cg := Q.mul_pos hC hg
  have less := OrderedRing.mul_lt_mul_of_pos_left small Cg
  rw [Q.mul_one] at less
  have rhs : C*(g*g) = C*g*g := by rat_ring
  have bound := all g hg
  rw [rhs] at bound
  have smaller : C*g < a := by
    apply (lt_iff_sub_pos _ _).mpr
    have eq : a-C*g=C*g := by rw [←cancel]; rat_ring
    rwa [eq]
  exact Std.lt_irrefl (Std.lt_of_le_of_lt bound (Std.lt_trans less smaller))

def halfSequence : Nat → Q
  | 0 => 1
  | n+1 => halfSequence n * (1/2)

-- OWE-6030
theorem dyadic_descent (n : Nat) : 0 < halfSequence n ∧ halfSequence (n+1) < halfSequence n := by
  have pos : ∀ k, 0 < halfSequence k := by
    intro k; induction k with
    | zero => decide +kernel
    | succ k ih => exact Q.mul_pos ih (by decide +kernel)
  have step := OrderedRing.mul_lt_mul_of_pos_left (by decide +kernel : (1/2:Q)<1) (pos n)
  rw [Q.mul_one] at step
  exact ⟨pos n,step⟩

def tail (p : Q) : Nat → Q
  | 0 => 1
  | n+1 => tail p n * (1-p)

-- OWE-6070
theorem tail_decreases {x y : Q} (xy : x<y) (yt : y ≤ 1) (n : Nat) : tail y (n+1) < tail x (n+1) := by
  have base : 1-y < 1-x := by
    apply (lt_iff_sub_pos _ _).mpr
    have eq : (1-x)-(1-y) = y-x := by rat_ring
    exact eq.symm ▸ (lt_iff_sub_pos _ _).mp xy
  have hy := (Q.le_iff_sub_nonneg _ _).mp yt
  have hx := (lt_iff_sub_pos _ _).mp (Std.lt_of_lt_of_le xy yt)
  have pos : ∀ k, 0 < tail x k := by
    intro k; induction k with
    | zero => exact (by decide +kernel : (0:Q)<1)
    | succ k ih => exact Q.mul_pos ih hx
  induction n with
  | zero => simpa only [tail,Q.one_mul] using base
  | succ n ih =>
    exact Std.lt_of_le_of_lt (Order.mulLe (Std.le_of_lt ih) hy)
      (OrderedRing.mul_lt_mul_of_pos_left base (pos (n+1)))

/-- The endpoint need not be rational. Trichotomy at the two probabilities and
    strict tail monotonicity suffice to invert at the actual real root. -/
theorem invert_tail {R : Type} [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R]
    (noFailure : R → R) (alpha p u : R)
    (cmp : p < u ∨ p = u ∨ u < p)
    (down : ∀ x y, x < y → noFailure y < noFailure x) (atRoot : noFailure u = alpha) :
    (alpha ≤ noFailure p ↔ p ≤ u) ∧ (1/2:Q) ≠ (1/2)*(1/2) := by
  refine ⟨?_,by decide +kernel⟩
  rw [←atRoot]
  rcases cmp with h | h | h
  · exact ⟨fun _ => Std.le_of_lt h,fun _ => Std.le_of_lt (down p u h)⟩
  · subst p; exact ⟨fun _ => Std.le_refl _,fun _ => Std.le_refl _⟩
  · exact ⟨fun bad => False.elim (Std.lt_irrefl (Std.lt_of_lt_of_le (down u p h) bad)),
      fun bad => False.elim (Std.lt_irrefl (Std.lt_of_lt_of_le h bad))⟩

def wCost (x y z : Q) := absQ (1-(y-x)) + 2*absQ (1-(z-y)) + 3*absQ (1-(x-z))

-- OWE-6072
theorem weighted_min :
    wCost 0 (-2) (-1) = 3 ∧ (∀ x y z, 3 ≤ wCost x y z) ∧
    cut 0 (-2) (-1) = (-2,1,1) := by
  refine ⟨by decide +kernel,?_,by decide +kernel⟩
  intro x y z
  let r := 1-(y-x); let s := 1-(z-y); let t := 1-(x-z)
  have sum : r+s+t=3 := by dsimp [r,s,t]; rat_ring; decide +kernel
  have scale (a k : Q) (hk : 1 ≤ k) : a ≤ k*absQ a := by
    have v := Order.mulLe hk (abs_nonneg a)
    rw [Q.one_mul] at v
    exact Std.le_trans (signed_le_abs a) v
  rw [← sum]
  exact OrderedAdd.add_le_add (OrderedAdd.add_le_add (signed_le_abs r) (scale s 2 (by decide +kernel)))
    (scale t 3 (by decide +kernel))

-- OWE-6073
theorem scored_triggers :
    let r := [(true,false),(true,true),(true,true),(false,false),(false,false),(false,false)]
    let rate := fun (n m : Nat) => Q.ofInt n / Q.ofInt m
    rate (r.countP (fun b => b.1 && !b.2)) r.length = 1/6 ∧
    rate (r.countP (fun b => b.1 && !b.2)) (r.countP Prod.fst) = 1/3 ∧
    ¬ (1/5 : Q) ≤ 1/6 ∧ (1/5 : Q) ≤ rate 1 5 ∧
    ∀ n : Nat, (if n=0 then (0:Nat) else 1) = 0 ∨ (if n=0 then (0:Nat) else 1) = 1 := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro n; cases n <;> simp

-- OWE-6394
theorem null_prefactor (exp : Q → Q) (zero : exp 0 = 1) :
    let exponent : Q := -1*(1-1*1)
    let envelope := (1/4)*exp exponent
    exponent=0 ∧ (if envelope ≤ 1 then envelope else 1) = 1/4 ∧ (1/4:Q) ≠ 0 ∧ (1/4:Q) ≠ 1 := by
  dsimp only
  have e : (-1*(1-1*1):Q)=0 := by decide +kernel
  rw [e,zero]
  decide +kernel

end Reasoning.AgentFour.Constructive
