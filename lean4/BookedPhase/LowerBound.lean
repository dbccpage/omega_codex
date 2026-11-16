import BookedPhase.Round6

/-!
# Target B, Rounds 8–9: third differences and a certificate-independent lower bound

Core Lean only. `aq_third_difference`: 4 ∣ Δ³ of every AQ phase. `lower_bound`: a pointwise CQ
certificate forces 4 ∣ Δ³Q along directions fixing all booked forms. `local_aq_bound`: the
coset-local version covering every piecewise-AQ booking scheme (referee repair).
TASK: represent Q pointwise mod 4 on the cube; CLASS: CQ certificates (or piecewise AQ);
COST: number of booked forms.
-/

namespace BookedPhase.LowerBound
open BookedPhase.Kernel BookedPhase.AQEval BookedPhase.Clifford BookedPhase.AffineBook

theorem dot_comm : ∀ (a b : List Bool), dot a b = dot b a
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
    show xor (a && b) (dot as bs) = xor (b && a) (dot bs as)
    rw [dot_comm as bs, Bool.and_comm]

theorem fval_bxor (f : Form) (x a : List Bool) :
    fval f (bxor x a) = xor (fval f x) (dot f.coef a) := by
  unfold fval
  rw [dot_comm f.coef, dot_bxor, dot_comm x, dot_comm a]
  cases f.const <;> cases dot f.coef x <;> cases dot f.coef a <;> rfl

def D3 (F : List Bool → Nat) (x a b c : List Bool) : Int :=
  (F x : Int) - F (bxor x a) - F (bxor x b) - F (bxor x c)
    + F (bxor (bxor x a) b) + F (bxor (bxor x a) c) + F (bxor (bxor x b) c)
    - F (bxor (bxor (bxor x a) b) c)

theorem D3_add (F G : List Bool → Nat) (x a b c : List Bool) :
    D3 (fun y => F y + G y) x a b c = D3 F x a b c + D3 G x a b c := by
  unfold D3
  simp only [Int.natCast_add]
  omega

theorem D3_const (k : Nat) (x a b c : List Bool) : D3 (fun _ => k) x a b c = 0 := by
  simp only [D3]; omega

theorem lin8 (k a b c d e f g h : Int) :
    k * a - k * b - k * c - k * d + k * e + k * f + k * g - k * h =
      k * (a - b - c - d + e + f + g - h) := by
  simp only [Int.mul_sub, Int.mul_add]

theorem lin_small : ∀ u p q r : Bool,
    (4 : Int) ∣ (bn u : Int) - bn (xor u p) - bn (xor u q) - bn (xor u r)
      + bn (xor (xor u p) q) + bn (xor (xor u p) r) + bn (xor (xor u q) r)
      - bn (xor (xor (xor u p) q) r) := by
  decide

theorem quad_small : ∀ u p q r w s t z : Bool,
    (4 : Int) ∣ ((2 * (bn u * bn w) : Nat) : Int)
      - ((2 * (bn (xor u p) * bn (xor w s)) : Nat) : Int)
      - ((2 * (bn (xor u q) * bn (xor w t)) : Nat) : Int)
      - ((2 * (bn (xor u r) * bn (xor w z)) : Nat) : Int)
      + ((2 * (bn (xor (xor u p) q) * bn (xor (xor w s) t)) : Nat) : Int)
      + ((2 * (bn (xor (xor u p) r) * bn (xor (xor w s) z)) : Nat) : Int)
      + ((2 * (bn (xor (xor u q) r) * bn (xor (xor w t) z)) : Nat) : Int)
      - ((2 * (bn (xor (xor (xor u p) q) r) * bn (xor (xor (xor w s) t) z)) : Nat) : Int) := by
  decide

theorem D3_lin_term (k : Nat) (f : Form) (x a b c : List Bool) :
    (4 : Int) ∣ D3 (fun y => k * bn (fval f y)) x a b c := by
  unfold D3
  simp only [fval_bxor, Int.natCast_mul]
  rw [lin8]
  exact Int.dvd_trans (lin_small _ _ _ _) (Int.dvd_mul_left _ _)

theorem D3_quad_term (f g : Form) (x a b c : List Bool) :
    (4 : Int) ∣ D3 (fun y => 2 * (bn (fval f y) * bn (fval g y))) x a b c := by
  unfold D3
  simp only [fval_bxor]
  exact quad_small _ _ _ _ _ _ _ _

theorem D3_linVal (l : List (Nat × Form)) (x a b c : List Bool) :
    (4 : Int) ∣ D3 (linVal l) x a b c := by
  induction l with
  | nil => rw [show linVal [] = fun _ => 0 from rfl, D3_const]; exact Int.dvd_zero _
  | cons t rest ih =>
    rw [show linVal (t :: rest) = fun y => t.1 * bn (fval t.2 y) + linVal rest y from rfl, D3_add]
    exact Int.dvd_add (D3_lin_term _ _ _ _ _ _) ih

theorem D3_quadVal (l : List (Form × Form)) (x a b c : List Bool) :
    (4 : Int) ∣ D3 (quadVal l) x a b c := by
  induction l with
  | nil => rw [show quadVal [] = fun _ => 0 from rfl, D3_const]; exact Int.dvd_zero _
  | cons t rest ih =>
    rw [show quadVal (t :: rest) =
      fun y => 2 * (bn (fval t.1 y) * bn (fval t.2 y)) + quadVal rest y from rfl, D3_add]
    exact Int.dvd_add (D3_quad_term _ _ _ _ _ _) ih

/-- ROUND 8: third differences of AQ phases are divisible by 4. -/
theorem aq_third_difference (A : AQ) (x a b c : List Bool) :
    (4 : Int) ∣ D3 (pval A) x a b c := by
  rw [show pval A = fun y => (A.c + linVal A.lin y) + quadVal A.quad y from rfl, D3_add, D3_add,
    D3_const, Int.zero_add]
  exact Int.dvd_add (D3_linVal _ _ _ _ _) (D3_quadVal _ _ _ _ _)

def fixes (book : List Form) (a : List Bool) : Bool := book.all (fun l => !dot l.coef a)

theorem fixes_wire (book : List Form) (a : List Bool) (h : fixes book a = true) (i : Nat) :
    dot (wire book i).coef a = false := by
  unfold wire
  rw [List.getD_eq_getElem?_getD]
  cases hi : book[i]? with
  | none => simp [zeroForm, dot]
  | some l =>
    simp only [Option.getD_some]
    have hm := List.mem_of_getElem? hi
    simp only [fixes, List.all_eq_true] at h
    simpa using h l hm

theorem cubic_small : ∀ v u p q r w s t z : Bool,
    (4 : Int) ∣ ((2 * (bn v * (bn u * bn w)) : Nat) : Int)
      - ((2 * (bn v * (bn (xor u p) * bn (xor w s))) : Nat) : Int)
      - ((2 * (bn v * (bn (xor u q) * bn (xor w t))) : Nat) : Int)
      - ((2 * (bn v * (bn (xor u r) * bn (xor w z))) : Nat) : Int)
      + ((2 * (bn v * (bn (xor (xor u p) q) * bn (xor (xor w s) t))) : Nat) : Int)
      + ((2 * (bn v * (bn (xor (xor u p) r) * bn (xor (xor w s) z))) : Nat) : Int)
      + ((2 * (bn v * (bn (xor (xor u q) r) * bn (xor (xor w t) z))) : Nat) : Int)
      - ((2 * (bn v * (bn (xor (xor (xor u p) q) r) * bn (xor (xor (xor w s) t) z))) : Nat) : Int) := by
  decide

theorem D3_cubic_term (book : List Form) (t : Nat × Form × Form) (x a b c : List Bool)
    (ha : fixes book a = true) (hb : fixes book b = true) (hc : fixes book c = true) :
    (4 : Int) ∣ D3 (fun y =>
      2 * (bn (fval (wire book t.1) y) * (bn (fval t.2.1 y) * bn (fval t.2.2 y)))) x a b c := by
  unfold D3
  simp only [fval_bxor, fixes_wire book a ha, fixes_wire book b hb, fixes_wire book c hc,
    Bool.xor_false]
  exact cubic_small _ _ _ _ _ _ _ _ _

theorem D3_cubicVal (book : List Form) (l : List (Nat × Form × Form)) (x a b c : List Bool)
    (ha : fixes book a = true) (hb : fixes book b = true) (hc : fixes book c = true) :
    (4 : Int) ∣ D3 (cubicVal book l) x a b c := by
  induction l with
  | nil => rw [show cubicVal book [] = fun _ => 0 from rfl, D3_const]; exact Int.dvd_zero _
  | cons t rest ih =>
    rw [show cubicVal book (t :: rest) = fun y =>
      2 * (bn (fval (wire book t.1) y) * (bn (fval t.2.1 y) * bn (fval t.2.2 y))) +
        cubicVal book rest y from rfl, D3_add]
    exact Int.dvd_add (D3_cubic_term book t x a b c ha hb hc) ih

def cqPhase (C : CQ) (y : List Bool) : Nat := pval C.aq y + cubicVal C.book C.cubic y

theorem cq_third_difference (C : CQ) (x a b c : List Bool)
    (ha : fixes C.book a = true) (hb : fixes C.book b = true) (hc : fixes C.book c = true) :
    (4 : Int) ∣ D3 (cqPhase C) x a b c := by
  rw [show cqPhase C = fun y => pval C.aq y + cubicVal C.book C.cubic y from rfl, D3_add]
  exact Int.dvd_add (aq_third_difference _ _ _ _ _) (D3_cubicVal _ _ _ _ _ _ ha hb hc)

theorem D3_mod (F G : List Bool → Nat) (h : ∀ y, F y % 4 = G y % 4) (x a b c : List Bool)
    (hG : (4 : Int) ∣ D3 G x a b c) : (4 : Int) ∣ D3 F x a b c := by
  have e : ∀ y, ((F y : Int) - G y) % 4 = 0 := by intro y; have := h y; omega
  have hx := e x; have h1 := e (bxor x a); have h2 := e (bxor x b); have h3 := e (bxor x c)
  have h4 := e (bxor (bxor x a) b); have h5 := e (bxor (bxor x a) c)
  have h6 := e (bxor (bxor x b) c); have h7 := e (bxor (bxor (bxor x a) b) c)
  unfold D3 at hG ⊢
  omega

/-- LOWER BOUND (Round 9). -/
theorem lower_bound (Q : List Bool → Nat) (C : CQ) (hrep : ∀ y, Q y % 4 = cqPhase C y % 4)
    (x a b c : List Bool) (ha : fixes C.book a = true) (hb : fixes C.book b = true)
    (hc : fixes C.book c = true) : (4 : Int) ∣ D3 Q x a b c :=
  D3_mod Q (cqPhase C) hrep x a b c (cq_third_difference C x a b c ha hb hc)

/-- Referee repair: agreement with one AQ phase on the 8 coset points suffices. -/
theorem local_aq_bound (Q : List Bool → Nat) (A : AQ) (x a b c : List Bool)
    (h : ∀ y, y ∈ [x, bxor x a, bxor x b, bxor x c, bxor (bxor x a) b, bxor (bxor x a) c,
      bxor (bxor x b) c, bxor (bxor (bxor x a) b) c] → Q y % 4 = pval A y % 4) :
    (4 : Int) ∣ D3 Q x a b c := by
  have hG := aq_third_difference A x a b c
  have e : ∀ y, y ∈ [x, bxor x a, bxor x b, bxor x c, bxor (bxor x a) b, bxor (bxor x a) c,
      bxor (bxor x b) c, bxor (bxor (bxor x a) b) c] → ((Q y : Int) - pval A y) % 4 = 0 := by
    intro y hy; have := h y hy; omega
  have h0 := e x (by simp); have h1 := e (bxor x a) (by simp); have h2 := e (bxor x b) (by simp)
  have h3 := e (bxor x c) (by simp); have h4 := e (bxor (bxor x a) b) (by simp)
  have h5 := e (bxor (bxor x a) c) (by simp); have h6 := e (bxor (bxor x b) c) (by simp)
  have h7 := e (bxor (bxor (bxor x a) b) c) (by simp)
  unfold D3 at hG ⊢
  omega

end BookedPhase.LowerBound
