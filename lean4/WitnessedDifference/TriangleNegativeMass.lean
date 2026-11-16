import WitnessedDifference.NoisyTriangleMarginals

/-!
DER-9165. Exact minimum negative mass of a signed joint that reproduces the
DER-9160 triangle reports, in DER-9160's integer units (total 4*d). The
lower bound uses only the total and the three mismatch counts.
-/
namespace WitnessedDifference.TriangleNegativeMass

open WitnessedDifference.NoisyTriangleMarginals

def neg (w : Int) : Int := max 0 (-w)
def cost (ws : Weighted) : Int := (ws.map fun e => neg e.2).sum

def cNone (s : State) : Bool := !(m01 s) && !(m12 s)
def cFS (s : State) : Bool := m01 s && m12 s
def cFT (s : State) : Bool := m01 s && m02 s
def cST (s : State) : Bool := m12 s && m02 s

/-- The mass of each complementary pair of assignments is fixed by the total
    and the three mismatch counts, for arbitrary signed weights. -/
theorem class_counts (ws : Weighted) :
    2 * count cNone ws = 2 * total ws - (count m01 ws + count m12 ws + count m02 ws) ∧
    2 * count cFS ws = count m01 ws + count m12 ws - count m02 ws ∧
    2 * count cFT ws = count m01 ws + count m02 ws - count m12 ws ∧
    2 * count cST ws = count m12 ws + count m02 ws - count m01 ws := by
  induction ws with
  | nil => decide
  | cons e rest ih =>
    rcases e with ⟨⟨a,b,c⟩,w⟩
    rcases ih with ⟨h0,h1,h2,h3⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [count, total, List.map_cons, List.sum_cons] at * <;>
      cases a <;> cases b <;> cases c <;>
      simp [cNone, cFS, cFT, cST, m01, m12, m02, weight] at h0 h1 h2 h3 ⊢ <;> omega

theorem class_lower_bound (ws : Weighted) :
    neg (count cNone ws) + neg (count cFS ws) + neg (count cFT ws) + neg (count cST ws)
      ≤ cost ws := by
  induction ws with
  | nil => decide
  | cons e rest ih =>
    rcases e with ⟨⟨a,b,c⟩,w⟩
    simp only [count, cost, List.map_cons, List.sum_cons] at *
    cases a <;> cases b <;> cases c <;>
      simp [cNone, cFS, cFT, cST, m01, m12, m02, weight] at ih ⊢ <;>
      unfold neg at * <;> omega

def bound (d p q r : Int) : Int :=
  2 * (neg (2*d-p-q-r) + neg (p+q-r) + neg (p+r-q) + neg (q+r-p))

theorem canonical_full_reports (d p q r : Int) :
    FullReports (expand (canonical d p q r)) d p q r := by
  unfold FullReports
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [expand, canonical, total, count, m01, m12, m02, weight] <;> omega

theorem canonical_cost (d p q r : Int) :
    cost (expand (canonical d p q r)) = bound d p q r := by
  simp only [cost, expand, canonical, bound, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  omega

/-- Lower bound for every signed joint. Single marginals are not used. -/
theorem lower_bound (d p q r : Int) (ws : Weighted) (ht : total ws = 4*d)
    (h01 : count m01 ws = 4*p) (h12 : count m12 ws = 4*q) (h02 : count m02 ws = 4*r) :
    bound d p q r ≤ cost ws := by
  obtain ⟨c0,c1,c2,c3⟩ := class_counts ws
  have hl := class_lower_bound ws
  unfold bound
  unfold neg at *
  omega

theorem triangle_negative_mass_minimum (d p q r : Int) :
    FullReports (expand (canonical d p q r)) d p q r ∧
    cost (expand (canonical d p q r)) = bound d p q r ∧
    ∀ ws, FullReports ws d p q r → bound d p q r ≤ cost ws := by
  refine ⟨canonical_full_reports d p q r, canonical_cost d p q r, ?_⟩
  rintro ws ⟨ht,_,_,_,h01,h12,h02⟩
  exact lower_bound d p q r ws ht h01 h12 h02

/-- Closed form on the probability range: at most one term is negative. -/
theorem bound_closed_form (d p q r : Int) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hpd : p ≤ d) (hqd : q ≤ d) (hrd : r ≤ d) :
    bound d p q r = 2 * max 0 (max (p+q+r-2*d) (max (p-q-r) (max (q-p-r) (r-p-q)))) := by
  unfold bound neg
  omega

theorem bound_zero_iff (d p q r : Int) :
    bound d p q r = 0 ↔ p ≤ q+r ∧ q ≤ p+r ∧ r ≤ p+q ∧ p+q+r ≤ 2*d := by
  unfold bound neg
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  · rintro ⟨h0,h1,h2,h3⟩
    omega

/-- p=q=r=3, d=4: numerator 2 at total 16, so the minimum is 1/8. -/
theorem three_quarters_triangle :
    bound 4 3 3 3 = 2 ∧ total (expand (canonical 4 3 3 3)) = 16 := by decide

#print axioms class_counts
#print axioms class_lower_bound
#print axioms canonical_full_reports
#print axioms canonical_cost
#print axioms lower_bound
#print axioms triangle_negative_mass_minimum
#print axioms bound_closed_form
#print axioms bound_zero_iff
#print axioms three_quarters_triangle

end WitnessedDifference.TriangleNegativeMass
