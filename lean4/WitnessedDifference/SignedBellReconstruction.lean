/- Integer-scaled witness for proposal B4. The common scale is 16*d.
   The ambient comparison class consists of signed joint weights. -/
namespace WitnessedDifference.SignedBellReconstruction

structure Assignment where
  a0 : Bool
  a1 : Bool
  b0 : Bool
  b1 : Bool
  deriving DecidableEq

def sign (b : Bool) : Int := if b then 1 else -1

def chsh (z : Assignment) : Int :=
  sign z.a0 * sign z.b0 + sign z.a0 * sign z.b1 +
  sign z.a1 * sign z.b0 - sign z.a1 * sign z.b1

def assignments : List Assignment :=
  [false, true].flatMap fun a0 =>
    [false, true].flatMap fun a1 =>
      [false, true].flatMap fun b0 =>
        [false, true].map fun b1 => ⟨a0, a1, b0, b1⟩

theorem deterministic_chsh (z : Assignment) : chsh z = 2 ∨ chsh z = -2 := by
  cases z with
  | mk a b c d => cases a <;> cases b <;> cases c <;> cases d <;> decide

def neg (w : Int) : Int := max 0 (-w)
def total (ws : List (Assignment × Int)) : Int := (ws.map Prod.snd).sum
def cost (ws : List (Assignment × Int)) : Int := (ws.map fun t => neg t.2).sum
def moment (f : Assignment → Int) (ws : List (Assignment × Int)) : Int :=
  (ws.map fun t => f t.1 * t.2).sum

def cell (f g : Assignment → Bool) (a b : Bool) (ws : List (Assignment × Int)) : Int :=
  (ws.map fun (z,w) => if f z = a ∧ g z = b then w else 0).sum

/-- The total, two means and pair moment determine every binary context cell. -/
theorem binary_cell_from_moments (f g : Assignment → Bool) (a b : Bool)
    (ws : List (Assignment × Int)) :
    4 * cell f g a b ws =
      total ws + sign a * moment (fun z => sign (f z)) ws +
        sign b * moment (fun z => sign (g z)) ws +
        sign a * sign b * moment (fun z => sign (f z) * sign (g z)) ws := by
  induction ws with
  | nil => simp [cell, total, moment]
  | cons pair rest ih =>
    rcases pair with ⟨z,w⟩
    simp only [cell, total, moment, List.map_cons, List.sum_cons] at *
    cases a <;> cases b <;> cases hf : f z <;> cases hg : g z <;>
      simp [sign, hf, hg, Int.mul_add] at * <;> omega

/-- The constant coefficient and eight reported moments in numerator units. -/
structure Report where
  scale : Int
  alpha0 : Int
  alpha1 : Int
  beta0 : Int
  beta1 : Int
  gamma00 : Int
  gamma01 : Int
  gamma10 : Int
  gamma11 : Int
  deriving DecidableEq

def report (ws : List (Assignment × Int)) : Report :=
  ⟨total ws,
    moment (fun z => sign z.a0) ws, moment (fun z => sign z.a1) ws,
    moment (fun z => sign z.b0) ws, moment (fun z => sign z.b1) ws,
    moment (fun z => sign z.a0 * sign z.b0) ws, moment (fun z => sign z.a0 * sign z.b1) ws,
    moment (fun z => sign z.a1 * sign z.b0) ws, moment (fun z => sign z.a1 * sign z.b1) ws⟩

def reconstruct (r : Report) : List (Assignment × Int) :=
  assignments.map fun z =>
    let a := sign z.a0
    let b := sign z.a1
    let c := sign z.b0
    let d := sign z.b1
    (z, r.scale + a*r.alpha0 + b*r.alpha1 + c*r.beta0 + d*r.beta1 +
      a*c*r.gamma00 + a*d*r.gamma01 + b*c*r.gamma10 + b*d*r.gamma11)

def scaleReport (n : Int) (r : Report) : Report :=
  ⟨n*r.scale, n*r.alpha0, n*r.alpha1, n*r.beta0, n*r.beta1,
    n*r.gamma00, n*r.gamma01, n*r.gamma10, n*r.gamma11⟩

theorem report_section (r : Report) : report (reconstruct r) = scaleReport 16 r := by
  unfold report scaleReport
  congr <;> simp [reconstruct, assignments, sign, total, moment] <;> omega

theorem chsh_from_report (ws : List (Assignment × Int)) :
    moment chsh ws =
      (report ws).gamma00 + (report ws).gamma01 + (report ws).gamma10 -
        (report ws).gamma11 := by
  induction ws with
  | nil => rfl
  | cons head tail ih =>
    simp only [report, moment, List.map_cons, List.sum_cons] at *
    simp only [chsh, Int.sub_mul, Int.add_mul] at ih ⊢
    omega

private theorem bound (ws : List (Assignment × Int)) :
    moment chsh ws ≤ 2 * total ws + 4 * cost ws := by
  induction ws with
  | nil => decide
  | cons pair rest ih =>
    rcases pair with ⟨z,w⟩
    have pointwise : chsh z * w ≤ 2*w+4*neg w := by
      rcases deterministic_chsh z with h | h <;> rw [h] <;> simp [neg] <;> omega
    unfold moment total cost at *
    simp only [List.map_cons, List.sum_cons]
    omega

def signedSection (d p : Int) : List (Assignment × Int) :=
  assignments.map fun z => (z, d + chsh z * p)

private theorem section_reports (d p : Int) :
    total (signedSection d p) = 16*d ∧
    moment (fun z => sign z.a0) (signedSection d p) = 0 ∧
    moment (fun z => sign z.a1) (signedSection d p) = 0 ∧
    moment (fun z => sign z.b0) (signedSection d p) = 0 ∧
    moment (fun z => sign z.b1) (signedSection d p) = 0 ∧
    moment (fun z => sign z.a0 * sign z.b0) (signedSection d p) = 16*p ∧
    moment (fun z => sign z.a0 * sign z.b1) (signedSection d p) = 16*p ∧
    moment (fun z => sign z.a1 * sign z.b0) (signedSection d p) = 16*p ∧
    moment (fun z => sign z.a1 * sign z.b1) (signedSection d p) = -16*p := by
  repeat' apply And.intro
  all_goals simp [total, moment, signedSection, assignments, chsh, sign] <;> omega

private theorem section_cost (d p : Int) (dp : 0 ≤ d + 2*p) :
    cost (signedSection d p) = 8 * max 0 (2*p-d) := by
  have np : neg (d + 2*p) = 0 := by unfold neg; omega
  have nm : neg (d + -2*p) = max 0 (2*p-d) := by unfold neg; omega
  simp [cost, signedSection, assignments, chsh, sign, np, nm]
  omega

private theorem cost_nonneg (ws : List (Assignment × Int)) : 0 ≤ cost ws := by
  induction ws with
  | nil => decide
  | cons pair rest ih =>
    simp only [cost, List.map_cons, List.sum_cons] at *
    have h : 0 ≤ neg pair.2 := by unfold neg; omega
    omega

def Nonnegative (ws : List (Assignment × Int)) : Prop := ∀ e ∈ ws, 0 ≤ e.2

private theorem cost_zero_iff (ws : List (Assignment × Int)) :
    cost ws = 0 ↔ Nonnegative ws := by
  induction ws with
  | nil => simp [cost, Nonnegative]
  | cons e tail ih =>
    have n := cost_nonneg tail
    constructor
    · intro h f hf
      have equation : neg e.2 + cost tail = 0 := h
      have n' : 0 ≤ neg e.2 := by unfold neg; omega
      have eCost : neg e.2 = 0 := by omega
      have tCost : cost tail = 0 := by omega
      rcases List.mem_cons.mp hf with rfl | hm
      · unfold neg at eCost
        omega
      · exact (ih.mp tCost) f hm
    · intro h
      have en : 0 ≤ e.2 := h e List.mem_cons_self
      have et : neg e.2 = 0 := by unfold neg; omega
      have tt := ih.mpr (fun f hf => h f (List.mem_cons_of_mem _ hf))
      change neg e.2 + cost tail = 0
      omega

private theorem optimal_negative_mass (d p : Int) (dp : 0 ≤ d + 2*p)
    (ws : List (Assignment × Int)) (h1 : total ws = 16*d)
    (h2 : moment chsh ws = 64*p) :
    cost (signedSection d p) ≤ cost ws := by
  have h := bound ws
  rw [h1, h2] at h
  have hn := cost_nonneg ws
  rw [section_cost d p dp]
  omega

def isotropicReport (d p : Int) : Report :=
  ⟨16*d,0,0,0,0,16*p,16*p,16*p,-16*p⟩

private theorem isotropic_section_exact (d p : Int) :
    report (signedSection d p) = isotropicReport d p := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := section_reports d p
  unfold report isotropicReport
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8]

theorem isotropic_minimum (d p : Int) (dp : 0 ≤ d + 2*p) :
    report (signedSection d p) = isotropicReport d p ∧
    cost (signedSection d p) = 8 * max 0 (2*p-d) ∧
    ∀ ws, report ws = isotropicReport d p → 8 * max 0 (2*p-d) ≤ cost ws := by
  refine ⟨isotropic_section_exact d p, section_cost d p dp, ?_⟩
  intro ws h
  have ht := congrArg Report.scale h
  have hc := chsh_from_report ws
  rw [h] at hc
  change total ws = 16*d at ht
  simp [isotropicReport] at hc
  have hq : moment chsh ws = 64*p := by omega
  have hm := optimal_negative_mass d p dp ws ht hq
  rwa [section_cost d p dp] at hm

theorem isotropic_positive_iff (d p : Int) (dp : 0 ≤ d + 2*p) :
    (∃ ws, report ws = isotropicReport d p ∧ Nonnegative ws) ↔ 2*p ≤ d := by
  obtain ⟨hr,hc,hm⟩ := isotropic_minimum d p dp
  constructor
  · rintro ⟨ws,h,hn⟩
    have bound := hm ws h
    rw [(cost_zero_iff ws).mpr hn] at bound
    omega
  · intro h
    refine ⟨signedSection d p, hr, (cost_zero_iff _).mp ?_⟩
    omega

def perfectSection : List (Assignment × Int) :=
  reconstruct ⟨1,0,0,0,0,1,1,1,1⟩

def perfectPositive : List (Assignment × Int) :=
  [(⟨false, false, false, false⟩, 8), (⟨true, true, true, true⟩, 8)]

theorem section_negativity_need_not_be_minimal :
    total perfectSection = total perfectPositive ∧
    moment (fun z => sign z.a0) perfectSection = moment (fun z => sign z.a0) perfectPositive ∧
    moment (fun z => sign z.a1) perfectSection = moment (fun z => sign z.a1) perfectPositive ∧
    moment (fun z => sign z.b0) perfectSection = moment (fun z => sign z.b0) perfectPositive ∧
    moment (fun z => sign z.b1) perfectSection = moment (fun z => sign z.b1) perfectPositive ∧
    moment (fun z => sign z.a0 * sign z.b0) perfectSection =
      moment (fun z => sign z.a0 * sign z.b0) perfectPositive ∧
    moment (fun z => sign z.a0 * sign z.b1) perfectSection =
      moment (fun z => sign z.a0 * sign z.b1) perfectPositive ∧
    moment (fun z => sign z.a1 * sign z.b0) perfectSection =
      moment (fun z => sign z.a1 * sign z.b0) perfectPositive ∧
    moment (fun z => sign z.a1 * sign z.b1) perfectSection =
      moment (fun z => sign z.a1 * sign z.b1) perfectPositive ∧
    cost perfectSection = 6 ∧ cost perfectPositive = 0 := by decide

#print axioms deterministic_chsh
#print axioms binary_cell_from_moments
#print axioms report_section
#print axioms chsh_from_report
#print axioms isotropic_minimum
#print axioms isotropic_positive_iff
#print axioms section_negativity_need_not_be_minimal

end WitnessedDifference.SignedBellReconstruction
