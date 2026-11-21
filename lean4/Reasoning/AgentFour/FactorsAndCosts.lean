import Std

namespace Reasoning.AgentFour.FactorsAndCosts

def Factors (obs : X → A) (value : X → B) := ∃ read : A → B, ∀ x, read (obs x) = value x
def Invariant (obs : X → A) (value : X → B) := ∀ x y, obs x = obs y → value x = value y

/-- OWE-4977. A readout on the coarse quotient pulls back to the fine quotient. -/
theorem coarsening (f : X → A) (c : A → B) (v : X → V) :
    (Factors (c ∘ f) v → Factors f v) ∧ (¬ Factors f v → ¬ Factors (c ∘ f) v) ∧
    (Invariant (c ∘ f) v → Invariant f v) ∧ (¬ Invariant f v → ¬ Invariant (c ∘ f) v) := by
  have lift : Factors (c ∘ f) v → Factors f v := fun ⟨r,h⟩ => ⟨r ∘ c,h⟩
  have inv : Invariant (c ∘ f) v → Invariant f v := fun h x y he => h x y (congrArg c he)
  exact ⟨lift,fun h q => h (lift q),inv,fun h q => h (inv q)⟩

def InjectiveOnValues (v : X → A) (e : A → B) :=
  ∀ x y, e (v x) = e (v y) → v x = v y

-- OWE-4978
theorem image_composition (v : X → A) (e : A → B) (f : B → C) :
    InjectiveOnValues v (f ∘ e) ↔ InjectiveOnValues v e ∧ InjectiveOnValues (e ∘ v) f := by
  constructor
  · intro h
    exact ⟨fun x y he => h x y (congrArg f he), fun x y hf => congrArg e (h x y hf)⟩
  · exact fun ⟨he,hf⟩ x y h => he x y (hf x y h)

-- OWE-4981. The calibrated product captures c θ*; no analytic inequality is assumed here.
theorem endpoint_margins (c theta : Rat) (calibration : c*theta = 1/4) :
    1/2-c*theta = 1/4 ∧ 1/2-c*(3*theta/2) = 1/8 ∧ 1/2-c*(2*theta) = 0 ∧
    (∃ actual : Rat, actual ≥ 1/2-c*(2*theta) ∧ actual ≠ 0) := by
  have endpoint : 1/2-c*(2*theta) = 0 := by grind
  refine ⟨?_,?_,endpoint,1,?_,?_⟩
  · grind
  · grind
  · rw [endpoint]; decide +kernel
  · decide +kernel

-- OWE-4984
theorem reconstruction_comparison :
    (125 : Nat) < 20375 ∧ 20375 - 125 = 20250 ∧ ¬ (125 : Nat) < 125 := by decide +kernel

def swappedId (name : String) := name ++ "_p10"
-- OWE-4986. On binary input profiles the swap squares to the identity.
theorem swap_names (a b : A) :
    Prod.swap (Prod.swap (a,b)) = (a,b) ∧
    swappedId (swappedId "op") = "op_p10_p10" ∧ swappedId (swappedId "op") ≠ "op" :=
  ⟨rfl,rfl,by decide +kernel⟩

inductive Unary where
  | identity (color : String)
  | body (name : String) (eval : Nat → Nat)

def Unary.run : Unary → Nat → Nat
  | .identity _ => id
  | .body _ f => f

-- OWE-4988
theorem structural_unit (f : Nat → Nat) :
    f ∘ (Unary.identity "Code").run = f ∧
    ((Nat.succ ∘ (Unary.body "id_Code" (2 * ·)).run) 3 = 7) ∧
    ((Nat.succ ∘ (Unary.identity "Code").run) 3 = 4) := ⟨rfl,rfl,rfl⟩

def project (p : Rat × Rat) : Rat × Rat := (p.1+p.2,0)
def l1 (p q : Rat × Rat) : Rat := max (p.1-q.1) (q.1-p.1) + max (p.2-q.2) (q.2-p.2)

-- OWE-4991. The origin realizes the lower bound over the entire image.
theorem residual_vs_image :
    (∀ p, project (project p) = project p) ∧ l1 (0,1) (project (0,1)) = 2 ∧
    l1 (0,1) (project (0,0)) = 1 ∧ ∀ p, 1 ≤ l1 (0,1) (project p) := by
  refine ⟨fun p => by simp [project]; grind,by decide +kernel,by decide +kernel,?_⟩
  intro p
  simp [l1,project]; grind

def IsMinimum (f : A → Rat) (m : Rat) := (∃ x, f x = m) ∧ ∀ x, m ≤ f x
def shifted (cost : (V → Rat) → Rat) (φ p : V → Rat) := cost (fun v => p v + φ v)

-- OWE-4992. Subtracting a coboundary from the report translates the fitted potential.
theorem cut_minimum (cost : (V → Rat) → Rat) (φ : V → Rat) (m m' : Rat)
    (h : IsMinimum cost m) (h' : IsMinimum (shifted cost φ) m') : m' = m ∧ ¬ m' < m := by
  obtain ⟨⟨p,hp⟩,lower⟩ := h
  obtain ⟨⟨q,hq⟩,lower'⟩ := h'
  have a := lower (fun v => q v + φ v)
  have b := lower' (fun v => p v - φ v)
  have undo : (fun v => (p v - φ v) + φ v) = p := funext (fun _ => by grind)
  unfold shifted at b
  rw [undo] at b
  unfold shifted at hq
  grind

/-- Translating the report by an exact cut gives precisely the translated cost
    used in the minimum argument (the equality holds edge by edge). -/
theorem cut_edge_residual (report : Rat) (phi p : V → Rat) (u v : V) :
    (report - (phi v-phi u)) - (p v-p u) =
      report - ((p v+phi v)-(p u+phi u)) := by grind

abbrev Tri := Rat × Rat × Rat
def period (x : Tri) := x.1 + x.2.1 + x.2.2
def boundary (a b c : Rat) : Tri := (b-a,c-b,a-c)
def sameClass (x y : Tri) := ∃ a b c, boundary a b c = (x.1-y.1,x.2.1-y.2.1,x.2.2-y.2.2)
def basisSum (a b c : Rat) : Tri := (a*1+b*0+c*0,a*0+b*1+c*0,a*0+b*0+c*1)

-- OWE-4993. The three nonexact basis vectors span; circulation classifies the quotient.
theorem triangle_survivors :
    (∀ x y, sameClass x y ↔ period x = period y) ∧
    (∀ t : Rat, period (t,0,0) = t) ∧
    (period (1,0,0) ≠ 0 ∧ period (0,1,0) ≠ 0 ∧ period (0,0,1) ≠ 0) ∧
    ∀ a b c, basisSum a b c = (a,b,c) := by
  refine ⟨?_,fun t => by simp [period]; grind,by decide +kernel,fun a b c => by simp [basisSum]; grind⟩
  intro x y
  constructor
  · rintro ⟨a,b,c,h⟩
    simp [boundary,Prod.mk.injEq] at h
    unfold period; grind
  · intro h
    refine ⟨0,x.1-y.1,x.1-y.1+(x.2.1-y.2.1),?_⟩
    simp [boundary, Prod.mk.injEq]; unfold period at h; grind

-- OWE-6000
theorem guard_break_even (n h v g startup : Int) :
    n*v - (startup + n*g + (n-h)*v) = h*v - n*g - startup ∧
    (startup + n*g + (n-h)*v < n*v ↔ 0 < h*v - n*g - startup) := by grind

-- OWE-6004
theorem constant_evaluator :
    (∀ x : Int, (∃ y : Int, x = 0*y) ∧ x=0 ↔ x=0) ∧
    (fun _ : Int => (1:Int)) 0 ≠ 0 := by
  exact ⟨fun x => ⟨fun h => h.2,fun h => ⟨⟨0,by omega⟩,h⟩⟩,by decide +kernel⟩

-- OWE-6007. The unfilled triangle has no faces, so every edge cochain is closed.
theorem wrong_dual_witness :
    boundary 0 1 0 = (1,-1,0) ∧
    (1:Rat)*1 + (-1)*0 + 0*0 ≠ 0 ∧ ¬ sameClass (1,0,0) (0,0,0) ∧
    ¬ (∀ a b c, (boundary a b c).1 * 1 + (boundary a b c).2.1*0 + (boundary a b c).2.2*0 = 0) := by
  refine ⟨by decide +kernel,by decide +kernel,fun h => (by decide +kernel : period (1,0,0) ≠ period (0,0,0)) ((triangle_survivors.1 _ _).mp h),?_⟩
  exact fun h => (by decide +kernel : ¬ ((boundary 0 1 0).1 * 1 + (boundary 0 1 0).2.1*0 + (boundary 0 1 0).2.2*0 = 0)) (h 0 1 0)

end Reasoning.AgentFour.FactorsAndCosts
