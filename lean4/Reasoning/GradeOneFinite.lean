namespace Reasoning.GradeOneFinite

/-- One admissible model, one action, and two possible successors. -/
theorem excluded_outcome_allows_goal :
    (∀ _model : Unit, ¬ ((fun s : Bool => s = true) false)) ∧
    (∃ _model : Unit, ∃ v : Bool, (fun s : Bool => s = true) v ∧ v = true) :=
  ⟨fun _ => Bool.noConfusion, ⟨(), true, rfl, rfl⟩⟩

def swap {M : Type} [DecidableEq M] (a b x : M) :=
  if x = a then b else if x = b then a else x

theorem swap_involution {M : Type} [DecidableEq M] (a b x : M) :
    swap a b (swap a b x) = x := by
  by_cases h : a = b <;> by_cases ha : x = a <;> by_cases hb : x = b <;>
    simp_all [swap]

/-- The abstract version only uses reversal of a distinct ordered pair by an
actual permutation. This is the off-diagonal transitivity term on the worksheet. -/
theorem empty_on_exchangeable_pairs {M : Type} (r : M → M → Prop)
    (strict : ∀ x, ¬ r x x) (trans : ∀ x y z, r x y → r y z → r x z)
    (exchange : ∀ a b : M, a ≠ b → ∃ f g : M → M,
      (∀ x, g (f x) = x) ∧ (∀ x, f (g x) = x) ∧ f a = b ∧ f b = a)
    (inv : ∀ f g : M → M, (∀ x, g (f x) = x) → (∀ x, f (g x) = x) →
      ∀ x y, r x y → r (f x) (f y)) (a b : M) : ¬ r a b := by
  intro ab
  obtain ⟨f,g,left,right,ha,hb⟩ := exchange a b (fun e => strict b (e ▸ ab))
  have ba := inv f g left right a b ab
  rw [ha,hb] at ba
  exact strict a (trans a b a ab ba)

/-- Invariance under every permutation includes each transposition. -/
theorem symmetric_strict_order_empty {M : Type} [DecidableEq M] (r : M → M → Prop)
    (strict : ∀ x, ¬ r x x) (trans : ∀ x y z, r x y → r y z → r x z)
    (inv : ∀ (f g : M → M), (∀ x, g (f x) = x) → (∀ x, f (g x) = x) →
      ∀ x y, r x y → r (f x) (f y)) (a b : M) : ¬ r a b := by
  intro ab
  have ne : a ≠ b := fun h => strict b (h ▸ ab)
  have ba := inv (swap a b) (swap a b) (swap_involution a b) (swap_involution a b) a b ab
  simp [swap, Ne.symm ne] at ba
  exact strict a (trans a b a ab ba)

/-- The carrier supplies evaluation of finite affine combinations. Weights are
explicit and a list represents an affine combination precisely when they sum to one. -/
def Spans {K W : Type} [Add K] [Zero K] [One K] (mix : List (K × W) → W) (B : W → Prop) :=
  ∀ x, ∃ terms : List (K × W), (terms.map Prod.fst).sum = 1 ∧
    (∀ t ∈ terms, B t.2) ∧ mix terms = x

def Affine {K W V : Type} [Add K] [Zero K] [One K] (mix : List (K × W) → W) (blend : List (K × V) → V)
    (f : W → V) := ∀ ts, (ts.map Prod.fst).sum = 1 →
      f (mix ts) = blend (ts.map (fun t => (t.1, f t.2)))

theorem spanning_zero_set {K W V : Type} [Add K] [Zero K] [One K] (mix : List (K × W) → W)
    (blend : List (K × V) → V) (B : W → Prop) (zero : V)
    (constant : ∀ ts : List (K × V), (ts.map Prod.fst).sum = 1 →
      (∀ t ∈ ts, t.2 = zero) → blend ts = zero)
    (span : Spans mix B) (proper : ∃ x, ¬ B x) (f : W → V) (aff : Affine mix blend f) :
    ¬ (∀ x, f x = zero ↔ B x) := by
  intro exactSet
  obtain ⟨x, outside⟩ := proper
  obtain ⟨ts, hw, inside, hx⟩ := span x
  apply outside ((exactSet x).mp ?_)
  rw [← hx, aff ts hw]
  apply constant
  · simpa [List.map_map, Function.comp_def] using hw
  · intro t ht
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
    exact (exactSet q.2).mpr (inside q hq)

theorem spanning_fixed_set {K W : Type} [Add K] [Zero K] [One K] (mix : List (K × W) → W) (B : W → Prop)
    (span : Spans mix B) (proper : ∃ x, ¬ B x) (f : W → W) (aff : Affine mix mix f) :
    ¬ (∀ x, f x = x ↔ B x) := by
  intro exactSet
  obtain ⟨x, outside⟩ := proper
  obtain ⟨ts, hw, inside, rfl⟩ := span x
  apply outside ((exactSet _).mp ?_)
  rw [aff ts hw]
  congr 1
  calc
    _ = ts.map id := List.map_congr_left (fun t ht => by
      simp [(exactSet t.2).mpr (inside t ht)])
    _ = ts := List.map_id ts

/-- Each sector can carry its own even function vanishing at zero. -/
def sectorCost {I : Type} (g : I → Int → Int) (v : I → Int) (indices : List I) :=
  (indices.map (fun i => g i (v i))).sum

theorem even_disjoint_cost {I : Type} (g : I → Int → Int) (u v : I → Int)
    (even : ∀ i x, g i (-x) = g i x) (zero : ∀ i, g i 0 = 0)
    (disjoint : ∀ i, u i = 0 ∨ v i = 0) (indices : List I) :
    sectorCost g (fun i => -u i) indices = sectorCost g u indices ∧
    sectorCost g (fun i => u i + v i) indices = sectorCost g u indices + sectorCost g v indices := by
  induction indices with
  | nil => simp [sectorCost]
  | cons i rest ih =>
    obtain h | h := disjoint i <;>
      simp [sectorCost, even, h, zero] at ih ⊢ <;> omega

theorem independent_sign_changes {I : Type} (g : I → Int → Int) (u v : I → Int)
    (even : ∀ i x, g i (-x) = g i x) (signs : ∀ i, v i = u i ∨ v i = -u i)
    (indices : List I) : sectorCost g v indices = sectorCost g u indices := by
  unfold sectorCost
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rcases signs i with h | h
  · rw [h]
  · rw [h, even]

theorem square_cost_breaks_homogeneity :
    (∀ x : Int, (-x)*(-x) = x*x) ∧ (2: Int)*2 ≠ 2*(1*1) :=
  ⟨fun x => Int.neg_mul_neg x x, by decide⟩

/-- With event probability q/n the net saving in units of 1/n is 8q−2n. -/
theorem expected_switch_saving (q n : Int) (_valid : 0 ≤ q ∧ q ≤ n ∧ 0 < n) :
    q*8 + (n-q)*0 - n*2 = 8*q-2*n ∧ (0 < 8*q-2*n ↔ n < 4*q) := by
  refine ⟨by omega, ⟨fun h => by omega, fun h => by omega⟩⟩

/-- For a uniform finite support the Shannon entropy is log2 of its size.
These three supports have powers of two as their cardinalities. -/
def informationBits (left right : List Bool) (joint : List (Bool × Bool)) : Int :=
  (Nat.log2 left.length : Int) + Nat.log2 right.length - Nat.log2 joint.length

theorem faithful_fair_bit :
    let outcomes := [false, true]
    let joint := outcomes.map (fun b => (b,b))
    joint.Nodup ∧ (joint.map Prod.fst).Nodup ∧ (joint.map Prod.snd).Nodup ∧
    informationBits (joint.map Prod.fst) (joint.map Prod.snd) joint = 1 := by decide

structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq

def mm (m n : Mat2) := Mat2.mk (m.a*n.a+m.b*n.c) (m.a*n.b+m.b*n.d)
  (m.c*n.a+m.d*n.c) (m.c*n.b+m.d*n.d)

theorem power_and_commutant :
    ((List.range 6).map (· + 1) |>.filter (fun p => 3^p+4^p == 5^p)) = [2] ∧
    ∀ m : Mat2, let x : Mat2 := ⟨0,1,1,0⟩; let z : Mat2 := ⟨1,0,0,-1⟩
      mm m x = mm x m → mm m z = mm z m → m = ⟨m.a,0,0,m.a⟩ := by
  refine ⟨by decide, ?_⟩
  intro ⟨a,b,c,d⟩
  dsimp only
  intro hx hz
  have hb := congrArg Mat2.b hz
  have hc := congrArg Mat2.c hz
  have hd := congrArg Mat2.b hx
  simp [mm, Int.mul_neg] at hb hc hd
  simp only [Mat2.mk.injEq]
  exact ⟨True.intro, by omega, by omega, by omega⟩

def profiles {X Y : Type} [BEq Y] (o : X → Y) (family : List X) :=
  ((family.map o).eraseDups).length

/-- Enumerate the extension by appending the previously absent candidates.
Reordering either enumeration leaves the cardinalities and ratio unchanged. -/
theorem extension_ratio {X Y : Type} [BEq Y] [LawfulBEq Y]
    (f extra : List X) (o old : X → Y) (proper : extra ≠ []) (_unique : (f ++ extra).Nodup)
    (_respects : ∀ x ∈ f, o x = old x)
    (same : ((f ++ extra).map o).eraseDups.Perm ((f.map old).eraseDups))
    (pos : 0 < profiles old f) :
    f.length * profiles o (f ++ extra) < (f ++ extra).length * profiles old f := by
  have h := same.length_eq
  change f.length * _ < _ * _
  unfold profiles at *
  rw [h, List.length_append]
  apply Nat.mul_lt_mul_of_pos_right _ pos
  have := List.length_pos_iff.mpr proper
  omega

theorem new_profile_can_lower_ratio : 101*1 < 100*2 := by decide

abbrev V3 := Int × Int × Int
def t01 (v : V3) : V3 := (v.2.1,v.1,v.2.2)
def t12 (v : V3) : V3 := (v.1,v.2.2,v.2.1)
def rot (v : V3) := t01 (t12 v)
def sub (u v : V3) : V3 := (u.1-v.1,u.2.1-v.2.1,u.2.2-v.2.2)
def comm (v : V3) := sub (rot v) (t12 (t01 v))
def scale (a : Int) (v : V3) : V3 := (a*v.1,a*v.2.1,a*v.2.2)
def add (u v : V3) : V3 := (u.1+v.1,u.2.1+v.2.1,u.2.2+v.2.2)
def basis (i : Fin 3) : V3 := if i = 0 then (1,0,0) else if i = 1 then (0,1,0) else (0,0,1)
def entry (i j : Fin 3) : Int := let v := comm (basis j); if i = 0 then v.1 else if i = 1 then v.2.1 else v.2.2

theorem three_swap_commutator (v : V3) :
    comm v = sub (rot v) (rot (rot v)) ∧
    (∀ i j, entry i j = -(entry j i)) ∧ entry 0 0 + entry 1 1 + entry 2 2 = 0 ∧
    add (comm (comm (comm v))) (scale 3 (comm v)) = (0,0,0) ∧
    (v.1+v.2.1+v.2.2 = 0 →
      add (add (rot (rot v)) (rot v)) v = (0,0,0) ∧
      add (comm (comm v)) (scale 3 v) = (0,0,0)) := by
  refine ⟨rfl, by decide, by decide, ?_, ?_⟩
  · simp only [comm, sub, add, scale, rot, t01, t12, Prod.mk.injEq]
    exact ⟨by omega, by omega, by omega⟩
  · intro h
    simp only [comm, sub, add, scale, rot, t01, t12, Prod.mk.injEq]
    exact ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩⟩

end Reasoning.GradeOneFinite
