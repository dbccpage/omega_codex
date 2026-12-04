/-! Finite separations, calibration arithmetic, cochains and counting. -/
namespace Reasoning.ElementaryGradeOne

/-- Sum over all cluster subsets, accumulating the unsigned and signed branches. -/
def subsetProducts : List Int → List Int
  | [] => [1]
  | e::es => let old := subsetProducts es; old ++ old.map (e * ·)

theorem sum_scaled (k : Int) (xs : List Int) : (xs.map (k * ·)).sum = k * xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Int.mul_add]

theorem cluster_factor (es : List Int) : (subsetProducts es).sum = (es.map (1 + ·)).prod := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [subsetProducts,List.sum_append,sum_scaled,ih,Int.add_mul]

theorem meron_vanishes (xs : List Int) (h : -1 ∈ xs) : (subsetProducts xs).sum = 0 := by
  rw [cluster_factor]
  induction xs with
  | nil => simp at h
  | cons e es ih =>
    cases List.mem_cons.mp h with
    | inl h => subst e; simp
    | inr h => simp [ih h]

theorem no_merons (n : Nat) : (subsetProducts (List.replicate n 1)).sum = 2^n := by
  rw [cluster_factor]
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,Int.pow_succ,Int.mul_comm]

/-- The indicator for a genuinely new symbol gives a disjoint split by whether
it occurs. Extending a no-new prefix has n choices; a new-ending prefix may
use the extra symbol after any old-alphabet prefix. -/
def newWords (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => newWords n k * (n+1) + n^k

theorem context_increment (n k : Nat) :
    newWords n k + n^k = (n+1)^k ∧ newWords n k = (n+1)^k - n^k := by
  have count (i : Nat) : newWords n i + n^i = (n+1)^i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [newWords,Nat.pow_succ,Nat.pow_succ,← ih,Nat.add_mul,Nat.mul_add (n^i)]
      omega
  exact ⟨count k, by have := count k; omega⟩

def separated (ps : List (Nat → Bool)) (a b : Nat) := ∃ p ∈ ps, p a ≠ p b
theorem separation_extends (ps : List (Nat → Bool)) (q : Nat → Bool) {a b : Nat} :
    separated ps a b → separated (q::ps) a b := by
  rintro ⟨p,h,s⟩
  exact ⟨p,List.mem_cons_of_mem _ h,s⟩
def pairTable (ps : List (Nat → Bool)) :=
  [(0,1),(0,2),(1,2)].filter fun (a,b) => ps.any fun p => p a != p b

theorem three_separations :
    let first := fun (i : Nat) => i == 0
    let second := fun (i : Nat) => i == 1
    pairTable [] = [] ∧ pairTable [first] = [(0,1),(0,2)] ∧
    pairTable [first,second] = [(0,1),(0,2),(1,2)] := by decide

/-- Extend the old predicate at datum 2, or retain it and add a fresh predicate. -/
theorem recollapse :
    let old := fun (i : Nat) => i == 0
    let extended := fun (i : Nat) => i == 0 || i == 2
    let fresh := fun (i : Nat) => i == 2
    pairTable [old] = [(0,1),(0,2)] ∧ pairTable [extended] = [(0,1),(1,2)] ∧
    pairTable [old,fresh] = [(0,1),(0,2),(1,2)] := by decide

def circulation (f : α → Int) (start : α) : List α → Int
  | [] => 0
  | b::rest => f b - f start + circulation f b rest

theorem telescopes (f : α → Int) (s : α) (path : List α) :
    circulation f s path = f (path.getLastD s) - f s := by
  induction path generalizing s with
  | nil => simp [circulation]
  | cons b rest ih =>
    rw [circulation,ih]
    cases rest <;> simp [List.getLastD] <;> omega

theorem closed_path (f : α → Int) (s : α) (path : List α) (h : path.getLastD s = s) :
    circulation f s path = 0 := by rw [telescopes,h,Int.sub_self]

/-- There are no face coordinates on the empty degree-two carrier. -/
theorem empty_faces (d : α → Empty → Int) (u : α) :
    (∀ i, d u i = 0) ∧ (([] : List Empty).map (fun i => (d u i).natAbs)).sum = 0 :=
  ⟨(fun i => nomatch i),rfl⟩

/-- A fraction is represented by its unreduced numerator and common denominator. -/
def weights (a b : Nat) := ((a,a+b),(b,a+b))
theorem price_witness :
    weights (1*1) (2*2) = ((1,5),(4,5)) ∧ weights 1 2 = ((1,3),(2,3)) ∧
    1*3 ≠ 1*5 := by decide

def price (swapped action : Bool) : Nat := if action ^^ swapped then 10 else 0

theorem reversed_cost : (price false false,price false true) = (0,10) ∧
    (price true false,price true true) = (10,0) := by decide

/-- Track accumulated peak loss and the terminal loss from the initial value. -/
def decline (xs : List Int) (start : Int) :=
  xs.foldl (fun (s : Int × Int) x => (max s.1 x,max s.2 (s.1-x))) (start,0)

theorem terminal_and_drawdown :
    (0:Int) - ([(0:Int),10,-10].getLastD 0) = 10 ∧
      (decline [0,10,-10] 0).2 = 20 := by decide

end Reasoning.ElementaryGradeOne
