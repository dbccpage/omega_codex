
/-! A truth-table CNF for a clocked nondeterministic local tape machine.
A row stores all tape tracks and head/state tracks in a finite window.
Every output bit reads a list of old bits and the same branch bit for that
step. Thus incompatible local choices cannot be spliced into a run. -/
namespace OmegaCodex.Computation.LocalTableau

abbrev Clause (α : Type) := List (α × Bool)
abbrev CNF (α : Type) := List (Clause α)

def models (a : α → Bool) (f : CNF α) : Prop :=
  ∀ c ∈ f, ∃ l ∈ c, a l.1 = l.2

private theorem append_models (a : α → Bool) (f g : CNF α) :
    models a (f++g) ↔ models a f ∧ models a g := by
  simp [models, List.mem_append, or_imp, forall_and]

private theorem blocks_models (a : α → Bool) (xs : List β) (f : β → CNF α) :
    models a (xs.flatMap f) ↔ ∀ x ∈ xs, models a (f x) := by
  unfold models
  constructor
  · intro h x hx c hc
    exact h c (List.mem_flatMap.mpr ⟨x,hx,hc⟩)
  · intro h c hc
    obtain ⟨x,hx,hc⟩ := List.mem_flatMap.mp hc
    exact h x hx c hc

def guard (x : α) (b : Bool) (f : CNF α) : CNF α :=
  f.map (fun c => (x,b)::c)

private theorem guard_models (a : α → Bool) (x : α) (b : Bool) (f : CNF α) :
    models a (guard x b f) ↔ a x ≠ b → models a f := by
  constructor
  · intro h hn c hc
    obtain ⟨l,hl,he⟩ := h _ (List.mem_map.mpr ⟨c,hc,rfl⟩)
    rcases List.mem_cons.mp hl with rfl | hm
    · exact False.elim (hn he)
    · exact ⟨l,hm,he⟩
  · intro h c hc
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    by_cases he : a x = b
    · exact ⟨_,List.mem_cons_self ..,he⟩
    · obtain ⟨l,hl,hh⟩ := h he d hd
      exact ⟨l,List.mem_cons_of_mem _ hl,hh⟩

/-- One forbidden output for each input pattern, as a disjunction of literals. -/
def gate (out : α) (inputs : List α) (f : List Bool → Bool) : CNF α :=
  match inputs with
  | [] => [[(out,f [])]]
  | x::xs => guard x true (gate out xs (fun bs => f (false::bs))) ++
             guard x false (gate out xs (fun bs => f (true::bs)))

theorem gate_iff (a : α → Bool) (o : α) (xs : List α) (f : List Bool → Bool) :
    models a (gate o xs f) ↔ a o = f (xs.map a) := by
  induction xs generalizing f with
  | nil => simp [gate,models]
  | cons x xs ih =>
    simp only [gate,append_models,guard_models,ih,List.map_cons]
    cases a x <;> simp

theorem gate_clauses (o : α) (xs : List α) (f : List Bool → Bool) :
    (gate o xs f).length = 2^xs.length := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => simp [gate,guard,ih,Nat.pow_succ]; omega

theorem gate_width (o : α) (xs : List α) (f : List Bool → Bool)
    {c : Clause α} (hc : c ∈ gate o xs f) : c.length = xs.length+1 := by
  induction xs generalizing f c with
  | nil => simpa [gate] using congrArg List.length (List.mem_singleton.mp hc)
  | cons x xs ih =>
    rcases List.mem_append.mp hc with h | h <;>
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp h <;>
      simp only [List.length_cons, ih _ hd]

/-- The transition lookup is finite. Bit order in each input is least
significant first. Missing table entries default to false. -/
def index : List Bool → Nat
  | [] => 0
  | b::bs => b.toNat + 2*index bs

structure Machine (w : Nat) where
  taps : Fin w → List (Fin w)
  table : Fin w → List Bool
  accept : Fin w

def next {w} (m : Machine w) (branch : Bool) (row : Fin w → Bool) (i : Fin w) :=
  (m.table i).getD (index (branch :: (m.taps i).map row)) false

def run {w} (m : Machine w) (start : Fin w → Bool) (choices : Nat → Bool) :
    Nat → Fin w → Bool
  | 0 => start
  | t+1 => next m (choices t) (run m start choices t)

inductive Var (w : Nat)
  | cell (time : Nat) (site : Fin w)
  | branch (time : Nat)
deriving DecidableEq

def layer {w} (m : Machine w) (t : Nat) : CNF (Var w) :=
  (List.finRange w).flatMap fun i =>
    gate (.cell (t+1) i) (.branch t :: (m.taps i).map (.cell t))
      (fun bs => (m.table i).getD (index bs) false)

private theorem layer_iff {w} (m : Machine w) (t : Nat) (a : Var w → Bool) :
    models a (layer m t) ↔
      ∀ i, a (.cell (t+1) i) = next m (a (.branch t)) (fun j => a (.cell t j)) i := by
  simp [layer,blocks_models,gate_iff,next,List.map_map,Function.comp_def]

def formula {w} (m : Machine w) (s : Fin w → Bool) (t : Nat) : CNF (Var w) :=
  ((List.finRange w).map fun i => [(Var.cell 0 i,s i)]) ++
    (List.range t).flatMap (layer m) ++ [[(.cell t m.accept,true)]]

theorem tableau_iff {w} (m : Machine w) (s : Fin w → Bool) (t : Nat) :
    (∃ a, models a (formula m s t)) ↔
    ∃ choices, run m s choices t m.accept = true := by
  have spec (a : Var w → Bool) : models a (formula m s t) ↔
      ((∀ i, a (.cell 0 i) = s i) ∧
       ∀ k, k<t → ∀ i, a (.cell (k+1) i) =
         next m (a (.branch k)) (fun j => a (.cell k j)) i) ∧ a (.cell t m.accept) = true := by
    simp only [formula,append_models,blocks_models,layer_iff,List.mem_range]
    have st : models a ((List.finRange w).map (fun i => [(Var.cell 0 i,s i)])) ↔
        ∀ i, a (.cell 0 i) = s i := by
      constructor
      · intro h i
        simpa using h _ (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)
      · intro h c hc
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
        exact ⟨(Var.cell 0 i,s i),by simp,h i⟩
    rw [st]
    simp [models,and_assoc]
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨⟨init,steps⟩,accepts⟩ := (spec a).mp ha
    let choices := fun k => a (.branch k)
    have correct (k : Nat) (hk : k ≤ t) : run m s choices k = fun i => a (.cell k i) := by
      induction k with
      | zero => exact funext (fun i => (init i).symm)
      | succ k ih =>
        funext i
        simp only [run, ih (by omega)]
        exact (steps k (by omega) i).symm
    exact ⟨choices, by rw [correct t (by omega)]; exact accepts⟩
  · rintro ⟨choices,ha⟩
    let a : Var w → Bool
      | .cell k i => run m s choices k i
      | .branch k => choices k
    exact ⟨a,(spec a).mpr ⟨⟨fun _ => rfl,fun _ _ _ => rfl⟩,ha⟩⟩

private theorem flat_length_le (xs : List α) (f : α → List β) (bound : Nat)
    (h : ∀ x ∈ xs, (f x).length ≤ bound) : (xs.flatMap f).length ≤ xs.length * bound := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have := ih (fun y hy => h y (by simp [hy]))
    have := h x (by simp)
    omega

theorem polynomial_tableau_size {w} (m : Machine w) (s : Fin w → Bool) (t k : Nat)
    (hk : ∀ i, (m.taps i).length ≤ k) :
    (formula m s t).length ≤ w + t*(w*2^(k+1)) + 1 := by
  have bound (j : Nat) : (layer m j).length ≤ w*2^(k+1) := by
    unfold layer
    conv => rhs; lhs; rw [← List.length_finRange (n := w)]
    apply flat_length_le
    intro i hi
    rw [gate_clauses]
    simp only [List.length_cons, List.length_map]
    exact Nat.pow_le_pow_right (by decide) (by have := hk i; omega)
  have h := flat_length_le (List.range t) (layer m) _ (fun j _ => bound j)
  simpa only [formula,List.length_append,List.length_map,List.length_finRange,List.length_singleton,List.length_range,← Nat.add_assoc] using Nat.add_le_add_right (Nat.add_le_add_left h w) 1

end OmegaCodex.Computation.LocalTableau
