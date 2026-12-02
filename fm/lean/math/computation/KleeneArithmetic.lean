import computation.KleeneDeciders

namespace OmegaCodex.Computation.KleeneArithmetic

open KleeneDeciders

private def next (p : Nat × Nat) : Nat × Nat :=
  let (a,b) := p
  if a<b then (if a+1<b then (a+1,b) else (b,0))
  else if b<a then (a,b+1) else (0,a+1)

private theorem next_pair (a b : Nat) : pair (next (a,b)).1 (next (a,b)).2 = pair a b+1 := by
  simp only [next]
  by_cases x : a<b
  · rw [if_pos x]; by_cases y : a+1<b
    · rw [if_pos y]; simp [pair,y,x,Nat.add_assoc]
    · rw [if_neg y]; simp [pair,x]; omega
  · rw [if_neg x]; by_cases y : b<a
    · rw [if_pos y]; simp [pair,x,show ¬a<b+1 by omega,Nat.add_assoc]
    · rw [if_neg y]
      have eq : a=b := by omega
      subst b; simp [pair,Nat.add_mul,Nat.mul_add,Nat.add_assoc]

def unpair : Nat → Nat × Nat | 0 => (0,0) | n+1 => next (unpair n)

theorem pair_unpair (n : Nat) : pair (unpair n).1 (unpair n).2=n := by
  induction n with
  | zero => rfl
  | succ n ih => exact (next_pair (unpair n).1 (unpair n).2).trans (congrArg Nat.succ ih)

theorem unpair_pair (a b : Nat) : unpair (pair a b)=(a,b) := by
  obtain ⟨h,g⟩ := pair_injective (pair_unpair (pair a b)); exact Prod.ext h g

def Correct (c : Code) (f : Nat → Nat) := ∀ x v, Eval c x v ↔ v=f x
def Recursive (f : Nat → Nat) := ∃ c, Correct c f

theorem replace {f g : Nat → Nat} (h : Recursive f) (eq : ∀ x, f x=g x) : Recursive g :=
  (funext eq) ▸ h

theorem zeroR : Recursive (fun _ => 0) := by
  refine ⟨.zero,fun x v => ⟨?_,?_⟩⟩
  · intro h; cases h; rfl
  · rintro rfl; exact .zero _
theorem succR : Recursive Nat.succ := by
  refine ⟨.succ,fun x v => ⟨?_,?_⟩⟩
  · intro h; cases h; rfl
  · rintro rfl; exact .succ _

theorem compose {f g} (hf : Recursive f) (hg : Recursive g) : Recursive (fun x => f (g x)) := by
  obtain ⟨a,ha⟩ := hf; obtain ⟨b,hb⟩ := hg
  refine ⟨.comp a b,fun x v => ⟨?_,?_⟩⟩
  · intro h; cases h with
    | comp h1 h2 => exact (ha _ _).mp (((hb _ _).mp h1) ▸ h2)
  · rintro rfl; exact .comp ((hb _ _).mpr rfl) ((ha _ _).mpr rfl)

theorem pairR {f g} (hf : Recursive f) (hg : Recursive g) : Recursive (fun x => pair (f x) (g x)) := by
  obtain ⟨a,ha⟩ := hf; obtain ⟨b,hb⟩ := hg
  refine ⟨.pair a b,fun x v => ⟨?_,?_⟩⟩
  · intro h; cases h with
    | pair h1 h2 => rw [(ha _ _).mp h1,(hb _ _).mp h2]
  · rintro rfl; exact .pair ((ha _ _).mpr rfl) ((hb _ _).mpr rfl)

theorem leftR : Recursive (fun x => (unpair x).1) := by
  refine ⟨.left,fun x v => ⟨?_,?_⟩⟩
  · intro h; cases h; simp [unpair_pair]
  · rintro rfl; have t := Eval.left (unpair x).1 (unpair x).2; rwa [pair_unpair] at t
theorem rightR : Recursive (fun x => (unpair x).2) := by
  refine ⟨.right,fun x v => ⟨?_,?_⟩⟩
  · intro h; cases h; simp [unpair_pair]
  · rintro rfl; have t := Eval.right (unpair x).1 (unpair x).2; rwa [pair_unpair] at t

theorem idR : Recursive id := replace (pairR leftR rightR) pair_unpair

theorem constR (k : Nat) : Recursive (fun _ => k) := by
  induction k with
  | zero => exact zeroR
  | succ k ih => exact compose (f:=Nat.succ) (g:=fun _ => k) succR ih

def recur (f g : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => f a
  | n+1 => g (pair a (pair n (recur f g a n)))

private theorem precGraph {a b f g} (ha : Correct a f) (hb : Correct b g) (x n v : Nat) :
    Eval (.prec a b) (pair x n) v ↔ v=recur f g x n := by
  induction n generalizing v with
  | zero =>
    constructor
    · intro h; generalize eq : pair x 0=y at h
      cases h with
      | base h => have e := (pair_injective eq).1; rw [e]; exact (ha _ _).mp h
      | stepRec _ _ => have e := (pair_injective eq).2; omega
    · rintro rfl; exact .base ((ha _ _).mpr rfl)
  | succ n ih =>
    constructor
    · intro h; generalize eq : pair x (n+1)=y at h
      cases h with
      | base _ => have e := (pair_injective eq).2; omega
      | stepRec prev step =>
        obtain ⟨e,d⟩ := pair_injective eq; cases e
        have c := Nat.succ.inj d; cases c
        rw [recur,←(ih _).mp prev]; exact (hb _ _).mp step
    · rintro rfl; exact .stepRec ((ih _).mpr rfl) ((hb _ _).mpr rfl)

theorem precR {f g} (hf : Recursive f) (hg : Recursive g) :
    Recursive (fun x => recur f g (unpair x).1 (unpair x).2) := by
  obtain ⟨a,ha⟩ := hf; obtain ⟨b,hb⟩ := hg
  refine ⟨.prec a b,fun x v => ?_⟩
  have h := precGraph ha hb (unpair x).1 (unpair x).2 v
  rwa [pair_unpair] at h

/-- Iteration with an explicit parameter and zero-based counter. -/
theorem loop {f g : Nat → Nat} (hf : Recursive f) (hg : Recursive g)
    {a limit : Nat → Nat} (hparam : Recursive a) (hlimit : Recursive limit) :
    Recursive (fun x => recur f g (a x) (limit x)) :=
  replace (compose (precR hf hg) (pairR hparam hlimit)) (fun x => by simp [unpair_pair])

theorem addR {f g : Nat → Nat} (hf : Recursive f) (hg : Recursive g) : Recursive (fun x => f x+g x) := by
  let tick := fun z => ((unpair (unpair z).2).2)+1
  have h := loop idR (compose succR (compose rightR rightR)) hf hg
  apply replace h
  intro x
  change recur id tick (f x) (g x)=_
  generalize f x=a; generalize g x=k
  induction k with
  | zero => rfl
  | succ k ih => simp [recur,tick,unpair_pair,ih,Nat.add_assoc]

theorem mulR {f g : Nat → Nat} (hf : Recursive f) (hg : Recursive g) : Recursive (fun x => f x*g x) := by
  let tick := fun z => ((unpair (unpair z).2).2)+(unpair z).1
  have h := loop zeroR (addR (compose rightR rightR) leftR) hf hg
  apply replace h
  intro x; change recur _ tick (f x) (g x)=_
  generalize f x=a; generalize g x=k
  induction k with
  | zero => simp [recur]
  | succ k ih => simp [recur,tick,unpair_pair,ih,Nat.mul_succ]


theorem branch {test a b : Nat → Nat} (ht : Recursive test) (ha : Recursive a) (hb : Recursive b) :
    Recursive (fun x => if test x=0 then a x else b x) := by
  let tick z := (unpair (unpair z).1).2
  apply replace (loop leftR (compose rightR leftR) (pairR ha hb) ht)
  intro x; change recur _ tick (pair (a x) (b x)) (test x)=_
  cases h : test x <;> simp [recur,tick,unpair_pair]

private def halfStep (z : Nat) : Nat :=
  let last := (unpair (unpair z).2).2
  let (a,b) := unpair last
  pair (a+b) (if b=0 then 1 else 0)

private theorem halfRec : Recursive (fun n => pair (n/2) (n%2)) := by
  let recLast := compose rightR rightR
  have qa := compose leftR recLast
  have qb := compose rightR recLast
  have tick : Recursive halfStep := pairR (addR qa qb) (branch qb (constR 1) zeroR)
  apply replace (loop (constR (pair 0 0)) tick zeroR idR)
  intro n; change recur _ halfStep 0 n=_
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [recur,halfStep]; simp only [unpair_pair,ih]
    have h : n%2=0 ∨ n%2=1 := by omega
    rcases h with h|h <;> simp [h] <;> congr 1 <;> omega

theorem halfR : Recursive (fun n => n/2) :=
  replace (compose leftR halfRec) (fun _ => by simp [unpair_pair])

theorem parityR : Recursive (fun n => n%2) :=
  replace (compose rightR halfRec) (fun _ => by simp [unpair_pair])

end OmegaCodex.Computation.KleeneArithmetic
