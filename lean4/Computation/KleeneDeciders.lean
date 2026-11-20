import Computation.DiagonalHalting

namespace OmegaCodex.Computation.KleeneDeciders

open DiagonalHalting

/-- The square-shell pairing used by Nat.Partrec.Code. -/
def pair (a b : Nat) := if a<b then b*b+a else a*a+a+b

private theorem shell (a b : Nat) :
    max a b*max a b ≤ pair a b ∧ pair a b < (max a b+1)*(max a b+1) := by
  by_cases h : a<b
  · simp only [Nat.max_eq_right (Nat.le_of_lt h),pair,if_pos h,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    constructor <;> omega
  · simp only [Nat.max_eq_left (by omega : b≤a),pair,if_neg h,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    constructor <;> omega

theorem pair_injective {a b c d : Nat} (h : pair a b=pair c d) : a=c ∧ b=d := by
  have ab := shell a b
  have cd := shell c d
  have eq : max a b=max c d := by
    by_cases l : max a b < max c d
    · have bound : (max a b+1)*(max a b+1)≤max c d*max c d := Nat.mul_le_mul l l; omega
    · by_cases r : max c d < max a b
      · have bound : (max c d+1)*(max c d+1)≤max a b*max a b := Nat.mul_le_mul r r; omega
      · omega
  by_cases x : a<b <;> by_cases y : c<d
  · simp only [Nat.max_eq_right (Nat.le_of_lt x),Nat.max_eq_right (Nat.le_of_lt y)] at eq
    subst d; simp only [pair,if_pos x,if_pos y] at h; constructor <;> omega
  · simp only [Nat.max_eq_right (Nat.le_of_lt x),Nat.max_eq_left (by omega : d≤c)] at eq
    subst c; simp only [pair,if_pos x,if_neg y] at h; constructor <;> omega
  · simp only [Nat.max_eq_left (by omega : b≤a),Nat.max_eq_right (Nat.le_of_lt y)] at eq
    subst d; simp only [pair,if_neg x,if_pos y] at h; constructor <;> omega
  · simp only [Nat.max_eq_left (by omega : b≤a),Nat.max_eq_left (by omega : d≤c)] at eq
    subst c; simp only [pair,if_neg x,if_neg y] at h; constructor <;> omega

inductive Code
  | zero | succ | left | right
  | pair (a b : Code) | comp (outer inner : Code) | prec (base step : Code) | search (body : Code)
deriving DecidableEq

def encode : Code → Nat
  | .zero => 0 | .succ => 1 | .left => 2 | .right => 3
  | .pair a b => 4*pair (encode a) (encode b)+4
  | .comp a b => 4*pair (encode a) (encode b)+6
  | .prec a b => 4*pair (encode a) (encode b)+5
  | .search a => 4*encode a+7

/-- Graph of partial evaluation. Search enumerates from the supplied lower
bound and must terminate positively at every candidate skipped. -/
inductive Eval : Code → Nat → Nat → Prop
  | zero (x) : Eval .zero x 0
  | succ (x) : Eval .succ x (x+1)
  | left (a b) : Eval .left (pair a b) a
  | right (a b) : Eval .right (pair a b) b
  | pair {a b x y z} : Eval a x y → Eval b x z → Eval (.pair a b) x (pair y z)
  | comp {a b x y z} : Eval b x y → Eval a y z → Eval (.comp a b) x z
  | base {a b x y} : Eval a x y → Eval (.prec a b) (pair x 0) y
  | stepRec {a b x n old y} : Eval (.prec a b) (pair x n) old →
      Eval b (pair x (pair n old)) y → Eval (.prec a b) (pair x (n+1)) y
  | found {a x n} : Eval a (pair x n) 0 → Eval (.search a) (pair x n) n
  | skip {a x n y k} : Eval a (pair x n) (y+1) → Eval (.search a) (pair x (n+1)) k →
      Eval (.search a) (pair x n) k

def system : ProgramSystem := ⟨Code,Nat,fun p n => ∃ v, Eval p n v,encode⟩

def bit (b : Bool) : Nat := if b then 0 else 1

/-- A decider is a single Kleene partial-recursive program computing the
total Boolean result at every input in the given encoding. -/
def Computes {α : Type} (name : α → Nat) (d : α → Bool) :=
  ∃ p, ∀ x n, Eval p (name x) n ↔ n=bit (d x)

private theorem right_iff {x y k} : Eval .right (pair x y) k ↔ k=y := by
  constructor
  · intro h
    generalize he : pair x y=v at h
    cases h with
    | right a b => exact (pair_injective he).2.symm
  · rintro rfl; exact .right _ _

private theorem searchRight_aux {p input k} (h : Eval p input k) :
    p=.search .right → ∀ x n, input=pair x n → n=0 ∧ k=0 := by
  induction h with
  | found t _ =>
    intro e x n eq; cases e
    have g := pair_injective eq
    have hn := right_iff.mp t
    constructor <;> omega
  | skip _ _ _ ih =>
    intro e x n eq; cases e
    have g := pair_injective eq
    have z := ih rfl _ _ rfl
    constructor <;> omega
  | _ => intro e; cases e

private theorem gate_yes : Eval (.search .right) 0 0 :=
  Eval.found (x:=0) (n:=0) (Eval.right 0 0)

private theorem gate_no {k} (h : Eval (.search .right) 1 k) : False := by
  have z := searchRight_aux h rfl 0 1 rfl; omega

/-- The standard partial-recursive program system realizes every machine in the
declared computable class as a halting set on quoted inputs. -/
theorem realises : Realises system (Computes encode) := by
  intro d hd
  obtain ⟨p,hp⟩ := hd
  refine ⟨.comp (.search .right) p,?_⟩
  intro x; change (∃ n, Eval (.comp (.search .right) p) (encode x) n) ↔ d x=true
  constructor
  · rintro ⟨n,h⟩
    cases h with
    | comp arg g =>
      have eq := (hp _ _).mp arg
      cases hx : d x with
      | false => simp [hx,bit] at eq; rw [eq] at g; exact False.elim (gate_no g)
      | true => rfl
  · intro hx
    have arg : Eval p (encode x) 0 := (hp x 0).mpr (by simp [hx,bit])
    exact ⟨0,.comp arg gate_yes⟩

private def flip := Code.prec .succ .zero

private theorem flip_zero {v} : Eval flip 0 v ↔ v=1 := by
  constructor
  · intro h; generalize he : (0:Nat)=x at h
    cases h with
    | base h => have g := pair_injective (a:=0) (b:=0) he; cases h; omega
    | stepRec _ _ => have g := pair_injective (a:=0) (b:=0) he; omega
  · rintro rfl; exact Eval.base (b:=.zero) (x:=0) (.succ 0)

private theorem flip_one {v} : Eval flip 1 v ↔ v=0 := by
  constructor
  · intro h; generalize he : (1:Nat)=x at h
    cases h with
    | base h => have g := pair_injective (a:=0) (b:=1) he; omega
    | stepRec _ h => cases h; rfl
  · rintro rfl
    exact Eval.stepRec (x:=0) (n:=0) (old:=1) (flip_zero.mpr rfl) (.zero _)

theorem negation {α : Type} (name : α → Nat) (d : α → Bool) (hd : Computes name d) :
    Computes name (fun x => !(d x)) := by
  obtain ⟨p,hp⟩ := hd
  refine ⟨.comp flip p,?_⟩
  intro x k
  cases hx : d x with
  | false =>
    constructor
    · intro h; cases h with
      | comp arg f => have e := (hp x _).mp arg; simp [hx,bit] at e; rw [e] at f; simpa [hx,bit] using flip_one.mp f
    · intro h
      have e : k=0 := by simpa [hx,bit] using h
      exact Eval.comp ((hp x 1).mpr (by simp [hx,bit])) (flip_one.mpr e)
  | true =>
    constructor
    · intro h; cases h with
      | comp arg f => have e := (hp x _).mp arg; simp [hx,bit] at e; rw [e] at f; simpa [hx,bit] using flip_zero.mp f
    · intro h
      have e : k=1 := by simpa [hx,bit] using h
      exact Eval.comp ((hp x 0).mpr (by simp [hx,bit])) (flip_zero.mpr e)

/-- Precomposition is witnessed by the composition constructor of the same
programming language, with no oracle for the predicate. -/
theorem precompose {α β : Type} (input : α → Nat) (output : β → Nat) (map : α → β)
    (c : Code) (hm : ∀ x n, Eval c (input x) n ↔ n=output (map x))
    (d : β → Bool) (hd : Computes output d) : Computes input (fun x => d (map x)) := by
  obtain ⟨p,hp⟩ := hd
  refine ⟨.comp p c,?_⟩
  intro x n; constructor
  · intro h; cases h with
    | comp h1 h2 => exact (hp _ _).mp (((hm _ _).mp h1) ▸ h2)
  · intro h; exact .comp ((hm x _).mpr rfl) ((hp _ _).mpr h)

def SearchSpec (p : Code) (x lo k : Nat) := lo≤k ∧ Eval p (pair x k) 0 ∧
  ∀ j, lo≤j → j<k → ∃ v, Eval p (pair x j) (v+1)

private theorem search_sound {c y k} (h : Eval c y k) :
    ∀ p x lo, c=.search p → y=pair x lo → SearchSpec p x lo k := by
  induction h with
  | @found a x n body _ =>
    intro p b lo eq e; cases eq; obtain ⟨rfl,rfl⟩ := pair_injective e
    exact ⟨Nat.le_refl _,body,fun j h₁ h₂ => False.elim (by omega)⟩
  | @skip a x n v k body _ _ ih =>
    intro p b lo eq e; cases eq; obtain ⟨rfl,rfl⟩ := pair_injective e
    obtain ⟨bound,last,prior⟩ := ih _ _ _ rfl rfl
    refine ⟨by omega,last,?_⟩
    intro j h₁ h₂
    by_cases same : j=n
    · subst j; exact ⟨v,body⟩
    · exact prior j (by omega) h₂
  | _ => intro _ _ _ h; cases h

theorem search_iff (p : Code) (x lo k : Nat) :
    Eval (.search p) (pair x lo) k ↔ SearchSpec p x lo k := by
  constructor
  · intro h; exact search_sound h _ _ _ rfl rfl
  · intro h
    obtain ⟨bound,last,prior⟩ := h
    generalize he : k-lo=fuel
    induction fuel generalizing lo with
    | zero =>
      have eq : lo=k := by omega
      subst lo; exact .found last
    | succ fuel ih =>
      have lt : lo<k := by omega
      obtain ⟨v,body⟩ := prior lo (Nat.le_refl _) lt
      exact .skip body (ih (lo+1) lt (fun j h₁ h₂ => prior j (by omega) h₂) (by omega))

theorem self_halting_not_computable :
    NoTotalDecider (Computes encode) (SelfHalts system) :=
  self_halting_no_allowed_decider system _ realises (negation encode)

end OmegaCodex.Computation.KleeneDeciders
