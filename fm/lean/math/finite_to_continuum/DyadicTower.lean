import finite_to_continuum.DyadicCharacterStabilization
import Init.Grind

namespace FiniteToContinuum.DyadicTower

open Lean.Grind

structure Quad (R : Type) (_ : R) where
  a : R
  b : R
deriving DecidableEq

section
variable {R : Type} [CommRing R] (u : R)
attribute [local instance] Semiring.natCast Ring.intCast
local instance : Add (Quad R u) := ⟨fun x y => ⟨x.a+y.a,x.b+y.b⟩⟩
local instance : Neg (Quad R u) := ⟨fun x => ⟨-x.a,-x.b⟩⟩
local instance : Sub (Quad R u) := ⟨fun x y => x + -y⟩
local instance : Mul (Quad R u) := ⟨fun x y => ⟨x.a*y.a+u*(x.b*y.b),x.a*y.b+x.b*y.a⟩⟩
local instance (n : Nat) : OfNat (Quad R u) n := ⟨⟨OfNat.ofNat n,0⟩⟩

private def qpow (x : Quad R u) : Nat → Quad R u
  | 0 => 1
  | n+1 => qpow x n * x

omit [CommRing R] in
private theorem same (x y : Quad R u) (a : x.a=y.a) (b : x.b=y.b) : x=y := by
  cases x; cases y; simp_all

private theorem add_a (x y : Quad R u) : (x+y).a=x.a+y.a := rfl
private theorem add_b (x y : Quad R u) : (x+y).b=x.b+y.b := rfl
private theorem mul_a (x y : Quad R u) : (x*y).a=x.a*y.a+u*(x.b*y.b) := rfl
private theorem mul_b (x y : Quad R u) : (x*y).b=x.a*y.b+x.b*y.a := rfl
private theorem neg_a (x : Quad R u) : (-x).a= -x.a := rfl
private theorem neg_b (x : Quad R u) : (-x).b= -x.b := rfl

local instance : Std.Associative ((·+·) : R → R → R) := ⟨Semiring.add_assoc⟩
local instance : Std.Commutative ((·+·) : R → R → R) := ⟨Semiring.add_comm⟩
local instance : Std.Associative ((·*·) : R → R → R) := ⟨Semiring.mul_assoc⟩
local instance : Std.Commutative ((·*·) : R → R → R) := ⟨CommRing.mul_comm⟩

private theorem scalar_a (n : Nat) : (OfNat.ofNat n : Quad R u).a = OfNat.ofNat n := rfl
private theorem scalar_b (n : Nat) : (OfNat.ofNat n : Quad R u).b = 0 := rfl

macro "pair_law" : tactic => `(tactic|
  (intros; apply same <;>
    simp only [add_a,add_b,mul_a,mul_b,neg_a,neg_b,scalar_a _ 0,scalar_a _ 1,scalar_b _ 0,scalar_b _ 1,
      Semiring.left_distrib,Semiring.right_distrib,Semiring.zero_mul,Semiring.mul_zero,
      Semiring.one_mul,Semiring.mul_one,Semiring.add_zero,AddCommMonoid.zero_add,Ring.neg_add_cancel] <;> ac_rfl))

instance quadRing : CommRing (Quad R u) where
  natCast := ⟨fun n => ⟨(n:R),0⟩⟩
  intCast := ⟨fun i => ⟨(i:R),0⟩⟩
  nsmul := ⟨fun n x => (⟨(n:R),0⟩ : Quad R u) * x⟩
  zsmul := ⟨fun i x => (⟨(i:R),0⟩ : Quad R u) * x⟩
  npow := ⟨qpow u⟩
  add_assoc := by pair_law
  add_comm := by pair_law
  add_zero := by pair_law
  neg_add_cancel := by pair_law
  mul_assoc := by pair_law
  mul_comm := by pair_law
  mul_one := by pair_law
  one_mul := by pair_law
  left_distrib := by pair_law
  right_distrib := by pair_law
  zero_mul := by pair_law
  mul_zero := by pair_law
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := by
    apply same
    · exact Semiring.ofNat_succ n
    · exact (Semiring.add_zero 0).symm
  ofNat_eq_natCast n := by apply same <;> first | exact Semiring.ofNat_eq_natCast n | rfl
  sub_eq_add_neg _ _ := rfl
  intCast_neg i := by apply same <;> first | exact Ring.intCast_neg i | exact (AddCommGroup.neg_zero (M:=R)).symm
  intCast_ofNat n := by apply same <;> first | exact Ring.intCast_ofNat n | rfl
  zsmul_natCast_eq_nsmul n a := by
    change (⟨((n:Int):R),0⟩ : Quad R u)*a = ⟨(n:R),0⟩*a
    rw [Ring.intCast_natCast]
  neg_zsmul i x := by
    change (⟨((-i:Int):R),0⟩ : Quad R u) * x = -((⟨(i:R),0⟩ : Quad R u)*x)
    apply same <;> simp only [mul_a,mul_b,neg_a,neg_b,Semiring.zero_mul,Semiring.mul_zero,
      Semiring.add_zero,Ring.intCast_neg,Ring.neg_mul]

end

def embed {R : Type} [CommRing R] (u x : R) : Quad R u := ⟨x,0⟩
def root {R : Type} [CommRing R] (u : R) : Quad R u := ⟨0,1⟩
def conj {R : Type} [CommRing R] {u : R} (x : Quad R u) : Quad R u := ⟨x.a,-x.b⟩
def norm {R : Type} [CommRing R] {u : R} (x : Quad R u) := x.a*x.a-u*(x.b*x.b)

section
variable {R : Type} [CommRing R] {u : R}
private theorem shuffle (a b c d : R) : a*b*(c*d) = a*c*(b*d) := by
  rw [Semiring.mul_assoc,←Semiring.mul_assoc b c d,CommRing.mul_comm b c,
    Semiring.mul_assoc c b d,←Semiring.mul_assoc]

theorem embed_inj (x y : R) (h : embed u x = embed u y) : x=y := congrArg Quad.a h
theorem embed_zero : embed u 0 = 0 := rfl
theorem embed_one : embed u 1 = 1 := rfl
theorem embed_add (a b : R) : embed u (a+b) = embed u a + embed u b := by
  apply same <;> simp only [embed,add_a,add_b,Semiring.add_zero]
theorem embed_neg (a : R) : embed u (-a) = -(embed u a) := by
  apply same <;> simp only [embed,neg_a,neg_b,AddCommGroup.neg_zero]
theorem embed_mul (a b : R) : embed u (a*b) = embed u a * embed u b := by
  apply same <;> simp only [embed,mul_a,mul_b,Semiring.zero_mul,Semiring.mul_zero,Semiring.add_zero]
theorem root_sq : root u * root u = embed u u := by
  apply same <;> simp only [root,embed,mul_a,mul_b,Semiring.mul_zero,
    Semiring.mul_one,Semiring.add_zero,AddCommMonoid.zero_add]
private theorem conj_mul (x y : Quad R u) : conj (x*y) = conj x * conj y := by
  apply same <;> simp only [conj,mul_a,mul_b,Ring.mul_neg,Ring.neg_mul,AddCommGroup.neg_neg,AddCommGroup.neg_add]
private theorem norm_prod (x : Quad R u) : x * conj x = embed u (norm x) := by
  apply same
  · simp only [mul_a,conj,embed,norm,Ring.mul_neg,Ring.sub_eq_add_neg]
  · simp only [mul_b,conj,embed,Ring.mul_neg,CommRing.mul_comm x.b x.a,Ring.neg_add_cancel]

theorem norm_mul (x y : Quad R u) : norm (x*y) = norm x * norm y := by
  apply embed_inj (u:=u)
  rw [←norm_prod,conj_mul,shuffle, norm_prod,norm_prod,←embed_mul]

private theorem norm_zero : norm (0 : Quad R u) = 0 := by
  simp only [norm,scalar_a _ 0,scalar_b _ 0,Semiring.mul_zero,AddCommGroup.sub_self]
private theorem norm_root : norm (root u) = -u := by
  simp only [norm,root,Semiring.zero_mul,Semiring.mul_one,Ring.sub_eq_add_neg,AddCommMonoid.zero_add]

def Anis {R : Type} [CommRing R] (u : R) := ∀ a b : R, a*a = u*(b*b) → a=0 ∧ b=0
def Domain (R : Type) [CommRing R] := ∀ x y : R, x*y=0 → x=0 ∨ y=0

private theorem norm_detects (h : Anis u) (z : Quad R u) (hz : norm z=0) : z=0 := by
  obtain ⟨a,b⟩ := h z.a z.b (AddCommGroup.sub_eq_zero_iff.mp hz)
  exact same u z 0 a b

theorem domain_step (dom : Domain R) (h : Anis u) : Domain (Quad R u) := by
  intro x y eq
  have he := congrArg norm eq
  rw [norm_mul,norm_zero] at he
  exact (dom _ _ he).elim (fun a => Or.inl (norm_detects h _ a)) (fun b => Or.inr (norm_detects h _ b))

theorem anis_step (dom : Domain R) (h : Anis u) (i : R) (hi : i*i = -1) (ine : i≠0) :
    Anis (root u) := by
  intro x y eq
  have he := congrArg norm eq
  simp only [norm_mul,norm_root] at he
  have sign : u*((i*norm y)*(i*norm y)) = (-u)*(norm y*norm y) := by
    rw [shuffle,hi,Ring.neg_mul,Semiring.one_mul,Ring.mul_neg,Ring.neg_mul]
  obtain ⟨hx,hy⟩ := h (norm x) (i*norm y) (he.trans sign.symm)
  exact ⟨norm_detects h _ hx,norm_detects h _ ((dom _ _ hy).resolve_left ine)⟩
end

/-- A stage carries a nonsquare root parameter, measured by its anisotropic
binary norm, and a square root of -1 for the next extension. -/
structure Stage where
  R : Type
  [ring : CommRing R]
  d : Domain R
  z : R
  an : Anis z
  i : R
  isq : i*i = -1
  ine : i ≠ 0
  one_ne : (1:R) ≠ 0
attribute [instance] Stage.ring

def first : Stage where
  R := Fin 5
  d := by unfold Domain; decide
  z := 2
  an := by unfold Anis; decide
  i := 2
  isq := by decide
  ine := by decide
  one_ne := by decide

def next (s : Stage) : Stage where
  R := Quad s.R s.z
  d := domain_step s.d s.an
  z := root s.z
  an := anis_step s.d s.an s.i s.isq s.ine
  i := embed s.z s.i
  isq := by rw [←embed_mul,s.isq,embed_neg,embed_one]
  ine := fun h => s.ine (embed_inj _ _ h)
  one_ne := fun h => s.one_ne (embed_inj _ _ h)

def stage : Nat → Stage | 0 => first | n+1 => next (stage n)


abbrev A (n : Nat) := (stage n).R
def up (n : Nat) (x : A n) : A (n+1) := embed (stage n).z x
theorem up_inj (n) (x y : A n) (e : up n x=up n y) : x=y := embed_inj x y e
theorem up_zero (n) : up n 0 = 0 := rfl
theorem up_one (n) : up n 1 = 1 := rfl
theorem up_add (n) (x y : A n) : up n (x+y) = up n x + up n y := embed_add x y
theorem up_mul (n) (x y : A n) : up n (x*y) = up n x * up n y := embed_mul x y
theorem up_neg (n) (x : A n) : up n (-x) = -(up n x) := embed_neg x

structure Tail where
  get : ∀ n, A n
  stable : ∃ m, ∀ n, m≤n → get (n+1) = up n (get n)

def EqTail (x y : Tail) := ∃ m, ∀ n, m≤n → x.get n=y.get n
instance tails : Setoid Tail where
  r := EqTail
  iseqv := ⟨fun _ => ⟨0,fun _ _ => rfl⟩,fun ⟨m,h⟩ => ⟨m,fun n hn => (h n hn).symm⟩,
    fun ⟨m,h⟩ ⟨k,g⟩ => ⟨m+k,fun n hn => (h n (by omega)).trans (g n (by omega))⟩⟩

abbrev Limit := Quotient tails
abbrev mk (x : Tail) : Limit := Quotient.mk tails x
def bin (op : ∀ n, A n → A n → A n)
    (law : ∀ n x y, up n (op n x y) = op (n+1) (up n x) (up n y)) (x y : Tail) : Tail where
  get n := op n (x.get n) (y.get n)
  stable := by
    obtain ⟨m,h⟩ := x.stable; obtain ⟨k,g⟩ := y.stable
    exact ⟨m+k,fun n hn => by rw [law,h n (by omega),g n (by omega)]⟩

def lifted (op : ∀ n, A n → A n → A n) (law : ∀ n x y, up n (op n x y) = op (n+1) (up n x) (up n y)) : Limit → Limit → Limit :=
  Quotient.lift₂ (fun x y => mk (bin op law x y)) (fun _ _ _ _ ⟨m,h⟩ ⟨k,g⟩ =>
    Quotient.sound ⟨m+k,fun n hn => by change op n _ _=op n _ _; rw [h n (by omega),g n (by omega)]⟩)

def negT (x : Tail) : Tail where
  get n := -(x.get n)
  stable := by obtain ⟨m,h⟩ := x.stable; exact ⟨m,fun n hn => by rw [up_neg,h n hn]⟩
def negL : Limit → Limit := Quotient.lift (fun x => mk (negT x)) (fun _ _ ⟨m,h⟩ =>
  Quotient.sound ⟨m,fun n hn => congrArg Neg.neg (h n hn)⟩)
def oneT : Tail := ⟨fun _ => 1,⟨0,fun _ _ => rfl⟩⟩
def zeroT : Tail := ⟨fun _ => 0,⟨0,fun _ _ => rfl⟩⟩
def addL := lifted (fun _ => (·+·)) up_add
def mulL := lifted (fun _ => (·*·)) up_mul

private theorem eq_all (x y : Tail) (e : ∀ n, x.get n=y.get n) :
    (mk x : Limit)=mk y := Quotient.sound ⟨0,fun n _ => e n⟩

open CharacterOrthogonality DyadicCharacterStabilization
def scalars : Scalars Limit where
  zero := mk zeroT
  one := mk oneT
  add := addL
  mul := mulL
  neg := negL
  add_assoc := fun a b c => Quotient.inductionOn₃ a b c (fun _ _ _ => eq_all _ _ fun _ => Semiring.add_assoc _ _ _)
  add_comm := fun a b => Quotient.inductionOn₂ a b (fun _ _ => eq_all _ _ fun _ => Semiring.add_comm _ _)
  add_zero := fun z => Quotient.inductionOn z (fun _ => eq_all _ _ fun _ => Semiring.add_zero _)
  add_neg := fun z => Quotient.inductionOn z (fun _ => eq_all _ _ fun _ => AddCommGroup.add_neg_cancel _)
  mul_assoc := fun a b c => Quotient.inductionOn₃ a b c (fun _ _ _ => eq_all _ _ fun _ => Semiring.mul_assoc _ _ _)
  mul_comm := fun a b => Quotient.inductionOn₂ a b (fun _ _ => eq_all _ _ fun _ => CommRing.mul_comm _ _)
  mul_one := fun z => Quotient.inductionOn z (fun _ => eq_all _ _ fun _ => Semiring.mul_one _)
  mul_add := fun a b c => Quotient.inductionOn₃ a b c (fun _ _ _ => eq_all _ _ fun _ => Semiring.left_distrib _ _ _)

private theorem persist (x y : Tail) {n : Nat} (hx : ∀ k, n≤k → x.get (k+1)=up k (x.get k))
    (hy : ∀ k, n≤k → y.get (k+1)=up k (y.get k)) (e : x.get n=y.get n) :
    EqTail x y := by
  refine ⟨n,?_⟩
  intro k h
  induction h with
  | refl => exact e
  | step h ih => rw [hx _ h,hy _ h,ih]

theorem no_zero_divisors : NoZeroDivisors scalars := by
  intro x y
  induction x using Quotient.ind with
  | _ x =>
    induction y using Quotient.ind with
    | _ y =>
      intro e
      obtain ⟨r,he⟩ := Quotient.exact e
      obtain ⟨s,hs⟩ := x.stable
      obtain ⟨t,ht⟩ := y.stable
      let n := r+s+t
      have prod : x.get n*y.get n=0 := he n (by dsimp [n]; omega)
      rcases (stage n).d _ _ prod with h | h
      · exact Or.inl (Quotient.sound (persist x zeroT (fun k hk => hs k (by dsimp [n] at hk; omega)) (fun _ _ => rfl) h))
      · exact Or.inr (Quotient.sound (persist y zeroT (fun k hk => ht k (by dsimp [n] at hk; omega)) (fun _ _ => rfl) h))

def entry (n : Nat) (x : A n) : (k : Nat) → A k
  | 0 => if e : n=0 then e ▸ x else 0
  | k+1 => if e : n=k+1 then e ▸ x else up k (entry n x k)

theorem entry_at (x : A n) : entry n x n=x := by cases n <;> rw [entry,dif_pos rfl]
theorem entry_after (x : A n) (h : n≤k) : entry n x (k+1)=up k (entry n x k) := by
  rw [entry,dif_neg (by omega)]

def tailOf (n : Nat) (x : A n) : Tail := ⟨entry n x,⟨n,fun _ => entry_after x⟩⟩
def inc (n : Nat) (x : A n) : Limit := mk (tailOf n x)

theorem inc_inj (n : Nat) (x y : A n) (h : inc n x=inc n y) : x=y := by
  obtain ⟨m,hm⟩ := Quotient.exact h
  have inj (k : Nat) (hk : n≤k) (e : entry n x k=entry n y k) : x=y := by
    induction hk with
    | refl => simpa only [entry_at] using e
    | step h ih =>
      rw [entry_after x h,entry_after y h] at e
      exact ih (up_inj _ _ _ e)
  exact inj (m+n) (by omega) (hm _ (by omega))

theorem inc_mul (n) (x y : A n) : inc n (x*y) = scalars.mul (inc n x) (inc n y) := by
  apply Quotient.sound; apply persist (n:=n)
  · exact fun _ h => entry_after _ h
  · intro k h; change entry n x (k+1) * entry n y (k+1) = up k (entry n x k * entry n y k)
    rw [entry_after x h,entry_after y h,up_mul]
  · change entry n (x*y) n = entry n x n * entry n y n
    rw [entry_at,entry_at,entry_at]

theorem inc_one (n) : inc n 1 = scalars.one := by
  apply Quotient.sound; apply persist (n:=n)
  · exact fun _ h => entry_after _ h
  · exact fun _ _ => rfl
  · exact entry_at _

theorem inc_up (n) (x : A n) : inc (n+1) (up n x)=inc n x := by
  apply Quotient.sound; apply persist (n:=n+1)
  · exact fun _ h => entry_after _ h
  · exact fun _ h => entry_after _ (by omega)
  · change entry (n+1) (up n x) (n+1) = entry n x (n+1)
    rw [entry_at,entry_after _ (Nat.le_refl _),entry_at]


def zeta : Nat → Limit
  | 0 => scalars.one
  | 1 => inc 0 (4 : Fin 5)
  | n+2 => inc n (stage n).z

theorem compatible (n : Nat) : scalars.mul (zeta (n+1)) (zeta (n+1)) = zeta n := by
  cases n with
  | zero =>
    change scalars.mul (inc 0 4) (inc 0 4) = scalars.one
    rw [← inc_mul]
    exact inc_one 0
  | succ n =>
    cases n with
    | zero =>
      change scalars.mul (inc 0 2) (inc 0 2) = inc 0 4
      rw [←inc_mul]; rfl
    | succ n =>
      change scalars.mul (inc (n+1) (root (stage n).z)) (inc (n+1) (root (stage n).z)) =
        inc n (stage n).z
      calc
        _ = inc (n+1) ((stage (n+1)).z * (stage (n+1)).z) := (inc_mul (n+1) _ _).symm
        _ = inc (n+1) (up n (stage n).z) := congrArg (inc (n+1)) (root_sq (u:=(stage n).z))
        _ = _ := inc_up n _

private theorem twice (z : Limit) : pow scalars z 2 = scalars.mul z z := by
  simp only [pow,DyadicCharacterStabilization.one_mul]
private theorem double_order {m : Nat} {z w : Limit} (hm : 0<m)
    (h : PrimitiveRoot scalars (2*m) z) (sq : scalars.mul w w = z) :
    PrimitiveRoot scalars (2*(2*m)) w := by
  have power (a : Nat) : pow scalars w (2*a) = pow scalars z a := by rw [pow_mul,twice,sq]
  refine ⟨by omega,(power _).trans h.period,?_⟩
  intro j hj bound eq
  have hroot : pow scalars z j = scalars.one := by
    rw [←power,Nat.mul_comm,pow_mul,eq,one_pow]
  by_cases small : j<2*m
  · exact h.primitive j hj small hroot
  · have remainder := (pow_mod scalars h j).symm.trans hroot
    have md : j%(2*m)=j-2*m := by
      rw [Nat.mod_eq_sub_mod (by omega : 2*m≤j),Nat.mod_eq_of_lt (by omega)]
    rw [md] at remainder
    have mid : j=2*m := by
      by_cases he : j=2*m
      · exact he
      · exact False.elim (h.primitive _ (by omega) (by omega) remainder)
    rw [mid,power] at eq
    exact h.primitive m hm (by omega) eq

private theorem one_root : PrimitiveRoot scalars 1 (zeta 0) := by
  exact ⟨by decide,one_pow scalars 1,by intro j hj hk; omega⟩

private theorem minus_root : PrimitiveRoot scalars 2 (zeta 1) := by
  refine ⟨by decide,(twice _).trans (compatible 0),?_⟩
  intro j hj hlt he
  obtain rfl : j=1 := by omega
  rw [pow,pow,DyadicCharacterStabilization.one_mul] at he
  have bad : inc 0 4 = inc 0 1 := he.trans (inc_one 0).symm
  exact (by decide : (4 : Fin 5) ≠ 1) (inc_inj 0 _ _ bad)

theorem primitive (n : Nat) : PrimitiveRoot scalars (2^n) (zeta n) := by
  cases n with
  | zero => exact one_root
  | succ n =>
    induction n with
    | zero => exact minus_root
    | succ n ih =>
      have h : PrimitiveRoot scalars (2*(2^n)) (zeta (n+1)) := by
        simpa only [Nat.pow_succ,Nat.mul_comm] using ih
      have h2 := double_order (Nat.two_pow_pos n) h (compatible (n+1))
      simpa only [Nat.pow_succ,Nat.mul_comm] using h2

theorem exact_tower : NoZeroDivisors scalars ∧ DyadicRoots scalars zeta ∧
    ∀ n, scalars.mul (zeta (n+1)) (zeta (n+1))=zeta n :=
  ⟨no_zero_divisors,⟨primitive⟩,compatible⟩

end FiniteToContinuum.DyadicTower
