import computation.TMClassCorrespondence

/-! A single-tape binary transducer for first projection. It compacts the
output, restores the head, and terminates even on a malformed input. -/
namespace OmegaCodex.Computation.CleanProjection

open TuringRewriting BinaryTMClock TMProjection TMSequencing PolyTimeClasses

/-- A finite, possibly nonterminal segment of a run. -/
inductive Segment {Q : Type} (p : Machine Cell Q) : Cfg Cell Q → Nat → Cfg Cell Q → Prop
  | refl (c) : Segment p c 0 c
  | next {c d z k} : step p c=some d → Segment p d k z → Segment p c (k+1) z

theorem append {Q : Type} {p : Machine Cell Q} {x y z k l}
    (r : Segment p x k y) (s : Segment p y l z) : Segment p x (k+l) z := by
  induction r with
  | refl => simpa using s
  | next h _ ih => rw [Nat.succ_add]; exact .next h (ih s)

theorem finish {Q : Type} {p : Machine Cell Q} {x y k} (r : Segment p x k y)
    (h : step p y=none) : Run p x k y := by
  induction r with
  | refl => exact .stop h
  | next s _ ih => exact .advance s (ih h)

abbrev Control := Fin 30
private def pick (b : Bool) (lo hi : Control) : Control := if b then hi else lo

/-- State 0 installs the origin marker. States 2–9 append a forced
delimiter and return. States 10–24 move one retained bit through the erased
gap. States 25–29 erase the remainder and restore the origin. -/
def project : Program 30 := fun q a =>
  match q.val,a with
  | 0,_ => some (1,.write (some true))
  | 1,_ => some (2,.moveRight)
  | 2,some _ => some (2,.moveRight)
  | 2,none => some (3,.write (some true))
  | 3,_ => some (4,.moveRight)
  | 4,_ => some (5,.write (some false))
  | 5,_ => some (6,.moveRight)
  | 6,_ => some (7,.write (some true))
  | 7,_ => some (8,.moveLeft)
  | 8,some _ => some (8,.moveLeft)
  | 8,none => some (9,.moveRight)
  | 9,_ => some (10,.moveRight)
  | 10,some b => some (pick b 11 12,.write none)
  | 11,_ => some (13,.moveRight)
  | 12,_ => some (14,.moveRight)
  | 13,some false => some (15,.write none)
  | 14,some true => some (16,.write none)
  | 13,some true | 14,some false => some (20,.write none)
  | 15,_ => some (17,.moveLeft)
  | 16,_ => some (18,.moveLeft)
  | 17,none => some (17,.moveLeft)
  | 18,none => some (18,.moveLeft)
  | 17,some _ => some (21,.moveRight)
  | 18,some _ => some (22,.moveRight)
  | 21,_ => some (23,.write (some false))
  | 22,_ => some (23,.write (some true))
  | 23,_ => some (24,.moveRight)
  | 24,none => some (24,.moveRight)
  | 24,some b => some (10,.write (some b))
  | 20,_ => some (25,.moveRight)
  | 25,some _ => some (20,.write none)
  | 25,none => some (26,.moveLeft)
  | 26,none => some (26,.moveLeft)
  | 26,some _ => some (27,.moveLeft)
  | 27,some _ => some (27,.moveLeft)
  | 27,none => some (28,.moveRight)
  | 28,_ => some (29,.write none)
  | _,_ => none

private abbrev bits (w : Word) : List Cell := w.map some
private abbrev blanks (k : Nat) : List Cell := List.replicate k none
private def right (q : Control) (l r : List Cell) : Config 30 := ⟨q,r.headD none,l,r.tail⟩
private def left (q : Control) (l r : List Cell) : Config 30 := ⟨q,l.headD none,l.tail,r⟩

private theorem sweepR (q : Control) (xs : List Cell) (go : ∀ a∈xs, project q a=some (q,.moveRight))
    (l : List Cell) (a : Cell) (r : List Cell) :
    Segment project (right q l (xs++a::r)) xs.length ⟨q,a,xs.reverse++l,r⟩ := by
  induction xs generalizing l with
  | nil => exact .refl _
  | cons b xs ih =>
    have go' := go b (by simp)
    have tail := ih (fun z hz => go z (by simp [hz])) (b::l)
    simpa [List.reverse_cons,List.append_assoc] using
      (Segment.next (c:=right q l ((b::xs)++a::r))
        (by simp [right,step,go']) tail)

private theorem sweepL (q : Control) (xs : List Cell) (go : ∀ a∈xs, project q a=some (q,.moveLeft))
    (l : List Cell) (a : Cell) (r : List Cell) :
    Segment project (left q (xs++a::l) r) xs.length ⟨q,a,l,xs.reverse++r⟩ := by
  induction xs generalizing r with
  | nil => exact .refl _
  | cons b xs ih =>
    have go' := go b (by simp)
    have tail := ih (fun z hz => go z (by simp [hz])) (b::r)
    simpa [List.reverse_cons,List.append_assoc] using
      (Segment.next (c:=left q ((b::xs)++a::l) r)
        (by simp [left,step,go']) tail)

private theorem blank_cons (g : Nat) (xs : List Cell) :
    blanks g ++ none::xs=none::(blanks g++xs) := by
  induction g with
  | zero => rfl
  | succ g ih => exact congrArg (none :: ·) ih

private theorem keep (b a next : Bool) (g : Nat) (l r : List Cell) :
    Segment project ⟨10,some b,blanks g++some a::l,some b::some next::r⟩
      (2*g+10) ⟨10,some next,blanks (g+1)++some b::some a::l,r⟩ := by
  let mark := some a :: l
  let rem := some next :: r
  have walk := sweepL (pick b 17 18) (blanks (g+1)) (by
    intro z hz; have eq := (List.mem_replicate.mp hz).2; subst z; cases b <;> rfl)
    l (some a) (none::rem)
  have start : Segment project ⟨10,some b,blanks g++mark,some b::rem⟩ 4
      (left (pick b 17 18) (blanks (g+1)++mark) (none::rem)) := by
    cases b <;> exact .next rfl (.next rfl (.next rfl (.next rfl (.refl _))))
  have across := sweepR 24 (blanks (g+1)) (by
    intro z hz; have eq := (List.mem_replicate.mp hz).2; subst z; rfl)
    (some b::mark) (some next) r
  have expose : (blanks (g+1)).reverse++none::rem=none::none::(blanks g++rem) := by
    rw [List.reverse_replicate,List.replicate_succ,List.cons_append,blank_cons]
  have put : Segment project ⟨pick b 17 18,some a,l,(blanks (g+1)).reverse++none::rem⟩
      3 (right 24 (some b::mark) (blanks (g+1)++rem)) := by
    rw [expose]; cases b <;> exact .next rfl (.next rfl (.next rfl (.refl _)))
  have done : Segment project ⟨24,some next,(blanks (g+1)).reverse++(some b::mark),r⟩
      1 ⟨10,some next,blanks (g+1)++some b::some a::l,r⟩ := by
    simp only [List.reverse_replicate]; exact .next rfl (.refl _)
  have all := append (append (append (append start walk) put) across) done
  simpa only [List.length_replicate,mark,rem,show 4+(g+1)+3+(g+1)+1=2*g+10 by omega] using all

private theorem erase (w : Word) (l : List Cell) :
    Segment project (right 25 l (bits w++[none])) (2*w.length)
      ⟨25,none,blanks w.length++l,[]⟩ := by
  induction w generalizing l with
  | nil => exact .refl _
  | cons b w ih =>
    have s := Segment.next (p:=project) (c:=right 25 l (bits (b::w)++[none]))
      (d:=⟨20,none,l,bits w++[none]⟩) rfl
      (Segment.next (d:=right 25 (none::l) (bits w++[none])) rfl (ih (none::l)))
    simpa only [List.length_cons,Nat.mul_succ,blank_cons,List.replicate_succ,List.cons_append] using s

private theorem rewind (a : Bool) (xs : Word) (g : Nat) :
    ∃ k, k=g+xs.length+3 ∧
      Segment project ⟨25,none,blanks g++some a::(bits xs++[none]),[]⟩ k
        (right 28 [none] (bits ((a::xs).reverse)++blanks (g+1))) := by
  let ls := bits xs++[none]
  have first : Segment project ⟨25,none,blanks g++some a::ls,[]⟩ 1
      (left 26 (blanks g++some a::ls) [none]) := .next rfl (.refl _)
  have blank := sweepL 26 (blanks g) (by
    intro z h; have hz := (List.mem_replicate.mp h).2; subst z; rfl) ls (some a) [none]
  have occupied := sweepL 27 (bits xs) (by
    intro z h; obtain ⟨b,_,rfl⟩ := List.mem_map.mp h; rfl) [] none (some a::((blanks g).reverse++[none]))
  have go : Segment project ⟨26,some a,ls,(blanks g).reverse++[none]⟩ 1
      (left 27 (bits xs++[none]) (some a::((blanks g).reverse++[none]))) := .next rfl (.refl _)
  have last : Segment project ⟨27,none,[],(bits xs).reverse++some a::((blanks g).reverse++[none])⟩ 1
      (right 28 [none] (bits ((a::xs).reverse)++blanks (g+1))) := by
    have eq : bits ((a::xs).reverse)++blanks (g+1)=(bits xs).reverse++some a::((blanks g).reverse++[none]) := by
      simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,List.map_reverse,
        List.reverse_replicate,List.append_assoc,List.cons_append,List.nil_append,List.replicate_succ']
    rw [eq]; exact .next rfl (.refl _)
  refine ⟨_,?_,append (append (append (append first blank) go) occupied) last⟩
  simp only [List.length_map,List.length_replicate]; omega

private theorem mismatch (b : Bool) (pre rest : Word) (g : Nat) :
    ∃ k hi, k≤2*g+4*rest.length+2*pre.length+16 ∧
      Segment project ⟨10,some b,blanks g++(bits (pre++[true])++[none]),some (!b)::(bits rest++[none])⟩
        k (ready 29 pre.reverse 1 hi) := by
  let ls := bits (pre++[true])++[none]
  have beginRun : Segment project ⟨10,some b,blanks g++ls,some (!b)::(bits rest++[none])⟩ 4
      (right 25 (none::none::(blanks g++ls)) (bits rest++[none])) := by
    cases b <;> exact .next rfl (.next rfl (.next rfl (.next rfl (.refl _))))
  have erased := erase rest (none::none::(blanks g++ls))
  let d := rest.length+2+g
  obtain ⟨a,xs,h⟩ : ∃ a xs, pre++[true]=a::xs := by
    cases pre with
    | nil => exact ⟨_,_,rfl⟩
    | cons a xs => exact ⟨_,_,rfl⟩
  have lens : xs.length=pre.length := by have := congrArg List.length h; simp at this; omega
  obtain ⟨k,hk,back⟩ := rewind a xs d
  have join : blanks rest.length++none::none::(blanks g++ls)=blanks d++some a::(bits xs++[none]) := by
    rw [show blanks d=blanks rest.length++(none::none::blanks g) by
      unfold blanks; rw [show d=rest.length+(g+2) by unfold d; omega,←List.replicate_append_replicate]; rfl]
    simp [ls,h,List.append_assoc]
  rw [join] at erased
  have restore : Segment project (right 28 [none] (bits ((a::xs).reverse)++blanks (d+1))) 1
      (ready 29 pre.reverse 1 (d+1)) := by
    rw [←h,List.reverse_append]; exact .next rfl (.refl _)
  exact ⟨_,_,by dsimp [d] at hk; omega,append (append (append beginRun erased) back) restore⟩

private theorem rounds (x pre rest : Word) (b : Bool) (g N : Nat)
    (hg : g+x.length≤N) (hp : pre.length+x.length≤N) (hr : rest.length≤N) :
    ∃ k hi, k≤(x.length+1)*(10*N+40) ∧
      Segment project (right 10 (blanks g++(bits (pre++[true])++[none]))
        (bits (dbl x++b::(!b)::rest)++[none])) k (ready 29 (pre.reverse++x) 1 hi) := by
  induction x generalizing pre g with
  | nil =>
    obtain ⟨k,hi,hk,r⟩ := mismatch b pre rest g
    refine ⟨k,hi,?_,by simpa [dbl,right] using r⟩
    simp only [List.length_nil,Nat.add_zero,Nat.zero_add,Nat.one_mul] at *; omega
  | cons t ts ih =>
    obtain ⟨k,hi,hk,tail⟩ := ih (t::pre) (g+1) (by simp at hg; omega) (by simp_all; omega)
    obtain ⟨a,l,eq⟩ : ∃ a l, dbl ts++b::(!b)::rest=a::l := by
      cases ts <;> exact ⟨_,_,rfl⟩
    obtain ⟨z,zs,hz⟩ : ∃ z zs, pre++[true]=z::zs := by
      cases pre <;> exact ⟨_,_,rfl⟩
    have first := keep t z a g (bits zs++[none]) (bits l++[none])
    rw [eq] at tail
    simp only [List.cons_append,hz,List.map_cons,List.cons_append,List.reverse_cons,List.append_assoc,
      List.cons_append,List.nil_append] at tail
    have combined := append first tail
    refine ⟨2*g+10+k,hi,?_,?_⟩
    · simp only [List.length_cons,Nat.succ_mul] at hg hk ⊢; omega
    · simpa only [dbl,List.cons_append,eq,hz,List.map_cons,right,List.headD_cons,List.tail_cons]
        using combined

/-- Every augmented input has a first mismatching pair, including when an
odd last bit consumes the first bit of the trailer. -/
private theorem split_input (w : Word) :
    ∃ x b rest, w++[true,false,true]=dbl x++b::(!b)::rest := by
  match w with
  | [] => exact ⟨[],true,[true],rfl⟩
  | [false] => exact ⟨[],false,[false,true],rfl⟩
  | [true] => exact ⟨[true],false,[],rfl⟩
  | a::b::ws =>
    by_cases eq : a=b
    · subst b; obtain ⟨xs,k,tail,h⟩ := split_input ws
      exact ⟨a::xs,k,tail,by simp only [dbl,List.cons_append,h]⟩
    · exact ⟨[],a,ws++[true,false,true],by cases a <;> cases b <;> simp_all [dbl]⟩

private theorem prepare (w : Word) :
    Segment project (ready 0 w 1 4) (2*w.length+13)
      (right 10 [some true,none] (bits (w++[true,false,true])++[none])) := by
  let anchor : List Cell := [some true,none]
  have start : Segment project (ready 0 w 1 4) 2 (right 2 anchor (bits w++blanks 4)) :=
    .next rfl (.next rfl (.refl _))
  have scan := sweepR 2 (bits w) (by
    intro z h; obtain ⟨b,_,rfl⟩ := List.mem_map.mp h; rfl) anchor none (blanks 3)
  let back : Word := false::true::(w.reverse++[true])
  have turn : Segment project ⟨2,none,(bits w).reverse++anchor,blanks 3⟩ 6
      (left 8 (bits back++[none]) [some true,none]) := by
    simp only [back,List.map_cons,List.map_append,List.map_nil,←List.map_reverse,List.append_assoc,
      List.cons_append,List.nil_append,anchor]
    exact .next rfl (.next rfl (.next rfl (.next rfl (.next rfl (.next rfl (.refl _))))))
  have retreat := sweepL 8 (bits back) (by
    intro z h; obtain ⟨b,_,rfl⟩ := List.mem_map.mp h; rfl) [] none [some true,none]
  have enter : Segment project ⟨8,none,[],(bits back).reverse++[some true,none]⟩ 2
      (right 10 [some true,none] (bits (w++[true,false,true])++[none])) := by
    simp only [back,←List.map_reverse,List.reverse_cons,List.reverse_append,List.reverse_reverse,
      List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.nil_append]
    exact .next rfl (.next rfl (.refl _))
  have all := append (append (append (append start scan) turn) retreat) enter
  have count : 2+(bits w).length+6+(bits back).length+2=2*w.length+13 := by
    simp [back]; omega
  simpa only [count] using all

def budget (len : Nat) := 320*(len+1)^2

private theorem run_split (w x rest : Word) (b : Bool)
    (eq : w++[true,false,true]=dbl x++b::(!b)::rest) :
    ∃ k hi, k≤budget w.length ∧ Run project (ready 0 w 1 4) k (ready 29 x 1 hi) := by
  have lengths := congrArg List.length eq
  simp only [List.length_append,List.length_cons,List.length_nil,dbl_length] at lengths
  have N : x.length≤w.length+3 := by omega
  obtain ⟨k,hi,hk,main⟩ := rounds x [] rest b 0 (w.length+3) (by omega) (by simpa using N) (by omega)
  have prep := prepare w
  rw [eq] at prep
  have run := finish (append prep main) (h:=by rfl)
  refine ⟨_,hi,?_,by simpa using run⟩
  have v := Nat.mul_le_mul (show x.length+1≤4*(w.length+1) by omega)
    (show 10*(w.length+3)+40≤70*(w.length+1) by omega)
  rw [Nat.mul_mul_mul_comm] at v
  have sq : w.length+1≤(w.length+1)*(w.length+1) := by
    simpa using Nat.mul_le_mul_left (w.length+1) (Nat.le_add_left 1 w.length)
  unfold budget; rw [Nat.pow_two]; omega

private def measured (w : Word) : Word × Nat :=
  ((clock project (budget w.length) (ready 0 w 1 4)).map
    (fun z => (output z.1,z.2))).getD ([],0)

private theorem measured_eq {w x k hi} (hk : k≤budget w.length)
    (r : Run project (ready 0 w 1 4) k (ready 29 x 1 hi)) : measured w=(x,k) := by
  simp [measured,run_clock r _ hk,ready_output]

def cleanFst : CleanProgram where
  states := 30
  machine := project
  entry := 0
  result := measured
  runs w l r := by
    obtain ⟨x,b,rest,h⟩ := split_input w
    obtain ⟨k,hi,hk,run⟩ := run_split w x rest b h
    obtain ⟨lo',hi',pad⟩ := TMClassCorrespondence.padded_io run l r
    exact ⟨29,lo',hi',by rw [measured_eq hk run]; exact pad⟩

theorem output_pair (x y : Word) : model.out cleanFst (tpair x y)=x := by
  obtain ⟨k,hi,hk,r⟩ := run_split (tpair x y) x (y++[true,false,true]) true (by
    simp [tpair,List.append_assoc])
  change (measured _).1=_
  rw [measured_eq hk r]

theorem quadratic (w : Word) : model.steps cleanFst w≤320*(w.length+1)^2 := by
  obtain ⟨x,b,rest,h⟩ := split_input w
  obtain ⟨k,hi,hk,r⟩ := run_split w x rest b h
  change (measured w).2≤_
  rw [measured_eq hk r]; exact hk

def projection : Projection model tpair := ⟨cleanFst,output_pair,320,2,quadratic⟩

/-- This class inclusion uses the actual tape program to run the given
decider on the first component of a verifier input. -/
theorem inP_subset_np (lang : Word → Prop) (h : InP model lang) : NP model tpair lang :=
  p_sub_np projection h

end OmegaCodex.Computation.CleanProjection
