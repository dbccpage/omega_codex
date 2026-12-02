import computation.CleanProjection

/-! Finite binary stacks on the ordinary one-head tape. Adjacent stacks are
separated by single blank cells. Insertion and deletion shift the part to the
left of the selected stack so the remaining stacks need no traversal. -/
namespace OmegaCodex.Computation.BinaryStackTape

open TuringRewriting BinaryTMClock TMProjection PolyTimeClasses
open CleanProjection (Segment)

inductive Instr (Q : Type) (k : Nat)
  | stop
  | jump (next : Q)
  | push (slot : Fin k) (b : Bool) (next : Q)
  | pop (slot : Fin k) (empty zero one : Q)

abbrev Table Q k := Q → Instr Q k
abbrev Counter (k : Nat) := Fin (k+1)

inductive Phase (Q : Type) (k : Nat) where
  | home (q : Q)
  | seek (q : Q) (rest : Counter k)
  | pushRead (q : Q) (rest : Counter k) (carry : Cell)
  | pushMove (q : Q) (rest : Counter k) (carry : Cell)
  | pushEnd (q : Q)
  | popRead (q : Q) (rest : Counter k)
  | popPut (q : Q) (rest : Option (Counter k)) (carry : Cell)
  | popBack (q : Q) (rest : Counter k)
  | popAgain (q : Q) (rest : Counter k)
  | returnHome (q : Q) (rest : Counter k)
  deriving DecidableEq

private def predC (r : Counter k) : Counter k := ⟨r.val-1,by have := r.isLt; omega⟩
private def consume (r : Counter k) (a : Cell) : Option (Counter k) :=
  match a with
  | some _ => some r
  | none => if r.val=0 then none else some (predC r)

def machine (op : Table Q k) : Machine Cell (Phase Q k) := fun s a =>
  match s with
  | .home q => match op q with
    | .stop => none
    | .jump v => some (.home v,.write a)
    | .push i .. | .pop i .. => some (.seek q i.castSucc,.moveRight)
  | .seek q r =>
    if r.val=0 then match op q with
      | .stop | .jump _ => none
      | .push i b dest => some (.pushRead dest i.castSucc (some b),.moveLeft)
      | .pop i e f t => match a with
        | none => some (.returnHome e i.castSucc,.moveLeft)
        | some b => some (.popRead (if b then t else f) i.castSucc,.moveLeft)
    else some (.seek q (if a.isNone then predC r else r),.moveRight)
  | .pushRead q r c => match consume r a with
    | none => some (.pushEnd q,.write c)
    | some u => some (.pushMove q u a,.write c)
  | .pushMove q r c => some (.pushRead q r c,.moveLeft)
  | .pushEnd q => some (.home q,.moveLeft)
  | .popRead q r => some (.popPut q (consume r a) a,.moveRight)
  | .popPut q r c => match r with
    | none => some (.home q,.write c)
    | some u => some (.popBack q u,.write c)
  | .popBack q r => some (.popAgain q r,.moveLeft)
  | .popAgain q r => some (.popRead q r,.moveLeft)
  | .returnHome q r => match consume r a with
    | none => some (.home q,.write a)
    | some u => some (.returnHome q u,.moveLeft)

private def count : List Cell → Nat
  | [] => 0
  | none::l => count l + 1
  | some _::l => count l

private def index (l : List Cell) (h : count l≤k) : Counter k := ⟨count l,by omega⟩

private theorem consume_cons (a : Cell) (l : List Cell) (h : count (a::l)≤k) :
    ∃ h', consume (index (a::l) h) a=some (index l h') := by
  cases a with
  | none => simp only [count] at h; exact ⟨by omega,by simp [consume,index,count,predC]⟩
  | some b => exact ⟨h,rfl⟩

private def left (q : Phase Q k) (ls rs : List Cell) : Cfg Cell (Phase Q k) :=
  ⟨q,ls.headD none,ls.tail,rs⟩
private def right (q : Phase Q k) (ls rs : List Cell) : Cfg Cell (Phase Q k) :=
  ⟨q,rs.headD none,ls,rs.tail⟩

private theorem push_walk (op : Table Q k) (q : Q) (xs : List Cell) (h : count xs≤k)
    (carry : Cell) (lo rs : List Cell) :
    Segment (machine op) (left (.pushRead q (index xs h) carry) (xs++none::lo) rs)
      (2*xs.length+2) ⟨.home q,lo.headD none,lo.tail,xs.reverse++carry::rs⟩ := by
  induction xs generalizing carry rs with
  | nil => exact .next rfl (.next rfl (.refl _))
  | cons a xs ih =>
    obtain ⟨bound,cons⟩ := consume_cons a xs h
    have first : step (machine op) (left (.pushRead q (index (a::xs) h) carry) ((a::xs)++none::lo) rs)=
        some ⟨.pushMove q (index xs bound) a,carry,xs++none::lo,rs⟩ := by simp [left,step,machine,cons]
    have rest := Segment.next first (.next rfl (ih bound a (carry::rs)))
    simpa only [List.length_cons,Nat.mul_succ,List.reverse_cons,List.append_assoc,
      List.cons_append,List.nil_append,show ∀ n : Nat, n+2+1+1=n+2+2 from fun _ => rfl] using rest

private theorem pop_walk (op : Table Q k) (q : Q) (xs : List Cell) (h : count xs≤k)
    (drop : Cell) (lo rs : List Cell) :
    Segment (machine op) (left (.popRead q (index xs h)) (xs++none::lo) (drop::rs))
      (4*xs.length+2) ⟨.home q,none,none::lo,xs.reverse++rs⟩ := by
  induction xs generalizing drop rs with
  | nil => exact .next rfl (.next rfl (.refl _))
  | cons a xs ih =>
    obtain ⟨bound,cons⟩ := consume_cons a xs h
    have first : step (machine op) (left (.popRead q (index (a::xs) h)) ((a::xs)++none::lo) (drop::rs))=
        some ⟨.popPut q (some (index xs bound)) a,drop,a::(xs++none::lo),rs⟩ := by simp [left,step,machine,cons]
    have rest := Segment.next first (.next rfl (.next rfl (.next rfl (ih bound a (a::rs)))))
    simpa only [List.length_cons,Nat.mul_succ,List.reverse_cons,List.append_assoc,
      List.cons_append,List.nil_append] using rest

private theorem empty_walk (op : Table Q k) (q : Q) (xs : List Cell) (h : count xs≤k)
    (lo rs : List Cell) :
    Segment (machine op) (left (.returnHome q (index xs h)) (xs++none::lo) rs)
      (xs.length+1) ⟨.home q,none,lo,xs.reverse++rs⟩ := by
  induction xs generalizing rs with
  | nil => exact .next rfl (.refl _)
  | cons a xs ih =>
    obtain ⟨bound,cons⟩ := consume_cons a xs h
    have first : step (machine op) (left (.returnHome q (index (a::xs) h)) ((a::xs)++none::lo) rs)=
        some (left (.returnHome q (index xs bound)) (xs++none::lo) (a::rs)) := by simp [left,step,machine,cons]
    simpa [List.append_assoc] using Segment.next first (ih bound (a::rs))

def pack : List Word → List Cell
  | [] => []
  | w::ws => w.map some ++ none::pack ws

theorem pack_append (us vs : List Word) : pack (us++vs)=pack us++pack vs := by
  induction us with
  | nil => rfl
  | cons w us ih => simp [pack,ih,List.append_assoc]

private theorem count_append (xs ys : List Cell) : count (xs++ys)=count xs+count ys := by
  induction xs with
  | nil => simp [count]
  | cons a l ih => cases a <;> simp [count,ih,Nat.add_comm,Nat.add_left_comm]

private theorem count_reverse (xs : List Cell) : count xs.reverse=count xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases a <;> simp [count,count_append,ih]

private theorem count_digits (w : Word) : count (w.map some)=0 := by
  induction w <;> simp_all [count]

private theorem count_pack (words : List Word) : count (pack words)=words.length := by
  induction words with
  | nil => rfl
  | cons w ws ih => simp [pack,count_append,count_digits,count,ih]

private theorem skip_bits (op : Table Q k) (q : Q) (i : Counter k) (pos : i.val≠0)
    (w : Word) (l r : List Cell) :
    Segment (machine op) (right (.seek q i) l (w.map some++none::r)) w.length
      ⟨.seek q i,none,(w.map some).reverse++l,r⟩ := by
  induction w generalizing l with
  | nil => exact .refl _
  | cons b ws ih =>
    have first : step (machine op) (right (.seek q i) l ((b::ws).map some++none::r))=
      some (right (.seek q i) (some b::l) (ws.map some++none::r)) := by simp [right,step,machine,pos]
    simpa [List.append_assoc] using Segment.next first (ih (some b::l))

private theorem seek_prefix (op : Table Q k) (q : Q) (xs : List Word) (h : xs.length≤k)
    (l : List Cell) (a : Cell) (r : List Cell) :
    Segment (machine op) (right (.seek q ⟨xs.length,by omega⟩) l (pack xs++a::r))
      (pack xs).length ⟨.seek q 0,a,(pack xs).reverse++l,r⟩ := by
  induction xs generalizing l with
  | nil => exact .refl _
  | cons w ws ih =>
    let i : Counter k := ⟨(w::ws).length,by omega⟩
    have hpos : i.val≠0 := Nat.succ_ne_zero _
    have hw : ws.length≤k := by simp at h; omega
    have lefts := skip_bits op q i hpos w l (pack ws++a::r)
    have tail := ih hw (none::((w.map some).reverse++l))
    have cross : step (machine op) ⟨.seek q i,none,(w.map some).reverse++l,pack ws++a::r⟩=
        some (right (.seek q ⟨ws.length,by omega⟩) (none::((w.map some).reverse++l)) (pack ws++a::r)) := by
      simp [step,machine,right,predC,i]
    have all := CleanProjection.append lefts (.next cross tail)
    simpa only [pack,List.length_append,List.length_cons,List.length_map,List.append_assoc,
      List.reverse_append,List.reverse_cons,List.cons_append,List.nil_append,i] using all

def atHome (q : Q) (ws : List Word) (l r : Nat) : Cfg Cell (Phase Q k) :=
  ⟨.home q,none,List.replicate l none,pack ws++List.replicate r none⟩

/-- Instructions read the leftmost bit of their indexed stack. One stack
operation has a finite-state table and a one-tape polynomial simulation. -/
inductive Action (op : Table Q k) : Q → List Word → Q → List Word → Prop
  | jump {q v ws} : op q=.jump v → Action op q ws v ws
  | push {q i b v w pre post} : op q=.push i b v → pre.length=i.val →
      Action op q (pre++w::post) v (pre++(b::w)::post)
  | pop {q i e f t b w pre post} : op q=.pop i e f t → pre.length=i.val →
      Action op q (pre++(b::w)::post) (if b then t else f) (pre++w::post)
  | empty {q i e f t pre post} : op q=.pop i e f t → pre.length=i.val →
      Action op q (pre++[]::post) e (pre++[]::post)

private theorem arrive (op : Table Q k) (q : Q) (pre : List Word) (i : Fin k) (hlen : pre.length=i.val)
    (enabled : machine op (.home q) none=some (.seek q i.castSucc,.moveRight))
    (lo : List Cell) (a : Cell) (rs : List Cell) :
    Segment (machine op) ⟨.home q,none,lo,pack pre++a::rs⟩ ((pack pre).length+1)
      ⟨.seek q 0,a,(pack pre).reverse++none::lo,rs⟩ := by
  have hi := i.isLt
  have path := seek_prefix op q pre (by omega) (none::lo) a rs
  apply Segment.next _ path
  simp only [step,enabled,right]; congr 3; exact Fin.ext hlen.symm

private theorem tail_count (pre : List Word) (i : Fin k) (h : pre.length=i.val) :
    ∃ bound, index (pack pre).reverse bound=i.castSucc := by
  have hi := i.isLt
  have sz : count (pack pre).reverse=i.val := by rw [count_reverse,count_pack,h]
  exact ⟨by omega,Fin.ext sz⟩

private theorem push_segment (op : Table Q k) {q v i b} (h : op q=.push i b v)
    (pre : List Word) (hlen : pre.length=i.val) (lo : Nat) (a : Cell) (rs : List Cell) :
    Segment (machine op) ⟨.home q,none,List.replicate lo none,pack pre++a::rs⟩
      (3*(pack pre).length+4)
      ⟨.home v,none,List.replicate (lo-1) none,pack pre++some b::a::rs⟩ := by
  have arriveR := arrive op q pre i hlen (by simp [machine,h]) (List.replicate lo none) a rs
  obtain ⟨bound,eq⟩ := tail_count pre i hlen
  have walk := push_walk op v (pack pre).reverse bound (some b) (List.replicate lo none) (a::rs)
  rw [eq] at walk
  have turn : step (machine op) ⟨.seek q 0,a,(pack pre).reverse++none::List.replicate lo none,rs⟩=
    some (left (.pushRead v i.castSucc (some b)) ((pack pre).reverse++none::List.replicate lo none) (a::rs)) := by
    simp [step,machine,h,left]
  have all := CleanProjection.append arriveR (.next turn walk)
  have ticks : (pack pre).length+1+(2*(pack pre).reverse.length+2+1)=3*(pack pre).length+4 := by simp; omega
  rw [ticks,List.reverse_reverse] at all
  cases lo <;> exact all

private theorem pop_segment (op : Table Q k) {q i e f t} (h : op q=.pop i e f t)
    (pre : List Word) (hlen : pre.length=i.val) (lo : Nat) (b : Bool) (rs : List Cell) :
    Segment (machine op) ⟨.home q,none,List.replicate lo none,pack pre++some b::rs⟩
      (5*(pack pre).length+4)
      ⟨.home (if b then t else f),none,List.replicate (lo+1) none,pack pre++rs⟩ := by
  have arriveR := arrive op q pre i hlen (by simp [machine,h]) (List.replicate lo none) (some b) rs
  obtain ⟨bound,eq⟩ := tail_count pre i hlen
  have walk := pop_walk op (if b then t else f) (pack pre).reverse bound (some b) (List.replicate lo none) rs
  rw [eq] at walk
  have turn : step (machine op) ⟨.seek q 0,some b,(pack pre).reverse++none::List.replicate lo none,rs⟩=
    some (left (.popRead (if b then t else f) i.castSucc) ((pack pre).reverse++none::List.replicate lo none) (some b::rs)) := by
    simp [step,machine,h,left]
  have all := CleanProjection.append arriveR (.next turn walk)
  have ticks : (pack pre).length+1+(4*(pack pre).reverse.length+2+1)=5*(pack pre).length+4 := by simp; omega
  simpa only [ticks,List.reverse_reverse,List.replicate_succ] using all

private theorem empty_segment (op : Table Q k) {q i e f t} (h : op q=.pop i e f t)
    (pre : List Word) (hlen : pre.length=i.val) (lo : Nat) (rs : List Cell) :
    Segment (machine op) ⟨.home q,none,List.replicate lo none,pack pre++none::rs⟩
      (2*(pack pre).length+3) ⟨.home e,none,List.replicate lo none,pack pre++none::rs⟩ := by
  have arriveR := arrive op q pre i hlen (by simp [machine,h]) (List.replicate lo none) none rs
  obtain ⟨bound,eq⟩ := tail_count pre i hlen
  have walk := empty_walk op e (pack pre).reverse bound (List.replicate lo none) (none::rs)
  rw [eq] at walk
  have turn : step (machine op) ⟨.seek q 0,none,(pack pre).reverse++none::List.replicate lo none,rs⟩=
    some (left (.returnHome e i.castSucc) ((pack pre).reverse++none::List.replicate lo none) (none::rs)) := by
    simp [step,machine,h,left]
  have all := CleanProjection.append arriveR (.next turn walk)
  have ticks : (pack pre).length+1+((pack pre).reverse.length+1+1)=2*(pack pre).length+3 := by simp; omega
  simpa only [ticks,List.reverse_reverse,List.replicate_succ] using all

theorem action_cost {op : Table Q k} {q u v w} (h : Action op q u v w) (lo hi : Nat) :
    ∃ n lo', n≤5*(pack u).length+4 ∧
      Segment (machine op) (atHome q u lo hi) n (atHome v w lo' hi) := by
  cases h with
  | jump h =>
    exact ⟨1,lo,by omega,.next (by simp [atHome,step,machine,h]) (.refl _)⟩
  | @push i b v w pre post instr eq =>
    let suffix := w.map some ++ none::(pack post++List.replicate hi none)
    have shape : ∃ a r, suffix=a::r := by cases w <;> exact ⟨_,_,rfl⟩
    obtain ⟨a,r,hr⟩ := shape
    have run := push_segment op instr pre eq lo a r
    rw [←hr] at run
    exact ⟨3*(pack pre).length+4,lo-1,by simp [pack_append,pack]; omega,by simpa [atHome,pack_append,pack,suffix,List.append_assoc] using run⟩
  | @pop i e f t b w pre post instr eq =>
    have run := pop_segment op instr pre eq lo b (w.map some++none::(pack post++List.replicate hi none))
    exact ⟨5*(pack pre).length+4,lo+1,by simp [pack_append,pack]; omega,by simpa [atHome,pack_append,pack,List.append_assoc] using run⟩
  | @empty i e f t pre post instr eq =>
    have run := empty_segment op instr pre eq lo (pack post++List.replicate hi none)
    exact ⟨2*(pack pre).length+3,lo,by simp [pack_append,pack]; omega,by simpa [atHome,pack_append,pack,List.append_assoc] using run⟩

inductive Trace (op : Table Q k) : Q → List Word → Nat → Q → List Word → Prop
  | refl (q ws) : Trace op q ws 0 q ws
  | next {q u v w z ys t} : Action op q u v w → Trace op v w t z ys → Trace op q u (t+1) z ys

theorem Trace.append {op : Table Q k} {q u v w z ys t s}
    (a : Trace op q u t v w) (b : Trace op v w s z ys) : Trace op q u (t+s) z ys := by
  induction a with
  | refl => simpa using b
  | next h _ ih => rw [Nat.succ_add]; exact .next h (ih b)

theorem action_space {op : Table Q k} {q u v w} (h : Action op q u v w) :
    (pack w).length≤(pack u).length+1 := by
  cases h <;> simp [pack_append,pack] <;> omega

theorem simulate {op : Table Q k} {q u v w t} (tr : Trace op q u t v w) (M : Nat)
    (room : (pack u).length+t≤M) (lo hi : Nat) :
    ∃ ticks lo', ticks≤t*(5*M+4) ∧
      Segment (machine op) (atHome q u lo hi) ticks (atHome v w lo' hi) := by
  induction tr generalizing lo with
  | refl => exact ⟨0,lo,by simp,.refl _⟩
  | next h _ ih =>
    obtain ⟨j,l,hj,s⟩ := action_cost h lo hi
    have growth := action_space h
    obtain ⟨t,m,ht,r⟩ := ih (by omega) l
    exact ⟨j+t,m,by rw [Nat.succ_mul]; omega,CleanProjection.append s r⟩

/-- Finite enumeration need only cover each state; repeated entries are harmless. -/
structure Names (Q : Type) where
  all : List Q
  covers : ∀ q, q∈all

def Names.fin (n : Nat) : Names (Fin n) := ⟨List.finRange n,by simp⟩

def Names.map (n : Names A) (f : A → B) (onto : ∀ b, ∃ a, f a=b) : Names B :=
  ⟨n.all.map f,fun b => by obtain ⟨a,eq⟩ := onto b; exact List.mem_map.mpr ⟨a,n.covers a,eq⟩⟩

def Names.prod (a : Names A) (b : Names B) : Names (A × B) :=
  ⟨a.all.flatMap (fun x => b.all.map (Prod.mk x)),fun (x,y) =>
    List.mem_flatMap.mpr ⟨x,a.covers x,List.mem_map.mpr ⟨y,b.covers y,rfl⟩⟩⟩

def Names.option (a : Names A) : Names (Option A) :=
  ⟨none::a.all.map some,by intro x; cases x with
    | none => simp
    | some x => simp [a.covers]⟩

def Names.sum (a : Names A) (b : Names B) : Names (Sum A B) :=
  ⟨a.all.map Sum.inl ++ b.all.map Sum.inr,by intro x; cases x <;> simp [a.covers,b.covers]⟩

def Names.bool : Names Bool := ⟨[false,true],by intro b; cases b <;> simp⟩

private def ofKey (data : Q × Fin 10 × Option (Counter k) × Cell) : Phase Q k :=
  let (q,key,slot,c) := data
  let r := slot.getD 0
  match key.val with
  | 0 => .home q | 1 => .seek q r | 2 => .pushRead q r c | 3 => .pushMove q r c
  | 4 => .pushEnd q | 5 => .popRead q r | 6 => .popPut q slot c | 7 => .popBack q r
  | 8 => .popAgain q r | _ => .returnHome q r

def phaseNames (qs : Names Q) (k : Nat) : Names (Phase Q k) :=
  (qs.prod ((Names.fin 10).prod (((Names.fin (k+1)).option).prod Names.bool.option))).map ofKey (by
    intro s
    cases s with
    | home q => exact ⟨(q,0,none,none),rfl⟩
    | seek q r => exact ⟨(q,1,some r,none),rfl⟩
    | pushRead q r c => exact ⟨(q,2,some r,c),rfl⟩
    | pushMove q r c => exact ⟨(q,3,some r,c),rfl⟩
    | pushEnd q => exact ⟨(q,4,none,none),rfl⟩
    | popRead q r => exact ⟨(q,5,some r,none),rfl⟩
    | popPut q r c => exact ⟨(q,6,r,c),rfl⟩
    | popBack q r => exact ⟨(q,7,some r,none),rfl⟩
    | popAgain q r => exact ⟨(q,8,some r,none),rfl⟩
    | returnHome q r => exact ⟨(q,9,some r,none),rfl⟩)

def Names.number [DecidableEq Q] (qs : Names Q) (q : Q) : Fin qs.all.length :=
  ⟨qs.all.idxOf q,List.idxOf_lt_length_of_mem (qs.covers q)⟩

def numbered [DecidableEq Q] (qs : Names Q) (m : Machine Cell Q) : Program qs.all.length :=
  fun i a => (m qs.all[i.val] a).map (fun (q,s) => (qs.number q,s))

def rename [DecidableEq Q] (qs : Names Q) (c : Cfg Cell Q) : Config qs.all.length :=
  ⟨qs.number c.q,c.head,c.left,c.right⟩

private theorem numbered_step [DecidableEq Q] (qs : Names Q) (m : Machine Cell Q) (c : Cfg Cell Q) :
    step (numbered qs m) (rename qs c)=(step m c).map (rename qs) := by
  obtain ⟨q,a,l,r⟩ := c
  have read : qs.all[(qs.number q).val]=q := List.getElem_idxOf _
  cases h : m q a with
  | none => simp [step,numbered,rename,read,h]
  | some pair => obtain ⟨v,s⟩ := pair; cases s <;> simp [step,numbered,rename,read,h]

theorem number_run [DecidableEq Q] (qs : Names Q) {m : Machine Cell Q} {c z t}
    (h : Run m c t z) : Run (numbered qs m) (rename qs c) t (rename qs z) := by
  induction h with
  | stop halt => exact .stop (by rw [numbered_step,halt];rfl)
  | advance s _ ih => exact .advance (by rw [numbered_step,s];rfl) ih

structure Routine (k : Nat) where
  State : Type
  decEq : DecidableEq State
  names : Names State
  entry : State
  code : Table State k
attribute [instance] Routine.decEq

def Routine.Done (p : Routine k) (xs ys : List Word) (t : Nat) :=
  ∃ q, Trace p.code p.entry xs t q ys ∧ p.code q=.stop

def cells (k : Nat) (w : Word) : List Word := w::List.replicate k []

private theorem pack_empty (k : Nat) : pack (List.replicate k [])=List.replicate k none := by
  induction k <;> simp [List.replicate_succ,pack, *]

private theorem pack_cells (k : Nat) (w : Word) :
    pack (cells k w)=w.map some++List.replicate (k+1) none := by simp [cells,pack,pack_empty,List.replicate_succ]

private def labels (p : Routine (k+1)) := phaseNames p.names (k+1)
private def compiled (p : Routine (k+1)) := numbered (labels p) (machine p.code)
private def entry (p : Routine (k+1)) := (labels p).number (.home p.entry)

private def simulationBudget (k n t : Nat) := t*(5*(n+(k+1)+t)+4)

private theorem terminal_run (p : Routine (k+1)) {x y t} (h : p.Done (cells k x) (cells k y) t)
    (limit : Nat) (ht : t≤limit) :
    ∃ q n lo hi, n≤simulationBudget k x.length limit ∧
      Run (compiled p) (TMSequencing.ready (entry p) x 0 (k+1)) n (TMSequencing.ready q y lo hi) := by
  obtain ⟨q,r,stop⟩ := h
  have len : (pack (cells k x)).length=x.length+(k+1) := by simp [pack_cells]
  obtain ⟨n,lo,hn,path⟩ := simulate r (x.length+(k+1)+limit) (by omega) 0 0
  have ended : step (machine p.code) (atHome q (cells k y) lo 0)=none := by simp [step,atHome,machine,stop]
  have run := number_run (labels p) (CleanProjection.finish path ended)
  refine ⟨(labels p).number (.home q),n,lo,k+1,Nat.le_trans hn (Nat.mul_le_mul_right _ ht),?_⟩
  simpa only [compiled,entry,atHome,rename,TMSequencing.ready,pack_cells,List.replicate_zero,List.append_nil] using run

private def result (p : Routine (k+1)) (lim : Word → Nat) (w : Word) : Word × Nat :=
  ((clock (compiled p) (simulationBudget k w.length (lim w)) (TMSequencing.ready (entry p) w 0 (k+1))).map
    (fun z => (output z.1,z.2))).getD ([],0)

private theorem result_eq (p : Routine (k+1)) (lim : Word → Nat) {w y t}
    (h : p.Done (cells k w) (cells k y) t) (ht : t≤lim w) :
    ∃ q n lo hi, result p lim w=(y,n) ∧ n≤simulationBudget k w.length (lim w) ∧
      Run (compiled p) (TMSequencing.ready (entry p) w 0 (k+1)) n (TMSequencing.ready q y lo hi) := by
  obtain ⟨q,n,lo,hi,bound,r⟩ := terminal_run p h _ ht
  exact ⟨q,n,lo,hi,by simp [result,run_clock r _ bound,TMSequencing.ready_output],bound,r⟩

/-- A supplied bound on stack instructions becomes a real transition clock
for this finite binary single-tape machine. -/
structure Contract (p : Routine (k+1)) where
  output : Word → Word
  limit : Word → Nat
  terminates : ∀ w, ∃ t, t≤limit w ∧ p.Done (cells k w) (cells k (output w)) t

def program (p : Routine (k+1)) (spec : Contract p) : TMSequencing.CleanProgram where
  states := (labels p).all.length
  machine := compiled p
  entry := entry p
  result := result p spec.limit
  runs w l r := by
    obtain ⟨t,ht,done⟩ := spec.terminates w
    obtain ⟨q,n,lo,hi,eq,_,run⟩ := result_eq p spec.limit done ht
    obtain ⟨a,b,h⟩ := TMClassCorrespondence.padded_io run l r
    exact ⟨q,a,b,by rw [eq]; exact h⟩

theorem program_output (p : Routine (k+1)) (spec : Contract p) (w : Word) :
    TMSequencing.model.out (program p spec) w=spec.output w := by
  obtain ⟨_,ht,done⟩ := spec.terminates w
  obtain ⟨_,_,_,_,eq,_⟩ := result_eq p spec.limit done ht
  exact congrArg Prod.fst eq

theorem program_poly (p : Routine (k+1)) (spec : Contract p)
    (f : Nat → Nat) (hf : PolyBounded f) (bound : ∀ w, spec.limit w≤f w.length) :
    PolyProg TMSequencing.model (program p spec) := by
  have poly := polyBounded_mul hf (polyBounded_add (polyBounded_mul (polyBounded_const 5)
    (polyBounded_add (polyBounded_add polyBounded_id (polyBounded_const (k+1))) hf)) (polyBounded_const 4))
  obtain ⟨c,d,available⟩ := poly
  refine ⟨c,d,?_⟩
  intro w
  obtain ⟨_,ht,done⟩ := spec.terminates w
  obtain ⟨_,_,_,_,eq,nb,_⟩ := result_eq p spec.limit done ht
  change (result p spec.limit w).2≤_
  rw [eq]
  apply Nat.le_trans nb
  apply Nat.le_trans _ (available w.length)
  exact Nat.mul_le_mul (bound w) (by have := bound w; omega)

theorem Trace.space {op : Table Q k} {a x b y t} (tr : Trace op a x t b y) :
    (pack y).length≤(pack x).length+t := by
  induction tr with
  | refl => simp
  | next h _ ih => have := action_space h; omega

theorem Names.lookup [DecidableEq Q] (qs : Names Q) (q : Q) : qs.all[(qs.number q).val]=q :=
  List.getElem_idxOf _

end OmegaCodex.Computation.BinaryStackTape
