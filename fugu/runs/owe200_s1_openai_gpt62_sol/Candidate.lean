import Init

namespace ForkPacket

inductive DT where
  | bool | bits | quot
  | arr : DT → DT → DT
  deriving DecidableEq

inductive Expr where
  | v : Nat → Expr
  | tt | ff
  | pair : Expr → Expr → Expr
  | fst : Expr → Expr
  | lam : DT → DT → Expr → Expr
  | ap : DT → DT → Expr → Expr → Expr
  | dif : Expr → Expr → Expr → Expr
  | subD : DT → Expr → Expr → Expr
  | wkD : Expr → Expr
  | mk : Expr → Expr
  | liftQ : DT → Expr → Expr → Expr → Expr
  | pv : Nat → Expr
  | bot
  | disj : Expr → Expr → Expr
  | imp : Expr → Expr → Expr
  | allP : Expr → Expr
  | allD : DT → Expr → Expr
  | exD : DT → Expr → Expr
  | eqd : DT → Expr → Expr → Expr
  | eqp : Expr → Expr → Expr
  | pif : Expr → Expr → Expr → Expr
  | subP : Expr → Expr → Expr
  | wkP : Expr → Expr
  | qMethod : Expr → Expr
  | hv : Nat → Expr
  | absurd : Expr → Expr
  | inl : Expr → Expr
  | inr : Expr → Expr
  | orE : Expr → Expr → Expr → Expr
  | absH : Expr → Expr
  | useH : Expr → Expr → Expr
  | absP : Expr → Expr
  | useP : Expr → Expr → Expr
  | absD : DT → Expr → Expr
  | useD : Expr → Expr → Expr
  | exI : Expr → Expr → Expr
  | exE : Expr → Expr → Expr
  | eqR : Expr → Expr
  | eqE : Expr → Expr → Expr
  | px : Expr → Expr → Expr
  | qs : Expr → Expr → Expr → Expr
  | qi : Expr → Expr → Expr

inductive Ty where
  | data : DT → Ty
  | prop : Ty
  | proof : Expr → Ty

structure Ctx where
  ds : List DT
  np : Nat
  hs : List Expr

def Ctx.empty : Ctx := ⟨[], 0, []⟩
def Ctx.bd (G : Ctx) (a : DT) : Ctx := ⟨a :: G.ds, G.np, G.hs.map Expr.wkD⟩
def Ctx.bp (G : Ctx) : Ctx := ⟨G.ds, G.np + 1, G.hs.map Expr.wkP⟩
def Ctx.hyp (G : Ctx) (P : Expr) : Ctx := ⟨G.ds, G.np, P :: G.hs⟩

inductive Slot {α : Type} : List α → Nat → α → Prop where
  | here {x xs} : Slot (x :: xs) 0 x
  | next {y xs i x} : Slot xs i x → Slot (y :: xs) (i + 1) x

theorem Slot.mem {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : Slot xs i x) : x ∈ xs := by
  induction h with
  | here => simp
  | next _ ih => exact List.mem_cons.mpr (Or.inr ih)

def Respect (b : DT) (f : Expr) : Expr :=
  .allD .bits (.allD .bits
    (.imp (.eqd .bool (.fst (.v 1)) (.fst (.v 0)))
      (.eqd b (.ap .bits b (.wkD (.wkD f)) (.v 1))
              (.ap .bits b (.wkD (.wkD f)) (.v 0)))))

inductive Jud where
  | ty : Ctx → Expr → Ty → Jud
  | eq : Ctx → Expr → Expr → Ty → Jud

inductive Deriv : Jud → Prop where
  | dv {G i a} : Slot G.ds i a → Deriv (.ty G (.v i) (.data a))
  | dt {G} : Deriv (.ty G .tt (.data .bool))
  | df {G} : Deriv (.ty G .ff (.data .bool))
  | dpair {G x y} : Deriv (.ty G x (.data .bool)) → Deriv (.ty G y (.data .bool)) →
      Deriv (.ty G (.pair x y) (.data .bits))
  | dfst {G x} : Deriv (.ty G x (.data .bits)) → Deriv (.ty G (.fst x) (.data .bool))
  | dlam {G a b t} : Deriv (.ty (G.bd a) t (.data b)) →
      Deriv (.ty G (.lam a b t) (.data (.arr a b)))
  | dap {G a b f x} : Deriv (.ty G f (.data (.arr a b))) → Deriv (.ty G x (.data a)) →
      Deriv (.ty G (.ap a b f x) (.data b))
  | dsub {G a b t x} : Deriv (.ty (G.bd a) t (.data b)) → Deriv (.ty G x (.data a)) →
      Deriv (.ty G (.subD a t x) (.data b))
  | dwk {G a b x} : Deriv (.ty G x (.data b)) → Deriv (.ty (G.bd a) (.wkD x) (.data b))
  | dif {G a c t f} : Deriv (.ty G c (.data .bool)) →
      Deriv (.ty G t (.data a)) → Deriv (.ty G f (.data a)) →
      Deriv (.ty G (.dif c t f) (.data a))
  | dmk {G x} : Deriv (.ty G x (.data .bits)) → Deriv (.ty G (.mk x) (.data .quot))
  | dlift {G b f h q} : Deriv (.ty G f (.data (.arr .bits b))) →
      Deriv (.ty G h (.proof (Respect b f))) → Deriv (.ty G q (.data .quot)) →
      Deriv (.ty G (.liftQ b f h q) (.data b))
  | pv {G i} : i < G.np → Deriv (.ty G (.pv i) .prop)
  | pbot {G} : Deriv (.ty G .bot .prop)
  | por {G P Q} : Deriv (.ty G P .prop) → Deriv (.ty G Q .prop) →
      Deriv (.ty G (.disj P Q) .prop)
  | pimp {G P Q} : Deriv (.ty G P .prop) → Deriv (.ty G Q .prop) →
      Deriv (.ty G (.imp P Q) .prop)
  | pallP {G P} : Deriv (.ty G.bp P .prop) → Deriv (.ty G (.allP P) .prop)
  | pallD {G a P} : Deriv (.ty (G.bd a) P .prop) → Deriv (.ty G (.allD a P) .prop)
  | pexD {G a P} : Deriv (.ty (G.bd a) P .prop) → Deriv (.ty G (.exD a P) .prop)
  | peqd {G a x y} : Deriv (.ty G x (.data a)) → Deriv (.ty G y (.data a)) →
      Deriv (.ty G (.eqd a x y) .prop)
  | peqp {G P Q} : Deriv (.ty G P .prop) → Deriv (.ty G Q .prop) →
      Deriv (.ty G (.eqp P Q) .prop)
  | pif {G c P Q} : Deriv (.ty G c (.data .bool)) → Deriv (.ty G P .prop) →
      Deriv (.ty G Q .prop) → Deriv (.ty G (.pif c P Q) .prop)
  | psubD {G a P x} : Deriv (.ty (G.bd a) P .prop) → Deriv (.ty G x (.data a)) →
      Deriv (.ty G (.subD a P x) .prop)
  | psubP {G P Q} : Deriv (.ty G.bp P .prop) → Deriv (.ty G Q .prop) →
      Deriv (.ty G (.subP P Q) .prop)
  | pwkD {G a P} : Deriv (.ty G P .prop) → Deriv (.ty (G.bd a) (.wkD P) .prop)
  | pwkP {G P} : Deriv (.ty G P .prop) → Deriv (.ty G.bp (.wkP P) .prop)
  | pqMethod {G P} : Deriv (.ty (G.bd .quot) P .prop) → Deriv (.ty G (.qMethod P) .prop)
  | hv {G i P} : Slot G.hs i P → Deriv (.ty G (.hv i) (.proof P))
  | hbot {G e P} : Deriv (.ty G e (.proof .bot)) → Deriv (.ty G P .prop) →
      Deriv (.ty G (.absurd e) (.proof P))
  | hinl {G e P Q} : Deriv (.ty G e (.proof P)) → Deriv (.ty G Q .prop) →
      Deriv (.ty G (.inl e) (.proof (.disj P Q)))
  | hinr {G e P Q} : Deriv (.ty G P .prop) → Deriv (.ty G e (.proof Q)) →
      Deriv (.ty G (.inr e) (.proof (.disj P Q)))
  | horE {G P Q R e f g} : Deriv (.ty G e (.proof (.disj P Q))) →
      Deriv (.ty (G.hyp P) f (.proof R)) → Deriv (.ty (G.hyp Q) g (.proof R)) →
      Deriv (.ty G (.orE e f g) (.proof R))
  | habsH {G P Q e} : Deriv (.ty G P .prop) → Deriv (.ty (G.hyp P) e (.proof Q)) →
      Deriv (.ty G (.absH e) (.proof (.imp P Q)))
  | huseH {G P Q e f} : Deriv (.ty G e (.proof (.imp P Q))) → Deriv (.ty G f (.proof P)) →
      Deriv (.ty G (.useH e f) (.proof Q))
  | habsP {G P e} : Deriv (.ty G.bp e (.proof P)) → Deriv (.ty G (.absP e) (.proof (.allP P)))
  | huseP {G P Q e} : Deriv (.ty G e (.proof (.allP P))) → Deriv (.ty G Q .prop) →
      Deriv (.ty G (.useP e Q) (.proof (.subP P Q)))
  | habsD {G a P e} : Deriv (.ty (G.bd a) e (.proof P)) →
      Deriv (.ty G (.absD a e) (.proof (.allD a P)))
  | huseD {G a P e x} : Deriv (.ty G e (.proof (.allD a P))) → Deriv (.ty G x (.data a)) →
      Deriv (.ty G (.useD e x) (.proof (.subD a P x)))
  | hexI {G a P x e} : Deriv (.ty G x (.data a)) → Deriv (.ty G e (.proof (.subD a P x))) →
      Deriv (.ty G (.exI x e) (.proof (.exD a P)))
  | hexE {G a P R e k} : Deriv (.ty G e (.proof (.exD a P))) →
      Deriv (.ty ((G.bd a).hyp P) k (.proof (.wkD R))) →
      Deriv (.ty G (.exE e k) (.proof R))
  | heqR {G a x} : Deriv (.ty G x (.data a)) → Deriv (.ty G (.eqR x) (.proof (.eqd a x x)))
  | heqE {G a P x y h e} : Deriv (.ty (G.bd a) P .prop) →
      Deriv (.ty G h (.proof (.eqd a x y))) → Deriv (.ty G e (.proof (.subD a P x))) →
      Deriv (.ty G (.eqE h e) (.proof (.subD a P y)))
  | hpx {G P Q f g} : Deriv (.ty G f (.proof (.imp P Q))) → Deriv (.ty G g (.proof (.imp Q P))) →
      Deriv (.ty G (.px f g) (.proof (.eqp P Q)))
  | hqs {G x y h} : Deriv (.ty G x (.data .bits)) → Deriv (.ty G y (.data .bits)) →
      Deriv (.ty G h (.proof (.eqd .bool (.fst x) (.fst y)))) →
      Deriv (.ty G (.qs x y h) (.proof (.eqd .quot (.mk x) (.mk y))))
  | hqi {G P k q} : Deriv (.ty (G.bd .quot) P .prop) →
      Deriv (.ty G k (.proof (.qMethod P))) → Deriv (.ty G q (.data .quot)) →
      Deriv (.ty G (.qi k q) (.proof (.subD .quot P q)))
  | conv {G e P Q} : Deriv (.ty G e (.proof P)) → Deriv (.eq G P Q .prop) →
      Deriv (.ty G e (.proof Q))
  | erefl {G e A} : Deriv (.ty G e A) → Deriv (.eq G e e A)
  | esym {G x y A} : Deriv (.eq G x y A) → Deriv (.eq G y x A)
  | etrans {G x y z A} : Deriv (.eq G x y A) → Deriv (.eq G y z A) → Deriv (.eq G x z A)
  | beta {G a b t x} : Deriv (.ty (G.bd a) t (.data b)) → Deriv (.ty G x (.data a)) →
      Deriv (.eq G (.ap a b (.lam a b t) x) (.subD a t x) (.data b))
  | iotaDT {G a t f} : Deriv (.ty G t (.data a)) → Deriv (.ty G f (.data a)) →
      Deriv (.eq G (.dif .tt t f) t (.data a))
  | iotaDF {G a t f} : Deriv (.ty G t (.data a)) → Deriv (.ty G f (.data a)) →
      Deriv (.eq G (.dif .ff t f) f (.data a))
  | iotaPT {G P Q} : Deriv (.ty G P .prop) → Deriv (.ty G Q .prop) →
      Deriv (.eq G (.pif .tt P Q) P .prop)
  | iotaPF {G P Q} : Deriv (.ty G P .prop) → Deriv (.ty G Q .prop) →
      Deriv (.eq G (.pif .ff P Q) Q .prop)
  | iotaQ {G b f h x} : Deriv (.ty G f (.data (.arr .bits b))) →
      Deriv (.ty G h (.proof (Respect b f))) → Deriv (.ty G x (.data .bits)) →
      Deriv (.eq G (.liftQ b f h (.mk x)) (.ap .bits b f x) (.data b))
  | irrel {G P x y} : Deriv (.ty G P .prop) → Deriv (.ty G x (.proof P)) →
      Deriv (.ty G y (.proof P)) → Deriv (.eq G x y (.proof P))
  | congAp {G a b f g x y} : Deriv (.eq G f g (.data (.arr a b))) →
      Deriv (.eq G x y (.data a)) → Deriv (.eq G (.ap a b f x) (.ap a b g y) (.data b))
  | congOr {G P Q R S} : Deriv (.eq G P Q .prop) → Deriv (.eq G R S .prop) →
      Deriv (.eq G (.disj P R) (.disj Q S) .prop)

def HasType (G : Ctx) (e : Expr) (A : Ty) : Prop := Deriv (.ty G e A)
def DefEq (G : Ctx) (x y : Expr) (A : Ty) : Prop := Deriv (.eq G x y A)

inductive WfCtx : Ctx → Prop where
  | empty : WfCtx Ctx.empty
  | bd {G a} : WfCtx G → WfCtx (G.bd a)
  | bp {G} : WfCtx G → WfCtx G.bp
  | hyp {G P} : WfCtx G → HasType G P .prop → WfCtx (G.hyp P)

inductive World where
  | root | left | right

def Reach : World → World → Prop
  | .root, _ => True
  | .left, .left => True
  | .right, .right => True
  | _, _ => False

theorem reachRefl (w : World) : Reach w w := by cases w <;> exact True.intro

theorem reachTrans {u v w : World} (h : Reach u v) (k : Reach v w) : Reach u w := by
  cases u <;> cases v <;> cases w <;> simp_all [Reach]

structure Diagram where
  X : World → Type
  toLeft : X .root → X .left
  toRight : X .root → X .right

def constantDiagram (A : Type) : Diagram := ⟨fun _ => A, id, id⟩

structure Open where
  holds : World → Prop
  mono : ∀ {u v}, Reach u v → holds u → holds v

def oc (P : Prop) : Open := ⟨fun _ => P, fun _ h => h⟩
def oo (P Q : Open) : Open :=
  ⟨fun w => P.holds w ∨ Q.holds w, fun h hp => hp.elim (fun p => Or.inl (P.mono h p)) (fun q => Or.inr (Q.mono h q))⟩
def oi (P Q : Open) : Open :=
  ⟨fun w => ∀ v, Reach w v → P.holds v → Q.holds v,
    fun h hp v k => hp v (reachTrans h k)⟩
def oa {α : Type} (F : α → Open) : Open :=
  ⟨fun w => ∀ a, (F a).holds w, fun h hw a => (F a).mono h (hw a)⟩
def oe {α : Type} (F : α → Open) : Open :=
  ⟨fun w => ∃ a, (F a).holds w, fun h ⟨a, ha⟩ => ⟨a, (F a).mono h ha⟩⟩
def oq (P Q : Open) : Open :=
  ⟨fun w => ∀ v, Reach w v → (P.holds v ↔ Q.holds v),
    fun h hp v k => hp v (reachTrans h k)⟩
def cut (w : World) (P : Open) : Open :=
  ⟨fun v => Reach w v ∧ P.holds v,
    fun h hp => ⟨reachTrans hp.1 h, P.mono h hp.2⟩⟩
def LocalProp (w : World) := {P : Open // ∀ v, P.holds v → Reach w v}
def propDiagram : Diagram :=
  ⟨LocalProp, fun P => ⟨cut .left P.val, fun _ h => h.1⟩,
              fun P => ⟨cut .right P.val, fun _ h => h.1⟩⟩

theorem local_propext {w : World} {P Q : Open} (h : (oq P Q).holds w) :
    (cut w P).holds = (cut w Q).holds := by
  funext v
  exact propext ⟨fun x => ⟨x.1, (h v x.1).mp x.2⟩,
                 fun x => ⟨x.1, (h v x.1).mpr x.2⟩⟩

abbrev Bits := Bool × Bool
def Rel (x y : Bits) : Prop := x.1 = y.1

def rep : Quot Rel → Bits :=
  Quot.lift (fun x => (x.1, false)) (fun _ _ h => congrArg (fun b : Bool => (b, false)) h)

theorem rep_lift {B : Type} (f : Bits → B) (h : ∀ x y, Rel x y → f x = f y) (q : Quot Rel) :
    f (rep q) = Quot.lift f h q :=
  Quot.ind (motive := fun z => f (rep z) = Quot.lift f h z)
    (fun x => h (x.1, false) x rfl) q

theorem quotient_collapses_second_bit :
    Quot.mk Rel (true, false) = Quot.mk Rel (true, true) := Quot.sound rfl

theorem quotient_separates_first_bit
    (h : Quot.mk Rel (false, false) = Quot.mk Rel (true, false)) : False := by
  have k : false = true := congrArg (fun q => (rep q).1) h
  cases k

def El : DT → Type
  | .bool => Bool
  | .bits => Bits
  | .quot => Quot Rel
  | .arr a b => El a → El b

def zeroD : (a : DT) → El a
  | .bool => false
  | .bits => (false, false)
  | .quot => Quot.mk Rel (false, false)
  | .arr _ b => fun _ => zeroD b

def coeD (a b : DT) (x : El a) : El b :=
  if h : a = b then cast (congrArg El h) x else zeroD b

@[simp] theorem coeSelf (a : DT) (x : El a) : coeD a a x = x := by simp [coeD]

abbrev DE := Nat → (a : DT) → El a
abbrev PE := Nat → Open

def put {α : Type} (x : α) (s : Nat → α) : Nat → α
  | 0 => x
  | n + 1 => s n

def pop {α : Type} (s : Nat → α) : Nat → α := fun n => s (n + 1)
def pushD (d : DE) (a : DT) (x : El a) : DE := put (fun b => coeD a b x) d

-- Incorrect tags have defaults in run. Good is the domain of the typed graph.
def run : Expr → (a : DT) → DE → El a
  | .v i, a, d => d i a
  | .tt, a, _ => coeD .bool a true
  | .ff, a, _ => coeD .bool a false
  | .pair x y, a, d => coeD .bits a (run x .bool d, run y .bool d)
  | .fst x, a, d => coeD .bool a (run x .bits d).1
  | .lam b c t, a, d => coeD (.arr b c) a (fun x => run t c (pushD d b x))
  | .ap b c f x, a, d => coeD c a (run f (.arr b c) d (run x b d))
  | .subD b t x, a, d => run t a (pushD d b (run x b d))
  | .wkD t, a, d => run t a (pop d)
  | .dif c t f, a, d => match run c .bool d with
      | true => run t a d
      | false => run f a d
  | .mk x, a, d => coeD .quot a (Quot.mk Rel (run x .bits d))
  | .liftQ b f _ q, a, d => coeD b a (run f (.arr .bits b) d (rep (run q .quot d)))
  | _, a, _ => zeroD a

def Good : Expr → DT → DE → Prop
  | .v _, _, _ => True
  | .tt, a, _ => a = .bool
  | .ff, a, _ => a = .bool
  | .pair x y, a, d => a = .bits ∧ Good x .bool d ∧ Good y .bool d
  | .fst x, a, d => a = .bool ∧ Good x .bits d
  | .lam b c t, a, d => a = .arr b c ∧ ∀ x, Good t c (pushD d b x)
  | .ap b c f x, a, d => a = c ∧ Good f (.arr b c) d ∧ Good x b d
  | .subD b t x, a, d => Good t a (pushD d b (run x b d)) ∧ Good x b d
  | .wkD t, a, d => Good t a (pop d)
  | .dif c t f, a, d => Good c .bool d ∧ Good t a d ∧ Good f a d
  | .mk x, a, d => a = .quot ∧ Good x .bits d
  | .liftQ b f _ q, a, d =>
      a = b ∧ Good f (.arr .bits b) d ∧ Good q .quot d ∧
        ∀ x y, Rel x y → run f (.arr .bits b) d x = run f (.arr .bits b) d y
  | _, _, _ => False

def InterpTm (e : Expr) (a : DT) (d : DE) (x : El a) : Prop :=
  Good e a d ∧ run e a d = x

theorem interpTm_unique {e a d x y} (hx : InterpTm e a d x) (hy : InterpTm e a d y) : x = y :=
  hx.2.symm.trans hy.2

theorem interp_lift_is_quot_lift {b f h q d} (hv : Good (.liftQ b f h q) b d) :
    ∃ r : ∀ x y, Rel x y → run f (.arr .bits b) d x = run f (.arr .bits b) d y,
      run (.liftQ b f h q) b d = Quot.lift (run f (.arr .bits b) d) r (run q .quot d) := by
  have r : ∀ x y, Rel x y → run f (.arr .bits b) d x = run f (.arr .bits b) d y := hv.2.2.2
  refine ⟨r, ?_⟩
  simp only [run, coeSelf]
  exact rep_lift _ r _

def valP : Expr → DE → PE → Open
  | .pv i, _, p => p i
  | .bot, _, _ => oc False
  | .disj P Q, d, p => oo (valP P d p) (valP Q d p)
  | .imp P Q, d, p => oi (valP P d p) (valP Q d p)
  | .allP P, d, p => oa (fun x : Open => valP P d (put x p))
  | .allD a P, d, p => oa (fun x : El a => valP P (pushD d a x) p)
  | .exD a P, d, p => oe (fun x : El a => valP P (pushD d a x) p)
  | .eqd a x y, d, _ => oc (run x a d = run y a d)
  | .eqp P Q, d, p => oq (valP P d p) (valP Q d p)
  | .pif c P Q, d, p => match run c .bool d with
      | true => valP P d p
      | false => valP Q d p
  | .subD a P x, d, p => valP P (pushD d a (run x a d)) p
  | .subP P Q, d, p => valP P d (put (valP Q d p) p)
  | .wkD P, d, p => valP P (pop d) p
  | .wkP P, d, p => valP P d (pop p)
  | .qMethod P, d, p => oa (fun x : Bits => valP P (pushD d .quot (Quot.mk Rel x)) p)
  | _, _, _ => oc False

def force (e : Expr) (d : DE) (p : PE) (w : World) : Prop := (valP e d p).holds w

def Sat (G : Ctx) (d : DE) (p : PE) (w : World) : Prop :=
  ∀ e, e ∈ G.hs → force e d p w

def InterpCtx (G : Ctx) (w : World) : Type := {s : DE × PE // Sat G s.1 s.2 w}

theorem satFuture {G d p u v} (h : Reach u v) (hs : Sat G d p u) : Sat G d p v :=
  fun e he => (valP e d p).mono h (hs e he)

def moveCtx {G u v} (h : Reach u v) (s : InterpCtx G u) : InterpCtx G v :=
  ⟨s.val, satFuture h s.property⟩

def contextDiagram (G : Ctx) : Diagram :=
  ⟨InterpCtx G, moveCtx True.intro, moveCtx True.intro⟩

theorem wfCtx_sound {G : Ctx} (_ : WfCtx G) :
    ∀ {u v}, Reach u v → InterpCtx G u → InterpCtx G v := fun h s => moveCtx h s

theorem satHyp {G d p w P} (hs : Sat G d p w) (hp : force P d p w) : Sat (G.hyp P) d p w := by
  intro e he
  change e ∈ P :: G.hs at he
  rcases List.mem_cons.mp he with h | h
  · cases h
    exact hp
  · exact hs e h

theorem satBD {G d p w} (hs : Sat G d p w) (a : DT) (x : El a) : Sat (G.bd a) (pushD d a x) p w := by
  intro e he
  change e ∈ G.hs.map Expr.wkD at he
  rcases List.mem_map.mp he with ⟨r, hr, h⟩
  cases h
  exact hs r hr

theorem satBP {G d p w} (hs : Sat G d p w) (x : Open) : Sat G.bp d (put x p) w := by
  intro e he
  change e ∈ G.hs.map Expr.wkP at he
  rcases List.mem_map.mp he with ⟨r, hr, h⟩
  cases h
  exact hs r hr

theorem respect_at {b f d p w} (hh : force (Respect b f) d p w) :
    ∀ x y, Rel x y → run f (.arr .bits b) d x = run f (.arr .bits b) d y := by
  intro x y hxy
  let dxy := pushD (pushD d .bits x) .bits y
  have e : run (.fst (.v 1)) .bool dxy = run (.fst (.v 0)) .bool dxy := by
    simpa only [dxy, run, pushD, put, coeSelf, Rel] using hxy
  have k := hh x y w (reachRefl w) e
  simpa only [force, valP, oc, run, coeSelf, pushD, put, pop] using k

def interpProof (_ : Expr) : Unit := ()

def SemTy (d : DE) (p : PE) (w : World) (e : Expr) : Ty → Prop
  | .data a => Good e a d
  | .prop => True
  | .proof P => force P d p w

def SemEq (d : DE) (p : PE) (w : World) (x y : Expr) : Ty → Prop
  | .data a => run x a d = run y a d
  | .prop => valP x d p = valP y d p
  | .proof P => force P d p w ∧ interpProof x = interpProof y

def Valid : Jud → Prop
  | .ty G e A => ∀ d p w, Sat G d p w → SemTy d p w e A
  | .eq G x y A => ∀ d p w, Sat G d p w → SemEq d p w x y A

-- One induction over the disjoint sum of typing and equality judgments.
theorem joint_sound {j : Jud} (h : Deriv j) : Valid j := by
  induction h with
  | dv _ => exact fun _ _ _ _ => True.intro
  | dt => exact fun _ _ _ _ => rfl
  | df => exact fun _ _ _ _ => rfl
  | dpair _ _ ix iy => exact fun d p w hs => ⟨rfl, ix d p w hs, iy d p w hs⟩
  | dfst _ ix => exact fun d p w hs => ⟨rfl, ix d p w hs⟩
  | @dlam G a b t _ it =>
    exact fun d p w hs => ⟨rfl, fun x => it (pushD d a x) p w (satBD hs a x)⟩
  | dap _ _ iF ix => exact fun d p w hs => ⟨rfl, iF d p w hs, ix d p w hs⟩
  | @dsub G a b t x _ _ it ix =>
    intro d p w hs
    exact ⟨it (pushD d a (run x a d)) p w (satBD hs a (run x a d)), ix d p w hs⟩
  | @dwk G a b x _ ix =>
    intro d p w hs
    apply ix (pop d) p w
    intro e he
    exact hs (.wkD e) (List.mem_map.mpr ⟨e, he, rfl⟩)
  | dif _ _ _ ic it iF => exact fun d p w hs => ⟨ic d p w hs, it d p w hs, iF d p w hs⟩
  | dmk _ ix => exact fun d p w hs => ⟨rfl, ix d p w hs⟩
  | @dlift G b f h q _ _ _ it ih iq =>
    intro d p w hs
    exact ⟨rfl, it d p w hs, iq d p w hs,
      respect_at (b := b) (f := f) (d := d) (p := p) (w := w) (ih d p w hs)⟩
  | pv _ => exact fun _ _ _ _ => True.intro
  | pbot => exact fun _ _ _ _ => True.intro
  | por _ _ _ _ => exact fun _ _ _ _ => True.intro
  | pimp _ _ _ _ => exact fun _ _ _ _ => True.intro
  | pallP _ _ => exact fun _ _ _ _ => True.intro
  | pallD _ _ => exact fun _ _ _ _ => True.intro
  | pexD _ _ => exact fun _ _ _ _ => True.intro
  | peqd _ _ _ _ => exact fun _ _ _ _ => True.intro
  | peqp _ _ _ _ => exact fun _ _ _ _ => True.intro
  | pif _ _ _ _ _ _ => exact fun _ _ _ _ => True.intro
  | psubD _ _ _ _ => exact fun _ _ _ _ => True.intro
  | psubP _ _ _ _ => exact fun _ _ _ _ => True.intro
  | pwkD _ _ => exact fun _ _ _ _ => True.intro
  | pwkP _ _ => exact fun _ _ _ _ => True.intro
  | pqMethod _ _ => exact fun _ _ _ _ => True.intro
  | hv h => exact fun _ _ _ hs => hs _ (Slot.mem h)
  | hbot _ _ ie _ => exact fun d p w hs => False.elim (ie d p w hs)
  | hinl _ _ ie _ => exact fun d p w hs => Or.inl (ie d p w hs)
  | hinr _ _ _ ie => exact fun d p w hs => Or.inr (ie d p w hs)
  | horE _ _ _ ie iF iG =>
    intro d p w hs
    rcases ie d p w hs with h | h
    · exact iF d p w (satHyp hs h)
    · exact iG d p w (satHyp hs h)
  | habsH _ _ _ ie =>
    exact fun d p w hs v hv hp => ie d p v (satHyp (satFuture hv hs) hp)
  | huseH _ _ ie iF => exact fun d p w hs => ie d p w hs w (reachRefl w) (iF d p w hs)
  | habsP _ ie => exact fun d p w hs x => ie d (put x p) w (satBP hs x)
  | @huseP G P Q e _ _ ie _ => exact fun d p w hs => ie d p w hs (valP Q d p)
  | @habsD G a P e _ ie => exact fun d p w hs x => ie (pushD d a x) p w (satBD hs a x)
  | @huseD G a P e x _ _ ie _ => exact fun d p w hs => ie d p w hs (run x a d)
  | @hexI G a P x e _ _ _ ie => exact fun d p w hs => ⟨run x a d, ie d p w hs⟩
  | @hexE G a P R e k _ _ ie ik =>
    intro d p w hs
    rcases ie d p w hs with ⟨x, hx⟩
    exact ik (pushD d a x) p w (satHyp (satBD hs a x) hx)
  | heqR _ _ => exact fun _ _ _ _ => rfl
  | @heqE G a P x y h e _ _ _ _ ih ie =>
    intro d p w hs
    have he : run x a d = run y a d := ih d p w hs
    have hx : force P (pushD d a (run x a d)) p w := ie d p w hs
    change force P (pushD d a (run y a d)) p w
    rw [← he]
    exact hx
  | hpx _ _ iF iG =>
    exact fun d p w hs v hv => ⟨iF d p w hs v hv, iG d p w hs v hv⟩
  | @hqs G x y h _ _ _ _ _ ih =>
    intro d p w hs
    have hh := ih d p w hs
    have r : Rel (run x .bits d) (run y .bits d) := by
      simpa only [SemTy, force, valP, oc, run, coeSelf, Rel] using hh
    simpa only [SemTy, force, valP, oc, run, coeSelf] using Quot.sound r
  | @hqi G P k q _ _ _ _ ik _ =>
    intro d p w hs
    have hm : ∀ x : Bits, force P (pushD d .quot (Quot.mk Rel x)) p w := ik d p w hs
    exact Quot.ind (motive := fun z => force P (pushD d .quot z) p w) hm (run q .quot d)
  | @conv G e P Q _ _ ie iq =>
    intro d p w hs
    have he : valP P d p = valP Q d p := iq d p w hs
    change (valP Q d p).holds w
    rw [← he]
    exact ie d p w hs
  | @erefl G e A _ ih =>
    intro d p w hs
    cases A with
    | data a => rfl
    | prop => rfl
    | proof P => exact ⟨ih d p w hs, rfl⟩
  | @esym G x y A _ ih =>
    intro d p w hs
    cases A with
    | data a => exact Eq.symm (ih d p w hs)
    | prop => exact Eq.symm (ih d p w hs)
    | proof P => exact ⟨(ih d p w hs).1, rfl⟩
  | @etrans G x y z A _ _ ix iy =>
    intro d p w hs
    cases A with
    | data a => exact Eq.trans (ix d p w hs) (iy d p w hs)
    | prop => exact Eq.trans (ix d p w hs) (iy d p w hs)
    | proof P => exact ⟨(ix d p w hs).1, rfl⟩
  | beta _ _ _ _ =>
    intro d p w hs
    simp only [SemEq, run, coeSelf]
  | iotaDT _ _ _ _ =>
    intro d p w hs
    simp only [SemEq, run, coeSelf]
  | iotaDF _ _ _ _ =>
    intro d p w hs
    simp only [SemEq, run, coeSelf]
  | iotaPT _ _ _ _ =>
    intro d p w hs
    simp only [SemEq, valP, run, coeSelf]
  | iotaPF _ _ _ _ =>
    intro d p w hs
    simp only [SemEq, valP, run, coeSelf]
  | @iotaQ G b f h x _ _ _ _ ih _ =>
    intro d p w hs
    have r := respect_at (b := b) (f := f) (d := d) (p := p) (w := w) (ih d p w hs)
    simp only [SemEq, run, coeSelf]
    exact r ((run x .bits d).1, false) (run x .bits d) rfl
  | irrel _ _ _ _ ix _ => exact fun d p w hs => ⟨ix d p w hs, rfl⟩
  | congAp _ _ iF ix =>
    intro d p w hs
    have hf := iF d p w hs
    have hx := ix d p w hs
    simp only [SemEq] at hf hx
    simp only [SemEq, run, coeSelf]
    rw [hf, hx]
  | congOr _ _ ix iy =>
    intro d p w hs
    have h1 := ix d p w hs
    have h2 := iy d p w hs
    simp only [SemEq] at h1 h2
    simp only [SemEq, valP]
    rw [h1, h2]

theorem hasType_sound {G e A} (h : HasType G e A) :
    ∀ d p w, Sat G d p w → SemTy d p w e A := joint_sound h

theorem defEq_sound {G x y A} (h : DefEq G x y A) :
    ∀ d p w, Sat G d p w → SemEq d p w x y A := joint_sound h

theorem data_graph_sound {G e a} (h : HasType G e (.data a))
    {d p w} (hs : Sat G d p w) : ∃ x, InterpTm e a d x :=
  ⟨run e a d, hasType_sound h d p w hs, rfl⟩

def neg (P : Expr) : Expr := .imp P .bot
def EM : Expr := .allP (.disj (.pv 0) (neg (.pv 0)))
def WLEM : Expr := .allP (.disj (neg (.pv 0)) (neg (neg (.pv 0))))

-- The two proposition binders give the rows at true and false, respectively.
def BoolComp : Expr :=
  .allP (.allP (.exD (.arr .bool .bool) (.allD .bool
    (.eqp (.pif (.v 0) (.pv 1) (.pv 0))
      (.eqd .bool (.ap .bool .bool (.v 1) (.v 0)) .tt)))))

theorem EM_formed : HasType Ctx.empty EM .prop := by
  unfold EM neg
  exact Deriv.pallP (Deriv.por (Deriv.pv (by decide)) (Deriv.pimp (Deriv.pv (by decide)) Deriv.pbot))

theorem WLEM_formed : HasType Ctx.empty WLEM .prop := by
  unfold WLEM neg
  exact Deriv.pallP (Deriv.por (Deriv.pimp (Deriv.pv (by decide)) Deriv.pbot)
    (Deriv.pimp (Deriv.pimp (Deriv.pv (by decide)) Deriv.pbot) Deriv.pbot))

theorem BoolComp_formed : HasType Ctx.empty BoolComp .prop := by
  unfold BoolComp
  exact Deriv.pallP (Deriv.pallP (Deriv.pexD (Deriv.pallD
    (Deriv.peqp (Deriv.pif (Deriv.dv Slot.here) (Deriv.pv (by decide)) (Deriv.pv (by decide)))
      (Deriv.peqd (Deriv.dap (Deriv.dv (Slot.next Slot.here)) (Deriv.dv Slot.here)) Deriv.dt)))))

def splitOpen : Open :=
  ⟨fun w => match w with
    | .left => True
    | _ => False,
   by
     intro u v h k
     cases u <;> cases v <;> simp_all [Reach]⟩

def d0 : DE := fun _ a => zeroD a
def p0 : PE := fun _ => oc False

theorem satEmpty (d : DE) (p : PE) (w : World) : Sat Ctx.empty d p w := by
  intro e he
  cases he

theorem no_EM {t : Expr} (ht : HasType Ctx.empty t (.proof EM)) : False := by
  have h : force EM d0 p0 .root := hasType_sound ht d0 p0 .root (satEmpty _ _ _)
  change ∀ P : Open, P.holds .root ∨ (∀ v, Reach .root v → P.holds v → False) at h
  rcases h splitOpen with hp | hn
  · exact hp
  · exact hn .left True.intro True.intro

theorem no_WLEM {t : Expr} (ht : HasType Ctx.empty t (.proof WLEM)) : False := by
  have h : force WLEM d0 p0 .root := hasType_sound ht d0 p0 .root (satEmpty _ _ _)
  change ∀ P : Open, (∀ v, Reach .root v → P.holds v → False) ∨
    (∀ v, Reach .root v → (∀ u, Reach v u → P.holds u → False) → False) at h
  rcases h splitOpen with hn | hnn
  · exact hn .left True.intro True.intro
  · apply hnn .right True.intro
    intro u hu hp
    cases u <;> simp_all [Reach, splitOpen]

theorem no_BoolComp {t : Expr} (ht : HasType Ctx.empty t (.proof BoolComp)) : False := by
  have h : force BoolComp d0 p0 .root := hasType_sound ht d0 p0 .root (satEmpty _ _ _)
  change ∀ P Q : Open, ∃ f : Bool → Bool, ∀ b : Bool, ∀ v, Reach .root v →
    ((match b with | true => P | false => Q).holds v ↔ f b = true) at h
  rcases h splitOpen splitOpen with ⟨f, hf⟩
  have hr := hf true .root True.intro
  have hl := hf true .left True.intro
  cases he : f true with
  | false =>
    have bad : f true = true := hl.mp True.intro
    rw [he] at bad
    cases bad
  | true => exact hr.mpr he

end ForkPacket

#print axioms ForkPacket.local_propext
#print axioms ForkPacket.rep_lift
#print axioms ForkPacket.quotient_collapses_second_bit
#print axioms ForkPacket.quotient_separates_first_bit
#print axioms ForkPacket.interpTm_unique
#print axioms ForkPacket.interp_lift_is_quot_lift
#print axioms ForkPacket.wfCtx_sound
#print axioms ForkPacket.joint_sound
#print axioms ForkPacket.hasType_sound
#print axioms ForkPacket.defEq_sound
#print axioms ForkPacket.data_graph_sound
#print axioms ForkPacket.no_EM
#print axioms ForkPacket.no_WLEM
#print axioms ForkPacket.no_BoolComp
