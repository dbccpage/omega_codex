import Init

/- Model-indexed rule trees. Semantic indices supply the operations of the
   fork model; the constructors of HasType specify the permitted derivations. -/
namespace ForkPacket

inductive World where
  | root | left | right

inductive Reach : World → World → Type where
  | refl (w : World) : Reach w w
  | goL : Reach .root .left
  | goR : Reach .root .right

structure Diagram where
  X : World → Type
  l : X .root → X .left
  r : X .root → X .right

variable {G H K : Diagram}

def resD (G : Diagram) {u v : World} (k : Reach u v) : G.X u → G.X v :=
  match k with
  | .refl _ => fun x => x
  | .goL => G.l
  | .goR => G.r

structure Mor (H G : Diagram) where
  run : (w : World) → H.X w → G.X w
  nl : ∀ g, G.l (run .root g) = run .left (H.l g)
  nr : ∀ g, G.r (run .root g) = run .right (H.r g)

def ident (G : Diagram) : Mor G G := ⟨fun _ g => g, fun _ => rfl, fun _ => rfl⟩

def comp (s : Mor H G) (t : Mor K H) : Mor K G where
  run w g := s.run w (t.run w g)
  nl g := (s.nl _).trans (congrArg (s.run .left) (t.nl g))
  nr g := (s.nr _).trans (congrArg (s.run .right) (t.nr g))

structure Fam (G : Diagram) where
  X : (w : World) → G.X w → Type
  l : (g : G.X .root) → X .root g → X .left (G.l g)
  r : (g : G.X .root) → X .root g → X .right (G.r g)

variable {A B : Fam G}

def fiber (A : Fam G) (g : G.X .root) : Diagram where
  X w := match w with
    | .root => A.X .root g
    | .left => A.X .left (G.l g)
    | .right => A.X .right (G.r g)
  l := A.l g
  r := A.r g

def resF (A : Fam G) {u v : World} (k : Reach u v) :
    (g : G.X u) → A.X u g → A.X v (resD G k g) :=
  match k with
  | .refl _ => fun _ x => x
  | .goL => A.l
  | .goR => A.r

structure Sec {G : Diagram} (A : Fam G) where
  run : (w : World) → (g : G.X w) → A.X w g
  nl : ∀ g, A.l g (run .root g) = run .left (G.l g)
  nr : ∀ g, A.r g (run .root g) = run .right (G.r g)

theorem secNat (t : Sec A) {u v : World} (k : Reach u v) (g : G.X u) :
    resF A k g (t.run u g) = t.run v (resD G k g) := by
  cases k with
  | refl => rfl
  | goL => exact t.nl g
  | goR => exact t.nr g

theorem secExt {s t : Sec A} (e : ∀ w g, s.run w g = t.run w g) : s = t := by
  cases s with
  | mk f fl fr =>
    cases t with
    | mk g gl gr =>
      have h : f = g := funext (fun w => funext (fun a => e w a))
      cases h
      rfl

def extend (A : Fam G) : Diagram where
  X w := Sigma (A.X w)
  l z := ⟨G.l z.1, A.l z.1 z.2⟩
  r z := ⟨G.r z.1, A.r z.1 z.2⟩

def drop (A : Fam G) : Mor (extend A) G :=
  ⟨fun _ z => z.1, fun _ => rfl, fun _ => rfl⟩

def pull (A : Fam G) (s : Mor H G) : Fam H where
  X w g := A.X w (s.run w g)
  l g x := cast (congrArg (A.X .left) (s.nl g)) (A.l (s.run .root g) x)
  r g x := cast (congrArg (A.X .right) (s.nr g)) (A.r (s.run .root g) x)

private theorem moveVal {I : Type} {F : I → Type} (f : (i : I) → F i)
    {i j : I} (h : i = j) : cast (congrArg F h) (f i) = f j := by
  cases h
  rfl

def subT (t : Sec A) (s : Mor H G) : Sec (pull A s) where
  run w g := t.run w (s.run w g)
  nl g := (congrArg (cast (congrArg (A.X .left) (s.nl g))) (t.nl (s.run .root g))).trans
    (moveVal (t.run .left) (s.nl g))
  nr g := (congrArg (cast (congrArg (A.X .right) (s.nr g))) (t.nr (s.run .root g))).trans
    (moveVal (t.run .right) (s.nr g))

def vz (A : Fam G) : Sec (pull A (drop A)) :=
  ⟨fun _ z => z.2, fun _ => rfl, fun _ => rfl⟩

private theorem sigmaPath {I : Type} {F : I → Type} {i j : I}
    {a : F i} {b : F j} (h : i = j) (e : cast (congrArg F h) a = b) :
    (Sigma.mk i a : Sigma F) = Sigma.mk j b := by
  cases h
  cases e
  rfl

def snoc (s : Mor H G) (t : Sec (pull A s)) : Mor H (extend A) where
  run w g := ⟨s.run w g, t.run w g⟩
  nl g := sigmaPath (F := A.X .left) (s.nl g) (t.nl g)
  nr g := sigmaPath (F := A.X .right) (s.nr g) (t.nr g)

def ins (t : Sec A) : Mor G (extend A) where
  run w g := ⟨g, t.run w g⟩
  nl g := congrArg (fun a => (⟨G.l g, a⟩ : (extend A).X .left)) (t.nl g)
  nr g := congrArg (fun a => (⟨G.r g, a⟩ : (extend A).X .right)) (t.nr g)

structure Pred (G : Diagram) where
  run : (w : World) → G.X w → Prop
  nl : ∀ g, run .root g → run .left (G.l g)
  nr : ∀ g, run .root g → run .right (G.r g)

theorem predNat (P : Pred G) {u v : World} (k : Reach u v) (g : G.X u)
    (h : P.run u g) : P.run v (resD G k g) := by
  cases k with
  | refl => exact h
  | goL => exact P.nl g h
  | goR => exact P.nr g h

def pullP (P : Pred G) (s : Mor H G) : Pred H where
  run w g := P.run w (s.run w g)
  nl g h := cast (congrArg (P.run .left) (s.nl g)) (P.nl _ h)
  nr g h := cast (congrArg (P.run .right) (s.nr g)) (P.nr _ h)

def topF : Pred G := ⟨fun _ _ => True, fun _ h => h, fun _ h => h⟩
def botF : Pred G := ⟨fun _ _ => False, fun _ h => h, fun _ h => h⟩

def andF (P Q : Pred G) : Pred G where
  run w g := P.run w g ∧ Q.run w g
  nl g h := ⟨P.nl g h.1, Q.nl g h.2⟩
  nr g h := ⟨P.nr g h.1, Q.nr g h.2⟩

def orF (P Q : Pred G) : Pred G where
  run w g := P.run w g ∨ Q.run w g
  nl g h := Or.elim h (fun p => Or.inl (P.nl g p)) (fun q => Or.inr (Q.nl g q))
  nr g h := Or.elim h (fun p => Or.inl (P.nr g p)) (fun q => Or.inr (Q.nr g q))

def impF (P Q : Pred G) : Pred G where
  run w g := ∀ v (k : Reach w v), P.run v (resD G k g) → Q.run v (resD G k g)
  nl g h := by
    intro v k
    cases k
    exact h .left .goL
  nr g h := by
    intro v k
    cases k
    exact h .right .goR

def notF (P : Pred G) : Pred G := impF P botF

def allF (P : Pred (extend A)) : Pred G where
  run w g := ∀ v (k : Reach w v) (a : A.X v (resD G k g)), P.run v ⟨resD G k g, a⟩
  nl g h := by
    intro v k
    cases k
    exact h .left .goL
  nr g h := by
    intro v k
    cases k
    exact h .right .goR

def exF (P : Pred (extend A)) : Pred G where
  run w g := ∃ a : A.X w g, P.run w ⟨g, a⟩
  nl g h := by
    cases h with
    | intro a ha => exact ⟨A.l g a, P.nl ⟨g, a⟩ ha⟩
  nr g h := by
    cases h with
    | intro a ha => exact ⟨A.r g a, P.nr ⟨g, a⟩ ha⟩

def eqF (s t : Sec A) : Pred G where
  run w g := s.run w g = t.run w g
  nl g e := (s.nl g).symm.trans ((congrArg (A.l g) e).trans (t.nl g))
  nr g e := (s.nr g).symm.trans ((congrArg (A.r g) e).trans (t.nr g))

def Ent (P Q : Pred G) : Prop := ∀ w g, P.run w g → Q.run w g

structure Open where
  truth : World → Prop
  l : truth .root → truth .left
  r : truth .root → truth .right

def PX : World → Type
  | .root => Open
  | .left => Prop
  | .right => Prop

def holds : (w : World) → PX w → Prop
  | .root, p => p.truth .root
  | .left, p => p
  | .right, p => p

def propF (G : Diagram) : Fam G :=
  ⟨fun w _ => PX w, fun _ p => p.truth .left, fun _ p => p.truth .right⟩

def atom (t : Sec (propF G)) : Pred G where
  run w g := holds w (t.run w g)
  nl g h := cast (t.nl g) ((t.run .root g).l h)
  nr g h := cast (t.nr g) ((t.run .root g).r h)

abbrev PE := Nat → Open

def pEnv : Diagram :=
  ⟨fun w => Nat → PX w, fun p i => (p i).truth .left, fun p i => (p i).truth .right⟩

def slot (i : Nat) : Sec (propF pEnv) :=
  ⟨fun _ p => p i, fun _ => rfl, fun _ => rfl⟩

def pv (i : Nat) : Pred pEnv := atom (slot i)

def boolF (G : Diagram) : Fam G := ⟨fun _ _ => Bool, fun _ b => b, fun _ b => b⟩

def lit (b : Bool) : Sec (boolF G) := ⟨fun _ _ => b, fun _ => rfl, fun _ => rfl⟩

private def pick {T : Type} (b : Bool) (t f : T) : T :=
  match b with
  | true => t
  | false => f

def branch (c : Sec (boolF G)) (t f : Sec A) : Sec A where
  run w g := pick (c.run w g) (t.run w g) (f.run w g)
  nl g := by
    change A.l g (pick (c.run .root g) (t.run .root g) (f.run .root g)) =
      pick (c.run .left (G.l g)) (t.run .left (G.l g)) (f.run .left (G.l g))
    have ec : c.run .root g = c.run .left (G.l g) := c.nl g
    rw [← ec]
    cases c.run .root g
    · exact f.nl g
    · exact t.nl g
  nr g := by
    change A.r g (pick (c.run .root g) (t.run .root g) (f.run .root g)) =
      pick (c.run .right (G.r g)) (t.run .right (G.r g)) (f.run .right (G.r g))
    have ec : c.run .root g = c.run .right (G.r g) := c.nr g
    rw [← ec]
    cases c.run .root g
    · exact f.nr g
    · exact t.nr g

structure RootFn {G : Diagram} (A B : Fam G) (g : G.X .root) where
  fr : A.X .root g → B.X .root g
  fl : A.X .left (G.l g) → B.X .left (G.l g)
  fg : A.X .right (G.r g) → B.X .right (G.r g)
  nl : ∀ x, B.l g (fr x) = fl (A.l g x)
  nr : ∀ x, B.r g (fr x) = fg (A.r g x)

def arr (A B : Fam G) : Fam G where
  X w := match w with
    | .root => RootFn A B
    | .left => fun g => A.X .left g → B.X .left g
    | .right => fun g => A.X .right g → B.X .right g
  l _ f := f.fl
  r _ f := f.fg

def ev (A B : Fam G) : (w : World) → (g : G.X w) → (arr A B).X w g → A.X w g → B.X w g
  | .root, _, f, a => f.fr a
  | .left, _, f, a => f a
  | .right, _, f, a => f a

private def lamRun (A B : Fam G) (t : Sec (pull B (drop A))) :
    (w : World) → (g : G.X w) → (arr A B).X w g
  | .root, g => ⟨fun a => t.run .root ⟨g, a⟩,
      fun a => t.run .left ⟨G.l g, a⟩, fun a => t.run .right ⟨G.r g, a⟩,
      fun a => t.nl ⟨g, a⟩, fun a => t.nr ⟨g, a⟩⟩
  | .left, g => fun a => t.run .left ⟨g, a⟩
  | .right, g => fun a => t.run .right ⟨g, a⟩

def lam (t : Sec (pull B (drop A))) : Sec (arr A B) :=
  ⟨lamRun A B t, fun _ => rfl, fun _ => rfl⟩

def ap (f : Sec (arr A B)) (a : Sec A) : Sec B where
  run w g := ev A B w g (f.run w g) (a.run w g)
  nl g := ((f.run .root g).nl _).trans
    ((congrFun (f.nl g) (A.l g (a.run .root g))).trans
      (congrArg (f.run .left (G.l g)) (a.nl g)))
  nr g := ((f.run .root g).nr _).trans
    ((congrFun (f.nr g) (A.r g (a.run .root g))).trans
      (congrArg (f.run .right (G.r g)) (a.nr g)))

def body (f : Sec (arr A B)) : Sec (pull B (drop A)) where
  run w z := ev A B w z.1 (f.run w z.1) z.2
  nl z := ((f.run .root z.1).nl z.2).trans (congrFun (f.nl z.1) (A.l z.1 z.2))
  nr z := ((f.run .root z.1).nr z.2).trans (congrFun (f.nr z.1) (A.r z.1 z.2))

abbrev pairCtx (A : Fam G) := extend (pull A (drop A))
abbrev fstM (A : Fam G) : Mor (pairCtx A) (extend A) := drop (pull A (drop A))

def sndM (A : Fam G) : Mor (pairCtx A) (extend A) :=
  ⟨fun _ z => ⟨z.1.1, z.2⟩, fun _ => rfl, fun _ => rfl⟩

def baseM (A : Fam G) : Mor (pairCtx A) G := comp (drop A) (fstM A)

def qRel (R : Pred (pairCtx A)) (w : World) (g : G.X w) (x y : A.X w g) : Prop :=
  R.run w ⟨⟨g, x⟩, y⟩

def qF (A : Fam G) (R : Pred (pairCtx A)) : Fam G where
  X w g := Quot (qRel R w g)
  l g := Quot.lift (fun a => Quot.mk (qRel R .left (G.l g)) (A.l g a))
    (fun a b h => Quot.sound (R.nl ⟨⟨g, a⟩, b⟩ h))
  r g := Quot.lift (fun a => Quot.mk (qRel R .right (G.r g)) (A.r g a))
    (fun a b h => Quot.sound (R.nr ⟨⟨g, a⟩, b⟩ h))

def mkQ (R : Pred (pairCtx A)) (t : Sec A) : Sec (qF A R) where
  run w g := Quot.mk (qRel R w g) (t.run w g)
  nl g := congrArg (Quot.mk (qRel R .left (G.l g))) (t.nl g)
  nr g := congrArg (Quot.mk (qRel R .right (G.r g))) (t.nr g)

private theorem moveMk (R : Pred (pairCtx A)) {w : World} {g g' : G.X w}
    (e : g = g') (a : A.X w g) :
    cast (congrArg ((qF A R).X w) e) (Quot.mk (qRel R w g) a) =
    Quot.mk (qRel R w g') (cast (congrArg (A.X w) e) a) := by
  cases e
  rfl

def mkAlong (s : Mor H G) (R : Pred (pairCtx A)) (t : Sec (pull A s)) :
    Sec (pull (qF A R) s) where
  run w g := Quot.mk (qRel R w (s.run w g)) (t.run w g)
  nl g := (moveMk R (s.nl g) (A.l (s.run .root g) (t.run .root g))).trans
    (congrArg (Quot.mk (qRel R .left (s.run .left (H.l g)))) (t.nl g))
  nr g := (moveMk R (s.nr g) (A.r (s.run .root g) (t.run .root g))).trans
    (congrArg (Quot.mk (qRel R .right (s.run .right (H.r g)))) (t.nr g))

def mark (R : Pred (pairCtx A)) : Mor (extend A) (extend (qF A R)) where
  run w z := ⟨z.1, Quot.mk (qRel R w z.1) z.2⟩
  nl _ := rfl
  nr _ := rfl

def mark1 (R : Pred (pairCtx A)) : Sec (pull (qF A R) (baseM A)) :=
  ⟨fun w z => Quot.mk (qRel R w z.1.1) z.1.2, fun _ => rfl, fun _ => rfl⟩

def mark2 (R : Pred (pairCtx A)) : Sec (pull (qF A R) (baseM A)) :=
  ⟨fun w z => Quot.mk (qRel R w z.1.1) z.2, fun _ => rfl, fun _ => rfl⟩

def respect (R : Pred (pairCtx A)) (f : Sec (arr A B)) : Pred (pairCtx A) :=
  impF R (eqF (A := pull B (baseM A)) (subT (body f) (fstM A)) (subT (body f) (sndM A)))

def RespectsAt (R : Pred (pairCtx A)) (t : Sec (pull B (drop A))) : Prop :=
  ∀ w (g : G.X w) (x y : A.X w g), qRel R w g x y → t.run w ⟨g, x⟩ = t.run w ⟨g, y⟩

private def qRun (R : Pred (pairCtx A)) (t : Sec (pull B (drop A))) (h : RespectsAt R t)
    (w : World) (z : (extend (qF A R)).X w) : B.X w z.1 :=
  Quot.lift (fun a => t.run w ⟨z.1, a⟩) (h w z.1) z.2

def qRec (R : Pred (pairCtx A)) (t : Sec (pull B (drop A))) (h : RespectsAt R t) :
    Sec (pull B (drop (qF A R))) where
  run := qRun R t h
  nl z := by
    cases z with
    | mk g q =>
      exact @Quot.ind _ (qRel R .root g)
        (fun z' => B.l g (qRun R t h .root ⟨g, z'⟩) =
          qRun R t h .left ⟨G.l g, (qF A R).l g z'⟩)
        (fun a => t.nl ⟨g, a⟩) q
  nr z := by
    cases z with
    | mk g q =>
      exact @Quot.ind _ (qRel R .root g)
        (fun z' => B.r g (qRun R t h .root ⟨g, z'⟩) =
          qRun R t h .right ⟨G.r g, (qF A R).r g z'⟩)
        (fun a => t.nr ⟨g, a⟩) q

def liftQ (R : Pred (pairCtx A)) (f : Sec (arr A B)) (h : Ent topF (respect R f)) :
    Sec (arr (qF A R) B) :=
  lam (qRec R (body f) (fun w g x y e => h w ⟨⟨g, x⟩, y⟩ True.intro w (.refl w) e))

private theorem betaSem (t : Sec (pull B (drop A))) (a : Sec A) :
    ap (lam t) a = subT t (ins a) := by
  apply secExt
  intro w
  cases w <;> intro g <;> rfl

private theorem liftIotaSem (R : Pred (pairCtx A)) (f : Sec (arr A B))
    (h : Ent topF (respect R f)) (a : Sec A) : ap (liftQ R f h) (mkQ R a) = ap f a := by
  apply secExt
  intro w
  cases w <;> intro g <;> rfl

private theorem liftCongSem (R : Pred (pairCtx A)) {f g : Sec (arr A B)}
    (h : Ent topF (respect R f)) (k : Ent topF (respect R g)) (e : f = g) :
    liftQ R f h = liftQ R g k := by
  cases e
  rfl

private theorem qIndSem (R : Pred (pairCtx A)) {U : Pred G} {P : Pred (extend (qF A R))}
    (d : Ent (pullP U (drop A)) (pullP P (mark R))) : Ent U (allF P) := by
  intro w g h v k q
  exact @Quot.ind _ (qRel R v (resD G k g))
    (fun z => P.run v ⟨resD G k g, z⟩)
    (fun a => d v ⟨resD G k g, a⟩ (predNat U k g h)) q

def castSec (e : A = B) (t : Sec A) : Sec B := e ▸ t

inductive J where
  | ty {G : Diagram} (A : Fam G)
  | tm {G : Diagram} {A : Fam G} (t : Sec A)
  | sub {G H : Diagram} (s : Mor H G)
  | fm {G : Diagram} (P : Pred G)
  | pr {G : Diagram} (U P : Pred G)
  | de {G : Diagram} {A : Fam G} (s t : Sec A)
  | fe {G : Diagram} (P Q : Pred G)
  | te {G : Diagram} (A B : Fam G)

inductive HasType : J → Type 1 where
  | tBool {G : Diagram} : HasType (.ty (boolF G))
  | tProp {G : Diagram} : HasType (.ty (propF G))
  | tArr {G : Diagram} {A B : Fam G} :
      HasType (.ty A) → HasType (.ty B) → HasType (.ty (arr A B))
  | tQuot {G : Diagram} {A : Fam G} {R : Pred (pairCtx A)} :
      HasType (.ty A) → HasType (.fm R) → HasType (.ty (qF A R))
  | tSub {G H : Diagram} {A : Fam G} {s : Mor H G} :
      HasType (.ty A) → HasType (.sub s) → HasType (.ty (pull A s))
  | sId {G : Diagram} : HasType (.sub (ident G))
  | sComp {G H K : Diagram} {s : Mor H G} {t : Mor K H} :
      HasType (.sub s) → HasType (.sub t) → HasType (.sub (comp s t))
  | sDrop {G : Diagram} {A : Fam G} : HasType (.ty A) → HasType (.sub (drop A))
  | sIns {G : Diagram} {A : Fam G} {t : Sec A} : HasType (.tm t) → HasType (.sub (ins t))
  | sMark {G : Diagram} {A : Fam G} {R : Pred (pairCtx A)} :
      HasType (.ty A) → HasType (.fm R) → HasType (.sub (mark R))
  | vZero {G : Diagram} {A : Fam G} : HasType (.ty A) → HasType (.tm (vz A))
  | vSub {G H : Diagram} {A : Fam G} {t : Sec A} {s : Mor H G} :
      HasType (.tm t) → HasType (.sub s) → HasType (.tm (subT t s))
  | vLit {G : Diagram} (b : Bool) : HasType (.tm (lit (G := G) b))
  | vBool {G : Diagram} {A : Fam G} {c : Sec (boolF G)} {t f : Sec A} :
      HasType (.tm c) → HasType (.tm t) → HasType (.tm f) → HasType (.tm (branch c t f))
  | vLam {G : Diagram} {A B : Fam G} {t : Sec (pull B (drop A))} :
      HasType (.ty A) → HasType (.ty B) → HasType (.tm t) → HasType (.tm (lam t))
  | vAp {G : Diagram} {A B : Fam G} {f : Sec (arr A B)} {t : Sec A} :
      HasType (.tm f) → HasType (.tm t) → HasType (.tm (ap f t))
  | vMk {G : Diagram} {A : Fam G} {R : Pred (pairCtx A)} {t : Sec A} :
      HasType (.fm R) → HasType (.tm t) → HasType (.tm (mkQ R t))
  | vMkAlong {G H : Diagram} {A : Fam G} (s : Mor H G) (R : Pred (pairCtx A))
      {t : Sec (pull A s)} :
      HasType (.sub s) → HasType (.fm R) → HasType (.tm t) → HasType (.tm (mkAlong s R t))
  | vLift {G : Diagram} {A B : Fam G} {R : Pred (pairCtx A)} {f : Sec (arr A B)}
      (h : Ent topF (respect R f)) : HasType (.fm R) → HasType (.tm f) →
      HasType (.pr topF (respect R f)) → HasType (.tm (liftQ R f h))
  | vConv {G : Diagram} {A B : Fam G} {t : Sec A} (h : A = B) :
      HasType (.te A B) → HasType (.tm t) → HasType (.tm (castSec h t))
  | fTop {G : Diagram} : HasType (.fm (topF (G := G)))
  | fBot {G : Diagram} : HasType (.fm (botF (G := G)))
  | fSlot (i : Nat) : HasType (.fm (pv i))
  | fAtom {G : Diagram} {t : Sec (propF G)} : HasType (.tm t) → HasType (.fm (atom t))
  | fEq {G : Diagram} {A : Fam G} {s t : Sec A} :
      HasType (.tm s) → HasType (.tm t) → HasType (.fm (eqF s t))
  | fAnd {G : Diagram} {P Q : Pred G} : HasType (.fm P) → HasType (.fm Q) → HasType (.fm (andF P Q))
  | fOr {G : Diagram} {P Q : Pred G} : HasType (.fm P) → HasType (.fm Q) → HasType (.fm (orF P Q))
  | fImp {G : Diagram} {P Q : Pred G} : HasType (.fm P) → HasType (.fm Q) → HasType (.fm (impF P Q))
  | fAll {G : Diagram} {A : Fam G} {P : Pred (extend A)} :
      HasType (.ty A) → HasType (.fm P) → HasType (.fm (allF P))
  | fEx {G : Diagram} {A : Fam G} {P : Pred (extend A)} :
      HasType (.ty A) → HasType (.fm P) → HasType (.fm (exF P))
  | fSub {G H : Diagram} {P : Pred G} {s : Mor H G} :
      HasType (.fm P) → HasType (.sub s) → HasType (.fm (pullP P s))
  | pHyp {G : Diagram} {P : Pred G} : HasType (.fm P) → HasType (.pr P P)
  | pTop {G : Diagram} {U : Pred G} : HasType (.fm U) → HasType (.pr U topF)
  | pFalse {G : Diagram} {U P : Pred G} : HasType (.pr U botF) → HasType (.fm P) → HasType (.pr U P)
  | pAnd {G : Diagram} {U P Q : Pred G} :
      HasType (.pr U P) → HasType (.pr U Q) → HasType (.pr U (andF P Q))
  | pAndL {G : Diagram} {U P Q : Pred G} : HasType (.pr U (andF P Q)) → HasType (.pr U P)
  | pAndR {G : Diagram} {U P Q : Pred G} : HasType (.pr U (andF P Q)) → HasType (.pr U Q)
  | pOrL {G : Diagram} {U P Q : Pred G} : HasType (.pr U P) → HasType (.fm Q) → HasType (.pr U (orF P Q))
  | pOrR {G : Diagram} {U P Q : Pred G} : HasType (.fm P) → HasType (.pr U Q) → HasType (.pr U (orF P Q))
  | pOrE {G : Diagram} {U P Q S : Pred G} : HasType (.pr U (orF P Q)) →
      HasType (.pr (andF U P) S) → HasType (.pr (andF U Q) S) → HasType (.pr U S)
  | pImpI {G : Diagram} {U P Q : Pred G} : HasType (.pr (andF U P) Q) → HasType (.pr U (impF P Q))
  | pImpE {G : Diagram} {U P Q : Pred G} :
      HasType (.pr U (impF P Q)) → HasType (.pr U P) → HasType (.pr U Q)
  | pAllI {G : Diagram} {A : Fam G} {U : Pred G} {P : Pred (extend A)} :
      HasType (.ty A) → HasType (.pr (pullP U (drop A)) P) → HasType (.pr U (allF P))
  | pAllE {G : Diagram} {A : Fam G} {U : Pred G} {P : Pred (extend A)} (t : Sec A) :
      HasType (.pr U (allF P)) → HasType (.tm t) → HasType (.pr U (pullP P (ins t)))
  | pExI {G H : Diagram} {A : Fam G} {U : Pred H} {P : Pred (extend A)}
      (s : Mor H G) (t : Sec (pull A s)) : HasType (.sub s) → HasType (.tm t) → HasType (.fm P) →
      HasType (.pr U (pullP P (snoc s t))) → HasType (.pr U (pullP (exF P) s))
  | pExE {G : Diagram} {A : Fam G} {U Q : Pred G} {P : Pred (extend A)} :
      HasType (.pr U (exF P)) → HasType (.pr (andF (pullP U (drop A)) P) (pullP Q (drop A))) →
      HasType (.pr U Q)
  | pRefl {G : Diagram} {A : Fam G} {U : Pred G} {t : Sec A} :
      HasType (.tm t) → HasType (.pr U (eqF t t))
  | pSub {G H : Diagram} {U P : Pred G} {s : Mor H G} :
      HasType (.sub s) → HasType (.pr U P) → HasType (.pr (pullP U s) (pullP P s))
  | pConv {G : Diagram} {U P Q : Pred G} :
      HasType (.fe P Q) → HasType (.pr U P) → HasType (.pr U Q)
  | pQSound {G : Diagram} {A : Fam G} {R : Pred (pairCtx A)} :
      HasType (.ty A) → HasType (.fm R) → HasType (.pr R (eqF (mark1 R) (mark2 R)))
  | pQInd {G : Diagram} {A : Fam G} {U : Pred G} (R : Pred (pairCtx A)) {P : Pred (extend (qF A R))} :
      HasType (.ty A) → HasType (.fm R) → HasType (.fm P) →
      HasType (.pr (pullP U (drop A)) (pullP P (mark R))) → HasType (.pr U (allF P))
  | eRefl {G : Diagram} {A : Fam G} {t : Sec A} : HasType (.tm t) → HasType (.de t t)
  | eSym {G : Diagram} {A : Fam G} {s t : Sec A} : HasType (.de s t) → HasType (.de t s)
  | eTrans {G : Diagram} {A : Fam G} {s t u : Sec A} :
      HasType (.de s t) → HasType (.de t u) → HasType (.de s u)
  | eLam {G : Diagram} {A B : Fam G} {s t : Sec (pull B (drop A))} :
      HasType (.de s t) → HasType (.de (lam s) (lam t))
  | eAp {G : Diagram} {A B : Fam G} {f g : Sec (arr A B)} {s t : Sec A} :
      HasType (.de f g) → HasType (.de s t) → HasType (.de (ap f s) (ap g t))
  | eSub {G H : Diagram} {A : Fam G} (s : Mor H G) {t u : Sec A} :
      HasType (.sub s) → HasType (.de t u) → HasType (.de (subT t s) (subT u s))
  | eBool {G : Diagram} {A : Fam G} {c d : Sec (boolF G)} {t u f g : Sec A} :
      HasType (.de c d) → HasType (.de t u) → HasType (.de f g) →
      HasType (.de (branch c t f) (branch d u g))
  | eMk {G : Diagram} {A : Fam G} (R : Pred (pairCtx A)) {t u : Sec A} :
      HasType (.fm R) → HasType (.de t u) → HasType (.de (mkQ R t) (mkQ R u))
  | eMkAlong {G H : Diagram} {A : Fam G} (s : Mor H G) (R : Pred (pairCtx A)) {t u : Sec (pull A s)} :
      HasType (.sub s) → HasType (.fm R) → HasType (.de t u) →
      HasType (.de (mkAlong s R t) (mkAlong s R u))
  | eLift {G : Diagram} {A B : Fam G} (R : Pred (pairCtx A)) {f g : Sec (arr A B)}
      (h : Ent topF (respect R f)) (k : Ent topF (respect R g)) :
      HasType (.fm R) → HasType (.de f g) → HasType (.pr topF (respect R f)) →
      HasType (.pr topF (respect R g)) → HasType (.de (liftQ R f h) (liftQ R g k))
  | eCast {G : Diagram} {A B : Fam G} (h : A = B) {t u : Sec A} :
      HasType (.te A B) → HasType (.de t u) → HasType (.de (castSec h t) (castSec h u))
  | eBeta {G : Diagram} {A B : Fam G} (t : Sec (pull B (drop A))) (a : Sec A) :
      HasType (.tm t) → HasType (.tm a) → HasType (.de (ap (lam t) a) (subT t (ins a)))
  | eTrue {G : Diagram} {A : Fam G} {t f : Sec A} :
      HasType (.tm t) → HasType (.tm f) → HasType (.de (branch (lit true) t f) t)
  | eFalse {G : Diagram} {A : Fam G} {t f : Sec A} :
      HasType (.tm t) → HasType (.tm f) → HasType (.de (branch (lit false) t f) f)
  | eQIota {G : Diagram} {A B : Fam G} (R : Pred (pairCtx A)) (f : Sec (arr A B))
      (h : Ent topF (respect R f)) (a : Sec A) : HasType (.fm R) → HasType (.tm f) →
      HasType (.pr topF (respect R f)) → HasType (.tm a) → HasType (.de (ap (liftQ R f h) (mkQ R a)) (ap f a))
  | efRefl {G : Diagram} {P : Pred G} : HasType (.fm P) → HasType (.fe P P)
  | efSym {G : Diagram} {P Q : Pred G} : HasType (.fe P Q) → HasType (.fe Q P)
  | efTrans {G : Diagram} {P Q S : Pred G} : HasType (.fe P Q) → HasType (.fe Q S) → HasType (.fe P S)
  | efAtom {G : Diagram} {s t : Sec (propF G)} : HasType (.de s t) → HasType (.fe (atom s) (atom t))
  | efEq {G : Diagram} {A : Fam G} {s t u v : Sec A} :
      HasType (.de s t) → HasType (.de u v) → HasType (.fe (eqF s u) (eqF t v))
  | efAnd {G : Diagram} {P Q S T : Pred G} :
      HasType (.fe P Q) → HasType (.fe S T) → HasType (.fe (andF P S) (andF Q T))
  | efOr {G : Diagram} {P Q S T : Pred G} :
      HasType (.fe P Q) → HasType (.fe S T) → HasType (.fe (orF P S) (orF Q T))
  | efImp {G : Diagram} {P Q S T : Pred G} :
      HasType (.fe P Q) → HasType (.fe S T) → HasType (.fe (impF P S) (impF Q T))
  | efAll {G : Diagram} {A : Fam G} {P Q : Pred (extend A)} :
      HasType (.ty A) → HasType (.fe P Q) → HasType (.fe (allF P) (allF Q))
  | efEx {G : Diagram} {A : Fam G} {P Q : Pred (extend A)} :
      HasType (.ty A) → HasType (.fe P Q) → HasType (.fe (exF P) (exF Q))
  | efSub {G H : Diagram} (s : Mor H G) {P Q : Pred G} :
      HasType (.sub s) → HasType (.fe P Q) → HasType (.fe (pullP P s) (pullP Q s))
  | etRefl {G : Diagram} {A : Fam G} : HasType (.ty A) → HasType (.te A A)
  | etSym {G : Diagram} {A B : Fam G} : HasType (.te A B) → HasType (.te B A)
  | etTrans {G : Diagram} {A B C : Fam G} : HasType (.te A B) → HasType (.te B C) → HasType (.te A C)
  | etArr {G : Diagram} {A B C D : Fam G} :
      HasType (.te A B) → HasType (.te C D) → HasType (.te (arr A C) (arr B D))
  | etQuot {G : Diagram} (A : Fam G) {R S : Pred (pairCtx A)} :
      HasType (.ty A) → HasType (.fe R S) → HasType (.te (qF A R) (qF A S))
  | etSub {G H : Diagram} (s : Mor H G) {A B : Fam G} :
      HasType (.sub s) → HasType (.te A B) → HasType (.te (pull A s) (pull B s))

abbrev DT (A : Fam G) := HasType (.ty A)
abbrev Formula (P : Pred G) := HasType (.fm P)

def Natural (t : Sec A) : Prop := ∀ {u v : World} (k : Reach u v) (g : G.X u),
  resF A k g (t.run u g) = t.run v (resD G k g)

def Valid : J → Prop
  | .tm t => Natural t
  | .pr U P => Ent U P
  | .de s t => s = t
  | .fe P Q => P = Q
  | .te A B => A = B
  | _ => True

universe u v w z

private theorem cong2 {S : Sort u} {T : Sort v} {V : Sort w} (f : S → T → V)
    {a b : S} {c d : T} (h : a = b) (k : c = d) : f a c = f b d := by
  cases h
  cases k
  rfl

private theorem cong3 {S : Sort u} {T : Sort v} {V : Sort w} {W : Sort z} (f : S → T → V → W)
    {a b : S} {c d : T} {e g : V} (h : a = b) (k : c = d) (l : e = g) : f a c e = f b d g := by
  cases h
  cases k
  cases l
  rfl

private theorem entConv {U P Q : Pred G} (e : P = Q) (h : Ent U P) : Ent U Q := e ▸ h

theorem joint_sound {j : J} (d : HasType j) : Valid j :=
  match d with
  | .tBool => True.intro
  | .tProp => True.intro
  | .tArr _ _ => True.intro
  | .tQuot _ _ => True.intro
  | .tSub _ _ => True.intro
  | .sId => True.intro
  | .sComp _ _ => True.intro
  | .sDrop _ => True.intro
  | .sIns _ => True.intro
  | .sMark _ _ => True.intro
  | .vZero _ => secNat _
  | .vSub _ _ => secNat _
  | .vLit _ => secNat _
  | .vBool _ _ _ => secNat _
  | .vLam _ _ _ => secNat _
  | .vAp _ _ => secNat _
  | .vMk _ _ => secNat _
  | .vMkAlong _ _ _ _ _ => secNat _
  | .vLift _ _ _ _ => secNat _
  | .vConv _ _ _ => secNat _
  | .fTop => True.intro
  | .fBot => True.intro
  | .fSlot _ => True.intro
  | .fAtom _ => True.intro
  | .fEq _ _ => True.intro
  | .fAnd _ _ => True.intro
  | .fOr _ _ => True.intro
  | .fImp _ _ => True.intro
  | .fAll _ _ => True.intro
  | .fEx _ _ => True.intro
  | .fSub _ _ => True.intro
  | .pHyp _ => fun _ _ h => h
  | .pTop _ => fun _ _ _ => True.intro
  | .pFalse d _ => fun w g h => False.elim (joint_sound d w g h)
  | .pAnd d e => fun w g h => ⟨joint_sound d w g h, joint_sound e w g h⟩
  | .pAndL d => fun w g h => (joint_sound d w g h).1
  | .pAndR d => fun w g h => (joint_sound d w g h).2
  | .pOrL d _ => fun w g h => Or.inl (joint_sound d w g h)
  | .pOrR _ d => fun w g h => Or.inr (joint_sound d w g h)
  | .pOrE d e f => fun w g h => Or.elim (joint_sound d w g h)
      (fun p => joint_sound e w g ⟨h, p⟩) (fun q => joint_sound f w g ⟨h, q⟩)
  | .pImpI d => fun w g h v k p => joint_sound d v (resD _ k g) ⟨predNat _ k g h, p⟩
  | .pImpE d e => fun w g h => joint_sound d w g h w (.refl w) (joint_sound e w g h)
  | .pAllI _ d => fun w g h v k a => joint_sound d v ⟨resD _ k g, a⟩ (predNat _ k g h)
  | .pAllE t d _ => fun w g h => joint_sound d w g h w (.refl w) (t.run w g)
  | .pExI _ t _ _ _ d => fun w g h => ⟨t.run w g, joint_sound d w g h⟩
  | .pExE d e => fun w g h => Exists.elim (joint_sound d w g h)
      (fun a ha => joint_sound e w ⟨g, a⟩ ⟨h, ha⟩)
  | .pRefl _ => fun _ _ _ => rfl
  | .pSub _ d => fun w g h => joint_sound d w _ h
  | .pConv e d => entConv (joint_sound e) (joint_sound d)
  | .pQSound _ _ => fun _ _ e => Quot.sound e
  | .pQInd R _ _ _ d => qIndSem R (joint_sound d)
  | .eRefl _ => rfl
  | .eSym e => Eq.symm (joint_sound e)
  | .eTrans e f => Eq.trans (joint_sound e) (joint_sound f)
  | .eLam e => congrArg lam (joint_sound e)
  | .eAp e f => cong2 ap (joint_sound e) (joint_sound f)
  | .eSub s _ e => congrArg (fun t => subT t s) (joint_sound e)
  | .eBool e f g => cong3 branch (joint_sound e) (joint_sound f) (joint_sound g)
  | .eMk R _ e => congrArg (mkQ R) (joint_sound e)
  | .eMkAlong s R _ _ e => congrArg (mkAlong s R) (joint_sound e)
  | .eLift R h k _ e _ _ => liftCongSem R h k (joint_sound e)
  | .eCast h _ e => congrArg (castSec h) (joint_sound e)
  | .eBeta t a _ _ => betaSem t a
  | .eTrue _ _ => secExt (fun _ _ => rfl)
  | .eFalse _ _ => secExt (fun _ _ => rfl)
  | .eQIota R f h a _ _ _ _ => liftIotaSem R f h a
  | .efRefl _ => rfl
  | .efSym e => Eq.symm (joint_sound e)
  | .efTrans e f => Eq.trans (joint_sound e) (joint_sound f)
  | .efAtom e => congrArg atom (joint_sound e)
  | .efEq e f => cong2 eqF (joint_sound e) (joint_sound f)
  | .efAnd e f => cong2 andF (joint_sound e) (joint_sound f)
  | .efOr e f => cong2 orF (joint_sound e) (joint_sound f)
  | .efImp e f => cong2 impF (joint_sound e) (joint_sound f)
  | .efAll _ e => congrArg allF (joint_sound e)
  | .efEx _ e => congrArg exF (joint_sound e)
  | .efSub s _ e => congrArg (fun P => pullP P s) (joint_sound e)
  | .etRefl _ => rfl
  | .etSym e => Eq.symm (joint_sound e)
  | .etTrans e f => Eq.trans (joint_sound e) (joint_sound f)
  | .etArr e f => cong2 arr (joint_sound e) (joint_sound f)
  | .etQuot A _ e => congrArg (qF A) (joint_sound e)
  | .etSub s _ e => congrArg (fun A => pull A s) (joint_sound e)
termination_by structural d

theorem hasType_sound {j : J} (d : HasType j) : Valid j := joint_sound d

inductive EqGoal where
  | data {G : Diagram} {A : Fam G} (s t : Sec A)
  | formula {G : Diagram} (P Q : Pred G)
  | typeEq {G : Diagram} (A B : Fam G)
  | proof {G : Diagram} {U P : Pred G} (s t : HasType (.pr U P))

inductive DefEq : EqGoal → Prop where
  | data {G : Diagram} {A : Fam G} {s t : Sec A} :
      HasType (.tm s) → HasType (.tm t) → HasType (.de s t) → DefEq (.data s t)
  | formula {G : Diagram} {P Q : Pred G} : HasType (.fe P Q) → DefEq (.formula P Q)
  | typeEq {G : Diagram} {A B : Fam G} : HasType (.te A B) → DefEq (.typeEq A B)
  | proofIrrel {G : Diagram} {U P : Pred G} (s t : HasType (.pr U P)) : DefEq (.proof s t)

def EqValid : EqGoal → Prop
  | .data s t => s = t
  | .formula P Q => P = Q
  | .typeEq A B => A = B
  | .proof s t => ∀ w g h, hasType_sound s w g h = hasType_sound t w g h

theorem defEq_sound {j : EqGoal} (d : DefEq j) : EqValid j :=
  match d with
  | .data _ _ e => hasType_sound e
  | .formula e => hasType_sound e
  | .typeEq e => hasType_sound e
  | .proofIrrel _ _ => fun _ _ _ => rfl

/- One proposition binder; the two relation arguments are Bool variables. -/
def emptyD : Diagram := ⟨fun _ => Unit, fun _ => (), fun _ => ()⟩
abbrev PA := propF emptyD
abbrev PG := extend PA
abbrev BA := boolF PG
abbrev BW := pull BA (drop BA)

def p0 : Pred PG := atom (vz PA)

def diacRel : Pred (pairCtx BA) :=
  orF (eqF (subT (vz BA) (fstM BA)) (vz BW))
    (pullP (pullP p0 (drop BA)) (fstM BA))

def baTy : DT BA := .tBool
def bwTy : DT BW := .tSub baTy (.sDrop baTy)
def p0Form : Formula p0 := .fAtom (.vZero (.tProp (G := emptyD)))

def diacRelForm : Formula diacRel :=
  .fOr (.fEq (.vSub (.vZero baTy) (.sDrop bwTy)) (.vZero bwTy))
       (.fSub (.fSub p0Form (.sDrop baTy)) (.sDrop bwTy))

abbrev QA := qF BA diacRel
abbrev SB := pull BA (drop QA)

def qaTy : DT QA := .tQuot baTy diacRelForm
def sbTy : DT SB := .tSub baTy (.sDrop qaTy)

def surjBase : Mor (extend SB) PG := comp (drop QA) (drop SB)

def surjEq : Pred (extend SB) :=
  eqF (mkAlong surjBase diacRel (vz SB)) (subT (vz QA) (drop SB))

def surjEqForm : Formula surjEq :=
  .fEq (.vMkAlong surjBase diacRel (.sComp (.sDrop qaTy) (.sDrop sbTy)) diacRelForm (.vZero sbTy))
       (.vSub (.vZero qaTy) (.sDrop sbTy))

def surjLocal : Pred (extend QA) := exF surjEq

def DiacSurj : Pred emptyD := allF (allF surjLocal)

private def markProof : HasType (.sub (mark diacRel)) := .sMark baTy diacRelForm
private def witnessB : Sec (pull SB (mark diacRel)) := vz BA

private def onMk : HasType (.pr topF (pullP surjLocal (mark diacRel))) :=
  .pExI (P := surjEq) (mark diacRel) witnessB markProof (.vZero baTy) surjEqForm
    (.pRefl (.vSub (.vZero qaTy) markProof))

def diaconescu_surj_derivable : HasType (.pr topF DiacSurj) :=
  .pAllI (A := PA) .tProp
    (.pQInd diacRel (P := surjLocal) baTy diacRelForm (.fEx sbTy surjEqForm) onMk)

def EM : Pred emptyD := allF (orF p0 (notF p0))
def WLEM : Pred emptyD := allF (orF (notF p0) (notF (notF p0)))

def boolTrue : Pred (extend BA) := eqF (vz BA) (lit true)
def boolP : Pred (extend BA) := pullP p0 (drop BA)
def BoolComp : Pred emptyD := allF (exF (andF (impF boolTrue boolP) (impF boolP boolTrue)))

def splitOpen : Open :=
  ⟨fun w => match w with | .root => False | .left => True | .right => False,
    fun h => False.elim h, fun h => h⟩

theorem no_EM (d : HasType (.pr topF EM)) : False := by
  have h := hasType_sound d .root () True.intro .root (.refl .root) splitOpen
  exact Or.elim h (fun p => p) (fun n => n .left .goL True.intro)

theorem no_WLEM (d : HasType (.pr topF WLEM)) : False := by
  have h := hasType_sound d .root () True.intro .root (.refl .root) splitOpen
  refine Or.elim h (fun n => n .left .goL True.intro) ?_
  intro nn
  apply nn .right .goR
  intro v k p
  cases k
  exact p

theorem no_BoolComp (d : HasType (.pr topF BoolComp)) : False := by
  have h := hasType_sound d .root () True.intro .root (.refl .root) splitOpen
  cases h with
  | intro b hb =>
    cases b with
    | false =>
      have e : false = true := hb.2 .left .goL True.intro
      cases e
    | true => exact hb.1 .root (.refl .root) rfl

private theorem diacSeparates (w : World) (g : PG.X w) (h : p0.run w g → False) :
    Quot.mk (qRel diacRel w g) false ≠ Quot.mk (qRel diacRel w g) true := by
  let f : Quot (qRel diacRel w g) → Bool := Quot.lift (fun b => b)
    (fun _ _ e => Or.elim e (fun p => p) (fun p => False.elim (h p)))
  intro e
  have bad : false = true := congrArg f e
  cases bad

theorem split_collapses_left :
    Quot.mk (qRel diacRel .left ⟨(), splitOpen.truth .left⟩) false =
    Quot.mk (qRel diacRel .left ⟨(), splitOpen.truth .left⟩) true :=
  Quot.sound (Or.inr True.intro)

theorem split_separates_root :
    Quot.mk (qRel diacRel .root ⟨(), splitOpen⟩) false ≠
    Quot.mk (qRel diacRel .root ⟨(), splitOpen⟩) true :=
  diacSeparates .root ⟨(), splitOpen⟩ (fun h => h)

theorem split_separates_right :
    Quot.mk (qRel diacRel .right ⟨(), splitOpen.truth .right⟩) false ≠
    Quot.mk (qRel diacRel .right ⟨(), splitOpen.truth .right⟩) true :=
  diacSeparates .right ⟨(), splitOpen.truth .right⟩ (fun h => h)

end ForkPacket

#print axioms ForkPacket.joint_sound
#print axioms ForkPacket.hasType_sound
#print axioms ForkPacket.defEq_sound
#print axioms ForkPacket.diaconescu_surj_derivable
#print axioms ForkPacket.split_collapses_left
#print axioms ForkPacket.split_separates_root
#print axioms ForkPacket.split_separates_right
#print axioms ForkPacket.no_EM
#print axioms ForkPacket.no_WLEM
#print axioms ForkPacket.no_BoolComp
