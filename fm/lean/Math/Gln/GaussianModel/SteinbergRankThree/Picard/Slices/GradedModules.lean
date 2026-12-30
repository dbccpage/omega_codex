import Gln.GaussianModel.Foundations.Classes.GraphMaps

namespace SteinbergRankThree.Picard
open GaussianFoundations Finset

variable {κ S : Type} [CommRing S]

structure Graded (sec : (κ → ℕ) → AddSubgroup S) (D : κ → ℕ) where
  L : Lin
  [ranked : Ranked L]
  (top bot : (κ → ℕ) → L.Sub Unit)
  bot_le (a) : bot a ≤ top a
  act (a b : κ → ℕ) : S → L.Map Unit Unit
  act_top {a d b s x} : a + d = b → b ≤ D → s ∈ sec d → x ∈ top a → act a b s x ∈ top b
  act_bot {a d b s x} : a + d = b → b ≤ D → s ∈ sec d → x ∈ bot a → act a b s x ∈ bot b
  act_one {a x} : a ≤ D → x ∈ top a → act a a 1 x = x
  act_add {a d b s t x} : a + d = b → b ≤ D → s ∈ sec d → t ∈ sec d → x ∈ top a → act a b (s + t) x = act a b s x + act a b t x
  act_mul {a d b e c s t x} : a + d = b → b + e = c → c ≤ D → s ∈ sec e → t ∈ sec d → x ∈ top a → act a c (s * t) x = act b c s (act a b t x)

namespace Graded

attribute [instance] ranked

variable {sec : (κ → ℕ) → AddSubgroup S} {D : κ → ℕ} (E : Graded sec D)

def rank (a : κ → ℕ) : ℝ := rk (E.top a) - rk (E.bot a)

def KillsAt (a d : κ → ℕ) (s : S) : Prop := ∀ x ∈ E.top a, E.act a (a + d) s x ∈ E.bot (a + d)

def Kills (d : κ → ℕ) (s : S) : Prop := ∀ a, a + d ≤ D → E.KillsAt a d s

def IsPrime (T : Finset ((κ → ℕ) × S)) (r : ℕ) : Prop := ∀ m : List ((κ → ℕ) × S), m ≠ [] → m.length ≤ r → (∀ s ∈ m, s ∈ T) →
  E.Kills (m.map (·.1)).sum (m.map (·.2)).prod → ∃ s ∈ m, E.Kills s.1 s.2

structure Sub where
  obj : (κ → ℕ) → E.L.Sub Unit
  bot_le (a) : E.bot a ≤ obj a
  le_top (a) : obj a ≤ E.top a
  act_mem {a d b s x} : a + d = b → b ≤ D → s ∈ sec d → x ∈ obj a → E.act a b s x ∈ obj b

variable {E} in
abbrev Sub.graded (A : E.Sub) : Graded sec D :=
  { E with
    top := A.obj
    bot_le := A.bot_le
    act_top := A.act_mem
    act_one l m := E.act_one l (A.le_top _ m)
    act_add e l s t m := E.act_add e l s t (A.le_top _ m)
    act_mul e f l s t m := E.act_mul e f l s t (A.le_top _ m) }

variable {E} in
abbrev Sub.quot (A B : E.Sub) (l : B.obj ≤ A.obj) : Graded sec D := { A.graded with bot := B.obj, bot_le := l, act_bot := B.act_mem }

variable (a d : κ → ℕ) {n : ℕ} (s : Fin n → S)

noncomputable def koszul : E.L.Map (Finset (Fin n) × Unit) (Finset (Fin n) × Unit) :=
  .matrix fun I J => ∑ c ∈ I, if I.erase c = J then (-1 : ℤ) ^ #(I.filter (· < c)) • E.act (a + #J • d) (a + #I • d) (s c) else 0

variable (n) in
noncomputable def chains {L : Lin} (X : (κ → ℕ) → L.Sub Unit) : L.Sub (Finset (Fin n) × Unit) := .pi fun I => X (a + #I • d)

noncomputable def defect : ℝ :=
  exc (chains a d n E.top ⊓ (E.koszul a d s).preimage (chains a d n E.bot)) ((E.koszul a d s).image (chains a d n E.top) ⊔ chains a d n E.bot)

def Exact (ε : ℝ := 0) : Prop := ∀ a, a + n • d ≤ D → E.defect a d s ≤ ε

def Regular [DecidableEq κ] {n : κ → ℕ} (s : ∀ j, Fin (n j) → S) (ε : ℝ := 0) : Prop := ∀ j, E.Exact (Pi.single j 1) (s j) ε

end Graded

end SteinbergRankThree.Picard
