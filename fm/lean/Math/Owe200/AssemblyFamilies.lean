import Owe200.AssemblyPrograms

namespace Owe200.Assembly

open Program
universe u v w z

structure Obj where
  El : Type u
  realizes : Program → El → Prop
  covered : ∀ x, ∃ r, realizes r x

def Tracks (Γ : Obj.{u}) (A : Γ.El → Obj.{v}) (e : Program) (t : (x : Γ.El) → (A x).El) : Prop :=
  ∀ x r, Γ.realizes r x → ∃ s, Runs e r s ∧ (A x).realizes s (t x)

/-- A map contains an extensional value and the propositional existence of
    a single program for all supplied realizers. -/
structure Section (Γ : Obj.{u}) (A : Γ.El → Obj.{v}) where
  value (x : Γ.El) : (A x).El
  tracked : ∃ e, Tracks Γ A e value

abbrev Hom (Γ : Obj.{u}) (Δ : Obj.{v}) := Section Γ fun _ => Δ

@[ext] theorem Section.ext {Γ : Obj.{u}} {A : Γ.El → Obj.{v}} {s t : Section Γ A}
    (h : ∀ x, s.value x = t.value x) : s = t := by
  cases s; cases t; congr; exact funext h

def idMap (Γ : Obj) : Hom Γ Γ :=
  ⟨id, .intro .identity (fun _ r hr => ⟨r, .identity, hr⟩)⟩

def reindex {Γ Δ : Obj} {A : Γ.El → Obj} (t : Section Γ A) (σ : Hom Δ Γ) :
    Section Δ (fun d => A (σ.value d)) where
  value d := t.value (σ.value d)
  tracked := by
    obtain ⟨e, he⟩ := t.tracked
    obtain ⟨f, hf⟩ := σ.tracked
    refine ⟨.compose e f, fun d r hr => ?_⟩
    obtain ⟨s, hs, hσ⟩ := hf d r hr
    obtain ⟨b, hb, ht⟩ := he _ s hσ
    exact ⟨b, .compose hs hb, ht⟩

def extend (Γ : Obj.{u}) (A : Γ.El → Obj.{v}) : Obj.{max u v} where
  El := (x : Γ.El) × (A x).El
  realizes p x := ∃ r a, p = .pair r a ∧ Γ.realizes r x.1 ∧ (A x.1).realizes a x.2
  covered x := by
    obtain ⟨r, hr⟩ := Γ.covered x.1
    obtain ⟨a, ha⟩ := (A x.1).covered x.2
    exact ⟨.pair r a, r, a, rfl, hr, ha⟩

def extendSub {Γ Δ : Obj} (σ : Hom Δ Γ) (A : Γ.El → Obj) :
    Hom (extend Δ (fun d => A (σ.value d))) (extend Γ A) where
  value x := ⟨σ.value x.1, x.2⟩
  tracked := by
    obtain ⟨e, he⟩ := σ.tracked
    refine ⟨.pairWith (.compose e .first) .second, ?_⟩
    rintro ⟨d, a⟩ _ ⟨r, p, rfl, hr, hp⟩
    obtain ⟨s, run, hs⟩ := he d r hr
    exact ⟨_, .pairWith (.compose .first run) .second, s, p, rfl, hs, hp⟩

def product (A : Obj.{u}) (B : A.El → Obj.{v}) : Obj.{max u v} where
  El := Section A B
  realizes e f := Tracks A B e f.value
  covered f := f.tracked

variable {Γ : Obj.{u}} {A : Γ.El → Obj.{v}} {B : (γ : Γ.El) → (A γ).El → Obj.{w}}

abbrev Body (Γ : Obj.{u}) (A : Γ.El → Obj.{v}) (B : (γ : Γ.El) → (A γ).El → Obj.{w}) :=
  Section (extend Γ A) (fun x => B x.1 x.2)

private theorem close_body {t : Body Γ A B} {e r γ} (he : Tracks _ _ e t.value)
    (hr : Γ.realizes r γ) : Tracks (A γ) (B γ) (.closure e r) (fun a => t.value ⟨γ, a⟩) := by
  intro a p hp
  obtain ⟨s, hs, out⟩ := he ⟨γ, a⟩ (.pair r p) ⟨r, p, rfl, hr, hp⟩
  exact ⟨s, .closure hs, out⟩

def abstract (t : Body Γ A B) : Section Γ (fun γ => product (A γ) (B γ)) where
  value γ := ⟨fun a => t.value ⟨γ, a⟩, by
    obtain ⟨r, hr⟩ := Γ.covered γ
    obtain ⟨e, he⟩ := t.tracked
    exact ⟨.closure e r, close_body (t := t) he hr⟩⟩
  tracked := by
    obtain ⟨e, he⟩ := t.tracked
    exact ⟨.curry e, fun _ r hr => ⟨.closure e r, .curry, close_body (t := t) he hr⟩⟩

def uncurry (f : Section Γ (fun γ => product (A γ) (B γ))) : Body Γ A B where
  value x := (f.value x.1).value x.2
  tracked := by
    obtain ⟨e, he⟩ := f.tracked
    refine ⟨.compose .applyPair (.pairWith (.compose e .first) .second), ?_⟩
    rintro ⟨γ, a⟩ _ ⟨r, p, rfl, hr, hp⟩
    obtain ⟨g, run, hg⟩ := he γ r hr
    obtain ⟨b, app, hb⟩ := hg a p hp
    exact ⟨b, .compose (.pairWith (.compose .first run) .second) (.applyPair app), hb⟩

theorem product_beta (t : Body Γ A B) : uncurry (abstract t) = t := rfl

theorem product_eta (f : Section Γ (fun γ => product (A γ) (B γ))) : abstract (uncurry f) = f := rfl

theorem abstraction_substitution {Δ : Obj.{z}} (σ : Hom Δ Γ) (t : Body Γ A B) :
    reindex (abstract t) σ = abstract (reindex t (extendSub σ A)) := rfl

/-- An indiscrete assembly lets the same program realize every value. Its
    elements retain their ordinary equality. -/
def indiscrete (X : Type u) : Obj.{u} := ⟨X, fun _ _ => True, fun _ => ⟨.identity, trivial⟩⟩

def classify {Γ : Obj} {X : Type v} (f : Γ.El → X) : Hom Γ (indiscrete X) :=
  ⟨f, .intro (.constant .identity) (fun _ _ _ => ⟨_, .constant, trivial⟩)⟩

def universeObj : Obj.{u+1} := indiscrete Obj.{u}

def truthObj : Obj.{0} := indiscrete Prop

def proofs (p : Prop) : Obj.{0} := indiscrete (PLift p)

theorem proof_irrelevance (p : Prop) (a b : (proofs p).El) : a = b := by
  cases a; cases b; rfl

theorem truth_ext {p q : truthObj.El} (h : p ↔ q) : p = q := propext h

theorem proof_section_iff {Γ : Obj} (p : Γ.El → Prop) :
    Nonempty (Section Γ (fun γ => proofs (p γ))) ↔ ∀ γ, p γ := by
  constructor
  · rintro ⟨s⟩ γ; exact (s.value γ).down
  · intro h
    exact ⟨⟨fun γ => ⟨h γ⟩, .intro (.constant .identity) (fun _ _ _ => ⟨_, .constant, trivial⟩)⟩⟩

/-- Quantification over a small data type returns the same proof-irrelevant
    truth universe, independently of the data universe. -/
def allCode (B : (γ : Γ.El) → (A γ).El → Prop) : Hom Γ truthObj :=
  classify (fun γ => ∀ a, B γ a)

theorem all_code_substitution {Δ : Obj.{z}} (σ : Hom Δ Γ) (p : (γ : Γ.El) → (A γ).El → Prop) :
    reindex (allCode p) σ = allCode (A := fun d => A (σ.value d)) (fun d => p (σ.value d)) := rfl

theorem exists_elim {p : (γ : Γ.El) → (A γ).El → Prop} {q : Γ.El → Prop}
    (major : Section Γ (fun γ => proofs (∃ a, p γ a)))
    (minor : ∀ γ a, p γ a → q γ) : Nonempty (Section Γ (fun γ => proofs (q γ))) :=
  (proof_section_iff q).mpr (fun γ => (major.value γ).down.elim (minor γ))

#print axioms product_beta
#print axioms product_eta
#print axioms abstraction_substitution
#print axioms proof_irrelevance
#print axioms truth_ext
#print axioms proof_section_iff
#print axioms all_code_substitution
#print axioms exists_elim

end Owe200.Assembly
