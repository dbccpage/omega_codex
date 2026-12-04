import Owe200.AssemblyFamilies

namespace Owe200.Assembly

open Program
universe u v w z

/-- A code realizes a quotient class if it already realizes a representative
    in that class. The quotient stores the extensional class alone. -/
def quotient (A : Obj.{u}) (R : A.El → A.El → Prop) : Obj.{u} where
  El := Quot R
  realizes e q := ∃ a, A.realizes e a ∧ Quot.mk R a = q
  covered q := Quot.inductionOn q fun a => by
    obtain ⟨e, he⟩ := A.covered a
    exact ⟨e, a, he, rfl⟩

variable {Γ : Obj.{u}} {A : Γ.El → Obj.{v}}
abbrev Relation {Γ : Obj.{u}} (A : Γ.El → Obj.{v}) := (γ : Γ.El) → (A γ).El → (A γ).El → Prop

def quotFamily (R : Relation A) (γ : Γ.El) := quotient (A γ) (R γ)

def quotMk (R : Relation A) : Hom (extend Γ A) (extend Γ (quotFamily R)) where
  value x := ⟨x.1, Quot.mk _ x.2⟩
  tracked := by
    refine ⟨.identity, ?_⟩
    rintro ⟨γ, a⟩ _ ⟨r, p, rfl, hr, hp⟩
    exact ⟨_, .identity, r, p, rfl, hr, a, hp, rfl⟩

theorem quot_sound (R : Relation A) {γ : Γ.El} {a b : (A γ).El} (h : R γ a b) :
    (quotMk R).value ⟨γ, a⟩ = (quotMk R).value ⟨γ, b⟩ :=
  congrArg (fun q => Sigma.mk γ q) (Quot.sound h)

variable {B : Γ.El → Obj.{w}}
abbrev Invariant (R : Relation A) (f : (γ : Γ.El) → (A γ).El → (B γ).El) :=
  ∀ γ a b, R γ a b → f γ a = f γ b

def descended (R : Relation A) (f : (γ : Γ.El) → (A γ).El → (B γ).El) (h : Invariant R f)
    (x : (extend Γ (quotFamily R)).El) : (B x.1).El := Quot.lift (f x.1) (h x.1) x.2

/-- The original program operates on exactly the same pair of input codes.
    The representative is unpacked only to prove that its output realizes
    the value of the descended function. -/
theorem same_tracker (R : Relation A) (f : (γ : Γ.El) → (A γ).El → (B γ).El) (h : Invariant R f)
    {e : Program} (hf : Tracks (extend Γ A) (fun x => B x.1) e (fun x => f x.1 x.2)) :
    Tracks (extend Γ (quotFamily R)) (fun x => B x.1) e (descended R f h) := by
  rintro ⟨γ, q⟩ _ ⟨r, p, rfl, hr, a, hp, eq⟩
  change Quot.mk (R γ) a = q at eq
  obtain ⟨out, run, ok⟩ := hf ⟨γ, a⟩ _ ⟨r, p, rfl, hr, hp⟩
  refine ⟨out, run, ?_⟩
  change (B γ).realizes out (Quot.lift (f γ) (h γ) q)
  rw [← eq]
  exact ok

def lift (R : Relation A) (f : Section (extend Γ A) (fun x => B x.1))
    (h : Invariant R (fun γ a => f.value ⟨γ, a⟩)) :
    Section (extend Γ (quotFamily R)) (fun x => B x.1) where
  value := descended R (fun γ a => f.value ⟨γ, a⟩) h
  tracked := f.tracked.imp fun _ he => same_tracker R _ h he

theorem lift_beta (R : Relation A) (f : Section (extend Γ A) (fun x => B x.1))
    (h : Invariant R (fun γ a => f.value ⟨γ, a⟩)) :
    reindex (lift R f h) (quotMk R) = f := rfl

theorem lift_substitution {Δ : Obj.{z}} (σ : Hom Δ Γ)
    (R : Relation A) (f : Section (extend Γ A) (fun x => B x.1))
    (h : Invariant R (fun γ a => f.value ⟨γ, a⟩)) :
    reindex (lift R f h) (extendSub σ (quotFamily R)) =
      lift (A := fun d => A (σ.value d)) (B := fun d => B (σ.value d)) (fun d => R (σ.value d))
        (reindex f (extendSub σ A)) (fun d => h (σ.value d)) := rfl

/-- At a constructor, code-valued quotient elimination preserves both the
    carrier and its realizability relation definitionally. -/
theorem decode_at_constructor (R : Relation A) (C : (γ : Γ.El) → (A γ).El → Obj.{w})
    (h : ∀ γ a b, R γ a b → C γ a = C γ b) (γ : Γ.El) (a : (A γ).El) (e : Program) (x : (C γ a).El) :
    ((lift (B := fun _ => universeObj.{w}) R (classify (fun p => C p.1 p.2)) h).value
      ⟨γ, Quot.mk _ a⟩).realizes e x ↔ (C γ a).realizes e x := Iff.rfl

/-- The primitive proposition-valued quotient induction uses the same
    erased proof representation in every class, also over open contexts. -/
def quotInd (R : Relation A) (P : (γ : Γ.El) → (quotFamily R γ).El → Prop)
    (minor : Section (extend Γ A) (fun x => proofs (P x.1 (Quot.mk _ x.2)))) :
    Section (extend Γ (quotFamily R)) (fun x => proofs (P x.1 x.2)) where
  value x := ⟨Quot.inductionOn x.2 fun a => (minor.value ⟨x.1, a⟩).down⟩
  tracked := ⟨.constant .identity, fun _ _ _ => ⟨_, .constant, trivial⟩⟩

theorem quot_ind_beta (R : Relation A) (P : (γ : Γ.El) → (quotFamily R γ).El → Prop)
    (minor : Section (extend Γ A) (fun x => proofs (P x.1 (Quot.mk _ x.2)))) :
    reindex (quotInd R P minor) (quotMk R) = minor :=
  Section.ext fun _ => proof_irrelevance _ _ _

/-- At source sort Prop all representatives carry the same erased proof.
    Every program realizes every inhabited class at this sort. -/
theorem prop_class_erased (p : Prop) (R : (proofs p).El → (proofs p).El → Prop)
    (q : (quotient (proofs p) R).El) (e : Program) : (quotient (proofs p) R).realizes e q :=
  Quot.inductionOn q fun a => ⟨a, trivial, rfl⟩

def proofFromClass (p : Prop) (R : (proofs p).El → (proofs p).El → Prop) :
    Hom (quotient (proofs p) R) (proofs p) where
  value q := ⟨Quot.inductionOn q fun a => a.down⟩
  tracked := ⟨.identity, fun _ r _ => ⟨r, .identity, trivial⟩⟩

def classFromProof (p : Prop) (R : (proofs p).El → (proofs p).El → Prop) :
    Hom (proofs p) (quotient (proofs p) R) where
  value a := Quot.mk R a
  tracked := ⟨.identity, fun a r _ => ⟨r, .identity, prop_class_erased p R (Quot.mk R a) r⟩⟩

theorem prop_quotient_roundtrip (p : Prop) (R : (proofs p).El → (proofs p).El → Prop) :
    reindex (proofFromClass p R) (classFromProof p R) = idMap (proofs p) ∧
    reindex (classFromProof p R) (proofFromClass p R) = idMap (quotient (proofs p) R) := by
  refine ⟨Section.ext (fun _ => proof_irrelevance _ _ _), Section.ext (fun q => ?_)⟩
  exact Quot.inductionOn q (fun a => congrArg (Quot.mk R) (proof_irrelevance p _ a))

#print axioms quot_sound
#print axioms same_tracker
#print axioms lift_beta
#print axioms lift_substitution
#print axioms decode_at_constructor
#print axioms quot_ind_beta
#print axioms prop_class_erased
#print axioms prop_quotient_roundtrip

end Owe200.Assembly
