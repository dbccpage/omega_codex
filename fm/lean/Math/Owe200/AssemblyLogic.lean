import Owe200.AssemblyQuotient

namespace Owe200.Assembly

open Program
universe u v

def inputs : Obj.{0} where
  El := Program
  realizes r e := r = e
  covered e := ⟨e, rfl⟩

def bits : Obj.{0} where
  El := Bool
  realizes r b := r = .bit b
  covered b := ⟨.bit b, rfl⟩

def bitCase {Γ : Obj.{u}} (B : Γ.El → Bool → Obj.{v})
    (f : Section Γ (fun γ => B γ false)) (t : Section Γ (fun γ => B γ true)) :
    Section (extend Γ (fun _ => bits)) (fun x => B x.1 x.2) where
  value x := match x.2 with | false => f.value x.1 | true => t.value x.1
  tracked := by
    obtain ⟨e₀, h₀⟩ := f.tracked
    obtain ⟨e₁, h₁⟩ := t.tracked
    refine ⟨.casesBit e₀ e₁, ?_⟩
    rintro ⟨γ, b⟩ _ ⟨r, p, rfl, hr, hp⟩
    change p = .bit b at hp
    subst p
    cases b with
    | false =>
      obtain ⟨y, run, hy⟩ := h₀ γ r hr
      exact ⟨y, .falseCase run, hy⟩
    | true =>
      obtain ⟨y, run, hy⟩ := h₁ γ r hr
      exact ⟨y, .trueCase run, hy⟩

theorem bit_beta {Γ : Obj} (B : Γ.El → Bool → Obj) (f : Section Γ (fun γ => B γ false))
    (t : Section Γ (fun γ => B γ true)) (γ : Γ.El) :
    (bitCase B f t).value ⟨γ, false⟩ = f.value γ ∧ (bitCase B f t).value ⟨γ, true⟩ = t.value γ :=
  ⟨rfl, rfl⟩

def diagonal (e : Program) : Prop := ¬ Runs e e (.bit true)

def graph (n : Program) (b : Bool) : Prop := diagonal n ↔ b = true

/-- A single tracker is run on itself. Determinism identifies the returned
    Boolean even when a different evaluation derivation is supplied. -/
theorem no_readout (f : Hom inputs bits) : ¬ ∀ n, graph n (f.value n) := by
  intro agrees
  obtain ⟨e, he⟩ := f.tracked
  obtain ⟨out, run, output⟩ := he e e rfl
  change out = .bit (f.value e) at output
  have observed : Runs e e (.bit true) ↔ f.value e = true := by
    constructor
    · intro yes; exact Program.bit.inj (output.symm.trans (run.deterministic yes))
    · intro h; rwa [output, h] at run
  have paradox : (¬ Runs e e (.bit true)) ↔ Runs e e (.bit true) :=
    (agrees e).trans observed.symm
  have no : ¬ Runs e e (.bit true) := fun yes => paradox.mpr yes yes
  exact no (paradox.mp no)

def EM : Prop := ∀ p : truthObj.El, p ∨ ¬ p
def WLEM : Prop := ∀ p : truthObj.El, ¬ p ∨ ¬ ¬ p

def BoolComp : Prop := ∀ (A : Obj.{0}) (p : Hom A truthObj), ∃ f : Hom A bits,
  ∀ x, p.value x ↔ f.value x = true

def SectionFor (A B : Obj.{0}) : Prop :=
  ∀ r : Hom A (product B (fun _ => truthObj)),
    (∀ x, ∃ y, (r.value x).value y) →
    (∀ x y z, (r.value x).value y → (r.value x).value z → y = z) →
    ∃ f : Hom A B, ∀ x, (r.value x).value (f.value x)

def UniqueBool : Prop := ∀ A, SectionFor A bits
def Unique : Prop := ∀ A B, SectionFor A B

theorem no_boolComp : ¬ BoolComp := by
  intro comp
  obtain ⟨f, hf⟩ := comp inputs (classify diagonal)
  exact no_readout f hf

/-- Every external relation is represented at the curried predicate type.
    Its output sort has an indiscrete representation of truth values. -/
def relation (A B : Obj) (r : A.El → B.El → Prop) : Hom A (product B (fun _ => truthObj)) :=
  abstract (Γ := A) (A := fun _ => B) (B := fun _ _ => truthObj) (classify fun x => r x.1 x.2)

theorem graph_total_unique (em : EM) (e : Program) :
    ∃ b, graph e b ∧ ∀ c, graph e c → c = b := by
  rcases em (diagonal e) with h | h
  · exact ⟨true, ⟨fun _ => rfl, fun _ => h⟩, fun _ hc => hc.mp h⟩
  · refine ⟨false, ⟨fun p => (h p).elim, fun bad => Bool.noConfusion bad⟩, ?_⟩
    intro c hc
    cases c with
    | false => rfl
    | true => exact (h (hc.mpr rfl)).elim

def graphObj : Obj.{0} where
  El := {p : Program × Bool // graph p.1 p.2}
  realizes r x := r = .pair x.val.1 (.bit x.val.2)
  covered _ := ⟨_, rfl⟩

def graphInput : Hom graphObj inputs :=
  ⟨fun x => x.val.1, ⟨.first, fun _ _ hr => hr ▸ ⟨_, .first, rfl⟩⟩⟩

def graphBit : Hom graphObj bits :=
  ⟨fun x => x.val.2, ⟨.second, fun _ _ hr => hr ▸ ⟨_, .second, rfl⟩⟩⟩

/-- Classical existential truth covers every input. Both projections have
    programs and the bit is constant on each input fiber, but it cannot
    descend to a map on the input assembly. -/
theorem graph_image_obstruction (em : EM) :
    (∀ n, ∃ x, graphInput.value x = n) ∧
    (∀ x y, graphInput.value x = graphInput.value y → graphBit.value x = graphBit.value y) ∧
    ¬ ∃ g : Hom inputs bits, reindex g graphInput = graphBit := by
  refine ⟨fun n => ?_, ?_, ?_⟩
  · obtain ⟨b, hb, _⟩ := graph_total_unique em n
    exact ⟨⟨(n, b), hb⟩, rfl⟩
  · rintro ⟨⟨n, b⟩, hb⟩ ⟨⟨m, c⟩, hc⟩ same
    change n = m at same
    subst m
    obtain ⟨_, _, unique⟩ := graph_total_unique em n
    exact (unique b hb).trans (unique c hc).symm
  · rintro ⟨g, square⟩
    apply no_readout g
    intro n
    obtain ⟨b, hb, _⟩ := graph_total_unique em n
    let x : graphObj.El := ⟨(n, b), hb⟩
    have eq : g.value n = b := congrArg (fun (t : Hom graphObj bits) => t.value x) square
    exact eq.symm ▸ hb

theorem no_uniqueBool (em : EM) : ¬ UniqueBool := by
  intro sections
  let r := relation inputs bits graph
  have total : ∀ e, ∃ b, (r.value e).value b := fun e =>
    (graph_total_unique em e).imp fun _ h => h.1
  have single : ∀ x a b, (r.value x).value a → (r.value x).value b → a = b := by
    intro e a b ha hb
    obtain ⟨_, _, h⟩ := graph_total_unique em e
    exact (h a ha).trans (h b hb).symm
  obtain ⟨f, hf⟩ := sections inputs r total single
  exact no_readout f hf

theorem no_unique (em : EM) : ¬ Unique := fun h => no_uniqueBool em (fun a => h a bits)

theorem wlem (em : EM) : WLEM := by
  intro p
  rcases em p with hp | hn
  · exact .inr (fun hn => hn hp)
  · exact .inl hn

theorem five_on_terms (em : EM) : EM ∧ WLEM ∧ ¬ BoolComp ∧ ¬ UniqueBool ∧ ¬ Unique :=
  ⟨em, wlem em, no_boolComp, no_uniqueBool em, no_unique em⟩

#print axioms bit_beta
#print axioms no_readout
#print axioms no_boolComp
#print axioms graph_total_unique
#print axioms graph_image_obstruction
#print axioms no_uniqueBool
#print axioms no_unique
#print axioms wlem
#print axioms five_on_terms

end Owe200.Assembly
