import Gln.GaussianModel.RationalPoints.Construction.Family.GeneralPoints

noncomputable section
namespace GaussianFoundations.Points.Construction
open Filter
open scoped Kronecker
variable {k : Type} [Field k] [Ground k] {X X' : Type} [Variety k X] [Variety k X'] {ι κ ι' κ' α : Type} {A B : X → Matrix κ ι k} {p : X}

def Rational (A : X → Matrix κ ι k) : Prop := ∀ᶠ p in general X, ∀ a i, RegularAt (A · a i) p

theorem regularAt_act [Finite ι] {u : X → ι → k} (h : ∀ a i, RegularAt (A · a i) p) (h' : ∀ i, RegularAt (u · i) p) (a) :
    RegularAt (fun q => act (A q) (u q) a) p := by
  have := Fintype.ofFinite ι
  simp only [act_apply]; exact .sum _ fun i _ => (h a i).mul (h' i)

theorem regularAt_of_act [Finite ι] (h : ∀ (x : ι → k) a, RegularAt (fun q => act (A q) x a) p) (a i) : RegularAt (A · a i) p := by
  classical
  have := Fintype.ofFinite ι
  simpa [act_eq_mulVec] using h (Pi.single i 1) a

theorem regularAt_scalarComp [Finite ι] [Finite ι'] {B : X → Matrix ι ι' k} (h : ∀ a i, RegularAt (A · a i) p) (h' : ∀ a i, RegularAt (B · a i) p) :
    ∀ a i, RegularAt (fun q => scalarComp (A q) (B q) a i) p :=
  regularAt_of_act fun x => by simpa using regularAt_act h (regularAt_act h' fun i => .const (x i))

namespace Rational

protected theorem const (f : Matrix κ ι k) : Rational fun _ : X => f := .of_forall fun _ _ _ => .const _

theorem of_entries [Finite ι] [Finite κ] (h : ∀ a i, ∃ p, RegularAt (A · a i) p) : Rational A :=
  eventually_all.2 fun a => eventually_all.2 fun i => (h a i).elim fun _ => RegularAt.general

theorem of_regularAt [Finite ι] [Finite κ] (h : ∀ a i, RegularAt (A · a i) p) : Rational A := of_entries fun a i => ⟨p, h a i⟩

theorem of_act [Finite ι] (h : ∀ᶠ p in general X, ∀ (x : ι → k) a, RegularAt (fun q => act (A q) x a) p) : Rational A :=
  h.mono fun _ => regularAt_of_act

theorem of_forms {d b} (h : ∀ a i, IsForm d (A · a i)) (h' : IsForm d b) (n : b p ≠ 0) : Rational fun q => (b q)⁻¹ • A q :=
  (h'.general n).mono fun _ n a i => by simpa [div_eq_inv_mul] using RegularAt.of_forms (h a i) h' n

protected theorem add (h : Rational A) (h' : Rational B) : Rational fun p => A p + B p := (h.and h').mono fun _ h a i => (h.1 a i).add (h.2 a i)
protected theorem sub (h : Rational A) (h' : Rational B) : Rational fun p => A p - B p := (h.and h').mono fun _ h a i => (h.1 a i).sub (h.2 a i)
protected theorem neg (h : Rational A) : Rational fun p => -A p := h.mono fun _ h a i => (h a i).neg

protected theorem smul {f : X → k} (h : Rational A) (r : RegularAt f p) : Rational fun p => f p • A p :=
  (h.and r.general).mono fun _ h a i => h.2.mul (h.1 a i)

protected theorem sum {β : Type*} (s : Finset β) {A : β → X → Matrix κ ι k} (h : ∀ b ∈ s, Rational (A b)) : Rational fun p => ∑ b ∈ s, A b p :=
  (s.eventually_all.2 h).mono fun _ h a i => by simp only [Matrix.sum_apply]; exact .sum _ fun b m => h b m a i

protected theorem mul [Fintype ι] {B : X → Matrix ι ι' k} (h : Rational A) (h' : Rational B) : Rational fun p => A p * B p :=
  (h.and h').mono fun _ h a i => .sum _ fun j _ => (h.1 a j).mul (h.2 j i)

protected theorem transpose (h : Rational A) : Rational fun p => (A p).transpose := h.mono fun _ h a i => h i a
protected theorem submatrix (h : Rational A) (f : κ' → κ) (g : ι' → ι) : Rational fun p => (A p).submatrix f g := h.mono fun _ h _ _ => h ..

protected theorem diagonal [DecidableEq ι] {u : X → ι → k} (h : ∀ᶠ p in general X, ∀ i, RegularAt (u · i) p) : Rational fun p => .diagonal (u p) :=
  h.mono fun _ h a _ => .ite _ (h a) (.const 0)

protected theorem fromRows {B : X → Matrix κ' ι k} (h : Rational A) (h' : Rational B) : Rational fun p => (A p).fromRows (B p) :=
  (h.and h').mono fun _ h => Sum.forall.2 h

protected theorem fromCols {B : X → Matrix κ ι' k} (h : Rational A) (h' : Rational B) : Rational fun p => (A p).fromCols (B p) :=
  (h.and h').mono fun _ h a => Sum.forall.2 ⟨h.1 a, h.2 a⟩

protected theorem fromBlocks {B : X → Matrix κ ι' k} {C : X → Matrix κ' ι k} {D} (a : Rational A) (b : Rational B) (c : Rational C) (d : Rational D) :
    Rational fun p => .fromBlocks (A p) (B p) (C p) (D p) := by simpa using (a.fromCols b).fromRows (c.fromCols d)

protected theorem rational_scalarBlockSum {B : X → Matrix κ' ι' k} (h : Rational A) (h' : Rational B) : Rational fun p => scalarBlockSum₂ (A p) (B p) :=
  h.fromBlocks (.const 0) (.const 0) h'

protected theorem kronecker {B : X → Matrix κ' ι' k} (h : Rational A) (h' : Rational B) : Rational fun p => A p ⊗ₖ B p :=
  (h.and h').mono fun _ h _ _ => (h.1 ..).mul (h.2 ..)

protected theorem comp [Uncountable k] (h : Rational A) {φ : X' → X} (m : Morphism φ) (s : φ.Surjective) : Rational fun p => A (φ p) :=
  ((m.general s).eventually h).mono fun _ h a i => (h a i).comp m

variable [Finite ι] [Finite ι'] [Finite α]

protected theorem rational_scalarComp {B : X → Matrix ι ι' k} (h : Rational A) (h' : Rational B) : Rational fun p => scalarComp (A p) (B p) :=
  (h.and h').mono fun _ h => regularAt_scalarComp h.1 h.2

protected theorem rational_blockSum {A : α → X → Matrix κ ι k} (h : ∀ a, Rational (A a)) : Rational fun p => blockSum₃ (A · p) :=
  of_act <| (eventually_all.2 h).mono fun _ h x a => by simp only [act_scalarPi]; exact regularAt_act (h a.1) (fun i => .const (x (a.1, i))) _

protected theorem kroneckerOneLeft (h : Rational A) : Rational fun p => kroneckerOneLeft α (A p) := .rational_blockSum fun _ => h

protected theorem kroneckerOneRight (h : Rational A) : Rational fun p => kroneckerOneRight α (A p) :=
  of_act <| h.mono fun _ h x a => by simp only [act_kroneckerOneRight]; exact regularAt_act h (fun i => .const (x (i, a.2))) _

end Rational
end GaussianFoundations.Points.Construction
