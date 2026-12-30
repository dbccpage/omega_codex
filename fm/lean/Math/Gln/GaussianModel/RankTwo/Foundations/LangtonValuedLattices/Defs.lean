import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Commensurability
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Defs

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField

variable {K : Lin} [Tensor K] [ValuedField K] {P Q ι κ : Type} [Finite ι] [Finite κ]

namespace ValuedField

def WithinAll (Y : K.Mod ι) (B : P → K.Mod ι) : Prop := ∃ t, ∀ z, twist t Y ≤ B z

@[inherit_doc] scoped infix:50 " ≲ᵤ " => WithinAll

def vanish (M : K.Mod ι) (A : P → K.Sub ι) (m : P → ℝ) (z : P) : K.Mod ι := twist (m z) M ⊔ sub (A z)

namespace WithinAll

variable {M Y Z : K.Mod ι} {B C : P → K.Mod ι} {A : P → K.Sub ι} {m : P → ℝ}

theorem within (h : Y ≲ᵤ B) (z : P) : Y ≲ B z := h.imp fun _ h => h z

protected theorem eventually (h : Y ≲ᵤ B) : ∀ᶠ t in Filter.atTop, ∀ z, twist t Y ≤ B z :=
  h.elim fun t h => (Filter.eventually_ge_atTop t).mono fun _ l z => (twist_le_twist l le_rfl).trans (h z)

theorem exists_pos (h : Y ≲ᵤ B) : ∃ t, 0 < t ∧ ∀ z, twist t Y ≤ B z := ((Filter.eventually_gt_atTop 0).and h.eventually).exists

protected theorem const (h : Y ≲ Z) : Y ≲ᵤ fun _ : P => Z := h.imp fun _ h _ => h

theorem of_within (h : M ≲ᵤ B) (l : Y ≲ M) : Y ≲ᵤ B := by
  obtain ⟨⟨s, h⟩, t, l⟩ := And.intro h l
  exact ⟨s + t, fun z => by rw [← twist_twist]; exact ((twist s).mono l).trans (h z)⟩

protected theorem mono (h : Y ≲ᵤ B) (l : ∀ z, B z ≤ C z) : Y ≲ᵤ C := h.imp fun _ h z => (h z).trans (l z)

theorem sup_left (h : Y ≲ᵤ B) : Y ≲ᵤ fun z => B z ⊔ C z := h.mono fun _ => le_sup_left
theorem sup_right (h : Y ≲ᵤ C) : Y ≲ᵤ fun z => B z ⊔ C z := h.mono fun _ => le_sup_right

protected theorem inf (h : Y ≲ᵤ B) (k : Y ≲ᵤ C) : Y ≲ᵤ fun z => B z ⊓ C z :=
  (h.eventually.and k.eventually).exists.imp fun _ h z => le_inf (h.1 z) (h.2 z)

protected theorem sup (h : Y ≲ᵤ B) (k : Z ≲ᵤ B) : Y ⊔ Z ≲ᵤ B :=
  (h.eventually.and k.eventually).exists.imp fun _ h z => by rw [Hom.map_sup]; exact sup_le (h.1 z) (h.2 z)

protected theorem twist (b : Bdd m) (h : Y ≲ᵤ B) : Y ≲ᵤ fun z => twist (m z) (B z) := by
  obtain ⟨⟨c, b⟩, t, h⟩ := And.intro b h
  exact ⟨c + t, fun z => by rw [← twist_twist]; exact twist_le_twist (le_of_abs_le (b z)) (h z)⟩

protected theorem vanish (b : Bdd m) (h : Y ≲ M) : Y ≲ᵤ vanish M A m := ((WithinAll.const h).twist b).sup_left

protected theorem comp (h : Y ≲ᵤ B) (e : Q → P) : Y ≲ᵤ fun z => B (e z) := h.imp fun _ h _ => h _

protected theorem move (h : Y ≲ᵤ B) (g) : move g Y ≲ᵤ fun z => move g (B z) :=
  h.imp fun _ h z => by rw [← move_twist]; exact (move g).mono (h z)

protected theorem map (h : Y ≲ᵤ B) (f : Mat ι κ) : Y.map f ≲ᵤ fun z => (B z).map f :=
  h.imp fun _ h z => by rw [Hom.map_map]; dsimp only; gcongr; exact h z

protected theorem comap (h : Y ≲ᵤ B) (f : Mat κ ι) : Y.comap f ≲ᵤ fun z => (B z).comap f :=
  h.imp fun _ h z => by rw [Hom.map_comap]; dsimp only; gcongr; exact h z

protected theorem prod {Z : K.Mod κ} {C : P → K.Mod κ} (h : Y ≲ᵤ B) (k : Z ≲ᵤ C) : Y.prod Z ≲ᵤ fun z => (B z).prod (C z) :=
  (h.eventually.and k.eventually).exists.imp fun _ h z => by rw [Lax.map_prod]; dsimp only; gcongr; exacts [h.1 z, h.2 z]

end WithinAll

syntax "within_all" (" [" term,* "]")? : tactic

macro_rules
  | `(tactic| within_all [$ts,*]) => `(tactic| (($[have := $ts:term];*); within_all))
  | `(tactic| within_all) => `(tactic| first
    | with_reducible assumption
    | (with_reducible refine WithinAll.vanish ?_ ?_); fun_prop; within
    | (with_reducible refine WithinAll.of_within (by assumption) ?_); within
    | (with_reducible refine WithinAll.const ?_); within
    | (with_reducible refine WithinAll.twist ?_ ?_); fun_prop; within_all
    | (with_reducible refine WithinAll.inf ?_ ?_) <;> within_all
    | (with_reducible refine WithinAll.sup_left ?_); within_all
    | (with_reducible refine WithinAll.sup_right ?_); within_all
    | (with_reducible refine WithinAll.sup ?_ ?_) <;> within_all
    | (with_reducible refine WithinAll.move ?_ _); within_all
    | fail "within_all could not prove this goal")

example {M Y Z : K.Mod ι} {B C : P → K.Mod ι} {A : P → K.Sub ι} {m : P → ℝ} (b : Bdd m) (h : M ≲ᵤ B) (l : Y ≤ M) :
    Y ⊓ Z ≲ᵤ fun z => C z ⊔ B z ⊓ twist (m z + 1) M ⊓ vanish M A (fun _ => 2) z := by within_all

end ValuedField

namespace Weight

variable (w : Weight P) (θ η Λ : ℝ) (M : K.Mod ι) (A : P → K.Sub ι) (B : P → K.Mod ι) (m : P → ℝ)

def lenShare (Y : K.Mod ι) : ℝ := w fun z => len Y (B z)

open Classical in
def lenKer : K.Mod ι := if h : ∃ Y, IsGreatest {Y | Y ≤ M ∧ w.lenShare B Y = 0} Y then h.choose else ⊥

abbrev deep : K.Mod ι := w.lenKer M (vanish M A m)

def lenHull : ℝ := ⨅ J : {J // J ≤ M ∧ M ≲ J}, len M J.1 + Λ * w.lenShare B J.1

structure IsLenMinimiser (J : K.Mod ι) : Prop where
  le : J ≤ M
  within : M ≲ J
  eq : len M J + Λ * w.lenShare B J = w.lenHull Λ M B

def lengthDeficit : ℝ := Λ * w.lenShare B M - w.lenHull Λ M B

def shareAt (Y : K.Mod ι) : ℝ := w.lenShare (vanish M A fun _ => θ) Y / θ

def hullAt : ℝ := w.lenHull Λ M (vanish M A fun _ => θ) / θ

def deficitAt : ℝ := w.lengthDeficit Λ M (vanish M A fun _ => θ) / θ

def Balanced : Prop := (1 - η) * (Λ * w.share A (span M)) ≤ w.hullAt θ Λ M A

end Weight

def Samp.hullAt (X : Samp K P) (w : Weight P) (θ Λ : ℝ) : ℝ := w.hullAt θ Λ (lat X.source) X.kernel

end RankTwoForms
