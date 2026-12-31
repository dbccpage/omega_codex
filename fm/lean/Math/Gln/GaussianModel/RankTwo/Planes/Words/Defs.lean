import Gln.GaussianModel.RankTwo.Planes.ColouredLattices.Defs
import Gln.GaussianModel.Foundations.Flag.Defs

noncomputable section
namespace RankTwoForms.Planes.Letters
open GaussianFoundations Maass Lin.Sub Filter
open Codes (Sums)
open scoped BigOperators
variable {τ : Scale} {L K : Lin} [World L] [Ranked K] (W : AllFields τ L) {T α : Type} [Fintype T] {S J : Set Site}

structure IsShade (P : K.Sub Unit → Prop) (I : K.Sub T) (β : T → GaussianFoundations.Flag (K.Sub Unit)) : Prop where
  mem (t r) : P (β t r)
  lawSupportedIn₃ (t) : (β t).LawSupportedIn (.Icc 0 1)
  le {Z : T → K.Sub Unit} : (∀ t, P (Z t)) → sols I Z ≤ 𝔼 t, (β t).meanOn (Z t)
  eq (r) : sols I (β · r) = 𝔼 t, (β t).meanOn (β t r)

def Word.flag (x : Word L T S J) : T → GaussianFoundations.Flag (L.Sub Unit) :=
  @Classical.epsilon _ ⟨fun _ => 0⟩ (IsShade (On S ·) x.sub)

def weight (β : ℝ → K.Sub Unit) (E : K.Sub Unit) : ℝ := ∫ r in 0..1, rk (β r ⊓ E)

section
variable {I : Type} {𝒰 : Ultrafilter I} {v : I → Tests L} (ℒ : ValuedLimit 𝒰 (fun _ => L) v)

abbrev special (X : I → L.Sub Unit) : ℒ.K.Res.Sub Unit := ValuedField.red (ℒ.lim X)

def corr (β : I → GaussianFoundations.Flag (L.Sub Unit)) (E : L.Sub Unit) : ℝ := weight (fun r => special ℒ (β · r)) (special ℒ fun _ => E)
end

variable (L α) in
structure Source where
  Bounded : α → Prop
  Size : α → ℝ → Prop
  Close : α → α → L.Div → ℝ → Prop

variable (T S J) in
def Source.lists (ι : Type) (A : ℝ) : Source L (ι → Word L T S J) :=
  ⟨fun x => ∀ a, (x a).Bounded A, fun x l => ∀ a, (x a).Size W l, fun x y V h => ∀ a, (x a).Close (y a) V h⟩

def Source.families (s : Source L α) (H : Type) : Source L (H → α) :=
  ⟨fun x => ∀ σ, s.Bounded (x σ), fun x l => ∀ σ, s.Size (x σ) l, fun x y V h => ∃ π : Equiv.Perm H, ∀ σ, s.Close (x σ) (y (π σ)) V h⟩

structure WordConstruction (s : Source L α) where
  T : Type
  [fintype : Fintype T]
  [nonempty : Nonempty T]
  (S J : Set Site)
  countable : S.Countable ∧ J.Countable
  disjoint : Disjoint S J
  word : α → Word L T S J
  (mass C : ℝ)
  mass_pos : 0 < mass
  C_pos : 0 < C
  rk_eq (x) : rk (word x).sub = Fintype.card T * mass
  bounded {x} : s.Bounded x → (word x).Bounded C
  size {x l} : s.Size x l → (word x).Size W (C * l)
  close {x y V h} : Modulus W V → s.Close x y V h → (word x).Close (word y) V (C * h)
attribute [instance] WordConstruction.fintype WordConstruction.nonempty

structure Value (s : Source L α) where
  val : α → L.Sub Unit
  count : α → ℝ
  defect : α → L.Div → ℝ
  C : ℝ
  sites : Set Site
  countable : sites.Countable
  on (x) : On sites (val x)
  rk_val (x) : rk (val x) = 1 / 2
  bdl (x) : Bdl (val x)
  bounded {x} : s.Bounded x → |count x| ≤ C ∧ ∀ V, Modulus W V → defect x V ∈ Set.Icc 0 C
  size {x l} : s.Size x l → ht (val x) ≤ C * l ∧ Sums W (defect x) (C * l)
  close {x y V h} : Modulus W V → s.Close x y V h →
    |count x + defect x V - (count y + defect y V)| ≤ C * h ∧ distAt V (val x) (val y) ^ 2 ≤ C * h + defect x V + defect y V

end RankTwoForms.Planes.Letters
