import Gln.GaussianModel.RankTwo.Planes.ColouredLattices.GaussianMarkings
import Gln.GaussianModel.RankTwo.Planes.ColouredLattices.LevelStructure
import Gln.GaussianModel.RankTwo.Planes.Shadows.Defs
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Constants

noncomputable section
namespace RankTwoForms.Planes.Letters
open GaussianFoundations Maass Lattices Lin.Sub Filter
open Codes (Sums)
open scoped BigOperators MatrixGroups
variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) {T : Type} [Fintype T] {S J : Set Site}

def diag {K : Lin} (X : T → K.Sub Unit) : K.Sub T := .inter fun t => (X t).comap (.pull fun _ => t)
def sols {K : Lin} [Ranked K] (I : K.Sub T) (X : T → K.Sub Unit) : ℝ := rk (I ⊓ diag X) / Fintype.card T
def meet {K : Lin} [Ranked K] (X E : T → K.Sub Unit) : ℝ := 𝔼 t, rk (X t ⊓ E t)

variable (L T S J) in
structure Word where
  sub : L.Sub T
  low (V : L.Div) : (Red V).Sub T
  count : ℝ
  defect : L.Div → ℝ
  on : On (S ∪ J) sub
  bdl : Bdl sub
  on_low (V) : RedOn V (S ∪ J) (low V)
  dist_le (V) : dist (low V) (red V sub) ≤ Fintype.card T * defect V

namespace Word
variable (x y : Word L T S J)
def Bounded (A : ℝ) : Prop := |x.count| ≤ A ∧ ∀ V, x.defect V ≤ A
def Size (l : ℝ) : Prop := ht x.sub ≤ Fintype.card T * l ∧ Sums W x.defect l
def Close (V : L.Div) (h : ℝ) : Prop := |x.count + x.defect V - (y.count + y.defect V)| ≤ h ∧
  ∀ X, (∀ t, RedOn V Jᶜ (X t)) → |sols (x.low V) X - sols (y.low V) X| ≤ h
end Word

variable (T S J) in
structure Reader where
  U : Set Site
  cell : Word L T S J → T → L.Sub Unit
  count : Word L T S J → ℝ
  defect : Word L T S J → L.Div → ℝ
  countable : U.Countable
  disjoint : Disjoint S U
  on (x t) : On (S ∪ U) (cell x t)
  bdl (x t) : Bdl (cell x t)
  rk_cell (x) : 𝔼 t, rk (cell x t) = rk x.sub / Fintype.card T
  ht_cell (x) : 𝔼 t, ht (cell x t) ≤ ht x.sub / Fintype.card T
  defect_nonneg (x) {V} : Modulus W V → 0 ≤ defect x V
  bounded {x A} : x.Bounded A → |count x| ≤ 100 * (A + 1) ∧ ∀ V, Modulus W V → defect x V ≤ 100 * (A + 1)
  sums {x l} : x.Size W l → Sums W (defect x) (100 * l)
  close {x y V h} : Modulus W V → x.Close y V h → |count x + defect x V - (count y + defect y V)| ≤ 100 * h ∧
    (𝔼 t, distAt V (cell x t) (cell y t)) ^ 2 ≤ 100 * h + defect x V + defect y V
  exists_slack (x : Word L T S J) {I : Type} {Λ : I → Lin} [∀ j, Ranked (Λ j)] {F : Finset I} {Δ : I → ℝ} {φ : ∀ j, Spec L (Λ j)} :
    Liouville F Δ φ → ∃ e : I → ℝ, (∀ j, 0 ≤ e j) ∧ ∑ j ∈ F, Δ j * e j ≤ 100 * (ht x.sub / Fintype.card T) ∧
      ∀ j ∈ F, ∀ E : T → L.Sub Unit, (∀ t, On S (E t)) → sols (φ j x.sub) (φ j <| E ·) ≤ meet (φ j <| cell x ·) (φ j <| E ·) + e j

variable {W} in
structure Reader.Symmetric (ρ : Reader W T S J) (H ι : Type) [Fintype ι] (A c : ℝ) where
  val : (H → ι → Word L T S J) → L.Sub Unit
  count : (H → ι → Word L T S J) → ℝ
  defect : (H → ι → Word L T S J) → L.Div → ℝ
  C : ℝ
  sites : Set Site
  countable : sites.Countable
  on (x) : On sites (val x)
  rk_val (x) : rk (val x) = 1 / 2
  bdl (x) : Bdl (val x)
  bounded {x} : (∀ σ a, (x σ a).Bounded A) → |count x| ≤ C ∧ ∀ V, Modulus W V → defect x V ∈ Set.Icc 0 C
  size {x l} : (∀ σ a, (x σ a).Size W l) → ht (val x) ≤ C * l ∧ Sums W (defect x) (C * l)
  close {x y V h} (π : Equiv.Perm H) : Modulus W V → (∀ σ a, (x σ a).Close (y (π σ) a) V h) →
    |count x + defect x V - (count y + defect y V)| ≤ C * h ∧ distAt V (val x) (val y) ^ 2 ≤ C * h + defect x V + defect y V
  tells (E : H → ι → T → L.Sub Unit) : (∀ e a t, On ρ.Uᶜ (E e a t)) → ∃ (X : L.Sub Unit) (lo hi : ℝ), lo < hi ∧
    ∀ {I : Type} {𝒰 : Ultrafilter I} {v} (ℒ : ValuedLimit 𝒰 (fun _ => L) v) (x : I → H → ι → Word L T S J), (∀ᶠ i in 𝒰, (v i).TrivialOn Neutral) →
      let share σ e := 𝔼 a, meet (fun t => ValuedField.red (ℒ.lim fun i => ρ.cell (x i σ a) t)) fun t => ValuedField.red (ℒ.lim fun _ => E e a t)
      let total := rk (ValuedField.red (ℒ.lim fun i => val (x i)) ⊓ ValuedField.red (ℒ.lim fun _ => X))
      ((∀ σ, ∃ e, 5 * c ≤ share σ e) → hi ≤ total) ∧ ((∃ σ, ∀ e, share σ e ≤ 4 * c) → total ≤ lo)

class SymmetricWordsExist : Prop where
  out {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) (T : Type) [Fintype T] [Nonempty T] {S J : Set Site} :
    S.Countable → J.Countable → Disjoint S J → ∃ ρ : Reader W T S J,
      ∀ (H ι : Type) [Fintype H] [Nonempty H] [Fintype ι] [Nonempty ι] (A : ℝ), ∀ c > 0, Nonempty (ρ.Symmetric H ι A c)

structure Gauge (n : Ideal FldInt) (A lip : ℝ) where
  count : Board → Level n → ℝ
  defect : Board → Level n → L.Div → ℝ
  abs_le (P k) : |count P k| ≤ A
  defect_mem (P k) {V} : Modulus W V → defect P k V ∈ Set.Icc 0 A
  sums {P l} (k) : P.Bound l → Sums W (defect P k) (A * l)
  linked {V h P Q u} (k) : Modulus W V → Linked W n lip V h P Q u → |count P (k * u) + defect P (k * u) V - (count Q k + defect Q k V)| ≤ A * h

structure Alphabet (n : Ideal FldInt) (A : ℝ) where
  T : Type
  [fintype : Fintype T]
  [nonempty : Nonempty T]
  (S J : Set Site)
  countable : S.Countable ∧ J.Countable
  disjoint : Disjoint S J
  lip : ℝ
  one_le : 1 ≤ lip
  word : Board → Level n → Word L T S J
  bounded (P k) : (word P k).Bounded A
  size {P l} (k) : P.Bound l → (word P k).Size W (A * l)
  close {V h P Q u} (k) : Modulus W V → Linked W n lip V h P Q u → (word P (k * u)).Close (word Q k) V (A * h)
  unstable : Gauge W n A lip
  unstable_nonneg (P k) : 0 ≤ unstable.count P k
  unstable_one (k) (i : ℕ) : i ≤ 1 → unstable.count (.free (dil (.mu ^ i))⁻¹ 1 rfl) k = 0
attribute [instance] Alphabet.fintype Alphabet.nonempty

namespace Alphabet
variable {W} {n : Ideal FldInt} {A : ℝ} (X : Alphabet W n A) (ρ : Reader W X.T X.S X.J)

def Apart (c R : ℝ) (D : ℕ) (η : ℝ) : Prop := ∀ (r : Leg) (z : r.cls = 0), (1 : ℝ) ≤ r → ‖r‖ ≤ R →
  let Short (Z : Finset SL(2, FldInt)) := Z.Nonempty ∧ ∀ γ ∈ Z, Lattices.size (ofSL γ) ≤ R
  let share Z (B : G) (k : Level n) E := 𝔼 γ ∈ Z, meet (ρ.cell (X.word (.free (B * ofSL γ) r z) (k * reduce γ))) E
  let e Z (B : G) (k : Level n) := A * 𝔼 γ ∈ Z, X.unstable.count (.free (B * ofSL γ) r z) (k * reduce γ)
  ∀ Z B k, Short Z → Lattices.size B ≤ R → ∃ E : X.T → L.Sub Unit, (∀ t, On ρ.Uᶜ (E t) ∧ Bdl (E t)) ∧ 8 * c ≤ share Z B k E + e Z B k ∧
    ∀ Z' B' k', Short Z' → Lattices.size B' ≤ R → Foreign D η (arch B) (arch B') k k' → share Z' B' k' E ≤ c + e Z B k + e Z' B' k'

end Alphabet

class Alphabets : Prop where
  out {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) : HasMarks L → ∃ A ≥ 1, ∃ c > 0, ∀ R, ∃ D, ∀ η > 0, ∀ (n : Ideal FldInt) [Clear n],
    ∃ X : Alphabet W n A, ∀ ρ, X.Apart ρ c R D η

end RankTwoForms.Planes.Letters
