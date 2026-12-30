import Gln.GaussianModel.MaassForms.RichFields.Basic
import Gln.GaussianModel.MaassForms.RichFields.SubfieldConstants
import Gln.GaussianModel.MaassForms.RichFields.ExactIsomorphism
import Gln.GaussianModel.MaassForms.RichFields.PointCalculus
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology

variable {K : Lin} [Tensor K] {ι κ : Type} [Finite ι] [Finite κ]

namespace ValuedField

class Data (K : Lin) [Tensor K] where
  lin : Lin
  res : Lin
  [tensor : Tensor res]
  sub : Hom K lin
  span : Hom lin K
  integers : lin.Sub Unit
  twist : ℝ → Hom lin lin
  scalar : ℝ → lin.M ≃+ lin.M
  scalarGraph : ℝ → K.Sub (Unit ⊕ Unit)
  move : Equiv.Perm Site → Hom lin lin
  len {ι : Type} [Finite ι] (Y Z : lin.Sub ι) : ℝ
  red : Point K res
  fib : Lax lin res
  const : SubField K

export Data (sub span integers twist scalar scalarGraph move len red fib)

variable [Data K]

abbrev _root_.GaussianFoundations.Lin.Mod (K : Lin) [Tensor K] [Data K] (ι : Type) := (Data.lin K).Sub ι

abbrev _root_.GaussianFoundations.Lin.Res (K : Lin) [Tensor K] [Data K] : Lin := Data.res K

attribute [instance_reducible, instance] Data.tensor

def ball (t : ℝ) : K.Mod ι := twist t (integers.pow ι)

def lat (X : K.Sub ι) : K.Mod ι := sub X ⊓ ball 0

def lead (t : ℝ) (Y : K.Mod ι) : K.Res.Sub ι := fib (twist (-t) Y)

def Within (Y Z : K.Mod ι) : Prop := ∃ t, twist t Y ≤ Z

@[inherit_doc] scoped infix:50 " ≲ " => Within

def Lies (S : Set Site) : Class (Data.lin K) where
  Mem Y := ∃ T ⊆ S, T.Countable ∧ ∀ g : Equiv.Perm Site, (∀ s ∈ T, g s = s) → move g Y = Y
  top := ⟨∅, by simp⟩
  inf := fun ⟨T, h, c, e⟩ ⟨T', h', c', e'⟩ => ⟨T ∪ T', Set.union_subset h h', c.union c', fun g hg => by
    rw [Hom.map_inf, e g fun s h => hg s (.inl h), e' g fun s h => hg s (.inr h)]⟩
  map := fun ⟨T, h, c, e⟩ => ⟨T, h, c, fun g hg => by rw [Hom.map_map, e g hg]⟩
  comap := fun ⟨T, h, c, e⟩ => ⟨T, h, c, fun g hg => by rw [Hom.map_comap, e g hg]⟩

def test (θ : ℝ) (f : Mat ι κ) (X : K.Sub ι) : ℝ := len ((lat X).map f) (ball θ) / θ

def excMod (θ : ℝ) (X Y : K.Sub ι) : ℝ := len (lat X) (sub Y ⊔ ball θ) / θ

def distMod (θ : ℝ) (X Y : K.Sub ι) : ℝ := excMod θ X Y + excMod θ Y X

end ValuedField

open ValuedField

class ValuedField (K : Lin) [Tensor K] where
  [data : Data K]
  [complete : Complete K]
  [rich : IsRich K]
  [complete_res : Complete K.Res]
  [rich_residue : IsRich K.Res]
  const_isRich : data.const.Rich
  const_compatibility {ι : Type} [Finite ι] (X : K.Sub ι) : Maass.old data.const X
  red_sup_const {ι : Type} [Finite ι] {X Y : K.Sub ι} : data.const X → data.const Y → red (X ⊔ Y) = red X ⊔ red Y
  red_surjective {ι : Type} [Finite ι] (Y : K.Res.Sub ι) : ∃ X, red X = Y
  span_sub {ι : Type} [Finite ι] (X : K.Sub ι) : span (sub X) = X
  le_sub_span {ι : Type} [Finite ι] (Y : K.Mod ι) : Y ≤ sub (span Y)
  span_integers : span data.integers = ⊤
  exists_image {ι : Type} [Finite ι] (Y : K.Mod ι) : ∃ R : K.Sub (ι ⊕ ι), (sub R).relImage (ball 0 : K.Mod ι) = Y
  twist_zero {ι : Type} [Finite ι] (Y : K.Mod ι) : twist 0 Y = Y
  twist_twist {ι : Type} [Finite ι] (s t) (Y : K.Mod ι) : twist s (twist t Y) = twist (s + t) Y
  twist_le {ι : Type} [Finite ι] {t} (Y : K.Mod ι) : 0 ≤ t → twist t Y ≤ Y
  mem_twist {ι : Type} [Finite ι] {t} {Y : K.Mod ι} {x} : (fun i => scalar t (x i)) ∈ twist t Y ↔ x ∈ Y
  mem_scalarGraph {t x} : x ∈ sub (data.scalarGraph t) ↔ x (.inr ()) = scalar t (x (.inl ()))
  perm_scalarGraph (g t) : perm g (data.scalarGraph t) = scalarGraph t
  move_sub {ι : Type} [Finite ι] (g) (X : K.Sub ι) : move g (sub X) = sub (perm g X)
  move_integers (g) : move g data.integers = integers
  len_sup {ι : Type} [Finite ι] (Y Z : K.Mod ι) : len (Y ⊔ Z) Z = len Y Z
  len_inf {ι : Type} [Finite ι] (Y Z : K.Mod ι) : len Y (Y ⊓ Z) = len Y Z
  len_nonneg {ι : Type} [Finite ι] (Y Z : K.Mod ι) : 0 ≤ len Y Z
  le_of_len {ι : Type} [Finite ι] {Y Z : K.Mod ι} : Y ≲ Z → len Y Z ≤ 0 → Y ≤ Z
  len_add {ι : Type} [Finite ι] {X Y Z : K.Mod ι} : Z ≤ Y → Y ≤ X → X ≲ Z → len X Y + len Y Z = len X Z
  len_exact {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {Y Z : K.Mod ι} : Z ≤ Y → Y ≲ Z →
    len (Y ⊓ ker f) (Z ⊓ ker f) + len (Y.map f) (Z.map f) = len Y Z
  len_move {ι : Type} [Finite ι] (g) (Y Z : K.Mod ι) : len (move g Y) (move g Z) = len Y Z
  len_ball {ι : Type} [Finite ι] {Y : K.Mod ι} {θ} : Y ≤ ball 0 → 0 ≤ θ → len Y (ball θ : K.Mod ι) = ∫ t in 0..θ, rk (lead t Y)
  fib_sub {ι : Type} [Finite ι] (X : K.Sub ι) : fib (sub X) = red X
  fib_inf_ball {ι : Type} [Finite ι] (Y : K.Mod ι) : fib (Y ⊓ ball 0) = fib Y
  fib_ball {ι : Type} [Finite ι] {t} : 0 < t → fib (ball t : K.Mod ι) = ⊥
  fib_map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {Y : K.Mod ι} : Y ≤ ball 0 → fib (Y.map f) = (fib Y).map f
  fib_move {ι : Type} [Finite ι] (g) (Y : K.Mod ι) : fib (move g Y) = perm g (fib Y)
  exists_lat_le {ι : Type} [Finite ι] (Y : K.Mod ι) : ∃ X, lat X ≤ Y ∧ red X = fib Y
  tendsto_lead_zero {ι : Type} [Finite ι] (Y : K.Mod ι) : Tendsto (fun t => rk (lead t Y)) (𝓝[>] 0) (𝓝 (rk (fib Y)))
  tendsto_lead_atTop {ι : Type} [Finite ι] (Y : K.Mod ι) : Tendsto (fun t => rk (lead t Y)) atTop (𝓝 (rk (span Y)))
  exists_limit {ι : Type} [Finite ι] {X Z : K.Mod ι} {Y : ℕ → K.Mod ι} : X ≲ Z → (∀ n, Y n ∈ Set.Icc Z X) →
    Tendsto (fun n : ℕ × ℕ => len (Y n.1) (Y n.2)) atTop (𝓝 0) → ∃ M ∈ Set.Icc Z X, Tendsto (fun n => len (Y n) M + len M (Y n)) atTop (𝓝 0)

attribute [instance_reducible, instance] ValuedField.data
attribute [instance] ValuedField.complete ValuedField.rich ValuedField.complete_res ValuedField.rich_residue

end RankTwoForms
