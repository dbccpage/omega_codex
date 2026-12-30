import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.DirectImage.KleimanUpper
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.UpperBound

noncomputable section
namespace FormsAsCovers.Blur.Image
open GaussianFoundations.Laurent QuaternionForms Function Set
open Gens (all)
open scoped ENNReal NNReal

variable {R R₂ ι 𝔾 ℒ : Type} [Sections R] [OpField R₂] [Group 𝔾] [MulSemiringAction 𝔾 R] {𝒮 : ℝ × ℝ → AddSubgroup R₂} {B : Space₂ 𝒮} {x : R →ₒ R₂}
  {𝔞 𝔟 : Gens R₂} {t u w T C : ℝ} {b : ι → ℝ} {P : ι → R} {φ : R₂ ≃+* R₂} {s : ℝ≥0} {Y : Geometry R} {D₁ : ℝ × ℝ}

def Gens.swap (𝔞 : Gens R₂) : Gens R₂ := Prod.map Prod.swap id '' 𝔞

theorem Gens.swap_subset (h : 𝔞 ⊆ all 𝒮) : 𝔞.swap ⊆ all fun D => 𝒮 D.swap := image_subset_iff.2 h

theorem Space₂.Respects.swap (r : B.Respects ⊥ φ) : B.swap.Respects ⊥ φ :=
  ⟨image_subset_iff.2 fun p m => r.keeps.mem m, fun {𝔞 𝔠} D a _ => by
    simp only [ideal_bot, sup_bot_eq]
    rw [ideal, ideal, Gens.map, iSup_image, iSup_subtype', iSup_subtype']
    exact r.keeps.iSup (f := fun p : 𝔞 => p.1.2) (D := (·.1.1.swap)) D.swap (a ·.2)⟩

structure Levels.Side (𝓛 : Levels 𝔾 ℒ B) (Y : Space R) (x : R →ₒ R₂) (y : Bool) : Prop where
  sym : Y.Symmetric 𝔾
  strong : Y.Strong 𝔾
  copy (c : 𝔾 × 𝔾) (h : 𝔖) (f : R₂) : 𝓛.act c (h • f) = h • 𝓛.act c f
  act (c : 𝔾 × 𝔾) (s : R) : 𝓛.act c (x s) = x (cond y c.2 c.1 • s)

namespace Levels.Side
variable {𝓛 : Levels 𝔾 ℒ B}

theorem isFree {y} (k : 𝓛.Side Y.toSpace x y) (h : IsAlgebra 𝒮) {D : ι → ℝ × ℝ} (mem : ∀ l, x (P l) ∈ 𝒮 (D l)) : 𝓛.IsFree y (B.even h) (B.odd D (x <| P ·)) 1 :=
  Space₂.isFree h mem 𝓛 y k.copy fun c l => by cases y <;> simp [k.act, onSide]

omit [MulSemiringAction 𝔾 R] in
theorem _root_.FormsAsCovers.Blur.Image.Levels.IsFree.image_diagonal {y N Z m} (f : 𝓛.IsFree y N Z m) (a : 𝔞 ⊆ all 𝒮) (b : 𝔟 ⊆ all 𝒮) (g : 𝔾) (D) :
    N.image Z (𝔞.map (𝓛.act (g, g))) (𝔟.map (𝓛.act (g, g))) (𝔞.map (𝓛.act (g, g))) D =
      N.image Z (𝔞.map (𝓛.act (onSide (!y) g))) (𝔟.map (𝓛.act (onSide (!y) g))) (𝔞.map (𝓛.act (onSide (!y) g))) D := by
  have r := 𝓛.respects (onSide (!y) g)
  rw [← (f.respects g).image f.toIsSub (r.subset a) (r.subset b) (r.subset a)]
  simp only [Gens.map_map, ← map_mul, show onSide y g * onSide (!y) g = (g, g) by cases y <;> simp [onSide]]

variable [Finite ι] (mem : ∀ l, P l ∈ sec R (b l)) (hom : Y.Uniform 𝔾 C) (pt : 0 < t) (pu : 0 < u) (pT : 0 < T) (le : C * u ≤ T)
include mem hom pt pu pT le

theorem general (k : 𝓛.Side Y.toSpace x true) (h : HasImage B Y.toSpace x) (deg : D₁.2 ≤ w) (pos : B.G (B.Γ (t, u)) ⊥ ≠ 0)
    (size : B.G (B.Γ (t, T)) (B.odd (0, b ·) (x <| P ·) (t, T)) ≤ s * B.G (B.Γ (t, u)) ⊥) :
    𝓛.General (B.even h.algebra) (B.odd (0, b ·) (x <| P ·)) D₁ (t, w + u) (t, w + T) s := fun _ _ _ _ gen degs rel _ p =>
  (h.upper mem (γ := fun g => 𝓛.act (1, g)) ⟨k.sym, k.strong, fun _ => 𝓛.respects _, fun _ => k.copy _, fun _ => k.act _⟩ hom pt pu pT le pos gen rel
    (fun j p m => (degs j p m).2.2.trans deg) size p).mono (fun g => Finset.sum_le_sum fun j _ =>
      ((k.isFree h.algebra fun l => h.snd_mem (mem l)).image_diagonal (gen j) (rel j) g _).le) le_rfl

theorem general_swap (k : 𝓛.Side Y.toSpace x false) (h : HasImage B.swap Y.toSpace x) (deg : D₁.1 ≤ w) (pos : B.G (B.Γ (u, t)) ⊥ ≠ 0)
    (size : B.G (B.Γ (T, t)) (B.odd (b ·, 0) (x <| P ·) (T, t)) ≤ s * B.G (B.Γ (u, t)) ⊥) :
    𝓛.General (B.even h.algebra.swap) (B.odd (b ·, 0) (x <| P ·)) D₁ (w + u, t) (w + T, t) s := fun _ _ Gen Rel gen degs rel _ p => by
  refine (h.upper mem (γ := fun g => 𝓛.act (g, 1)) (w := w) ⟨k.sym, k.strong, fun _ => (𝓛.respects _).swap, fun _ => k.copy _, fun _ => k.act _⟩ hom pt pu pT le pos
    (Gens.swap_subset <| gen ·) (Gens.swap_subset <| rel ·) (fun j => forall_mem_image.2 fun p m => (degs j p m).2.1.trans deg) size p).mono (fun g =>
      Finset.sum_le_sum fun j _ => ((k.isFree h.algebra.swap (D := (b ·, 0)) fun l => h.snd_mem (mem l)).image_diagonal (gen j) (rel j) g _).trans_le ?_) ?_
  all_goals simp only [Space₂.image, Space₂.excess, Space₂.ideal, Gens.map, Gens.swap, iSup_image]; exact le_rfl

end Levels.Side
end FormsAsCovers.Blur.Image
