import Gln.GaussianModel.QuaternionForms.Foundations.ValuedField
import Gln.GaussianModel.QuaternionForms.Rings.Subring
import Gln.GaussianModel.QuaternionForms.Spectral.Baire.Defs

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open scoped ENNReal NNReal

variable {E R R' : Type} [VField E] [NRing R] [NRing R']

namespace Pt

theorem exists_pt (x : Pt R) : ∃ (E : Type) (_ : VField E) (y : R →ᵣ 𝒪 E), y.pt = x :=
  let ⟨E, _, y, e⟩ := x.out; ⟨E, _, y, by ext s a; exact (e s a).symm⟩

private theorem exists_best (x : Pt R) : ∃ (E : Type) (_ : VField E) (y : R →ᵣ 𝒪 E), y.pt = x ∧
    ((∃ (E' : Type) (_ : VField E') (y' : R →ᵣ 𝒪 E'), y'.pt = x ∧ VComplete E') → VComplete E) := by
  by_cases h : ∃ (E' : Type) (_ : VField E') (y' : R →ᵣ 𝒪 E'), y'.pt = x ∧ VComplete E'
  · have ⟨E, _, y, e, c⟩ := h; exact ⟨E, _, y, e, fun _ => c⟩
  · have ⟨E, _, y, e⟩ := x.exists_pt; exact ⟨E, _, y, e, fun k => (h k).elim⟩

protected def Field (x : Pt R) : Type := (exists_best x).choose

instance (x : Pt R) : VField x.Field := (exists_best x).choose_spec.choose

def hom (x : Pt R) : R →ᵣ 𝒪 x.Field := (exists_best x).choose_spec.choose_spec.choose

instance : CoeFun (Pt R) fun x => R → x.Field := ⟨fun x a => x.hom a⟩

@[simp] theorem pt_hom (x : Pt R) : x.hom.pt = x := (exists_best x).choose_spec.choose_spec.choose_spec.1

theorem complete_field (y : R →ᵣ 𝒪 E) [c : VComplete E] : VComplete y.pt.Field :=
  (exists_best y.pt).choose_spec.choose_spec.choose_spec.2 ⟨E, _, y, rfl, c⟩

@[simp] theorem lenTo_hom (x : Pt R) (s a) : QuaternionForms.lenTo s (x a) = x.lenTo s a := by rw [← NHom.lenTo_pt, pt_hom]

def above (ι : 𝒪 E →ᵣ R) : Set (Pt R) := comap ι ⁻¹' {(NHom.id (𝒪 E)).pt}

def Anchored (K : Set (Pt R)) : Prop := ∀ s s', 0 ≤ s → s < s' → ∃ a, ∀ x ∈ K, Within s s' (x a)

open Classical in
def scale (c : ℝ) (x : Pt R) : Pt R := if h : ∃ y : Pt R, ∀ s a, y.lenTo s a = c * x.lenTo (s / c) a then h.choose else x

end Pt

inductive IsBasicPotential : (Pt R → ℝ) → Prop
  | lenTo (s : ℝ) (a : R) : IsBasicPotential fun x => x.lenTo s a
  | add {p q} : IsBasicPotential p → IsBasicPotential q → IsBasicPotential fun x => p x + q x
  | min {p q} : IsBasicPotential p → IsBasicPotential q → IsBasicPotential fun x => min (p x) (q x)
  | const_mul {c : ℝ} {p} : 0 ≤ c → IsBasicPotential p → IsBasicPotential fun x => c * p x

def IsContinuousPotential (K : Set (Pt R)) (u : Pt R → ℝ) : Prop := ∀ ε > 0, ∃ p, IsBasicPotential p ∧ ∀ x ∈ K, |u x - p x| ≤ ε

def IsPot (K : Set (Pt R)) (u : Pt R → ℝ≥0∞) : Prop := ∀ ε : ℝ, 0 < ε → ∃ p : ℕ → Pt R → ℝ, (∀ n, IsContinuousPotential K (p n)) ∧
  ∀ x ∈ K, Monotone (p · x) ∧ ⨆ n, ENNReal.ofReal (p n x) = u x + .ofReal ε

end QuaternionForms
