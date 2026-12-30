import Gln.GaussianModel.RankTwo.SecondReduction.Frames.FlatLattices
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.Exponent

namespace RankTwoForms.Congruence.Fibre.Bounded
open GaussianFoundations Maass ValuedField
open RankTwoForms.Integers.Frames (Flat)

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {w : Weight P} {A : P → K.Sub Unit} {M : K.Mod Unit} {C : K.Sub Unit} {ρ δ θ r Λ : ℝ}
  (i : M ≤ lat C) (v : lat C ≲ M) (e : w.share A C = r) (p : 0 < θ)
include i v e p

theorem lenShare_self : w.lenShare (vanish M A fun _ => θ) M = θ * r := by
  rw [w.lenShare_vanish_self M A fun _ => p.le, show span M = C by simpa using le_antisymm (span.mono i) v.span_le, w.const_mul, ← e]; rfl

theorem flat_of_le (q : 0 < Λ) (h : Λ * (r - δ) ≤ w.hullAt θ Λ M A) : Flat w A (fun _ : Unit => Λ⁻¹) δ θ fun _ => M := fun Y y => by
  simp only [Finset.univ_unique, Finset.sup_singleton, Finset.sum_singleton] at y ⊢
  have : M ≲ Y := ⟨θ, y⟩
  refine (w.lenShare_mono (C := fun z => vanish M A (fun _ => θ) z ⊔ M ⊓ Y) (Y := M) (fun z => by unfold vanish; order) le_rfl).trans ?_
  grw [Weight.hullAt, le_div_iff₀ p, w.lenHull_le Λ _ (inf_le_left (b := Y)), len_inf] at h
  rw [w.lenShare_quot inf_le_left _, lenShare_self i v e p]; field_simp; linarith

theorem le_of_flat (h : Flat w A (fun _ : Unit => ρ) δ θ fun _ => M) (q : 0 ≤ ρ) (l : 1 ≤ ρ * Λ) : r - δ ≤ ρ * w.hullAt θ Λ M A := by
  replace q : 0 < ρ := q.lt_of_ne (by rintro rfl; linarith)
  rw [← div_le_iff₀' q, Weight.hullAt, le_div_iff₀ p]
  refine w.le_lenHull fun J j _ => ?_
  have h := h (twist θ M ⊔ J) (by simp)
  simp only [Finset.univ_unique, Finset.sup_singleton, Finset.sum_singleton, sup_right_comm _ J] at h
  replace h := (w.lenShare_quot j (vanish M A fun _ => θ)).ge.trans h
  grw [lenShare_self i v e p, show len M (twist θ M ⊔ J) ≤ len M J by gcongr; exact le_sup_right] at h
  have := le_mul_of_one_le_left (w.lenShare_nonneg (vanish M A fun _ => θ) J) l
  field_simp; linarith

end RankTwoForms.Congruence.Fibre.Bounded
