import Gln.GaussianModel.QuaternionForms.TheoremOfTheSquare.PowerSeries.Division
import Gln.GaussianModel.QuaternionForms.TheoremOfTheSquare.PowerSeries.CommutingFamily

noncomputable section
namespace QuaternionForms.Square
open GaussianFoundations.Laurent PowerSeries Submodule
open scoped ENNReal

variable {E R : Type} [VField E] [CommMonoid R] [Stage R] {ι : Type*} {w X Z V r s : R} {m n x z u : ℝ}

theorem Seq.pow (p : Seq w X Z V) (d : ℕ) : Seq (w ^ d) X Z V :=
  ⟨fun _ _ _ => (p.lat ..).pow d, fun _ => pow_mul w .. ▸ p.x _, fun _ => pow_mul w .. ▸ p.z _, fun _ => pow_mul w .. ▸ p.v _, by
    have := p.mult_pow d 1 1 1; have f := p.fin; simp only [pow_one] at this; rw [this]; finiteness⟩

variable (E) in
abbrev Three := (𝒪 E)⟦X⟧⟦X⟧⟦X⟧

variable (E R) in
structure Space where
  ψ : R →* Three E
  model : Model ψ (Len.along (up (up (up (.id (𝒪 E))))).toRingHom)
  w : R
  w₀ : 𝒪 E
  eq : ψ w = C (C (C w₀))
  unit : IsUnit (w₀ : E)
  fin : len (w₀ : E) ≠ ∞
  M₁ : Submonoid (𝒪 E)⟦X⟧
  M₂ : Submonoid (𝒪 E)⟦X⟧⟦X⟧
  mem₁ : C w₀ ∈ M₁
  mem₂ : ∀ a ∈ M₁, C a ∈ M₂

theorem span_three {A : Type} [Ring A] (a b c : A) : span Aᵐᵒᵖ {c, b, a} = img a ⊔ img b ⊔ img c := by simp only [span_insert, img]; ac_rfl

namespace Space
variable (S : Space E R)

def IsEquationOfMass (i : Fin 3) (r : R) (m : ℝ) : Prop := S.ψ r ⫫ S.w₀ ∧ match i with
  | 0 => ∃ a ∈ S.M₁, S.ψ r = C (C a) ∧ Div (.id (𝒪 E)) (.powers S.w₀) a m
  | 1 => ∃ a ∈ S.M₂, S.ψ r = C a ∧ Div (up (.id (𝒪 E))) S.M₁ a m
  | 2 => Div (up (up (.id (𝒪 E)))) S.M₂ (S.ψ r) m

variable {S} {i : Fin 3}

theorem IsEquationOfMass.one : S.IsEquationOfMass i 1 0 := ⟨by simp, match i with
  | 0 => ⟨1, one_mem _, by simp, .one⟩ | 1 => ⟨1, one_mem _, by simp, .one⟩ | 2 => by simpa using .one⟩

theorem IsEquationOfMass.mul (h : S.IsEquationOfMass i r m) (k : S.IsEquationOfMass i s n) : S.IsEquationOfMass i (r * s) (m + n) := ⟨map_mul S.ψ .. ▸ mul_apart h.1 k.1, match i, h, k with
  | 0, ⟨_, _, p, e, h⟩, ⟨_, _, q, f, k⟩ => ⟨_, mul_mem p q, by simp [e, f], h.mul k⟩
  | 1, ⟨_, _, p, e, h⟩, ⟨_, _, q, f, k⟩ => ⟨_, mul_mem p q, by simp [e, f], h.mul k⟩
  | 2, ⟨_, h⟩, ⟨_, k⟩ => by simpa using Div.mul h k⟩

theorem IsEquationOfMass.prod {t : Finset ι} {r : ι → R} {m : ι → ℝ} (h : ∀ j, S.IsEquationOfMass i (r j) (m j)) : S.IsEquationOfMass i (∏ j ∈ t, r j) (∑ j ∈ t, m j) := by
  induction t using Finset.cons_induction with
  | empty => exact .one
  | cons j t _ q => rw [Finset.prod_cons, Finset.sum_cons]; exact (h j).mul q

set_option maxHeartbeats 600000 in
theorem seq (hx : S.IsEquationOfMass 0 X x) (hz : S.IsEquationOfMass 1 Z z) (hv : S.IsEquationOfMass 2 V u) : Seq S.w X Z V ∧ mult S.w X Z V = .ofReal (x * z * u) * len (S.w₀ : E) := by
  obtain ⟨ax, a, ma, ea, hx⟩ := hx; obtain ⟨az, b, mb, eb, hz⟩ := hz; obtain ⟨av, hv : Div ..⟩ := hv
  have m₁ := S.mem₁; have m₂ := S.mem₂ _ m₁; have ma' := S.mem₂ _ ma
  have stab (L : Sub R) (r) : S.ψ r ∈ RIdeal.stab (S.model.of L) := RIdeal.mem_stab_iff_le.2 (S.model.of_col L r ▸ S.model.le_iff.1 le_col)
  have free (i j k : ℕ) : Free (up (up (up (.id (𝒪 E))))) (S.model.of (⟪X ^ i⟫ ⊔ ⟪Z ^ j⟫ ⊔ ⟪V ^ k⟫)) (i * x * (j * z) * (k * u)) := by
    have := (hx.pow i).free (S := ∅) Function.injective_id (by simp) (by simp) (by simpa using Free.self)
    have := (hz.pow j).free (C_injective (R := 𝒪 E)) (by simp [pow_mem ma]) (by simp) this
    have := (hv.pow k).free (C_injective.comp (C_injective (R := 𝒪 E))) (by simp [Set.insert_subset_iff, pow_mem ma', pow_mem mb]) (by simp) this
    simpa [Set.image_insert_eq, span_three, ea, eb] using this
  have len : mult S.w X Z V = .ofReal (x * z * u) * len (S.w₀ : E) := by
    simpa [mult, S.model.cl_eq, S.eq, sup_assoc] using (free 1 1 1).len_eq (w := S.w₀) 
      (by simpa using RIdeal.sup_apart (RIdeal.sup_apart (img_apart ax) (img_apart az)) (img_apart av)) (by simpa only [S.eq] using! stab _ S.w)
  refine ⟨⟨fun i j k g t l => ?_, fun m j k => ?_, fun m i k => ?_, fun m i j => ?_, len ▸ ENNReal.mul_ne_top (by simp) S.fin⟩, len⟩ <;>
    rw [Reg, S.model.le_iff, S.model.of_col]
  · refine (free i j k).reg (stab _ (S.w ^ t)) (stab _ g) ?_ (by simpa using S.model.le_iff.1 l)
    have := (hx.pow i).reg_sup (S := ∅) (s := S.w₀ ^ t) (by simp) ⟨t, rfl⟩ fun c => by simp [𝒪.ext_iff, (S.unit.pow t).mul_right_eq_zero]
    have := (hz.pow j).reg_sup (by simp [pow_mem ma]) (by simp [pow_mem m₁]) this
    have := (hv.pow k).reg_sup (by simp [Set.insert_subset_iff, pow_mem ma', pow_mem mb]) (by simp [pow_mem m₂]) this
    simpa [Set.image_insert_eq, span_three, S.eq, ea, eb] using this
  · have := (hz.pow j).reg_sup (by simp [pow_mem m₁]) ma (hx.reg (S := {S.w₀ ^ m}) (by simp [pow_mem]))
    have := (hv.pow k).reg_sup (by simp [Set.insert_subset_iff, pow_mem m₂, pow_mem mb]) ma' this
    simpa [Set.image_insert_eq, span_three, S.eq, ea, eb] using this
  · have := (hv.pow k).reg_sup (by simp [Set.insert_subset_iff, pow_mem m₂, pow_mem ma']) mb
      (hz.reg (S := {a ^ i, C S.w₀ ^ m}) (by simp [Set.insert_subset_iff, pow_mem m₁, pow_mem ma]))
    simpa [Set.image_insert_eq, span_three, S.eq, ea, eb] using this
  · have := hv.reg (S := {b ^ j, C a ^ i, C (C S.w₀) ^ m}) (by simp [Set.insert_subset_iff, pow_mem m₂, pow_mem ma', pow_mem mb])
    simpa [Set.image_insert_eq, span_three, S.eq, ea, eb] using this

end Space
end QuaternionForms.Square
