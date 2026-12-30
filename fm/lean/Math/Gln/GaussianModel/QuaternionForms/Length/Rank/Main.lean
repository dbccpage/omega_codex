import Gln.GaussianModel.QuaternionForms.Length.Rank.Field
import Gln.GaussianModel.QuaternionForms.ValuedField.Row.Results
import Gln.GaussianModel.QuaternionForms.ValuedField.Residue.Results

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Function MulOpposite Submodule

variable {E M ι : Type} [VField E] [AddCommGroup M]

instance 𝒪.bezout : Bezout (𝒪 E) := ⟨_, E, _, _, 𝒪.ofConst E, 𝒪.incl E, fun _ _ => 𝒪.ext, fun _ => rfl, fun x => by
  obtain ⟨e, p, i, h, d, -⟩ := exists_idem_image x
  lift e to 𝒪 E using p
  obtain ⟨u, c, j, -, k⟩ := 𝒪.exists_conj_const (e := e) (𝒪.ext i)
  refine ⟨c, e * u, ↑u⁻¹, j, by simp [k], by rw [k, mul_assoc, ← map_mul, j], ?_⟩
  rw [map_mul, img_mul_unit (u.isUnit.map _)]; exact img_eq_img.2 ⟨d, x, h.symm⟩⟩

section
variable [Module (𝒪 E)ᵐᵒᵖ M] [Module Eᵐᵒᵖ M] [IsScalarTower (𝒪 E)ᵐᵒᵖ Eᵐᵒᵖ M]

theorem Bezout.coe_smul (a : 𝒪 E) (x : M) : op (a : E) • x = op a • x := by
  rw [← smul_one_smul Eᵐᵒᵖ (op a) x]; exact congrArg (op · • x) (one_mul _).symm

theorem Bezout.exists_denominator {Y : Submodule (𝒪 E)ᵐᵒᵖ M} {x} (m : x ∈ span Eᵐᵒᵖ (Y : Set M)) : ∃ d : 𝒪 E, IsUnit (d : E) ∧ op d • x ∈ Y := by
  induction m using closure_induction with
  | zero => exact ⟨1, by simp⟩
  | smul_mem a x m =>
    obtain ⟨d, u, p, q, -⟩ := exists_fraction_right a.unop
    exact ⟨.mk d p, u, by simpa [← coe_smul, mul_smul] using Y.smul_mem (op (.mk _ q)) m⟩
  | add x y _ _ p q =>
    obtain ⟨⟨a, u, p⟩, b, w, q⟩ := And.intro p q
    obtain ⟨d, t, h, k, -⟩ := exists_fraction_right (↑w.unit⁻¹ * a : E)
    refine ⟨a * .mk d h, u.mul t, smul_add (M := (𝒪 E)ᵐᵒᵖ) _ x y ▸ add_mem (by simpa [mul_smul] using Y.smul_mem _ p) ?_⟩
    rw [show a * .mk d h = b * .mk _ k by ext; simp [← mul_assoc]]
    simpa [mul_smul] using Y.smul_mem _ q

theorem Rk_span_field (X Y : Submodule (𝒪 E)ᵐᵒᵖ M) : Rk (.span Eᵐᵒᵖ (X : Set M)) (.span Eᵐᵒᵖ (Y : Set M)) = Rk X Y := by
  have c : GaloisConnection (fun X : Submodule (𝒪 E)ᵐᵒᵖ M => span Eᵐᵒᵖ (X : Set M)) (restrictScalars _) := fun _ _ => span_le
  refine Bezout.Rk_of_fg_left c (fun X Y g => ?_) X Y
  induction X, g using fg_induction generalizing Y with
  | sup X X' _ _ p q => rw [Rk.sup_left, ← p, ← q, c.l_sup, c.l_sup, Rk.sup_left]
  | singleton x =>
    rw [span_span_of_tower, Rk_span, Rk_span]
    refine le_antisymm (le_iInf₂ fun a m => iInf₂_le_of_le (a : E) (subset_span (by rwa [Bezout.coe_smul])) le_rfl) (le_iInf₂ fun a m => ?_)
    obtain ⟨d, u, -, p, -⟩ := exists_fraction_right a
    obtain ⟨b, w, m⟩ := Bezout.exists_denominator (smul_mem _ (op d) m)
    exact iInf₂_le_of_le (.mk _ p * b) (by simpa [← Bezout.coe_smul, mul_smul] using m) (by simp [rank_mul_unit, u, w])

theorem saturated_restrictScalars {Y : Submodule Eᵐᵒᵖ M} (s : Saturated Y) : Saturated (Y.restrictScalars (𝒪 E)ᵐᵒᵖ) := fun X h =>
  (span_le (p := Y)).1 (s (by simpa using (Rk_span_field ..).trans h))

end

theorem saturated_bot_field : Saturated (⊥ : Submodule (𝒪 E)ᵐᵒᵖ E) := saturated_restrictScalars (Y := ⊥) saturated_bot
theorem saturated_bot_pi_field : Saturated (⊥ : Submodule (𝒪 E)ᵐᵒᵖ (ι → E)) := saturated_restrictScalars (Y := ⊥) saturated_bot_pi

end QuaternionForms
