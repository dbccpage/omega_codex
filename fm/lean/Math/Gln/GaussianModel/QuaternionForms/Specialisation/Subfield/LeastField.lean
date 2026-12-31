import Gln.GaussianModel.QuaternionForms.Specialisation.Subfield.Splitting
import Gln.GaussianModel.QuaternionForms.Specialisation.Subfield.Fractions
import Gln.GaussianModel.QuaternionForms.ValuedFieldLimits.Laws.LawsDetermineValuation

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function

variable {k R F : Type} [OpField k] [NRing R] [VField F]

theorem ConstSubfield.exists_least {c : k →ᵣ R} (s : c.Serves) (x : R →ᵣ 𝒪 F) (small : ∀ ε > 0, ∃ a s s', 0 < s ∧ s' < ε ∧ Within s s' (x a : F)) :
    ∃ (F₀ : Type) (_ : VField F₀) (x₀ : R →ᵣ 𝒪 F₀), ↑(consts F₀) = range (fun a => (x₀ (c a) : F₀)) ∧ adjoin (range fun a => (x₀ a : F₀)) = ⊤ ∧
      ∀ (F' : Type) [VField F'] (y : R →ᵣ 𝒪 F'), y.pt = x.pt → ∃ φ : F₀ →ᵥ F', φ.int.comp x₀ = y := by
  obtain ⟨L, _, j, z, e, h, t⟩ := exists_generated_hom s ((𝒪.incl F).comp x)
  let V := (ValuedSub.isValuation j (fun _ m => by obtain ⟨a, rfl⟩ := h.le m; simp [e]) fun ε p =>
    let ⟨a, w⟩ := small ε p; ⟨z a, e a ▸ w⟩).vField
  have i (a) : 0 ≤ v (z a) := show 0 ≤ v (j (z a)) by simp [e]
  have l : ↑(consts L) ⊆ range z := h ▸ range_comp_subset_range c z
  refine ⟨L, V, SubAux.toInt z i, h, t, fun F' _ y p => ?_⟩
  have r (a s) : rks s (y a : F') = rks s (z a) :=
    (rks_eq_of_lenTo (y a).v_nonneg (x a).v_nonneg (fun s _ => congrArg (·.lenTo s a) p) s).trans
      ((congrArg _ (e a).symm).trans (ValuedFieldHom.rks_map ⟨j, fun _ => rfl⟩))
  obtain ⟨φ, q⟩ := exists_extend l t ((𝒪.incl F').comp y) fun a => (rank_le_of_rks (r a · |>.le)).antisymm (rank_le_of_rks (r a · |>.ge))
  refine ⟨⟨φ, CSubring.v_map_of_laws ⟨z.range.toSubring, l, z.range.smul_mem'⟩ φ t ?_ ?_⟩, NHom.ext fun a => 𝒪.ext (q a)⟩ <;> rintro _ ⟨a, rfl⟩
  · simp [pole_eq_zero.2 (i a)]
  · simp [q, r]

end QuaternionForms
