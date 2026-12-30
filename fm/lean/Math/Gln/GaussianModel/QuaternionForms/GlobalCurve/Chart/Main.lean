import Gln.GaussianModel.QuaternionForms.GlobalCurve.Chart.NonzeroExpansion
import Gln.GaussianModel.QuaternionForms.GlobalCurve.Chart.Jets.Main
import Gln.GaussianModel.QuaternionForms.GlobalCurve.Chart.CrossingBounds.Main

namespace QuaternionForms.Global
open GaussianFoundations.Laurent Set MeasureTheory
variable {L : Type} [CField L] {Z : GaussianFoundations.Flow} {α : Translations L Z} {κ : Measure Z} {C : Set Z}

theorem Rules.nonempty_chart (R : Rules α κ) (radon : ∀ {C}, IsCompact C → 1 ∉ C → κ C < ⊤) (nontrivial : κ {1}ᶜ ≠ 0) (h : IsClasses C) :
    Nonempty (Chart R.ideals κ (α.periodic C)) := by
  obtain ⟨b, t, sing, ⟨X⟩⟩ := Charts.exists_expansion R nontrivial h.compact h.one
  refine ⟨X.toLine, fun c y χ o d s j P => le_antisymm ?_ (X.le_jets c t o d (fun z m σ => sing _ (h.type_action_mem_periodic (s m) σ)) j P), fun P _ p => ?_,
    fun one s => X.crossing R radon one t fun z m => sing z (s m)⟩
  · refine ENNReal.le_of_forall_pos_le_add fun ε p _ => ?_
    obtain ⟨f, m, l⟩ := X.equation R P (NNReal.coe_pos.2 p)
    grw [SRk.anti_right (img_le.2 (RIdeal.mem_push χ (R.ideals.smul_mem 1 m))), l c o d j 1, ENNReal.ofReal_add_le]; simp
  · obtain ⟨f, m, l⟩ := X.equation R P p
    exact ⟨f, m, fun c _ _ o d _ j g _ => l c o d j g⟩

end QuaternionForms.Global
