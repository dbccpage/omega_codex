import Gln.GaussianModel.Ramanujan.BaseChange.PoincareSeries.UnipotentGroup
import Gln.GaussianModel.Ramanujan.BaseChange.Defs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp Automorphic.Tate Matrix Filter Topology
open scoped ENNReal
variable {n : ℕ} {E V : Type} [Field E] [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem mem_unipotents {γ : GL (Fin n) E} : γ ∈ unipotents n E ↔ ∃ y, upper y = γ := by
  refine ⟨Subgroup.closure_induction (fun _ => id) ⟨0, upper_zero⟩ ?_ ?_, fun m => Subgroup.subset_closure m⟩
  · rintro _ _ - - ⟨y, rfl⟩ ⟨z, rfl⟩; exact ⟨_, upper_unipotentMul y z⟩
  · rintro _ - ⟨y, rfl⟩; exact ⟨_, upper_unipotentInv y⟩

variable [NumberField E]

theorem global_upper (γ : Above n → E) : global (upper γ) = upper (rat γ) := map_upper ..

theorem global_lower (γ : Above n → E) : global (lower γ) = lower (rat γ) := map_lower ..

theorem rat_unipotentMul (γ δ : Above n → E) : rat (umul γ δ) = umul (rat γ) (rat δ) := map_unipotentMul γ δ (algebraMap E _)

theorem rat_unipotentInv (γ : Above n → E) : rat (uinv γ) = uinv (rat γ) := map_unipotentInv γ (algebraMap E _)

theorem simple_rat (γ : Above n → E) : simple (rat γ) = algebraMap E _ (simple γ) := (map_simple (algebraMap E _) γ).symm

theorem Triangular.existsUnique {ι : Type} [Finite ι] {ρ : ι → ℕ} {T : (ι → Adele E) → ι → Adele E} (t : Triangular ρ T) :
    ∃! γ, T (rat γ) ∈ Set.univ.pi fun _ => domain E := by
  choose r m u using existsUnique_rat (F := E) (ι := Unit)
  have e (a : E) (z) : z ∈ domain E ↔ r (fun _ => z - algebraMap E _ a) () = a :=
    ⟨fun h => congr($(u _ (fun _ => a) (by simpa)) ()).symm, fun h => by simpa [h] using m (fun _ => z - algebraMap E _ a) () trivial⟩
  let Φ (γ : ι → E) (i) := r (fun _ => T (rat γ) i - rat γ i) ()
  have c (k γ δ i) (l : ρ i < k) : Φ^[k] γ i = Φ^[k] δ i := by
    induction k generalizing i with
    | zero => omega
    | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact congr(r (fun _ => $(t _ _ i fun j h => congrArg (algebraMap E _) (ih j (by omega)))) ())
  obtain ⟨k, l⟩ := Finite.exists_le ρ
  replace c (γ δ) : Φ^[k + 1] γ = Φ^[k + 1] δ := funext fun i => c _ _ _ _ (Nat.lt_succ_of_le (l i))
  have (γ : ι → E) : T (rat γ) ∈ Set.univ.pi (fun _ => domain E) ↔ Φ γ = γ := Set.mem_univ_pi.trans ((forall_congr' fun i => e (γ i) _).trans funext_iff.symm)
  simp only [this]
  exact ⟨Φ^[k + 1] 0, (Function.Commute.self_iterate Φ _ 0).trans (c ..), fun γ h => (Function.iterate_fixed h _).symm.trans (c ..)⟩

theorem existsUnique_cell_left (y : Above n → Adele E) : ∃! γ, umul (rat γ) y ∈ Set.univ.pi fun _ => domain E := (triangular_right y).existsUnique

theorem existsUnique_cell_right (y : Above n → Adele E) : ∃! γ, umul y (rat γ) ∈ Set.univ.pi fun _ => domain E := (triangular_left y).existsUnique

namespace Series

variable (n E) in
def Uni := Above n → E

instance : Countable (Uni n E) := have := countable E; inferInstanceAs (Countable (_ → E))

instance : Countable (Uni n E)ᵐᵒᵖ := MulOpposite.unop_injective.countable

instance : Group (Uni n E) where
  mul := umul
  one := (0 : Above n → E)
  inv := uinv
  mul_assoc := unipotentMul_assoc
  one_mul := zero_unipotentMul
  mul_one := unipotentMul_zero
  inv_mul_cancel := unipotentInv_unipotentMul

instance : MulAction (Uni n E) (Above n → Adele E) where
  smul γ := umul (rat γ)
  one_smul y := show umul (rat 0) y = y by simp
  mul_smul γ δ y := show umul (rat (umul γ δ)) y = _ by rw [rat_unipotentMul, unipotentMul_assoc]; rfl

instance : MulAction (Uni n E)ᵐᵒᵖ (Above n → Adele E) where
  smul γ y := umul y (rat γ.unop)
  one_smul y := show umul y (rat 0) = y by simp
  mul_smul γ δ y := show umul y (rat (umul δ.unop γ.unop)) = _ by rw [rat_unipotentMul, ← unipotentMul_assoc]; rfl

instance : MeasurableConstSMul (Uni n E) (Above n → Adele E) := ⟨fun _ => (measurePreserving_unipotentMul_left _).measurable⟩
instance : MeasurableConstSMul (Uni n E)ᵐᵒᵖ (Above n → Adele E) := ⟨fun _ => (measurePreserving_unipotentMul_right _).measurable⟩

instance : SMulInvariantMeasure (Uni n E) (Above n → Adele E) volume := ⟨fun _ _ m => (measurePreserving_unipotentMul_left _).measure_preimage m.nullMeasurableSet⟩
instance : SMulInvariantMeasure (Uni n E)ᵐᵒᵖ (Above n → Adele E) volume := ⟨fun _ _ m => (measurePreserving_unipotentMul_right _).measure_preimage m.nullMeasurableSet⟩

variable (n E) in
abbrev tile : Set (Above n → Adele E) := Set.univ.pi fun _ => domain E

theorem measurable_tile : MeasurableSet (tile n E) := .univ_pi fun _ => measurableSet_domain

theorem fundamental_left (z : Above n → Adele E) : IsFundamentalDomain (Uni n E) ((umul · z) ⁻¹' tile n E) :=
  .mk' ((measurePreserving_unipotentMul_right z).measurable measurable_tile).nullMeasurableSet fun y => by
    simpa only [← unipotentMul_assoc] using! existsUnique_cell_left (umul y z)

theorem fundamental_right (z : Above n → Adele E) : IsFundamentalDomain (Uni n E)ᵐᵒᵖ (umul z ⁻¹' tile n E) :=
  .mk' ((measurePreserving_unipotentMul_left z).measurable measurable_tile).nullMeasurableSet fun y => MulOpposite.op_bijective.existsUnique_iff.2 <| by
    simpa only [unipotentMul_assoc] using! existsUnique_cell_right (umul z y)

theorem tile_left : IsFundamentalDomain (Uni n E) (tile n E) := by simpa using fundamental_left (0 : Above n → Adele E)

theorem tile_right : IsFundamentalDomain (Uni n E)ᵐᵒᵖ (tile n E) := by simpa [funext zero_unipotentMul] using fundamental_right (0 : Above n → Adele E)

end Series

open Series
variable {f : (Above n → Adele E) → V}

theorem tsum_lintegral_cell_left (f : (Above n → Adele E) → ℝ≥0∞) : ∑' γ, ∫⁻ y, f (umul (rat γ) y) ∂cell E (Above n) = ∫⁻ y, f y := by
  rw [cell_eq]; exact (tile_left.lintegral_eq_tsum'' f).symm

theorem tsum_lintegral_cell_right (f : (Above n → Adele E) → ℝ≥0∞) : ∑' γ, ∫⁻ y, f (umul y (rat γ)) ∂cell E (Above n) = ∫⁻ y, f y := by
  rw [cell_eq, tile_right.lintegral_eq_tsum'' f, ← MulOpposite.opEquiv.tsum_eq]; rfl

theorem tsum_integral_cell_left (i : Integrable f) : ∑' γ, ∫ y, f (umul (rat γ) y) ∂cell E (Above n) = ∫ y, f y := by
  rw [cell_eq]; exact (tile_left.integral_eq_tsum'' f i).symm

theorem tsum_integral_cell_right (i : Integrable f) : ∑' γ, ∫ y, f (umul y (rat γ)) ∂cell E (Above n) = ∫ y, f y := by
  rw [cell_eq, tile_right.integral_eq_tsum'' f i, ← MulOpposite.opEquiv.tsum_eq]; rfl

theorem integral_cell_tsum_left (i : Integrable f) : ∫ y, ∑' γ, f (umul (rat γ) y) ∂cell E (Above n) = ∫ y, f y := by
  have := countable E
  rw [integral_tsum (fun γ => ?_) ((tsum_lintegral_cell_left (‖f ·‖ₑ)).trans_ne i.2.ne), tsum_integral_cell_left i]
  rw [cell_eq]; exact (i.1.comp_measurePreserving (measurePreserving_unipotentMul_left _)).restrict

theorem integral_cell_tsum_right (i : Integrable f) : ∫ y, ∑' γ, f (umul y (rat γ)) ∂cell E (Above n) = ∫ y, f y := by
  have := countable E
  rw [integral_tsum (fun γ => ?_) ((tsum_lintegral_cell_right (‖f ·‖ₑ)).trans_ne i.2.ne), tsum_integral_cell_right i]
  rw [cell_eq]; exact (i.1.comp_measurePreserving (measurePreserving_unipotentMul_right _)).restrict

theorem integral_cell_unipotentMul_right (p : ∀ γ y, f (umul (rat γ) y) = f y) (z) : ∫ y, f (umul y z) ∂cell E (Above n) = ∫ y, f y ∂cell E (Above n) := by
  rw [cell_eq, ← (measurePreserving_unipotentMul_right z).setIntegral_preimage_emb (unipotentMulRight z).measurableEmbedding f]
  exact tile_left.setIntegral_eq (fundamental_left z) fun γ y => (congrArg f (unipotentMul_assoc ..)).trans (p γ _)

theorem integral_cell_unipotentMul_left (p : ∀ γ y, f (umul y (rat γ)) = f y) (z) : ∫ y, f (umul z y) ∂cell E (Above n) = ∫ y, f y ∂cell E (Above n) := by
  rw [cell_eq, ← (measurePreserving_unipotentMul_left z).setIntegral_preimage_emb (unipotentMulLeft z).measurableEmbedding f]
  exact tile_right.setIntegral_eq (fundamental_right z) fun γ y => (congrArg f (unipotentMul_assoc ..)).symm.trans (p γ.unop _)

theorem integral_cell_unipotentInv (p : ∀ γ y, f (umul (rat γ) y) = f y) : ∫ y, f (uinv y) ∂cell E (Above n) = ∫ y, f y ∂cell E (Above n) := by
  have d : IsFundamentalDomain (Uni n E) (uinv ⁻¹' tile n E) := .mk' (continuous_unipotentInv.measurable measurable_tile).nullMeasurableSet fun y =>
    (Function.Involutive.bijective (unipotentInv_unipotentInv₂ (n := n) (R := E))).existsUnique_iff.2 <| by
      have e (γ) : umul (uinv y) (rat γ) = uinv (umul (rat (uinv γ)) y) := upper_injective (by simp [rat_unipotentInv, upper_unipotentMul, upper_unipotentInv])
      simpa only [e] using! existsUnique_cell_right (uinv y)
  rw [cell_eq, tile_left.setIntegral_eq d p, ← measurePreserving_unipotentInv.setIntegral_preimage_emb
    (MeasurableEquiv.ofInvolutive _ unipotentInv_unipotentInv₂ continuous_unipotentInv.measurable).measurableEmbedding f, Function.Involutive.preimage unipotentInv_unipotentInv₂]

end RamanujanBound.Change
