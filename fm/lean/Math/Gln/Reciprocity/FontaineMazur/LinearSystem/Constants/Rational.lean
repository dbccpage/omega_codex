import Gln.Reciprocity.FontaineMazur.LinearSystem.Basic

noncomputable section

open MetricLattice ValuedModule Matrix Module

namespace FontaineMazurTheory.System.Constants

variable {Λ : DepthSpace} {ι κ : Type} [Fintype ι] [Fintype κ] {M : System Λ}

def vectors (A : M.Sub ι) : Submodule ℚ (ι → ℚ) where
  carrier := {v | ∀ w : M.Carrier, (fun i => v i • w) ∈ A}
  zero_mem' w := by simp only [Pi.zero_apply, zero_smul]; exact zero_mem A
  add_mem' h h' w := by simp only [Pi.add_apply, add_smul]; exact add_mem (h w) (h' w)
  smul_mem' c v h w := by simpa only [Pi.smul_apply, smul_eq_mul, mul_comm c, mul_smul] using h (c • w)

theorem map_top_le_iff (t : Matrix ι κ ℚ) (A : M.Sub ι) :
    Sub.map t ⊤ ≤ A ↔ LinearMap.range t.mulVecLin ≤ vectors A := by
  classical
  rw [Sub.map_le_iff_forall_onTuples_mem, range_mulVecLin, Submodule.span_le, Set.range_subset_iff]
  refine ⟨fun h k w => ?_, fun h x _ => ?_⟩
  · convert h (Pi.single k w) (Sub.mem_top _)
    simp [onTuples_apply, Pi.single_apply]
  · convert sum_mem fun k (_ : k ∈ Finset.univ) => h k (x k)
    ext i
    simp [onTuples_apply]

theorem exists_rational (neutral : M.IsNeutral) (V : Submodule ℚ (ι → ℚ)) : ∃ C : M.Sub ι,
    (∀ A, C ≤ A ↔ V ≤ vectors A) ∧ val C = finrank ℚ V ∧ M.FinDeg C ∧ 0 ≤ M.deg 0 C := by
  classical
  let f := V.subtype ∘ₗ (finBasis ℚ V).equivFun.symm.toLinearMap
  obtain ⟨g, inv⟩ := f.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (V.injective_subtype.comp (LinearEquiv.injective _)))
  have inv : g.toMatrix' * f.toMatrix' = 1 := by rw [← LinearMap.toMatrix'_comp, inv, LinearMap.toMatrix'_id]
  have ker : (⊤ : M.Sub _).infKer f.toMatrix' = ⊥ := le_bot_iff.1 <| Sub.le_def.2 fun x hx => by
    have := congr(g.toMatrix'.onTuples M.Carrier $((Sub.mem_infKer.1 hx).2))
    rwa [← onTuples_mul, inv, onTuples_one, map_zero, ← Sub.mem_bot] at this
  refine ⟨Sub.map f.toMatrix' ⊤, fun A => ?_, ?_, FinDeg.top.map _, ?_⟩
  · rw [map_top_le_iff, ← toLin'_apply', toLin'_toMatrix', LinearEquiv.range_comp, Submodule.range_subtype]
  · rw [RankModule.val_eq_dim, RankModule.dim_map_of_infKer_eq_bot ker, RankModule.dim_top, Fintype.card_fin]
  · simpa [ker, neutral.deg_top] using
      deg_le_infKer_add_map (M := M) (t := f.toMatrix') (δ := 0) (γ := 0) (fun _ _ _ => le_rfl) .top

theorem exists_rationalHom (neutral : M.IsNeutral) {E : Type} [AddCommGroup E] [Module ℚ E] (e : E ≃ₗ[ℚ] ι → ℚ) :
    ∃ c : BoundedLatticeHom (Submodule ℚ E) (M.Sub ι),
      ∀ V, val (c V) = finrank ℚ V ∧ M.FinDeg (c V) ∧ 0 ≤ M.deg 0 (c V) := by
  have : FiniteDimensional ℚ E := e.symm.finiteDimensional
  choose c le val_eq rest using fun V : Submodule ℚ E => exists_rational neutral (V.map e.toLinearMap)
  simp only [LinearEquiv.finrank_map_eq] at val_eq
  have gc : GaloisConnection c fun A => (vectors A).comap e.toLinearMap := fun V A =>
    (le V A).trans Submodule.map_le_iff_le_comap
  refine ⟨{ toFun := c, map_sup' _ _ := gc.l_sup, map_inf' V V' := ?_, map_top' := ?_, map_bot' := gc.l_bot },
    fun V => ⟨val_eq V, rest V⟩⟩
  · refine eq_of_le_of_val_le (gc.monotone_l.map_inf_le V V') ?_
    have h := val_sup_add_val_inf (c V) (c V')
    have h' := congrArg (Nat.cast (R := ℝ)) (Submodule.finrank_sup_add_finrank_inf_eq V V')
    simp only [← gc.l_sup, val_eq, Nat.cast_add] at h h' ⊢
    linarith
  · exact eq_of_le_of_val_le le_top (by simp [val_eq, e.finrank_eq])

end FontaineMazurTheory.System.Constants
