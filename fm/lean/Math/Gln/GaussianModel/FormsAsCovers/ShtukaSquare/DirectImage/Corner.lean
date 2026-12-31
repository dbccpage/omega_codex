import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.ColumnModules

noncomputable section
namespace FormsAsCovers.Blur.Image
open GaussianFoundations.Laurent QuaternionForms Function

section
variable {R Λ V Ω ι : Type} [Ring R] [Ring Λ] [AddCommGroup V] [Module R V] [Module Λ V] [SMulCommClass R Λ V] (G : Gauge Λ) {X : ι → Submodule Λ V}

theorem len_pack [Fintype Ω] [DecidableEq Ω] {E : Ω → Ω → R} (u : Hall.IsUnits E) (o : Ω) {f : ι → Ω → R} (comm : ∀ k ω p q, Commute (f k ω) (E p q))
    (kept : ∀ k p q, ∀ ξ ∈ X k, E p q • ξ ∈ X k) :
    G (⨆ k, (X k).map (column Λ V (f k))) ⊥ = Fintype.card Ω * G (⨆ k, (X k).map (DistribSMul.toLinearMap Λ V (∑ ω, E ω o * f k ω))) ⊥ := by
  let Ψ : (Ω → V) →ₗ[Λ] Ω → V := .pi fun q => ∑ ω, DistribSMul.toLinearMap Λ V (E ω q) ∘ₗ .proj ω
  have inj : Injective Ψ := LeftInverse.injective (g := fun ξ ω => ∑ q, E q ω • ξ q) fun ξ => funext fun ω => by
    simp [Ψ, Finset.smul_sum, ← mul_smul, u.mul, ← Finset.sum_smul, u.sum]
  have eq (k ξ q) : Ψ (column Λ V (f k) ξ) q = (∑ ω, E ω o * f k ω) • E o q • ξ := by
    simp [Ψ, ← mul_smul, Finset.sum_mul, mul_assoc, (comm ..).eq, u.mul', Finset.sum_smul]
  have : (⨆ k, (X k).map (column Λ V (f k))).map Ψ = .pi .univ fun _ => ⨆ k, (X k).map (DistribSMul.toLinearMap Λ V (∑ ω, E ω o * f k ω)) := by
    refine le_antisymm ?_ ?_
    · simp only [Submodule.map_le_iff_le_comap, iSup_le_iff]
      exact fun k ξ m q _ => Submodule.mem_iSup_of_mem k ⟨_, kept k o q ξ m, (eq k ξ q).symm⟩
    · simp only [← Submodule.iSup_map_single, Submodule.map_le_iff_le_comap, iSup_le_iff]
      refine fun q k ξ m => ⟨_, Submodule.mem_iSup_of_mem k ⟨_, kept k q o ξ m, rfl⟩, funext fun p => ?_⟩
      by_cases e : p = q <;> simp [eq, e, ← mul_smul, u.mul, Finset.sum_mul, mul_assoc, (comm ..).eq, u.mul']
  rw [← G.map_eq inj, this, Submodule.map_bot, ← Submodule.pi_univ_bot, G.pi]; simp

theorem len_conj {f f' : ι → R} (θ : Rˣ) (e : ∀ k, θ * f k = f' k * θ) (kept : ∀ k, ∀ ξ ∈ X k, θ.1 • ξ ∈ X k ∧ θ⁻¹.1 • ξ ∈ X k) :
    G (⨆ k, (X k).map (DistribSMul.toLinearMap Λ V (f' k))) ⊥ = G (⨆ k, (X k).map (DistribSMul.toLinearMap Λ V (f k))) ⊥ := by
  refine .trans ?_ (G.map_eq (f := DistribSMul.toLinearMap Λ V θ.1) (θ.isUnit.smul_bijective (β := V)).1 ..)
  rw [Submodule.map_bot, Submodule.map_iSup]
  refine congrArg (G · ⊥) (iSup_congr fun k => le_antisymm ?_ ?_)
  · rintro _ ⟨ξ, m, rfl⟩; exact ⟨_, ⟨_, (kept k ξ m).2, rfl⟩, by simp [← mul_smul, ← mul_assoc, e]⟩
  · rintro _ ⟨_, ⟨ξ, m, rfl⟩, rfl⟩; exact ⟨_, (kept k ξ m).1, by simp [← mul_smul, e]⟩

end

variable {R ι : Type} [Sections R]

theorem len_copy [Countable ι] (Y : Space R) (g : 𝔖) (s : ι → R) (t : ι → ℝ) : Y.G (⨆ k, Y.im (g • s k) (t k)) ⊥ = Y.G (⨆ k, Y.im (s k) (t k)) ⊥ := by
  obtain ⟨x, sub⟩ := Set.countable_iff_exists_subset_range.1 (Set.countable_range s)
  obtain ⟨θ, m, u, -, e⟩ := CField.swaps_const g ∅ x Set.countable_empty (by simp)
  obtain ⟨θ', inv⟩ := (Const.isUnit_coe (c := .mk θ m) |>.1 u).exists_right_inv
  have inv : θ * θ' = 1 := congrArg Const.val inv
  exact len_conj Y.G ⟨θ, θ', inv, mul_eq_one_symm inv⟩ (fun k => let ⟨n, h⟩ := sub ⟨k, rfl⟩; h ▸ e n) fun _ _ k => ⟨Y.const_smul_mem m k, Y.const_smul_mem θ'.mem k⟩

end FormsAsCovers.Blur.Image
