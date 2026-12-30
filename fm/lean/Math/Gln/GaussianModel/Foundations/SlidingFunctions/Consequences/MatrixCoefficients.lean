import Gln.GaussianModel.Foundations.SlidingFunctions.Consequences.IndependenceOfChoices

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Consequences
open Systems Matrix Module
variable {G : Type} [Group G] [Calculus] {f u x : G → ℂ}

theorem entry_mem {H : Subgroup G} {d} {ρ : H →* Matrix (Fin d) (Fin d) ℂ} (h : IsSemisimple ρ) (i j) :
    ∃ x ∈ translates H (char ρ), ∀ g : H, x g = ρ g i j :=
  ⟨_, (Characters.mem_translates_char h).2 ⟨single j i 1, rfl⟩, by simp [trace_mul_single]⟩

theorem irreducible_of_isIrr {d} {ρ : G →* Matrix (Fin d) (Fin d) ℂ} (h : IsIrr ⊤ fun g => (ρ g).trace) : IsIrreducible ρ := by
  have e : dim (fun g => (ρ g).trace) = d := by simp [dim]
  let T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] G → ℂ := .pi fun g => (traceLinearMap ..).comp (.mulLeft ℂ (ρ g))
  have top : Submodule.span ℂ (Set.range ρ) = ⊤ := Submodule.eq_of_le_of_finrank_le le_top <| by
    refine le_trans ?_ ((Submodule.finrank_mono (translates_le (H := ⊤) (V := (Submodule.span ℂ (Set.range ρ)).map T) (f := fun g => (ρ g).trace).2 fun g _ =>
      ⟨_, Submodule.subset_span ⟨g, rfl⟩, by ext; simp [T]⟩)).trans (Submodule.finrank_map_le T _))
    simp [(Characters.finrank_translates h.isChar le_rfl (by simp)).2, parts, h.pieces_eq, e, finrank_matrix, sq]
  refine ⟨e ▸ h.dim_pos, fun V s => or_iff_not_imp_left.2 fun ne => eq_top_iff.2 fun y _ => ?_⟩
  obtain ⟨x, m, ne⟩ := V.ne_bot_iff.1 ne
  obtain ⟨i, ne⟩ := Function.ne_iff.1 ne
  have (A : Matrix (Fin d) (Fin d) ℂ) : A *ᵥ x ∈ V := Submodule.span_le (p := V.comap ((mulVecBilin ℂ ℂ).flip x)).2 (Set.range_subset_iff.2 fun g => s g x m) (top.ge trivial)
  simpa [vecMulVec_mulVec, inv_mul_cancel₀ ne] using this (vecMulVec y (Pi.single i (x i)⁻¹))

open MeasureTheory in
theorem integral_char [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (h : IsChar ⊤ f) (c : Continuous f) : ∫ g, f g ∂μ = mult ⊤ f 1 := by
  classical
  have int {x : G → ℂ} (c : Continuous x) : Integrable x μ := c.integrable_of_hasCompactSupport (.of_compactSpace x)
  have cont {u} (m : u ∈ parts ⊤ f) := continuous_of_mem_translates (h.mem_translates (mem_parts.1 m)) c
  conv_lhs => rw [← h.sum_parts]; simp only [Finset.sum_apply, Pi.smul_apply, nsmul_eq_mul (α := ℂ)]
  rw [integral_finsetSum _ fun u m => (int (cont m)).const_mul _, Finset.sum_eq_single 1 (fun u m n => ?_) (by simp +contextual [mult_eq_zero.2])]
  · simp
  replace cont := cont m
  obtain ⟨d, ρ, i, rfl⟩ := isIrr_of_mem (mem_parts.1 m)
  obtain ⟨c, -, keep, kill⟩ := Characters.separate 1 {1} i
  have zero : ∑ g ∈ c.support, c g = 0 := by
    simpa [convolve, Finsupp.sum] using congrFun (kill 1 (by simp) (by simpa using isIrr_unit (H := (⊤ : Subgroup G))) n.symm) 1
  simp only [mul_one] at keep
  rw [integral_const_mul, ← keep]; simp only [convolve, Finsupp.sum]
  rw [integral_finsetSum _ fun g _ => int (by fun_prop)]
  simp [integral_const_mul, integral_mul_left_eq_self, ← Finset.sum_mul, zero]

variable (𝒞 : Subsemiring (G → ℂ)) (c : ∀ f ∈ 𝒞, IsChar ⊤ f)

def coefs : Subalgebra ℂ (G → ℂ) where
  carrier := {x | ∃ f ∈ 𝒞, x ∈ translates ⊤ f}
  mul_mem' := fun ⟨f, a, x⟩ ⟨g, b, y⟩ => ⟨_, mul_mem a b, Products.translates_mul (c f a) (c g b) ▸ Submodule.mul_mem_mul x y⟩
  add_mem' := fun ⟨f, a, x⟩ ⟨g, b, y⟩ => ⟨_, add_mem a b, by
    simp only [Characters.translates_eq (c _ (add_mem a b)) le_rfl, (c f a).pieces_add (c g b), Multiset.mem_add, iSup_or, iSup_sup_eq,
      ← Characters.translates_eq (c f a) le_rfl, ← Characters.translates_eq (c g b) le_rfl]
    exact Submodule.add_mem_sup x y⟩
  algebraMap_mem' a := ⟨1, one_mem _, Algebra.algebraMap_eq_smul_one (A := G → ℂ) a ▸ Submodule.smul_mem _ a self_mem_translates⟩

variable {𝒞 c}

theorem mem_coefs (h : IsChar ⊤ f) : f ∈ coefs 𝒞 c ↔ ∀ u ∈ pieces ⊤ f, ∃ g ∈ 𝒞, u ∈ pieces ⊤ g :=
  ⟨fun ⟨g, a, t⟩ _ m => ⟨g, a, (Characters.mem_pieces_iff (c g a) le_rfl).2 ⟨isIrr_of_mem m, translates_le_of_mem t (h.mem_translates m)⟩⟩,
    fun all => h.sum_pieces ▸ multiset_sum_mem _ fun u m => (all u m).imp fun g a => ⟨a.1, (c g a.1).mem_translates a.2⟩⟩

theorem dual_mem_coefs (h : ∀ f ∈ 𝒞, dual f ∈ coefs 𝒞 c) : x ∈ coefs 𝒞 c → dual x ∈ coefs 𝒞 c := fun ⟨f, a, t⟩ => (h f a).imp fun g b => ⟨b.1,
  translates_le (V := (translates ⊤ g).comap (.funLeft ℂ ℂ (·⁻¹))).2 (fun y _ => by
    convert translate_mem_of_mem b.2 (Subgroup.mem_top y⁻¹) using 0
    refine Iff.of_eq (congrArg (· ∈ translates ⊤ g) (funext fun z => ?_))
    simpa [dual] using (c f a).mem_classes.2 z⁻¹ trivial y) t⟩

theorem star_mem_coefs (h : ∀ f ∈ 𝒞, star f ∈ coefs 𝒞 c) : x ∈ coefs 𝒞 c → star x ∈ coefs 𝒞 c := fun ⟨f, a, t⟩ => (h f a).imp fun g b => ⟨b.1,
  translates_le (H := ⊤) (f := f) (V := (translates ⊤ g).comap (starLinearEquiv ℂ).toLinearMap).2 (fun _ m => by exact translate_mem_of_mem b.2 m) t⟩

end GaussianFoundations.SlidingFunctions.Consequences
