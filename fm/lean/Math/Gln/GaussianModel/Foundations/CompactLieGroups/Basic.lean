import Gln.GaussianModel.Foundations.CompactLieGroups.LieAlgebra

noncomputable section
namespace GaussianFoundations.Lie
open Filter Topology Set Function TopologicalSpace

section
variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

theorem IsLie.eventually_le_ker [IsLie H] (f : G →* H) (c : Continuous f) : ∀ᶠ V in (𝓝 (1 : G)).smallSets, ∀ S : Subgroup G, ↑S ⊆ V → S ≤ f.ker :=
  have ⟨_, n, h⟩ := IsLie.out (G := H)
  eventually_smallSets.2 ⟨_, c.tendsto' 1 1 f.map_one n, fun _ v S s => S.map_eq_bot_iff.1 (h _ (image_subset_iff.2 (s.trans v)))⟩

theorem IsLie.of_family {ι : Type*} [Finite ι] {H : ι → Type*} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)] [∀ i, IsLie (H i)]
    (f : ∀ i, G →* H i) (c : ∀ i, Continuous (f i)) (h : ∀ g, (∀ i, f i g = 1) → g = 1) : IsLie G :=
  have ⟨V, n, k⟩ := (eventually_all.2 fun i => eventually_le_ker (f i) (c i)).exists_mem_of_smallSets
  ⟨V, n, fun S s => S.eq_bot_iff_forall.2 fun g m => h g fun i => k i S s m⟩

theorem IsLie.of_injective [IsLie H] (f : G →* H) (c : Continuous f) (i : Injective f) : IsLie G :=
  .of_family (fun _ : Unit => f) (fun _ => c) fun _ h => i ((h ()).trans f.map_one.symm)

theorem IsLie.of_equiv [IsLie H] (e : G ≃ₜ* H) : IsLie G := .of_injective (e : G →* H) e.continuous e.injective

instance (priority := 100) IsLie.of_discrete [DiscreteTopology G] : IsLie G := ⟨{1}, by simp, fun S h => S.eq_bot_iff_forall.2 h⟩

instance IsLie.subgroup [IsLie G] (S : Subgroup G) : IsLie S := .of_injective S.subtype continuous_subtype_val Subtype.val_injective

instance IsLie.pi {ι : Type*} [Finite ι] {H : ι → Type*} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)] [∀ i, IsLie (H i)] : IsLie (∀ i, H i) :=
  .of_family (Pi.evalMonoidHom H) continuous_apply fun _ => funext

instance IsLie.prod [IsLie G] [IsLie H] : IsLie (G × H) :=
  have ⟨V, n, a, b⟩ := ((eventually_le_ker (.fst G H) continuous_fst).and (eventually_le_ker (.snd G H) continuous_snd)).exists_mem_of_smallSets
  ⟨V, n, fun S s => S.eq_bot_iff_forall.2 fun _ m => Prod.ext (a S s m) (b S s m)⟩

end

theorem IsLie.of_rep {G A : Type} [Group G] [TopologicalSpace G] [NormedRing A] [NormedAlgebra ℝ A] (ρ : G →* A) (c : Continuous ρ)
    (i : Injective ρ) : IsLie G := ⟨Galois.noSmallSubgroups_of_injective ρ c i⟩

instance IsLie.circle : IsLie Circle := .of_rep Circle.coeHom continuous_subtype_val Circle.coe_injective

section
open scoped Matrix.Norms.Operator
variable {n K : Type} [Fintype n] [DecidableEq n] [RCLike K]

instance IsLie.unitaryGroup : IsLie (Matrix.unitaryGroup n K) :=
  .of_rep (Matrix.unitaryGroup n K).subtype continuous_subtype_val Subtype.val_injective

instance IsLie.specialUnitaryGroup : IsLie (Matrix.specialUnitaryGroup n K) :=
  .of_rep (Matrix.specialUnitaryGroup n K).subtype continuous_subtype_val Subtype.val_injective

instance IsLie.so3 : IsLie SpecialOrthogonalThree := .specialUnitaryGroup (K := ℝ)

end

instance (priority := 10) IsLie.secondCountable (G : Type) [TopologicalSpace G] [Group G] [IsLie G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] : SecondCountableTopology G :=
  have ⟨n, _, c, _, i⟩ := exists_faithful G
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℂ) := inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℂ))
  (c.isClosedEmbedding i).secondCountableTopology

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MetrizableSpace G]

def sandwich : C(G, C(G × G, G)) := .curry ⟨fun p => p.2.1 * p.1 * p.2.2, by fun_prop⟩

abbrev invariantMetric : MetricSpace G :=
  have : Injective (sandwich G) := fun _ _ e => by simpa [sandwich] using congr($e 1)
  @IsEmbedding.comapMetricSpace G C(G × G, G) _ (letI := metrizableSpaceMetric G; inferInstance) (sandwich G)
    ((sandwich G).continuous.isClosedEmbedding this).isEmbedding

variable {G} in
theorem invariantMetric_dist (a b x y : G) : (invariantMetric G).dist (a * x * b) (a * y * b) = (invariantMetric G).dist x y := by
  suffices h : ∀ a b x y : G, (invariantMetric G).dist (a * x * b) (a * y * b) ≤ (invariantMetric G).dist x y from
    (h ..).antisymm (by simpa [mul_assoc] using h a⁻¹ b⁻¹ (a * x * b) (a * y * b))
  intro a b x y
  let := metrizableSpaceMetric G
  change dist (sandwich G _) (sandwich G _) ≤ dist (sandwich G _) (sandwich G _)
  refine (ContinuousMap.dist_le dist_nonneg).2 fun p => le_trans ?_ (ContinuousMap.dist_apply_le_dist (p.1 * a, b * p.2))
  simp [sandwich, mul_assoc]

instance invariantMetric_left : @IsIsometricSMul G G (letI := invariantMetric G; inferInstance) _ :=
  letI := invariantMetric G
  ⟨fun a => .of_dist_eq fun x y => by simpa using invariantMetric_dist a 1 x y⟩

instance invariantMetric_right : @IsIsometricSMul Gᵐᵒᵖ G (letI := invariantMetric G; inferInstance) _ :=
  letI := invariantMetric G
  ⟨fun a => .of_dist_eq fun x y => by simpa using invariantMetric_dist 1 a.unop x y⟩

example (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [IsLie G] :
    let m := invariantMetric G
    IsIsometricSMul G G ∧ IsIsometricSMul Gᵐᵒᵖ G ∧ @CompactSpace G m.toUniformSpace.toTopologicalSpace := by
  intro m; exact ⟨inferInstance, inferInstance, inferInstance⟩

end GaussianFoundations.Lie
