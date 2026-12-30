import Gln.GaussianModel.Foundations.Motives.ArtinInduction.Casimir

noncomputable section
namespace GaussianFoundations.Motives.Induction
open GaussianFoundations.Lie Set Filter MeasureTheory
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [IsLie G] {g x : G}

variable (G) in
abbrev Component := G ⧸ Subgroup.normalClosure (range (Exp (G := G)))

instance : DiscreteTopology (Component G) := QuotientGroup.discreteTopology (isOpen_of_Exp_mem fun X => Subgroup.subset_normalClosure ⟨X, rfl⟩)
instance : Fintype (Component G) := @Fintype.ofFinite _ finite_of_compact_of_discrete

@[simp] theorem coe_Exp (X : Alg G) : ((Exp X : G) : Component G) = 1 := (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure ⟨X, rfl⟩)

def coset (c : Component G) : Set G := {x | x = c}

@[simp] theorem mem_coset {c} : x ∈ coset c ↔ x = c := Iff.rfl

theorem isClopen_coset (c : Component G) : IsClopen (coset c) := (isClopen_discrete {c}).preimage QuotientGroup.continuous_mk

variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G}

theorem measurableSet_coset (c : Component G) : MeasurableSet (coset c) := (isClopen_coset c).2.measurableSet

theorem invariant_coset {X : Alg G} (h : MeasurePreserving (Exp X * ·) ν ν) (c) :
    MeasurePreserving (Exp X * ·) (ν.restrict (coset c)) (ν.restrict (coset c)) := by
  convert h.restrict_preimage (measurableSet_coset c) using 2
  ext; simp

theorem exists_int [IsProbabilityMeasure ν] (mem : ∀ᵐ x ∂ν, x ∈ cartan g) (inv : ∀ y ∈ cartan g, MeasurePreserving (y * ·) ν ν)
    {F : G → ℂ} (c : Continuous F) (h : (fun k => F (g ^ (k + 1))) ∈ sums) : ∃ m : ℤ, ∫ x, F x ∂ν = m := by
  obtain ⟨m, p, n, e⟩ := exists_mean h
  have : ∫ x, ∑ j ∈ p.support, p.coeff j * (F (g ^ j * x) - m) ∂ν = 0 := integral_eq_zero_of_ae <| mem.mono fun x a =>
    (isClosed_eq (f := fun x => ∑ j ∈ p.support, p.coeff j * (F (g ^ j * x) - m)) (by fun_prop) continuous_zero).mem_of_mapClusterPt
      (mapClusterPt_atTop_pow_iff_mem_topologicalClosure_zpowers.2 a) <| (eventually_ne_atTop 0).mono fun
        | k + 1, _ => by simpa only [add_assoc, pow_add g _ (k + 1)] using! e k
  have shift (j : ℕ) : ∫ x, F (g ^ j * x) - m ∂ν = ∫ x, F x ∂ν - m := by
    rw [integral_sub integrable integrable, (inv _ (pow_mem (mem_cartan g) j)).integral_comp (Homeomorph.mulLeft _).measurableEmbedding]; simp
  rw [integral_finsetSum _ fun _ _ => by exact integrable] at this
  simp only [integral_const_mul, shift, ← Finset.sum_mul, mul_eq_zero, sub_eq_zero] at this
  exact ⟨m, this.resolve_left (by simpa [Polynomial.eval_eq_sum, Polynomial.sum] using n)⟩

variable (g ν) in
structure IsWeyl : Prop where
  kills (c) : Kills (ν.restrict (coset c))
  pos : 0 < ν.real (coset g)
  int {F : G → ℂ} : Continuous F → (fun k => F (g ^ (k + 1))) ∈ sums → ∃ m : ℤ, ∫ x, F x ∂ν = m

theorem exists_weyl (c : Component G) : ∃ g ∈ coset c, ∃ ν, IsFiniteMeasure ν ∧ IsWeyl g ν := by
  obtain ⟨g, gen, e⟩ := dense_generic.exists_mem_open (isClopen_coset c).2 (QuotientGroup.mk_surjective c)
  have cl : IsClosed (cartan g : Set G) := isClosed_closure
  have : CompactSpace (cartan g) := isCompact_iff_compactSpace.1 cl.isCompact
  obtain ⟨μ, _, _⟩ := Galois.exists_haar (cartan g)
  let ν := μ.map Subtype.val
  have val : MeasurePreserving Subtype.val μ ν := measurable_subtype_coe.measurePreserving μ
  have : IsProbabilityMeasure ν := ⟨(Measure.map_apply val.1 .univ).trans measure_univ⟩
  have mem : ∀ᵐ x ∂ν, x ∈ cartan g := (ae_map_iff val.aemeasurable cl.measurableSet).2 (.of_forall (·.2))
  have inv (y) (m : y ∈ cartan g) : MeasurePreserving (y * ·) ν ν :=
    val.of_semiconj (measurePreserving_mul_left μ ⟨y, m⟩) (fun _ => rfl) (by fun_prop)
  have res (c) : (weigh g ν).restrict (coset c) = weigh g (ν.restrict (coset c)) := restrict_withDensity (measurableSet_coset c) _
  refine ⟨g, e, weigh g ν, inferInstance, fun c => ?_, ?_, fun c h => ?_⟩
  · exact res c ▸ kills_weigh (ae_restrict_of_ae mem) fun X m => invariant_coset (inv _ (gen X m)) c
  · refine ENNReal.toReal_pos (fun z => ?_) (by finiteness)
    rw [weigh, withDensity_apply_eq_zero (continuous_density g).measurable.ennreal_ofReal] at z
    exact (((isOpen_ne_fun (ENNReal.continuous_ofReal.comp (continuous_density g)) continuous_const).inter (isClopen_coset _).2).preimage
      continuous_subtype_val).measure_ne_zero μ ⟨⟨g, mem_cartan g⟩, by simp [density_pos]⟩ (val.preimage_null z)
  · rw [integral_weigh]
    exact exists_int mem inv (by fun_prop) (sums.mul_mem (density_mem g) h)

end GaussianFoundations.Motives.Induction
