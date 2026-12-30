import Gln.GaussianModel.Foundations.Flow.Constructions
import Gln.GaussianModel.Foundations.Zeros.HarmonicAnalysis.PeterWeyl

noncomputable section
namespace GaussianFoundations.Motives.Induction
open MeasureTheory ComplexConjugate Zeros GaussianFoundations.Flow
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] (μ : Measure G)

open Classical in
structure Characters {I : Type} (χ : I → C(G, ℂ)) : Prop where
  rep (i) : ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (π : G →* Matrix ι ι ℂ), Continuous π ∧ (∀ g, star (π g) = π g⁻¹) ∧
    (∀ M, (∀ g, Commute M (π g)) → ∃ c : ℂ, M = c • 1) ∧ ∀ g, χ i g = (π g).trace
  orthonormal (i j) : ∫ g, χ i g * conj (χ j g) ∂μ = if i = j then 1 else 0
  dense (f : C(G, ℂ)) : (∀ x y, f (x * y) = f (y * x)) → f ∈ closure (Submodule.span ℂ (Set.range χ) : Set C(G, ℂ))

theorem exists_characters [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace.MetrizableSpace G] [BorelSpace G] [μ.IsHaarMeasure]
    [IsProbabilityMeasure μ] : ∃ (I : Type) (χ : I → C(G, ℂ)), Characters μ χ := by
  let e : G →* (prod G).ker := (inr G).toMonoidHom.codRestrict _ pos_inr
  have c : Continuous e := (inr G).continuous.subtype_mk _
  have inv (z : (prod G).ker) : e (snd G z) = z := Subtype.ext (prod_ext z.2.symm rfl)
  refine ⟨Irr (prod G), fun χ => ⟨χ.1 ∘ inr G, (Irr.continuous χ.2).comp (inr G).continuous⟩, ?_, fun χ ψ => ?_, fun f h => ?_⟩
  · rintro ⟨_, σ, irr, rfl⟩
    refine ⟨σ.ι, _, _, σ.hom.comp (inr G).toMonoidHom, σ.continuous.comp (inr G).continuous,
      fun g => (σ.unitary _).symm.trans (by simp), fun M h => irr.2 M fun z => ?_, fun _ => rfl⟩
    rw [← real_mul_inr z, map_mul, σ.real, one_mul]
    exact h _
  · refine ((e.measurePreserving (μ := μ) (ν := haar _) c (fun z => ⟨_, inv z⟩) (by simp)).integral_comp
      (c.isClosedEmbedding fun a b h => congr(snd G $h)).measurableEmbedding fun z => χ.1 z * conj (ψ.1 z)).trans ?_
    rw [Irr.orthonormal χ.2 ψ.2]; congr 1; exact propext Subtype.val_inj
  refine Metric.mem_closure_iff.2 fun ε pos => ?_
  obtain ⟨p, m, le⟩ := Irr.dense (Z := prod G) (f := fun z => f (snd G z)) (by fun_prop) (fun _ _ => h ..) (half_pos pos)
  obtain ⟨n, a, χ, rfl⟩ := Submodule.mem_span_set'.1 m
  refine ⟨_, Submodule.sum_smul_mem (t := .univ) _ a fun i _ => Submodule.subset_span ⟨χ i, rfl⟩,
    ((ContinuousMap.dist_le (half_pos pos).le).2 fun g => ?_).trans_lt (half_lt_self pos)⟩
  simpa [dist_eq_norm] using! le (e g)

end GaussianFoundations.Motives.Induction
