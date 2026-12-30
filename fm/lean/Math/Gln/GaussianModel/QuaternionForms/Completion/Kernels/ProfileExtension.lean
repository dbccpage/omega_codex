import Gln.GaussianModel.QuaternionForms.GlobalCurve.TranslationsAndPeriods
import Gln.GaussianModel.QuaternionForms.Disc.Group.Theorems

noncomputable section
namespace QuaternionForms.Kernels
open Set Function Filter Topology Metric Cocompact
open GaussianFoundations (Flow)

variable {Z : Flow} {D : Subgroup Z} [Cocompact D]

theorem exists_extension (Q : Profile D) {U : Set Z} (o : IsOpen U) (s : (↑) '' tsupport Q ⊆ U) :
    ∃ P : Profile Z, P.comap (incl D) = Q ∧ tsupport P ⊆ U ∧ ∀ σ : D, σ.1 ∈ tsupport P → σ ∈ tsupport Q := by
  obtain e | ne := (tsupport Q).eq_empty_or_nonempty
  · exact ⟨0, by simp [Profile.tsupport_eq_empty.1 e]⟩
  have K := Q.isCompact_tsupport.image continuous_subtype_val
  obtain ⟨g, e⟩ := ContinuousMap.exists_extension' (closed (D := D)).isClosedEmbedding_subtypeVal ⟨Q, Q.continuous⟩
  replace e (σ : D) : g σ = Q σ := congrFun e σ
  obtain ⟨b, one, sub, -⟩ := Profile.exists_bump K o s
  refine ⟨⟨fun σ => b σ * max (g σ - infDist σ ((↑) '' tsupport Q)) 0, by fun_prop, fun σ => mul_nonneg (by simp) (by simp), b.compact.mul_right⟩,
    Profile.ext fun σ => ?_, tsupport_mul_subset_left.trans sub, fun σ m => ?_⟩
  · by_cases m : σ ∈ tsupport Q
    · simp [one _ ⟨σ, m, rfl⟩, infDist_zero_of_mem (mem_image_of_mem Subtype.val m), e]
    · simp [e, Q.eq_zero_of_notMem m, infDist_nonneg]
  · have : infDist σ.1 ((↑) '' tsupport Q) ≤ g σ := le_on_closure (f := (infDist · _))
      (fun σ n => by by_contra! h; simp [h.le] at n) (by fun_prop) (by fun_prop) m
    by_contra n
    exact ((K.isClosed.notMem_iff_infDist_pos (ne.image _)).1 (by simpa)).not_ge (this.trans (by simp [e, Q.eq_zero_of_notMem n]))

def wide (Q : Profile D) : Profile Z := (exists_extension Q isOpen_univ (subset_univ _)).choose

@[simp] theorem comap_wide (Q : Profile D) : (wide Q).comap (incl D) = Q := (exists_extension Q isOpen_univ (subset_univ _)).choose_spec.1

theorem tsupport_wide {Q : Profile D} {σ : D} : σ.1 ∈ tsupport (wide Q) → σ ∈ tsupport Q :=
  (exists_extension Q isOpen_univ (subset_univ _)).choose_spec.2.2 σ

theorem exists_fits {B C P : Profile D} (h : B.FitsInside C P) :
    ∃ B' C' : Profile Z, B'.comap (incl D) = B ∧ C'.comap (incl D) = C ∧ B'.FitsInside C' (wide P) := by
  obtain ⟨U, V, u, v, s, t, l⟩ := generalized_tube_lemma (B.isCompact_tsupport.image continuous_subtype_val)
    (C.isCompact_tsupport.image continuous_subtype_val) (n := {p : Z × Z | wide B p.1 + wide C p.2 / expo p.1 < wide P (p.1 * p.2)})
    (isOpen_lt (by fun_prop (disch := simp)) (by fun_prop)) (by
      rintro ⟨_, _⟩ ⟨⟨σ, m, rfl⟩, τ, n, rfl⟩
      have := h σ m τ n
      rwa [← comap_wide B, ← comap_wide C, ← comap_wide P] at this)
  obtain ⟨B', b, s, -⟩ := exists_extension B u s
  obtain ⟨C', c, t, -⟩ := exists_extension C v t
  refine ⟨wide B ⊓ B', wide C ⊓ C', by simp [b], by simp [c], fun σ m τ n =>
    lt_of_le_of_lt ?_ (l (mk_mem_prod (s (Profile.tsupport_mono inf_le_right m)) (t (Profile.tsupport_mono inf_le_right n))))⟩
  gcongr <;> simp

end QuaternionForms.Kernels
