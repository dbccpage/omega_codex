import Gln.GaussianModel.Foundations.Integers.GaloisExtensions.Descent
import Gln.GaussianModel.Foundations.LargeExtensions.Roots.Defs
import Gln.GaussianModel.Foundations.Galois.Main

namespace GaussianFoundations.Integers
open Galois

theorem isClosure_constants [HasRoots] (L : Lin) [World L] [HasCopies L] : IsClosure (constants L) (constants L) := by
  have r := rich (L := L) le_rfl
  refine (isClosure_self r).2 fun G _ _ _ _ _ _ _ _ c S g m h => ?_
  obtain ⟨Ω, _, _, j, N, cl⟩ := exists_closure r
  have mc : (c.image j.toEmb).In ((constants L).image j).toClass := fun V => ⟨_, m V, rfl⟩
  replace r := r.image j
  obtain ⟨u, -, s⟩ := cl.exists_solution r.1 (h.image j) mc
  obtain ⟨H, _, _, _, _, _, ⟨E⟩⟩ := s.isGaloisExt h.countable h.disjoint r.1 mc
  obtain ⟨f, cont, inj, -⟩ := s.exists_injection h.countable h.disjoint r.1 mc E rfl
  have := (cont.isClosedEmbedding inj).secondCountableTopology
  obtain ⟨σ, inv⟩ := j.exists_inverse
  obtain ⟨L', _, φ, τ, keeps, swaps, n, e⟩ := HasRoots.out E (σ.restrict ((SubField.gc j).monotone_l le_top)) HasCopies.swaps r
    (by rintro ι _ _ ⟨X, x, rfl⟩; exact (congrArg (Neutral ·) (inv X)).mpr x)
  have mu := (Label.field_le (u := u)).1 (le_sup_right (a := (constants L).image j))
  obtain ⟨u', s, k⟩ := Twist.exists_solution φ keeps swaps τ (c' := c) s (fun V => E.le (mc V)) mu fun V => (e (mc V)).trans (φ.eq_iff.2 (inv _))
  exact ⟨u', fun V => k V (n (mu V)), s⟩

end GaussianFoundations.Integers
