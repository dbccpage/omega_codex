import Gln.GaussianModel.Foundations.Integers.FinitenessCriterion.InvariantComplement
import Gln.GaussianModel.Foundations.Integers.FinitenessCriterion.Descent

namespace GaussianFoundations.Integers
open Galois Criterion
variable {Ω : Lin} [Tensor Ω] {K F : SubField Ω}

theorem FiniteDegreeCondition.lin (l : K ≤ F) (h : FiniteDegreeCondition K F) : FiniteDegreeCondition (K.preimage F.incl) ⊤ := h.imp fun d h X _ η hη => by
  obtain ⟨U, k, u⟩ := h _ (F.incl_mem X) η hη
  obtain ⟨U, rfl⟩ := F.exists_incl (l k)
  exact ⟨U, k, by simpa using u⟩

theorem SeparabilityCondition.lin (l : K ≤ F) (h : SeparabilityCondition K F) : SeparabilityCondition (K.preimage F.incl) ⊤ := fun ε' p => (h ε' p).imp fun ε => .imp_right <| by
  intro h D Y X S d _ _ _ δ hδ c
  obtain ⟨U, k, u⟩ := h (F.incl D) _ _ _ d (F.incl_mem Y) (F.incl_mem X) (F.incl_mem S) δ hδ fun Ω' _ x P y s =>
    c Ω' ⟨⟨x.toLax.comp F.incl.toLax, by simp⟩, by simp⟩ (P.preimage F.incl.toHom) (y.comp (F.incl.toPartialRankEmbedding _) fun _ _ _ => id)
      fun g _ z => by have := s g z; rwa [← F.incl.map_perm] at this
  obtain ⟨U, rfl⟩ := F.exists_incl (l k)
  exact ⟨U, k, by simpa using u⟩

instance finitenessCriterion [Theory] : FinitenessCriterion where
  out {Ω _ _ K F} l p sw a b := by
    have co : HasComplements F.lin := fun U ε hε => by
      obtain ⟨V, v, h⟩ := (Theory.out Ω).complement le_rfl (p.mono l) sw (F.incl_mem U) hε
      obtain ⟨V, rfl⟩ := F.exists_incl v
      exact ⟨V, by rwa [← F.incl.rk_eq, ← F.incl.excess_hom_eq, Hom.map_inf, Hom.map_sup, Lax.map_top]⟩
    have e : (K.preimage F.incl).image F.incl = K :=
      ((SubField.gc _).l_u_le K).antisymm fun _ _ _ k => by obtain ⟨U, rfl⟩ := F.exists_incl (l k); exact ⟨U, k, rfl⟩
    replace p : (K.preimage F.incl).HasPackings := .of_image F.incl (by rwa [e])
    obtain ⟨L, _, _, Λ, _⟩ := exists_power F.lin
    obtain ⟨c, T, E, deg, o, h⟩ := exists_eigen Λ co p (a.lin l)
    obtain ⟨Y, h⟩ := exists_split Λ deg (b.lin l) o h
    obtain ⟨Ω', _, _, j, s, ag, all⟩ := h.exists_roots deg o co F.incl
    obtain ⟨G, _, _, _, _, _, ⟨A⟩⟩ := h.isGaloisExt ag all p
    have := finite_group A rfl fun τ => ⟨ag τ, h.mem_roots ag all⟩
    have im (N : SubField F.lin) : N.image (j.comp F.incl) = (N.image F.incl).image j := by ext; simp
    rw [im, e] at A
    exact ⟨Ω', _, ‹_›, j, _, G, _, _, inferInstance, this, ⟨A⟩, le_iSup₂_of_le _ (h.mem_roots ag all fun _ _ _ _ => rfl)
      ((im ⊤).trans (congrArg _ F.range_incl)).ge⟩

end GaussianFoundations.Integers
