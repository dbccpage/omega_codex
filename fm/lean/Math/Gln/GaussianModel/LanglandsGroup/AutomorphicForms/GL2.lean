import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.GL1
import Gln.GaussianModel.RankTwo.Automorphic.Main

namespace LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Integers Filter Polynomial

variable {τ : Maass.Scale} {L : Lin} [World L] [Integers.Large L] [Sheaves L] [Places L] {W : Maass.AllFields τ L} {E : Type} [Field E] [NumberField E]

theorem roots_of_trace_det {A : Matrix (Fin 2) (Fin 2) ℂ} {a b : ℂ} (h : A.trace = a + b ∧ A.det = a * b) : A.charpoly.roots = {a, b} := by
  rw [← roots_multiset_prod_X_sub_C {a, b}, Matrix.charpoly_fin_two, h.1, h.2]
  congr 1; simp; ring

theorem represents_cuspForm {Γ : RayClassTheory.Ground W} {i : E →+* Motives.Qbar} {f : RankTwoForms.Statement.Eigenform E}
    (h : Automorphic.IsTrace Γ.Θ (RayClassTheory.primeDiv W i) 2 (f.α + f.β)) : Represents Γ.Θ fun v => {f.α v, f.β v} := by
  obtain ⟨Z, N, P, χ, h, e⟩ := h
  obtain ⟨G, _, _, _, _, _, V, q, -, pos, per, fr⟩ := Automorphic.exists_weil P
  obtain ⟨roots, -⟩ := V.hasRoots (f := f) (h.comp q.toMonoidHom q.continuous)
    (Automorphic.degOne_iff.2 ((e.and fr).mono fun v e => (h.eq_of_isConj e.2).trans e.1))
  obtain ⟨ρ, c, tr⟩ := Automorphic.isChar_iff.1 h
  refine (hasClassFields_ground Γ i).represents (N := N) P.isOpen ⟨ρ, c⟩ ?_
  filter_upwards [per, tendsto_fst_likely.eventually (Maass.Legs.eventually_primesAbove.2 roots)] with x per r v s
  obtain ⟨u, j, m⟩ := per v s
  refine ⟨u, m, (RayClassTheory.pos_of_isConj (P.S.subtype.map_isConj j)).trans ((pos _).trans (V.pos_Fr v)),
    roots_of_trace_det (Automorphic.roots_of_traces (ρ u) _ _ fun n => ?_)⟩
  rw [← map_pow, tr, ← h.eq_of_isConj (j.pow n), ← map_pow]; exact r v s.mem n

end LanglandsGroupTheory
