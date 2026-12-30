import Gln.GaussianModel.SteinbergForms.HodgeMetric.RationalSections.GeneralSubmodules
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.IntegralComplements

noncomputable section

namespace SteinbergForms.Cover.Rational
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub

variable {K : Lin} [Tensor K] [ValuedField K] {k k₀ : SubField K} {ι κ : Type} [Finite ι] [Finite κ] {X : K.Sub κ}

theorem Split.exists_basis (h : Split k k₀) (x : k X) (l : rk X ≤ Nat.card ι) : ∃ b : K.Map ι κ, k b.graph ∧ b.act (ball 0) = lat X := by
  obtain ⟨_, m, i⟩ := (h.rich.range h.emb).exists_isCompl (h.rich.value_mem_overfield h.extends (fun _ _ _ => h.emb.range_self) trivial (h.le_old x))
  obtain ⟨C, c, rfl⟩ := (PartialFieldEmb.range_apply _).1 m
  replace i : IsCompl (red X) (red C) := i
  obtain ⟨E, e, j⟩ := h.rich.exists_isCompl (Maass.le_baseConstantPart c)
  have r : rk E = rk X := by linarith [rk_add_of_isCompl j, rk_add_of_isCompl (isCompl_of_red i)]
  obtain ⟨u, m, le, rank⟩ := h.rich.exists_general_map (Y := fun _ : Unit => (⊤ : K.Sub ι)) (fun _ => Class.top _) e
  have range : u.graph.map .snd = E := by simpa [Lin.Map.range, Lin.Map.image, relImage] using eq_of_le_of_rk_le le (by simpa [r, l] using (rank ()).ge)
  have a : u.act (ball 0) = lat E := by
    rw [← range, lat_map (h.emb.map_map _ m), ← lat_top, show ⊤ = u.graph.map .fst by simp, lat_map (h.emb.map_map _ m), ← act_ofMat, ← act_ofMat, ← act_comp]
    exact act_congr (by rw [span_lat]; exact fun x m => by simpa [sub_eq_zero, Function.comp_def] using u.mem_graph.1 m)
  refine ⟨(projAlong (isCompl_of_red i)).comp u, Class.HasMap.comp (hasMap_projAlong _ x (h.le c)) (h.le m), ?_⟩
  have := act_projAlong (M := ball 0) (isCompl_of_red i) (by
    rw [inf_comm, inf_comm (ball 0), ← lat, ← lat, ← lat_sup (red_sup_of_disjoint i.1), (isCompl_of_red i).sup_eq_top, lat_top])
  nth_rw 1 [← lat_top, ← j.sup_eq_top, lat_sup (h.red_sup c e), act_sup, act_congr (b := 0) (M := lat C) (by simp [ker_projAlong])] at this
  simpa [a, inf_comm, lat] using this

end SteinbergForms.Cover.Rational
