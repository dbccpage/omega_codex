import Gln.GaussianModel.Ramanujan.Laminations.ColouredModule.FrobeniusLimit

namespace RamanujanBound.Start.Seed

open CategoryTheory Variety GrMod LeafTransversalData Filter Topology

variable {k : Type} [Field k] [PerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p] {X : Variety k} {U : Type} [AddCommGroup U] [Module k U] {δ g : X.G}
  {D : ℕ → LenCat k} {R : ℕ → Type} [∀ e, Ring (R e)] [∀ e, Algebra k (R e)] [X.Projective] [X.Integral] {S S' S'' : Seed p X U δ D R}
  (f f' : ∀ e, S.W e ⟶ S'.W e)

variable (S) in
theorem hom_id : S.hom S (fun _ => 𝟙 _) = 𝟙 _ := hom_ext fun _ => by rw [hom_app, id_app, map_id]

theorem hom_comp (g : ∀ e, S'.W e ⟶ S''.W e) : S.hom S'' (fun e => f e ≫ g e) = S.hom S' f ≫ S'.hom S'' g := hom_ext fun _ => by
  rw [comp_app, hom_app, hom_app, hom_app, map_comp]; simp only [LinearMap.comp_id]

theorem hom_add : S.hom S' (fun e => f e + f' e) = S.hom S' f + S.hom S' f' := hom_ext fun _ => by
  rw [add_app, hom_app, hom_app, hom_app]; exact map_add _ f f'

theorem hom_smul (c : k) : S.hom S' (fun e => c • f e) = c • S.hom S' f := hom_ext fun _ => by
  rw [smul_app, hom_app, hom_app]; exact map_smul _ f c

theorem tendsto_rank_hom : Tendsto (fun e => X.O.h 0 (p ^ e • g) * rank (f e)) (hyperfilter ℕ) (𝓝 (rank ((S.hom S' f).app g))) := by
  rw [hom_app]; exact (tendsto_rank _ f).congr fun e => by rw [rank_timesMap, finrank_whole, add_zero]

theorem action_hom (op : S'.op = S.op) (h : ∀ e r, S.ρ e r ≫ f e = f e ≫ S'.ρ e r) (z m) :
    (S.hom S' f).el (S.levels.action.ρ z m) = S'.levels.action.ρ z ((S.hom S' f).el m) := by
  rw [hom]
  refine Levels.action_map (fun e => ?_) z m
  obtain ⟨W, ρ, hρ, _, _, _, _⟩ := S'
  subst op
  exact isHom_level _ p e (S.ρ e) (S.ρ_algebraMap e) _ (S.op_mem e) (ρ e) (hρ e) (f e) (h e)

end RamanujanBound.Start.Seed
