import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Basic

noncomputable section
namespace GaussianFoundations.Points.Construction.FlatSheaf
open Lin.Sub
open Zeros (Spectrum)
variable {Z : Flow} {S : Spectrum Z} {k : Type} [Field k] {ι U : Type} [Finite ι] [AddCommGroup U] [Module ℝ U] [ShiftRightModule S U] {K : Lin}
  [Ranked K] [Module k K.M] [Linear k K] {W : FlatSheaf k U K} {N : Submodule ℝ S.N} [IsProbeSpace N] {x v : U} {A a : ℝ} {θ : K.Map ι ι} {Y : K.Sub ι}

theorem fin_ht_image (n : W.Neutral v θ.graph) (h : W.Fin v Y) : W.Fin v (θ.image Y) ∧ W.ht v (θ.image Y) ≤ W.ht v Y := by
  have c := Class.comap (f := (.fst : Mat (ι ⊕ ι) ι)) _ h
  have i := Class.inf _ c (W.fin_of_neutral n)
  have e : θ.image Y = (Y.comap .fst ⊓ θ.graph).map .snd := by
    ext y; simp only [Lin.Map.mem_image, mem_map, mem_inf, mem_comap, Lin.Map.mem_graph]
    exact ⟨fun ⟨z, m, e⟩ => ⟨Sum.elim z y, by simp [m, e]⟩, fun ⟨z, ⟨m, e⟩, f⟩ => ⟨_, m, by simpa [e] using f⟩⟩
  exact e ▸ ⟨Class.map _ i, (W.ht_map_le _ i).trans ((W.ht_inf_neutral c n).trans (W.ht_comap_le _ h))⟩

namespace Untwisted
variable (G : W.Untwisted x N A)

theorem neutral_Φ_twist (n : W.Neutral v Y) (φ) : G.sheaf.Neutral (v, φ) (G.Φ Y) := by
  have f := W.fin_of_neutral n
  have e := G.h0_Φ φ (Class.bot _) f bot_le
  rw [Lax.map_bot] at e
  have := (G.sheaf.isBundleQuotientAlong_bot (G.fin_Φ φ f)).ht_eq_of_h0 (c := 1) (c' := 1) (W.isBundleQuotientAlong_bot f) (by simp [e]) (by simp)
  exact G.sheaf.neutral_iff.2 ⟨G.fin_Φ φ f, by simpa [W.ht_of_neutral n] using this⟩

theorem rk_Φ_inf_T (n : W.Neutral x Y) (l : a ≤ A) : A * rk (G.Φ Y ⊓ (G.T a).pow ι) = max a 0 * rk Y := by
  have f := W.fin_of_neutral n
  rw [← G.Ψ_eq f l (W.h0_of_nonpos (W.isBundleQuotientAlong_top f) n (sub_nonpos.2 l)), G.rk_Ψ f l, W.h0_neutral (Class.bot _) n bot_le]; simp

structure Moves (θ : K.Map ι ι) (σ : G.lin.Sub ι ≃o G.lin.Sub ι) : Prop where
  rk_eq (X) : rk (σ X) = rk X
  fin {p X} : G.sheaf.Fin p X → G.sheaf.Fin p (σ X) ∧ G.sheaf.ht p (σ X) ≤ G.sheaf.ht p X
  fin_symm {p X} : G.sheaf.Fin p X → G.sheaf.Fin p (σ.symm X) ∧ G.sheaf.ht p (σ.symm X) ≤ G.sheaf.ht p X
  Φ (Y : K.Sub ι) : σ (G.Φ Y) = G.Φ (θ.image Y)
  T {a : ℝ} : a ≤ A → σ ((G.T a).pow ι) = (G.T a).pow ι

variable {G} in
theorem Moves.excess_eq_of_moves {σ} (h : G.Moves θ σ) (X X') : exc (σ X) (σ X') = exc X X' := by simp only [exc, ← σ.map_sup, h.rk_eq]

variable {G} in
theorem Moves.dist_eq {σ} (h : G.Moves θ σ) (X X') : dist (σ X) (σ X') = dist X X' := by simp only [dist_eq_excess_add_excess, h.excess_eq_of_moves]

theorem exists_moves (b : Function.Bijective θ) (n : ∀ v, W.Neutral v θ.graph) : ∃ σ, G.Moves θ σ := by
  obtain ⟨f, e⟩ : ∃ f : G.lin.Map ι ι, f.graph = G.Φ θ.graph :=
    ⟨.ofGraph (G.Φ θ.graph) (by rw [← Hom.map_map]; simp [-Hom.map_map]) (by rw [← Hom.map_comap]; simp [-Hom.map_comap]), by simp⟩
  have im (Y) : f.image (G.Φ Y) = G.Φ (θ.image Y) := by simp [Lin.Map.image, e, relImage]
  have s : Function.Surjective f := f.surjective_iff.2 (by simpa [show θ.image ⊤ = ⊤ from θ.surjective_iff.1 b.2] using im ⊤)
  have i := (f.injective_iff_surjective rfl).2 s
  have j : Function.Bijective f := ⟨i, s⟩
  have m (p : U × N) : G.sheaf.Neutral p f.graph := e ▸ G.neutral_Φ_twist (n p.1) p.2
  refine ⟨Equiv.toOrderIso ⟨f.image, (f.inv j).image, fun X => by rw [← Lin.Map.image_comp]; simp [-Lin.Map.image_comp],
    fun X => by rw [← Lin.Map.image_comp]; simp [-Lin.Map.image_comp]⟩ (fun _ _ => f.image_mono) fun _ _ => Lin.Map.image_mono _,
    fun _ => f.rk_image_eq _ i, fin_ht_image (m _), fin_ht_image (by rw [Lin.Map.graph_inv]; exact Class.comap _ (m _)), im, fun {a} l => ?_⟩
  change f.image _ = _
  have r := G.rk_Φ_inf_T (n x) l
  have t := G.rk_Φ_inf_T (Class.top (ι := ι) _) l
  rw [← e, θ.rk_graph, ← rk_map_eq (f := .snd) fun z m e => by
    have h := Lin.Map.mem_graph.1 m.1
    have e' : (fun j => z (.inr j)) = 0 := by simpa using e
    have := i (h.trans (e'.trans (map_zero f).symm))
    ext (j | j); exacts [congrFun this j, congrFun e' j]] at r
  rw [Lax.map_top, top_inf_eq, rk_top, ← r] at t
  replace t := mul_left_cancel₀ G.pos.ne' t
  have u : (f.graph ⊓ (G.T a).pow _).map .snd ≤ f.image ((G.T a).pow ι) ⊓ (G.T a).pow ι := map_le_iff.2 fun z m =>
    mem_comap.2 ⟨Lin.Map.mem_image.2 ⟨_, mem_pow.2 fun j => mem_pow.1 m.2 (.inl j), by simpa using Lin.Map.mem_graph.1 m.1⟩,
      mem_pow.2 fun j => by simpa using mem_pow.1 m.2 (.inr j)⟩
  exact (eq_of_le_of_rk_le (u.trans inf_le_left) ((f.rk_image_eq _ i).trans t).le).symm.trans (eq_of_le_of_rk_le (u.trans inf_le_right) t.le)

end Untwisted
end GaussianFoundations.Points.Construction.FlatSheaf
