import Gln.GaussianModel.RankTwo.MainComponent.Frames.Pieces
import Gln.GaussianModel.RankTwo.GenericSurface.Bases.SpanningField
import Gln.GaussianModel.RankTwo.Points.Rows.Main

namespace RankTwoForms.Component.Surface
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter Topology Points RankTwoForms.Bases

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f}
  {𝓢 : Surface K Q.P} {s t : Multiset Member} {O M : Samp K Q.P} {σ : ℝ}

theorem Piece.exists_sys (p : 𝓢.Piece s σ O) (h : Q.IsGeneric 𝓢.w) (i : (O * Q.plain t).Iso M) :
    ∃ X, S.FirstDegreeLe X (Member.degree s 0 / σ + Member.degree t 0) ∧ Q.IsLattice (𝓢.w + 𝓢.g) (sysOver S f X) M := by
  obtain ⟨A, B, C, C', _, _, e, near, j, -⟩ := p.1.mono ae_eq.ge
  obtain ⟨X, x, a⟩ := Q.exists_values_plain e (𝓢.w + 𝓢.g)
  have c := S.const.incl_mem C; have c' := S.const.incl_mem C'
  set Z := sys (S.const.incl C) (S.const.incl C ⊓ (X ⊔ S.const.incl C')) with z
  have l : Q.IsLattice (𝓢.w + 𝓢.g) (sysOver S f Z) O := ⟨_, by
    rw [sysOver_sys, ← fnEmb_apply S f (_ ⊓ _), Hom.map_inf, Hom.map_sup]
    simpa [fnEmb_apply, fnOver_const S f c, fnOver_const S f c'] using
      Sample.evaluates_sys (Tracks.of_dist (Tracks.inf (Q.values_const _ (f C)) (Tracks.sup a (Q.values_const _ (f C')))) near) (f C), j⟩
  have r : Z.rank = σ * (1 / 2) ^ s.card := by rw [← p.mean_rank, (l.of_le (le_sup_left.trans ae_eq.le)).mean_rank h, rank_sysOver]
  have σ0 := p.pos
  have F : S.Formula X := (Spanning.alg_sys.1 (x ▸ S.spanning.alg s : S.spanning.Alg (sys ⊤ X))).2.1
  have G := S.Formula.inf (S.formula_const c) (Class.sup _ F (S.formula_const c'))
  have alg : S.spanning.Alg Z := Spanning.alg_sys.2 ⟨c, G, by rw [← Sys.rank_sys, r]; positivity⟩
  have deg := (rat_of_tilt (h := S.height) (d := (Member.degree s · / σ)) alg.over fun i Λ l => by
    obtain ⟨-, -, b, e⟩ := Height.exactly_sys.1 (x ▸ S.exactly_prod s i)
    have q : 1 - rk X = (1 / 2) ^ s.card := by rw [← S.rank_prod, ← x]; simp [exc]
    have n := (S.height i).neutral c'
    grw [z, Height.tilt_sys _ trivial trivial, ← PHom.map_inf _ trivial trivial, inf_left_idem, ← Sys.rank_sys, r, tiltHt_le_ht l (S.bdl_height_emb_of_formula G i),
      PHom.map_inf _ trivial trivial, PHom.map_sup _ trivial trivial, inf_comm, ht_inf_neutral (Bdl.sup b n.1) ((S.height i).neutral c), ht_sup_neutral b n, e, q,
      mul_div_mul_right _ _ (by positivity)]).2 0
  have m : S.spanning.Alg (Z * S.prod t) := alg.mul (S.spanning.alg t)
  refine ⟨_, ⟨m.over, S.Formula.inf (S.formula_const m.over.source) m.formula, fun Λ l => ?_⟩, sysOver_mul S f .. ▸ (l.mul (Q.isLattice_plain _ t)).iso i⟩
  exact (m.rat.tilt_le 0 l).trans ((alg.rat.deg_mul (S.spanning.alg t).rat 0).trans
    (add_le_add deg ((rat_of_tilt (S.over_prod t) fun i _ l => S.tilt_prod t i l).2 0)))

end RankTwoForms.Component.Surface
