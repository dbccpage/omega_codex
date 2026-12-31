import Gln.GaussianModel.RankTwo.Heights.Frames.BalancedLatticeSections
import Gln.GaussianModel.RankTwo.Points.Skew.MaximumPrinciple
import Gln.GaussianModel.RankTwo.Foundations.Cuts.NewtonInequalityAtDepth

namespace RankTwoForms.Heights.Space.Valid
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Points Balance Component ValuedField Set

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {w g : Weight P} [w.IsMean] [g.IsMean] {N M : Space K P} {b β θ η ε μ : ℝ} {Y : K.Mod Unit}
  (n : N.Valid)
include n

theorem share_le_gauss {G : Grids K w} {Γ : G.Gauss g} (row : G.RowBound N.toSample₂ b) (sees : Γ.Sees N.toSample₂ β) (p : 0 < θ) (lo : twist θ N.lat ≤ Y) (hi : Y ≤ N.lat) :
    N.share w (fun _ => θ) Y ≤ N.share g (fun _ => θ) Y + b := by
  have := n.hasLim; have := n.rank_pos
  have e (v : Weight P) : v (gap (fun z => N.source ⊓ N.kernel z ⊔ N.source ⊓ ⊥) Y (ball θ)) = N.rank * N.share v (fun _ => θ) Y := by
    refine .trans (v.congr fun z => ?_) (n.lenShare_eq ..)
    rw [gap, inf_bot_eq, sup_bot_eq, ← Skew.len_twist_lat hi inf_le_left, Hom.map_inf, inf_comm, ← sup_inf_assoc_of_le _ (lo.trans (hi.trans (lat_le_sub _))),
      ← len_inf Y, inf_comm _ (sub N.source), ← inf_assoc, inf_of_le_left (hi.trans (lat_le_sub _)), len_inf]; rfl
  refine ge_of_tendsto (x := atTop) (add_zero (_ + b) ▸ (tendsto_id.const_div_atTop (θ * N.share g (fun _ => θ) Y + 4 * θ * (β + θ))).const_add _) ?_
  filter_upwards [eventually_gt_atTop 0] with T t
  have key := Skew.mean_le (A := fun z => N.source ⊓ N.kernel z) (B := fun _ => ⊥) (Γ := Γ) (ρ := N.rank) (σ := 1) (δ := 0) (b := b) (β := β) n.source_on
    (fun z => Class.inf _ n.source_on (n.kernel_on z)) (fun _ => Class.bot _) n.countable (fun _ => inf_le_left) (by simpa [excess_eq_rank_sub_rank_inf₂] using n.rank_eq) (by simp)
    (by rwa [sampled_inf_kernel]) (by simp only [inf_bot_eq, sup_bot_eq]; rwa [sampled_inf_kernel]) (by simp [Grids.Still]) p t le_rfl lo hi
  rw [e, e] at key
  rw [id, add_div' _ _ T t.ne', le_div_iff₀ t]
  exact le_of_mul_le_mul_left (by linarith) n.rank_pos

theorem balancedAt_gauss {G : Grids K w} {Γ : G.Gauss g} (row : G.RowBound N.toSample₂ b) (sees : Γ.Sees N.toSample₂ β) (h : N.toSample₂.BalancedAt w θ η μ) (p : 0 < θ)
    (l : 0 ≤ μ) : N.toSample₂.BalancedAt g θ (η + b / θ) μ := n.balancedAt_of_le_len fun J hi _ lo => by
  have := n.rank_pos
  grw [← n.le_len h (m := fun _ => θ) (fun _ => ⟨p.le, le_rfl⟩) hi ⟨_, lo⟩, n.share_le_gauss row sees p lo hi]
  exact le_of_eq (by simp only [Weight.const, Weight.IsMean.mass_eq]; field_simp; ring)

theorem share_le_of_balanced (m : M.Valid) (d : Disjoint N.sites M.sites) (h : M.toSample₂.BalancedAt w θ η μ) (k : M.toSample₂.BalancedAt g θ η μ) {R}
    (o : R ≤ (N * M).source) (c : exc (N * M).source R ≤ (1 + ε) * μ * (N * M).rank) (r : ∀ v ∈ ({w, g} : Set _), v.share (N * M).kernel R ≤ ε * (N * M).rank) (i : Y ≤ N.lat)
    (y : Lies M.sitesᶜ Y) (p : 0 < θ) (q : 0 < μ) : N.share w (fun _ => θ) Y ≤ N.share g (fun _ => θ) Y + (2 * η + 3 * ε) * θ := by
  have := n.hasLim; have := m.hasLim; have := n.rank_pos; have := m.rank_pos
  have x := n.mul m d
  have pos := x.rank_pos
  set J := (N * M).lat ⊓ sub R ⊔ twist θ (N * M).lat
  have j : J ≤ (N * M).lat := sup_le inf_le_left (twist_le _ p.le)
  have u : (N * M).lat ≲ J := ⟨θ, le_sup_right⟩
  have eq : Y * M.lat = Y ⊓ sub M.source := mul_lat (by sites [m.source_on])
  have le : Y * M.lat ≤ (N * M).lat := by rw [eq]; simp only [Space.lat, ValuedField.lat, mul_source, Hom.map_inf] at i ⊢; order
  have s (v : Weight P) [v.IsMean] (m : v ∈ ({w, g} : Set _)) : (N * M).share v (fun _ => θ) J ≤ θ * ε :=
    (x.share_rel_le v R (fun _ => le_rfl) p.le).trans (by grw [r v m, mul_div_cancel_right₀ _ pos.ne'])
  have dim : len (N * M).lat J = θ * exc (N * M).source R := by
    rw [show J = _ from (inf_sup_assoc_of_le _ (twist_le _ p.le)).trans (by rw [sup_comm]), len_inf, Skew.len_twist_lat le_rfl o, Skew.len_lat o p, exc, sup_of_le_left o]
  have hi := x.len_le (v := g) (η := η) (μ := μ) (by rw [toSample_mul n m d, mul_comm]; exact k.mul (n.hasRank g)) (m := fun _ => θ) (fun _ => ⟨p.le, le_rfl⟩) j le
  have lo := (Samp.RankLE.of_forall (w := w) n.rank_toSample.le).mul_hullAt_le (.of_forall m.rank_toSample.le) (Q := ⊤) (by simpa) y (On.compl n.source_on d.symm)
    (fun z => On.compl (n.kernel_on z) d.symm) (Class.top _) m.source_on m.kernel_on (by simp) (by simp) p q.le n.rank_pos.le m.rank_pos.le
  rw [← eq] at lo
  have mid : w.lenHull μ (Y * M.lat) ((N * M).vanish fun _ => θ) ≤ len (Y * M.lat) J + μ * w.lenShare ((N * M).vanish fun _ => θ) J :=
    (w.lenHull_le_inf μ _ _ J).trans (by gcongr; exact inf_le_right)
  grw [hi, dim, c, x.lenShare_eq, s w (by simp), s g (by simp), share_mul_right n m d g _ y] at mid
  have h := Samp.balancedAt_samp_iff_balanced.1 h
  rw [Weight.Balanced, span_lat, m.mean_share] at h
  erw [Weight.shareAt, n.lenShare_eq] at lo
  change _ ≤ w.lenHull μ _ ((N * M).vanish fun _ => θ) / θ + _ at lo
  grw [rk_top, Nat.card_unique, Nat.cast_one, ← h, mid] at lo
  simp only [Weight.const, mul_rank, Weight.IsMean.mass_eq] at lo
  field_simp at lo
  linarith

end RankTwoForms.Heights.Space.Valid
