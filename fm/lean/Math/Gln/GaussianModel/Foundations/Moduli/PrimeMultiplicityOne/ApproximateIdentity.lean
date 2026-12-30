import Gln.GaussianModel.Foundations.Moduli.PrimeMultiplicityOne.Stabilisation
import Gln.GaussianModel.Foundations.Moduli.Regular.Packing
import Gln.GaussianModel.Foundations.Zeros.Crossings.TriangleRule

namespace GaussianFoundations.Moduli.Once
open Lin.Sub Filter Topology Sheaf Places MeasureTheory Set GaussianFoundations.Flow SmoothCurve Rules
variable {L : Lin} [World L] [Sheaves L] [Places L] {c : SmoothCurve L} {J : L.Place → ℝ} {ψ : line → ℝ} {Λ t u : ℝ} {ι : Type} [Finite ι]
  {F G : L.Sheaf ι}

theorem le_of_nearly (σ : Sections c.C c.A) (f : σ.Dom F) (g : σ.Dom G) (h : Nearly (σ.Γ · F) (σ.Γ · G)) : F ≤ G := by
  have z (F : L.Sheaf ι) := (tendsto_H1 (bot_le (a := F))).comp tendsto_natCast_atTop_atTop
  have t : Tendsto (fun k : ℕ => k * (rk (sat F) - rk (sat (F ⊓ G))) + (height (F ⊓ G) - height F)) atTop (𝓝 (0 - 0 + 0)) :=
    ((Tendsto.sub h (z F)).add (z (F ⊓ G))).congr fun k => by
      simp only [Function.comp, excess_eq_rank_sub_rank_inf₂, ← σ.Γ_inf k f g, σ.rk_Γ_eq f, σ.rk_Γ_eq (Class.inf _ f g)]; ring
  have r : rk (sat F) - rk (sat (F ⊓ G)) = 0 := tendsto_nhds_unique tendsto_const_nhds <|
    (sub_self (_ : ℝ) ▸ (t.comp (tendsto_add_atTop_nat 1)).sub t).congr fun k => by simp only [Function.comp]; push_cast; ring
  rw [r] at t
  have e : height (F ⊓ G) = height F := by simpa [sub_eq_zero] using t
  exact inf_eq_left.1 (Sheaf.eq_of_le inf_le_left (sat_eq_of_rk_le inf_le_left (sub_eq_zero.1 r).le).ge e.le)

theorem tendsto_h1_K (f : c.square.Fin ψ) (l : mass (line.adj ψ) < u) : Tendsto (fun w => h1 ⊥ (c.K w ψ) u) atTop (𝓝 0) := by
  refine ((Cross.tendsto_gap f.adj l).comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually_gt_atTop (mass ψ)] with w p m
  obtain ⟨R, rfl, -⟩ := Rules.exists_frame c.toCurve p countable_empty
  have e := Cross.h1_K_T R.factor f (w := R.factor.width) m le_rfl u
  rw [R.factor.T_width, inf_top_eq] at e
  refine ((Cross.gap_adj f ..).trans e.symm).trans ?_
  change R.k * h1 ⊥ (pack R.Φ (c.K R.k ψ)) u = _
  have i := R.indep (R.off (c.on_K R.k ψ)); have n := c.C.neutral R.const; have b := c.finiteHeight_K_of_fin f R.k
  have r := R.packing.h0_pack n (isSubbundlePair_bot b) u Indep.bot_left i
  rw [R.packing.packs.pack_bot, Cross.h0_eq, ← H0_bot_sheaf b, H0_bot, H1_bot_sheaf b, sat_sheaf b, height_sheaf b,
    R.packing.ht_pack n b i, R.packing.rk_pack i, Nat.card_fin] at r
  have := R.pos; field_simp at r; linarith

theorem turned (A : c.IsAtom Λ t J) : Turned c J t := fun γ γ' h h' lt => by
  obtain ⟨g, d⟩ := c.σ.exists_copy c.σ.countable
  have cross := A.crossing h.adj h'.adj fun ξ i => by
    have := lt (-ξ) (closure_minimal (t := Neg.neg ⁻¹' tsupport γ) (fun _ z => subset_tsupport γ (right_ne_zero_of_mul z))
      ((isClosed_tsupport γ).preimage continuous_neg) i)
    rw [neg_sub, sub_eq_neg_add]
    exact (mul_lt_mul_of_pos_left this (Real.exp_pos (-ξ + t))).trans_eq' (by rw [Real.exp_add]; field_simp)
  have f := h.adj.fin; have f' := h'.adj.fin
  simp only [kernel_onLine, onLine_adj] at cross f f' ⊢
  have dom k ψ : c.σ.Dom (sheaf (perm g (c.K k ψ))) := c.σ.dom_sheaf (c.reg_of_alg (by simp)) (On.compl (On.image (c.on_K ..) g) d.symm)
  have dom' k ψ : (c.σ.copy g).Dom (sheaf (c.K k ψ)) := Sections.dom_sheaf _ (c.reg_of_alg (by simp)) (On.compl (c.on_K ..) d)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (mass (line.adj (line.adj (onLine γ))) + ∫ v, J v)] with k l
  have van := (c.σ.copy g).dom_const (c.σ.vanLaws.const k J) (On.compl (c.σ.vanLaws.on k J) d)
  refine le_of_nearly (c.σ.copy g) (dom' _ _) (Class.sup _ (dom' _ _) van)
    (squeeze_zero' (by simp) (cross.mono fun w cross => ?_) (tendsto_h1_K f (lt_sub_iff_add_lt.2 l)))
  have e := c.diagonal_symm d f k w; have e' := c.diagonal_symm d f' k w
  rw [adj_adj] at e e'
  beta_reduce; grw [← Sections.sup_Γ_le _ (dom' _ _) van]
  rw [Sections.Γ_const _ _ (c.σ.vanLaws.const k J) (On.compl (c.σ.vanLaws.on k J) d), ← excess_reindex _ _ (.prodComm ..), reindex_sup, ← e, ← e', ← left_eq_right]
  have hi := (excess_mono₃ (c.σ.sup_Γ_le (dom w (line.adj (onLine γ))) (dom w (line.adj (onLine γ')))) le_rfl).trans
    (c.σ.vanLaws.excess_le_lenMod (Class.sup _ (dom _ _) (dom _ _)) A.regular k)
  have lo := c.σ.vanLaws.lenMod_le (dom w (line.adj (onLine γ))) A.regular k
  simp only [← move_sheaf, ← Hom.map_sup, lenMod_move, exc] at hi lo ⊢
  rw [← (move g).map_bot, H1_move, H1_bot_sheaf (c.finiteHeight_K_of_fin f w)] at lo
  rw [sup_left_comm, ← sup_assoc]; linarith

end GaussianFoundations.Moduli.Once
