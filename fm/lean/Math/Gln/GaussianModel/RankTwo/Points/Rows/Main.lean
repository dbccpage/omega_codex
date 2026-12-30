import Gln.GaussianModel.RankTwo.Points.Rows.Algebraic
import Gln.GaussianModel.RankTwo.Points.Rows.Bezout
import Gln.GaussianModel.RankTwo.Points.Rows.Grids
import Gln.GaussianModel.RankTwo.Points.Values.GenericMeanTransfer

noncomputable section
namespace RankTwoForms.Points.Far
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Topology Rows Lin.Sub ValuedField Component Stable
variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω}
  {Y : Coordinate W} {R : S.Realises Y} {f : SitedFieldEmbedding S.const.lin F.K} {G : Grids F.K F.w} {Γ : G.Gauss F.gauss} {M : Samp F.K F.Pt} {X : Sys Ω} {b : ℝ}

variable (F Γ) in
def Carries : Prop := ∀ B [HasLim B] d, F.Algebraic F.typicalPt B d → Γ.Bezout B d

structure _root_.RankTwoForms.GenericSurface.FirstDegreeLe (S : GenericSurface Ω) (X : Sys Ω) (b : ℝ) : Prop where
  isOver : X.Over S.const ⊤
  formula : S.Formula (X.source ⊓ X.kernel)
  tilt : ∀ Λ ≥ 0, (S.height 0).tilt X Λ ≤ b

theorem Carries.rows_plain [IsRich L] (c : F.Carries Γ) {s} (i : ((F.sample R f).plain s).Iso M) :
    G.RowBound M (Member.degree s 0) ∧ Γ.Sees M (Member.degree s 0) := by
  have r : M.rank = fun _ => (1 / 2) ^ s.card := i.rank_eq.symm.trans (funext fun _ => (F.sample R f).rank_plain)
  have t : Γ.Bezout M.kernel (F.w M.rank * Member.degree s 0) := by
    rw [r, Weight.const, Weight.IsMean.mass_eq, one_mul]; exact c _ _ ((F.algebraic_plain _ R f s).iso i)
  exact ⟨t.rowBound (by simp [r]), t.sees (by simp [r])⟩

namespace Embeds
variable (e : F.Embeds R f) (h : (F.sample R f).IsGeneric F.w)
include e h

theorem share_gauss_le {k} (u : Fin k → Member) (C) :
    F.gauss.share (fun z => prodKer S u (F.value Y.toRules z)) (f C) ≤ exc (S.const.incl C) (prodKer S u S.member) := le_of_forall_pos_le_add fun ε o => by
  have o : 0 < ε / 3 := by positivity
  obtain ⟨Z, hz, near⟩ := Class.closure_iff.1 (SubField.adjoin_iff_span.1 (R.const_eq.le (S.const.incl_mem C))) _ o
  have c : S.const Z := R.const_eq.ge (SubField.adjoin_iff_span.2 (subset_closure hz))
  obtain ⟨a, ha, v, fixed⟩ := e.exists_expr le_sup_left h.type (x := fun x : _ × Member => (some x.1, x.2)) hz
  have same (z z') : F.trueValue R a z = F.trueValue R a z' := by
    simp only [trueValue, valueOf, onFar, formula, fixed (by simp) (Line.direction ..)]; rfl
  have eq (z) : F.trueValue R a z = f (S.const.toLin Z) := by
    have := h.type.tendsto_dist v ((F.sample R f).values_of_const F.w c)
    simp only [same _ z] at this
    simpa [fnEmb_apply] using tendsto_nhds_unique tendsto_const_nhds this
  obtain ⟨x, hx⟩ := a.exists_inf (prodExpr R u)
  have g : R.generic x = Z ⊓ prodKer S u S.member := (hx ..).trans (congrArg₂ _ ha (generic_prodExpr u))
  refine (F.gauss.mono_ae (g := fun _ => exc (S.const.incl C) (prodKer S u S.member) + ε) ?_).trans (by simp)
  filter_upwards [((tendsto_rk_trueValue (F := F) x).mono_left le_sup_right).eventually_const_le (sub_lt_self _ o)] with z t
  have l : F.trueValue R x z ≤ F.trueValue R a z ⊓ F.trueValue R (prodExpr R u) z := by simp only [trueValue_eq, hx]; exact F.limit.lim_inf_le ..
  rw [eq, trueValue_prodExpr] at l
  obtain ⟨D, -, rfl⟩ := S.const.range_incl.ge c
  have d : dist C D < ε / 3 := by simpa using near
  have a := excess_triangle₄ (f C) (f D) (prodKer S u (F.value Y.toRules z))
  have b := excess_triangle₄ (S.const.incl D) (S.const.incl C) (prodKer S u S.member)
  rw [excess_eq_rank_sub_rank_inf₂ (f D), f.excess_hom_eq, f.rk_eq] at a; rw [excess_eq_rank_sub_rank_inf₂ _ (prodKer ..), S.const.incl.excess_hom_eq, S.const.incl.rk_eq] at b
  have l := rk_mono l; simp only [SubField.toLin_incl] at l; rw [g] at t
  linarith [dist_eq_excess_add_excess C D]

variable (c : F.Carries Γ)
include c

theorem isGeneric_gauss : (F.sample R f).IsGeneric F.gauss := by
  refine h.of_lengths (fun s A _ a C => ?_) fun s A _ a => ⟨(1 / 2) ^ s.card * Member.degree s 0, fun C θ p => ?_⟩
  · obtain ⟨k, u, -, b⟩ := exists_prodKer (R := R) (f := f) s
    have : HasLim fun z => prodKer S u (F.value Y.toRules z) := by unfold prodKer; infer_instance
    obtain ⟨g, -, k⟩ := sample_eq_iff.1 (b.trans a.symm)
    obtain ⟨C, rfl⟩ : ∃ D, perm g D = C := ⟨perm g⁻¹ C, by simp⟩
    simp only [top_inf_eq] at k
    simp only [Weight.share, ← k, f.map_perm, Emb.excess_hom_eq]
    exact (e.share_gauss_le h u C).trans (h.share_prodKer u C).ge
  have r (z) : exc ⊤ (A z) = (1 / 2) ^ s.card := by rw [← (F.sample R f).rank_plain (z := z), ← a, Samp.rank_sampledSystem]
  have alg := F.algebraic_plain F.typicalPt R f s
  rw [← a, algebraic_samp_kernel_iff] at alg
  have t := Grids.Gauss.Bezout.gap_le (c A _ (alg.congr (by simp))) (N := ⊤) (Y := lat C ⊔ ball θ) (k := θ) (fun _ => le_top)
    (by simp only [Weight.share, r, Weight.const, Weight.IsMean.mass_eq, le_rfl]) (by simpa using ball_le_ball p.le) p.le (by simp)
  have g : Balance.gap A (lat C ⊔ ball θ) (twist θ (lat ⊤)) = fun z => len (lat C) (sub (A z) ⊔ ball θ) := funext fun z => by
    rw [Balance.gap, lat_top, twist_ball, add_zero, len_sup_of_le le_sup_left, sup_comm]
  simp only [excMod, Weight.div_const, ← add_div]
  rw [g] at t; gcongr

theorem rows [IsRich L] (x : S.FirstDegreeLe X b) (m : (F.sample R f).IsLattice (F.w + F.gauss) (sysOver S f X) M) :
    Γ.Bezout M.kernel (X.rank * b) ∧ G.RowBound M b ∧ Γ.Sees M b := by
  have g := e.isGeneric_gauss h c
  have t := e.algebraic F.ae_add.le (by rw [ae_add]; exact fun _ _ p u C k => (h.type p u C k).sup (g.type p u C k)) x.1 x.2 x.3 m
  rw [ae_add] at t
  have r := (m.of_le (le_sup_left.trans F.ae_add.ge)).mean_rank h
  have s := ((m.of_le (le_sup_right.trans F.ae_add.ge)).mean_rank g).trans r.symm
  have t := c _ _ t
  rw [← r.trans (rank_sysOver ..)] at t ⊢
  exact ⟨t, t.rowBound s, t.sees s⟩

end Embeds
end RankTwoForms.Points.Far
