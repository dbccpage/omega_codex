import Gln.GaussianModel.RankTwo.Points.Values.GenericMeanCriterion

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology ValuedField Stable

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {k : ℕ} {θ c : ℝ}

theorem Stable.pow_le_scale {P : Type} {w v : Weight P} {p : 0 ≤ c} (l : v ≤ w.scale c p) (n) : v.pow n ≤ (w.pow n).scale (c ^ n) := fun F b pos => by
  induction n with
  | zero => simp
  | succ n ih =>
    have b' (u : Weight P) : Bdd fun x => u.pow n fun z => F (Fin.cons x z) := Weight.bdd_apply _ (b.comp _)
    rw [Weight.scale_apply, Weight.pow_succ_apply, Weight.pow_succ_apply, pow_succ, mul_assoc]
    refine (v.mono (fun x => ih _ (b.comp _) fun _ => pos _) (b' v) ((Bdd.const _).mul (b' w))).trans ?_
    simpa using mul_le_mul_of_nonneg_left (l _ (b' w) fun _ => Weight.nonneg _ (fun _ => pos _) (b.comp _)) (pow_nonneg p n)

namespace Sample
variable {Q : Sample S f} {w v : Weight Q.P}

instance (u : Fin k → Member) : HasLim fun z => prodKer S u (Q.value z) := by unfold prodKer; infer_instance

theorem prodKer_star (u : Fin k → Member) (z) : prodKer S u (Q.star.value z) = (power K).lim fun j => prodKer S u (Q.value (z j)) :=
  eq_of_le_of_rk_le (by simpa [prodKer_eq] using (power K).map_lim_le (fun j => blockOf (Q.value (z j)) (place S) u) (sumMat _))
    ((power K).rk_lim_le (.of_forall fun _ => (((Q.pt _).rk_ker u).trans ((Q.star.pt z).rk_ker u).symm).le))

theorem share_star_le (w : Weight Q.P) [w.IsMean] (u : Fin k → Member) (C) :
    (seqs w).share (fun z => prodKer S u (Q.star.value z)) ((power K).diag one_pos C) ≤ w.share (fun z => prodKer S u (Q.value z)) C := by
  have t (z : ℕ → Q.P) := tendsto_ultrafilterLimitMean (hyperfilter ℕ) fun j => exc C (prodKer S u (Q.value (z j)))
  refine le_of_le_of_eq (Weight.mono _ fun z => le_of_forall_gt_imp_ge_of_dense fun _ l => ?_)
    (tendsto_nhds_unique (Weight.tendsto_ultralimit₃ (fun _ => w) (f := fun _ z => exc C (prodKer S u (Q.value z))) t) tendsto_const_nhds)
  dsimp only; rw [prodKer_star]; exact (power K).excess_lim_le₂ ((t z).eventually_le_const l)

theorem mean_excMod_star (w : Weight Q.P) [w.IsMean] (u : Fin k → Member) (C : ℕ → K.Sub Unit) (p : 0 < θ) :
    Tendsto (fun j => w fun z => excMod θ (C j) (prodKer S u (Q.value z))) (hyperfilter ℕ)
      (𝓝 (seqs w fun z => excMod θ ((power K).lim C) (prodKer S u (Q.star.value z)))) := by
  refine Weight.tendsto_ultralimit₃ _ (fun z => ?_) (by simp only [excMod_eq_excess _ _ p]; fun_prop)
  rw [prodKer_star]
  simpa only [mul_one] using ValuedProd.tendsto_excMod_lim (power K) (.of_forall fun _ => one_pos) C (fun j => prodKer S u (Q.value (z j))) p

namespace IsGeneric
variable (h : Q.IsGeneric w)
include h

theorem share_prodKer (u : Fin k → Member) (C) : w.share (fun z => prodKer S u (Q.value z)) (f C) = exc (S.const.incl C) (prodKer S u S.member) := by
  have := h.isMean
  simpa [prodKer_eq, Weight.share] using w.eq_of_tendsto (h.type_const.tendsto_excess (.const (S.const.incl_mem C))
    ((Tracks.sigma fun i => (Tracks.gen (B := Q.value) (u i)).copy (place S i)).map (sumMat _)))

variable [v.IsMean]

theorem of_le {p : 0 ≤ c} (l : v ≤ w.scale c p) : Q.IsGeneric v :=
  ⟨‹_›, fun _ _ p m C c => (h.type p m C c).mono_left (Weight.ae_le_of_le_scale l), fun {_ _ n} q x C => by
    have b {θ : ℝ} (t : 0 < θ) : Bdd fun z => exc (blockOf (Q.joint z) q x) C - excMod θ (blockOf (Q.joint z) q x) C := by
      simp only [excMod_eq_excess _ _ t]; fun_prop
    exact squeeze_zero' ((eventually_gt_atTop 0).mono fun θ t => Weight.nonneg _ (fun _ => sub_nonneg.2 (reducedExcess_le_excess ..)) (b t))
      ((eventually_gt_atTop 0).mono fun θ t => pow_le_scale l n _ (b t) fun _ => sub_nonneg.2 (reducedExcess_le_excess ..))
      (mul_zero (c ^ n) ▸ (h.losses q x C).const_mul (c ^ n))⟩

theorem of_lengths (le : ∀ s (A : Q.P → K.Sub Unit) [HasLim A], sampledSystem₂ ⊤ A = Q.plain s → ∀ C, v.share A (f C) ≤ w.share A (f C))
    (ge : ∀ s (A : Q.P → K.Sub Unit) [HasLim A], sampledSystem₂ ⊤ A = Q.plain s →
      ∃ b, ∀ C, ∀ θ > 0, (w fun z => excMod θ C (A z)) ≤ (v fun z => excMod θ C (A z)) + b / θ) : Q.IsGeneric v := by
  have := h.isMean
  have e {k} (u : Fin k → Member) : (sampledSystem₂ ⊤ fun z => prodKer S u (Q.value z)) = Q.plain (Finset.univ.val.map u) := by
    rw [sample_values_lemma2 S u Q.on_value, plain, Multiset.map_map]; rfl
  have swap {K : Lin} [Tensor K] {f : SitedFieldEmbedding S.const.lin K} (Q : Sample S f) (w : Weight Q.P) [w.IsMean] {k} (u : Fin k → Member) (C) :
      (w.map Q.pt fun x => exc (x.ker u) C) = w.share (fun z => prodKer S u (Q.value z)) C + (1 - (1 / 2) ^ k) - rk C := by
    simp only [excess_swap₂ C, Pt.rk_ker]; simp [Weight.share]
  have key {K : Lin} [Tensor K] [ValuedField K] {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f} {w v : Weight Q.P} (h : Q.IsGeneric w) [v.IsMean]
      (le : ∀ k (u : Fin k → Member) C, v.share (fun z => prodKer S u (Q.value z)) (f C) ≤ exc (S.const.incl C) (prodKer S u S.member))
      (ge : ∀ k (u : Fin k → Member) C, ∃ b, ∀ θ > 0,
        (w fun z => excMod θ C (prodKer S u (Q.value z))) ≤ (v fun z => excMod θ C (prodKer S u (Q.value z))) + b / θ) : Generic f (v.map Q.pt) := by
    have := h.isMean
    have g {k} (u : Fin k → Member) (C) : (late f fun x => exc (x.ker u) C) = w.map Q.pt fun x => exc (x.ker u) C := by simp only [Pt.exc_ker_eq_exc_block, h.generic _ _ _]
    refine generic_of_products (fun k u C => by rw [g, swap, swap]; linarith [le k u C, h.share_prodKer u C]) fun k u C => ?_
    obtain ⟨b, l⟩ := ge k u C
    have a : Q.Values w _ _ := (Tracks.sigma fun i => Tracks.copy (Q.values_member w (u i)) (place S i)).map (sumMat _)
    have t := (h.tendsto_excMod (Q.values_const w C) a).sub (tendsto_const_nhds (x := b) |>.div_atTop tendsto_id)
    rw [← h.share_eq a, sub_zero] at t
    simp only [← prodKer_eq] at t
    rw [g, swap, swap]
    gcongr ?_ + _ - _
    refine le_of_tendsto t ((eventually_gt_atTop 0).mono fun θ p => (sub_le_iff_le_add.2 (l θ p)).trans ?_)
    exact v.mono (fun _ => reducedExcess_le_excess ..) (by simp only [excMod_eq_excess _ _ p]; fun_prop)
  replace le (k) (u : Fin k → Member) (C) := (le _ _ (e u) C).trans_eq (h.share_prodKer u C)
  refine isGeneric_of_star (key h le fun k u C => (ge _ _ (e u)).imp fun _ h => h C) (key h.star (fun k u C => ?_) fun k u C => ?_)
  · exact (share_star_le v u (f C)).trans (le k u C)
  · obtain ⟨C, _, rfl⟩ := (power K).exists_lim C
    exact (ge _ _ (e u)).imp fun b l θ p => le_of_tendsto_of_tendsto' (mean_excMod_star w u C p) ((mean_excMod_star v u C p).add_const _) fun _ => l _ θ p

end IsGeneric
end Sample
end RankTwoForms.Points
