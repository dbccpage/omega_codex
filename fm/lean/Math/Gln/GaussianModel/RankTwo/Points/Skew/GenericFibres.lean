import Gln.GaussianModel.RankTwo.Points.Skew.Defs
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.Fibre
import Gln.GaussianModel.RankTwo.Points.RandomPoints.Means
import Gln.GaussianModel.RankTwo.Points.Values.GenericMeanCriterion

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset Filter Topology Equiv Stable

variable {Ω K L : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] [Tensor L] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {α ι κ : Type} [Finite α]
  [Finite ι] [Finite κ] {n : ℕ}

variable (S f) in
def KeepsConst : Prop := ∀ ⦃ι : Type⦄ [Finite ι] (C D : S.const.lin.Sub ι),
  Tendsto (fun r => rk (red (nearEmb S f r C) ⊔ red (nearEmb S f r D))) atTop (𝓝 (rk (C ⊔ D)))

def Sample.KeepsTest (Q : Sample S f) (w : Weight Q.P) (t : Test) : Prop :=
  ∀ ε > 0, ∀ᶠ r in atTop, t.generic S ≤ (w.pow t.n fun z => rk ((red ((Q.near r).block t z)).map t.mat)) + ε

def Sample.FibreMaximum (Q : Sample S f) (w γ : Weight Q.P) : Prop := ∀ s, ∀ ε > 0, ∀ᶠ r in atTop, ∀ A [HasLim A], sampledSystem₂ ⊤ A = (Q.near r).plain s →
  ∀ J, w.share (fun z => red (A z)) J ≤ γ.share (fun z => red (A z)) J + ε

theorem Sample.Maximum.fibre {Q : Sample S f} {w γ : Weight Q.P} [w.IsMean] {G : Component.Grids K w} {Γ : G.Gauss γ} (h : Q.Maximum Γ) (one : G.RowBound 1 0)
    (sees : ∀ s, ∃ b, ∀ᶠ r in atTop, Γ.Sees ((Q.near r).plain s) b) (steady : ∀ s A [HasLim A], sampledSystem₂ ⊤ A = Q.plain s → γ.Steady A) : Q.FibreMaximum w γ := by
  intro s ε e
  obtain ⟨b, sees⟩ := sees s
  filter_upwards [h s b 1 ε e, sees] with r h sees A _ a J
  obtain ⟨J, rfl⟩ := red_surjective J
  refine ge_of_tendsto ((γ.steady_iff.1 (steady _ A (a.trans (Q.plain_twist ..))) J).add_const ε) (mem_of_superset (Ioc_mem_nhdsGT one_pos) fun θ m => ?_)
  have := h 1 0 (by simp [funext (Samp.rank_one (K := K) (P := Q.P))]) one (by rwa [one_mul]) ⊤ A (by simp) (by rwa [one_mul]) θ m (lat J) (by simp)
  simp only [lat_top, twist_ball, add_zero, zero_add, sup_comm (ball θ), ← mul_excMod _ _ m.1, Weight.const_mul] at this
  have l : w.share A ⊤ ≤ 1 := (w.mono (g := fun _ => 1) fun _ => by simp [exc]).trans (by simp)
  grw [mul_le_of_le_one_left (mul_pos m.1 e).le l, ← mul_add] at this
  exact (w.share_red_le_excMod θ A J m.1).trans (le_of_mul_le_mul_left this m.1)

namespace Skew

theorem mean_test {f : SitedFieldEmbedding S.const.lin L} {Q : Sample S f} {w : Weight Q.P} [w.IsMean] (g : Generic f (w.map Q.pt)) (p : α → Perm Site) (x : α → Fin n × Member)
    (C : S.const.lin.Sub ι) (φ : Mat _ κ) : (w.pow n fun z => rk (((blockOf (Q.joint z) p x).prod (f C)).map φ)) = (ultrafilterLimitMean (hyperfilter ℕ)).pow n fun k =>
      rk (((blockOf (fun x : Fin n × Member => S.const.toLin (S.value (S.generic (k x.1)) x.2)) p x).prod C).map φ) := by
  have e (B : L.Sub (Σ _ : α, Unit)) :
      rk ((B.prod (f C)).map φ) = exc B (((f C).map (φ.comp .inr)).comap (φ.comp .inl)) + rk ((f C).map (φ.comp .inr)) := by
    rw [← excess_map_eq_comap, exc, sub_add_cancel, prod_eq_sup, Lin.Sub.map_sup, Lin.Sub.map_map, Lin.Sub.map_map]
  trans (late f).pow n fun z => rk (((blockOf (fun x : Fin n × Member => (z x.1).value x.2) p x).prod (f C)).map φ)
  · simp only [e, Weight.map_add, Weight.const, Weight.IsMean.mass_eq, add_left_inj]
    exact (pow_map ..).symm.trans (g.pow_eq (isJoint_block p Empty.elim (fun a => (.inr (x a).1, (x a).2)) _))
  · rw [late, pow_map]; exact Weight.congr _ fun k => by rw [← f.rk_eq]; simp [-Emb.rk_eq, f.map_perm]

theorem mean_ker {f : SitedFieldEmbedding S.const.lin L} {w} (g : Generic f w) (u : Fin n → Member) (C) : (w fun x => exc (x.ker u) C) = late f fun x => exc (x.ker u) C := by
  simp only [Pt.exc_ker_eq_exc_block]; exact g _ _ _

theorem mean_exc_ker_eq_ultrafilterLimitMean (f : SitedFieldEmbedding S.const.lin L) (u : Fin n → Member) (C) : (late f fun x => exc (x.ker u) (f C)) =
    ultrafilterLimitMean (hyperfilter ℕ) fun k => exc (prodKer S u fun m => S.const.toLin (S.value (S.generic k) m)) C :=
  Weight.congr (ultrafilterLimitMean _) fun k => by rw [← f.excess_hom_eq, map_prodKer]; rfl

theorem red_prodKer (u : Fin n → Member) (x : Pt K S) : prodKer S u (fun m => red (x.value m)) = red (x.ker u) :=
  eq_of_le_of_rk_le (Finset.sup_le fun i m => by rw [← red.map_perm]; exact red.mono (le_sup (f := fun i => perm (place S i) (x.value (u i))) m))
    (by rw [red.rk_eq, Pt.rk_ker, rk_prodKer S u (fun m => red.on (x.on_value m)) (by simp [x.rk_value])])

variable (c : KeepsConst S f) {r : ℕ → ℝ} (t : Tendsto r (hyperfilter ℕ) atTop)

def limEmb : SitedFieldEmbedding S.const.lin (FieldUltrapower (hyperfilter ℕ) K.Res) :=
  (((Point.ulim _ fun j => red.comp (nearEmb S f (r j)).toPoint).toPPoint ⊤).toPartialFieldEmb fun _ _ C D _ _ => by
    have := tendsto_rk_ultralimit (hyperfilter ℕ) fun j => red (nearEmb S f (r j) C) ⊔ red (nearEmb S f (r j) D)
    rw [ultralimit_sup] at this; exact (tendsto_nhds_unique ((c C D).comp t) this).le).after (.id _) fun _ _ _ => trivial

theorem limEmb_apply (C : S.const.lin.Sub ι) : limEmb c t C = ulim _ fun j => red (nearEmb S f (r j) C) := rfl

abbrev limit (Q : Sample S f) : Sample S (limEmb c t) where
  P := ℕ → Q.P
  value z m := ulim _ fun j => red ((Q.near (r j)).value (z j) m)
  on_value _ _ := on_ultralimit (.of_forall fun _ => red.on (Q.on_value ..))
  rk_value _ _ := tendsto_nhds_unique (tendsto_rk_ultralimit ..) (by simp [Q.rk_value])

variable {Q : Sample S f} {w γ : Weight Q.P} [w.IsMean] [γ.IsMean]

theorem mean_rk (w : Weight Q.P) [w.IsMean] (A : ℕ → (Fin n → Q.P) → L.Sub ι) :
    Tendsto (fun j => w.pow n fun z => rk (A j z)) (hyperfilter ℕ) (𝓝 ((seqs w).pow n fun z => rk (ulim (hyperfilter ℕ) fun j => A j (z · j)))) := by
  simp only [← ultrafilterLimitMean_eq (tendsto_rk_ultralimit ..)]
  rw [pow_seqs w fun j z => rk (A j z)]; exact tendsto_ultrafilterLimitMean _ _ (Weight.bdd_apply _ (by fun_prop))

theorem mean_limit (w : Weight Q.P) [w.IsMean] (u : Fin n → Member) (C : ℕ → K.Res.Sub Unit) :
    Tendsto (fun j => w fun z => exc (red (((Q.near (r j)).pt z).ker u)) (C j)) (hyperfilter ℕ)
      (𝓝 ((seqs w).map (limit c t Q).pt fun x => exc (x.ker u) (ulim _ C))) :=
  (Weight.isLimit_ultralimit _ fun _ => w).tendsto (b := .exc _ _) fun z => by
    simp only [← red_prodKer]
    simpa [prodKer] using tendsto_exc_ultralimit (hyperfilter ℕ) (fun j => prodKer S u fun m => red ((Q.near (r j)).value (z j) m)) C

theorem generic_limit (h : Q.IsGeneric w) (k : ∀ t ∈ countableTests S, (∀ a, (t.x a).1.isRight) → Q.KeepsTest w t) : Generic (limEmb c t) ((seqs w).map (limit c t Q).pt) := by
  have lim (s : Test) : Tendsto (fun j => w.pow s.n fun z => rk ((red ((Q.near (r j)).block s z)).map s.mat)) (hyperfilter ℕ)
      (𝓝 (((seqs w).map (limit c t Q).pt).pow s.n (testRank (limEmb c t) s))) := by
    rw [pow_map]; convert mean_rk w _ using 3 with z
    simp only [testRank, ultralimit_map₂, Lax.map_sigma, ultralimit_sigma, Point.map_perm, ultralimit_perm, Test.block, blockOf]
    congr! 5 with z a; rcases (s.x a).1 <;> rfl
  refine generic_of_countableTests _ (fun m ε e => ?_) (fun s _ _ => le_of_tendsto' (lim s) fun j => ?_)
    fun s m o => le_of_forall_pos_le_add fun ε e => ge_of_tendsto ((lim s).add_const ε) (t.eventually (k s m o ε e))
  · filter_upwards [Metric.tendsto_nhds.1 (S.continuous_member.tendsto m) ε e] with u d
    refine le_of_tendsto' ((Weight.isLimit_ultralimit _ fun _ => w).tendsto
      (b := .dist _ _) (f := fun j z => dist (red ((Q.near (r j)).value z u)) (red ((Q.near (r j)).value z m))) fun z => tendsto_dist_ultralimit ..) fun j => ?_
    refine (w.mono fun _ => red.dist_le ..).trans ?_
    rw [(h.twist _).mean_dist ((Q.near _).values_member w u) ((Q.near _).values_member w m), ← fnEmb_apply, ← fnEmb_apply]; simpa using d.le
  · rw [← limitMean_pow_testRank (nearEmb S f (r j)), ← (h.twist _).generic.pow_eq (isJoint_testRank ..), pow_map]
    exact Weight.mono _ (fun z => sub_nonneg.1 (red.testLoss_nonneg ..)) (b' := .rk _)

theorem generic_gauss (h : Q.IsGeneric γ) (k : Q.FibreMaximum w γ) (g : Generic (limEmb c t) ((seqs w).map (limit c t Q).pt)) :
    Generic (limEmb c t) ((seqs γ).map (limit c t Q).pt) := by
  refine generic_of_products (fun n u C => le_of_tendsto' (mean_limit c t γ u _) fun j => ?_) fun n u C => le_of_forall_pos_le_add fun ε e => ?_
  · rw [mean_exc_ker_eq_ultrafilterLimitMean, ← mean_exc_ker_eq_ultrafilterLimitMean (nearEmb S f (r j)), ← mean_ker (h.twist _).generic]
    exact γ.mono (b' := .exc _ _) fun _ => red.excess_spec_le ..
  obtain ⟨C, -, rfl⟩ := exists_ultralimit_eq C
  rw [← mean_ker g]
  refine le_of_tendsto_of_tendsto (mean_limit c t w u C) ((mean_limit c t γ u C).add_const ε) ((t.eventually (k (univ.1.map u) ε e)).mono fun j k => ?_)
  have : HasLim fun z => ((Q.near (r j)).pt z).ker u := by unfold Pt.ker prodKer; infer_instance
  have := k (fun z => ((Q.near (r j)).pt z).ker u) ((sample_values_lemma2 S u (Q.near _).on_value).trans (by rw [Sample.plain, Multiset.map_map]; rfl)) (C j)
  simp only [Weight.share, exc, Spec.rk_eq, Pt.rk_ker, Weight.map_sub, Weight.const, Weight.IsMean.mass_eq, sup_comm (C j)] at this ⊢; linarith

theorem keepsRanks (h : Q.IsGeneric w) (g : ∀ {r : ℕ → ℝ} (t : Tendsto r (hyperfilter ℕ) atTop), Generic (limEmb c t) ((seqs w).map (limit c t Q).pt)) : Q.KeepsRanks w := by
  intro α ι κ _ _ _ n p x C φ
  by_contra no
  obtain ⟨U, u, no⟩ := not_tendsto_iff_exists_frequently_notMem.1 no
  obtain ⟨r, t, no⟩ := exists_seq_forall_of_frequently no
  replace t := t.mono_left Nat.hyperfilter_le_atTop
  have l := mean_rk w fun j z => (red ((blockOf ((Q.near (r j)).joint z) p x).prod (nearEmb S f (r j) C))).map φ
  have e := mean_test (Q := limit c t Q) (w := seqs w) (g t) p x C φ
  conv at l => arg 3; simp only [ultralimit_map₂, Lax.map_prod, ultralimit_prod₂, Lax.map_sigma, ultralimit_sigma, Point.map_perm, ultralimit_perm]
  replace l := l.const_sub ((seqs w).pow n fun z => rk (((blockOf ((limit c t Q).joint z) p x).prod (limEmb c t C)).map φ))
  obtain ⟨j, m⟩ := (l.eventually_mem (s := U) (by convert u; exact sub_self _)).exists
  rw [e, ← mean_test (Q := Q.near (r j)) (w := w) (h.twist _).generic, ← Weight.map_sub] at m
  exact no j m

end Skew

variable {Q : Sample S f} {w γ : Weight Q.P} (h : Q.IsGeneric w) (c : KeepsConst S f) (k : ∀ t ∈ countableTests S, (∀ a, (t.x a).1.isRight) → Q.KeepsTest w t)
include h c k

theorem Sample.IsGeneric.keepsRanks : Q.KeepsRanks w := have := h.isMean; Skew.keepsRanks c h fun t => Skew.generic_limit c t h k

theorem Sample.IsGeneric.keepsRanks_gauss (g : Q.IsGeneric γ) (m : Q.FibreMaximum w γ) : Q.KeepsRanks γ :=
  have := h.isMean; have := g.isMean; Skew.keepsRanks c g fun t => Skew.generic_gauss c t g m (Skew.generic_limit c t h k)

end RankTwoForms.Points
