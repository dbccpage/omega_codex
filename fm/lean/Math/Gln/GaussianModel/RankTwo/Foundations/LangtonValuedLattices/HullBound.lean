import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.Fibre
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.HullAsTest
import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Length

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {P ι κ : Type} [Finite ι] [Fintype κ] {M J : K.Mod ι} {N : K.Sub ι} {A : P → K.Sub ι} {c θ Λ ε : ℝ}
  {S : Set Site} {n : ℕ}

theorem ValuedField.len_kernels_le (G : K.Sub κ) (B : κ → K.Mod ι) (b : ∀ k, J ≲ B k) (v : M ≲ J := by within) (m : Apart M (lat G) := by sites)
    (j : Apart J (lat G) := by sites) : len (M ⊡ lat G) (kernels B) ≤ rk G * len M J + ∑ k, len J (B k) := by
  have i : J ⊡ lat G ≤ kernels fun _ => J := .trans (b := J ⊡ ball 0) (by gcongr; simp) fun x => by simp [kernels]
  have u : (kernels fun _ => J) ≲ kernels B := (Within.pi b).reindex _
  grw [len_triangle _ (J ⊡ lat G) _ (v.imp fun t l => by rw [← twist_product]; gcongr) (i.trans_within u), len_product_left M J _, len_mono_left i _ u, kernels, kernels,
    len_reindex _ _ _ (.pi b), len_pi _ _ b, fibreRank_lat, mul_comm]

namespace Weight

variable (w : Weight P)

theorem mean_len_kernels_le [w.IsMean] {B : P → K.Mod ι} {G : K.Sub (Fin n)} (c : S.Countable) (m : Lies S M) (b : ∀ z, Lies S (B z)) (g : On Sᶜ G)
    (u : M ≲ᵤ B := by within_all) : (w.pow n fun y => len (M ⊡ lat G) (kernels fun i => B (y i))) / rk G ≤ w.lenHull (n / rk G) M B := by
  obtain r | r := (rk_nonneg G).eq_or_lt'
  · simpa [r] using w.lenHull_nonneg M B u le_rfl
  have h := w.isLenMinimiser (n / rk G) M B
  have j := w.lies_lenMinimiser (n / rk G) c m b
  generalize w.lenMinimiser (n / rk G) M B = J at h j
  have v := u.of_within h.le.within
  have k (y : Fin n → P) := len_kernels_le G (fun i => B (y i)) (fun _ => v.within _) h.within
  have d : Bdd fun y : Fin n → P => rk G * len M J + ∑ i, len J (B (y i)) := (Bdd.const _).add (.sum _ fun i => (bdd_len J B).comp fun y : Fin n → P => y i)
  grw [w.pow n |>.mono k (.of_le (fun _ => len_nonneg ..) k d) d, map_add, w.pow_sum fun z => len J (B z), ← h.eq, const, IsMean.mass_eq, lenShare]
  exact le_of_eq (by field_simp)

theorem mean_excMod_le_hull [w.IsMean] (θ : ℝ) {G : K.Sub (Fin n)} (c : S.Countable) (m : On S N) (a : ∀ z, On S (A z)) (g : On Sᶜ G)
    (p : 0 < θ := by positivity) :
    (w.pow n fun y => excMod θ (N.tens G) (kernels fun i => A (y i))) / rk G ≤ w.hull (n / rk G) (redMod θ N) fun z => redMod θ (A z) := by
  have r := rk_nonneg G
  have := w.mean_len_kernels_le (B := vanish (ball 0) A fun _ => θ) c (lies_lat.2 m) (fun z => Lies.vanish (lies_ball ..) (a z)) g
  rw [w.lenHull_eq_hull θ _ (lat_le_ball N) A, fibMod_lat, ← div_le_iff₀' p, div_right_comm, ← div_const] at this
  convert this using 4 with y
  rw [excMod, lat_product_lat]; congr 2
  simp [kernels, vanish_ball, pi_sup, reindex_sup, sup_comm]

theorem exists_hull_le_loss (c : S.Countable) (o : 1 ≤ Λ) (pos : 0 < n) (e : 3 * √(Λ / n) < ε) :
    ∃ G : K.Sub (Fin n), Data.const G ∧ On Sᶜ G ∧ n / rk G = Λ ∧ ∀ {P ι : Type} [Finite ι] (w : Weight P) [w.IsMean] {N : K.Sub ι} {A : P → K.Sub ι},
      On S N → (∀ z, On S (A z)) → ∀ θ > 0, w.hull Λ N A ≤ w.hull Λ (redMod θ N) (fun z => redMod θ (A z)) + ε * rk N +
        (w.pow n fun y => exc (N.tens G) (kernels fun i => A (y i)) - excMod θ (N.tens G) (kernels fun i => A (y i))) / rk G := by
  obtain ⟨G, k, g, r, h⟩ := exists_mean_hullTest (const_isRich (K := K)) c o pos e
  refine ⟨G, k, g, r, fun w _ N A m a θ p => ?_⟩
  grw [h w m a, ← r, ← w.mean_excMod_le_hull θ c m a g]
  simp only [hullTest, div_const, map_sub, sub_div]; linarith

def MeanLossTendstoZero (A : P → K.Sub ι) : Prop := ∀ n (C : K.Sub (Fin n × ι)),
  Tendsto (fun θ => w.pow n fun y => exc (Lin.Sub.pi fun i => A (y i)) C - excMod θ (Lin.Sub.pi fun i => A (y i)) C) atTop (𝓝 0)

variable {w} {v : Weight P}

theorem MeanLossTendstoZero.of_le (h : w.MeanLossTendstoZero A) {p : 0 ≤ c} (l : v ≤ w.scale c p) : v.MeanLossTendstoZero A := fun n C => by
  have key (n) (f) (b : Bdd f) (q : ∀ y, 0 ≤ f y) : v.pow n f ≤ c ^ n * w.pow n f := by
    induction n with
    | zero => simp
    | succ n ih =>
      have B (u : Weight P) : Bdd fun z => u.pow n fun y => f (Fin.cons z y) := bdd_apply _ (b.comp _)
      grw [pow_succ_apply, pow_succ_apply, v.mono (fun z => ih _ (b.comp (Fin.cons z)) fun _ => q _) (B v) ((Bdd.const _).mul (B w)), const_mul,
        l _ (B w) fun z => nonneg _ (fun _ => q _) (b.comp _), scale_apply, pow_succ, mul_assoc]
  refine squeeze_zero' ?_ ?_ (mul_zero (c ^ n) ▸ (h n C).const_mul (c ^ n)) <;> filter_upwards [eventually_gt_atTop 0] with θ q
  exacts [nonneg _ (fun _ => sub_nonneg.2 (reducedExcess_le_excess _ _)) ((Bdd.exc _ _).sub (bdd_excMod θ _ _)),
    key _ _ ((Bdd.exc _ _).sub (bdd_excMod θ _ _)) fun _ => sub_nonneg.2 (reducedExcess_le_excess _ _)]

theorem MeanLossTendstoZero.restrict (h : w.MeanLossTendstoZero A) (s : Set P) : (w.restrict s).MeanLossTendstoZero A :=
  h.of_le (p := zero_le_one) fun f b p => by simpa using w.restrict_le s f b p

theorem MeanLossTendstoZero.tendsto_kernels (h : w.MeanLossTendstoZero A) (C : K.Sub (ι × Fin n)) :
    Tendsto (fun θ => w.pow n fun y => exc C (kernels fun i => A (y i)) - excMod θ C (kernels fun i => A (y i))) atTop (𝓝 0) := by
  obtain ⟨C, rfl⟩ : ∃ D : K.Sub (Fin n × ι), D.reindex (.prodComm ..) = C := ⟨C.reindex (.prodComm ..), by ext; simp⟩
  refine (h n C).congr' ((eventually_gt_atTop 0).mono fun θ p => Weight.congr _ fun y => ?_)
  rw [excess_swap₂, excMod_swap _ _ p]; simp [excMod_eq_excess _ _ p, kernels]

theorem MeanLossTendstoZero.tendsto_hull_redMod [HasLim A] (h : w.MeanLossTendstoZero A) (Λ : ℝ) (N : K.Sub ι) (l : 0 ≤ Λ := by positivity) :
    Tendsto (fun θ => w.hull Λ (redMod θ N) fun z => redMod θ (A z)) atTop (𝓝 (w.hull Λ N A)) := by
  have key (w : Weight P) [w.IsMean] (h : w.MeanLossTendstoZero A) {Λ} (o : 1 ≤ Λ) :
      Tendsto (fun θ => w.hull Λ (redMod θ N) fun z => redMod θ (A z)) atTop (𝓝 (w.hull Λ N A)) := by
    refine tendsto_order.2 ⟨fun x l => ?_, fun x l => .of_forall fun θ => (w.hull_spec_le (redMod θ).toSpec N A).trans_lt l⟩
    obtain ⟨S, c, m, a⟩ := exists_common_sites N A
    obtain ⟨ε, p, e⟩ := exists_pos_mul_lt (sub_pos.2 l) (rk N)
    obtain ⟨n, pos, s⟩ := ((eventually_gt_atTop 0).and
      (((tendsto_const_div_atTop_nhds_zero_nat Λ).sqrt.const_mul 3).eventually_lt_const (u := ε) (by simpa))).exists
    obtain ⟨G, -, -, -, g⟩ := exists_hull_le_loss (K := K) c o pos s
    filter_upwards [eventually_gt_atTop 0, ((h.tendsto_kernels (N.tens G)).div_const (rk G)).eventually_lt_const ((zero_div _).trans_lt (sub_pos.2 e))]
      with θ p _ using by linarith [g w m a θ p]
  obtain z | z := w.mass_nonneg.eq_or_lt'
  · have e {L : Lin} [Ranked L] (N : L.Sub ι) (A) : w.hull Λ N A = 0 :=
      w.hull_eq_zero (le_antisymm (by simpa [z] using w.share_le_rk A N) (by simp))
    simp [e]
  have := w.isMean_normalize z
  have h : w.normalize.MeanLossTendstoZero A := h.of_le le_rfl
  have e {L : Lin} [Ranked L] (N : L.Sub ι) (A) : w.hull Λ N A = w.normalize.hull (Λ * w.mass) N A :=
    iInf_congr fun J => by simp only [share, normalize_apply]; field_simp
  simp only [e]
  obtain o | o := le_total 1 (Λ * w.mass)
  · exact key _ h o
  · simpa [w.normalize.hull_of_le_one (Λ := Λ * w.mass) _ _ (by simpa) (by positivity)] using (key _ h le_rfl).const_mul (Λ * w.mass)

theorem tendsto_hullAt_atTop [HasLim A] (h : w.MeanLossTendstoZero A) (Λ : ℝ) (N : K.Sub ι) (l : 0 ≤ Λ := by positivity) :
    Tendsto (w.hullAt · Λ (lat N) A) atTop (𝓝 (w.hull Λ N A)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' (h.tendsto_hull_redMod Λ N) tendsto_const_nhds
    ((eventually_gt_atTop 0).mono fun θ _ => w.hull_redMod_le_hullAt θ Λ N A)
    ((eventually_gt_atTop 0).mono fun θ _ => by simpa using w.hullAt_le_hull θ Λ (lat N) A)

end Weight
end RankTwoForms
