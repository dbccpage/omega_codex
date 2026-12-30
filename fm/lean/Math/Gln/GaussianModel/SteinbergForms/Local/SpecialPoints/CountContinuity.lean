import Gln.GaussianModel.SteinbergForms.Legs.FarPoints.CoordinateSymmetries
import Gln.GaussianModel.SteinbergForms.Local.CountableTests

noncomputable section

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Motives Maass Filter Topology CM Lin.Sub Theta
open Fintype (card)

variable {I α A : Type} {f : Filter I} {ε : ℝ}

structure Theta.Config.Grows {K : Lin} [Tensor K] (c : Config K (A × ℝ)) (d : ℕ) (s : ℝ) : Prop where
  anti (a) {ν ν' : ℝ} : ν ≤ max ν' 0 → c.ker (a, ν') ≤ c.ker (a, ν)
  exc_le (a) {ν ν' : ℝ} : 0 ≤ ν → ν ≤ ν' → exc (c.ker (a, ν)) (c.ker (a, ν')) ≤ (ν' - ν) * ν' ^ d / s

theorem Theta.Config.near_order (K : Lin) [Tensor K] [Finite α] (a : α → A) (ν : α → ℝ) (d s) (e : 0 < ε) : ∀ᶠ ν' in 𝓝 ν, ∀ {c : Config K (A × ℝ)}, c.Grows d s →
    ∀ Y, dist ((c.comap fun k => (a k, ν' k)).count Y) ((c.comap fun k => (a k, ν k)).count Y) ≤ ε := by
  have := Fintype.ofFinite α
  let δ (ν ν' : α → ℝ) := ∑ k, (max (ν' k) (max (ν k) 0) - max (ν k) 0) * max (ν' k) (max (ν k) 0) ^ d / s
  filter_upwards [(Continuous.tendsto' (f := δ ν) (by fun_prop) ν 0 (by simp [δ])).eventually_le_const e,
    (Continuous.tendsto' (f := (δ · ν)) (by fun_prop) ν 0 (by simp [δ])).eventually_le_const e] with ν' u v c h Y
  have k (ν ν') : (c.comap fun k => (a k, ν k)).Below (c.comap fun k => (a k, ν' k)) (δ ν ν') := (Config.below_sum _ _ _).mono (Finset.sum_le_sum fun k _ =>
    le_trans (excess_mono₃ (h.anti _ le_rfl) (h.anti _ (le_max_of_le_left (le_max_left ..)))) (h.exc_le (a k) (le_max_right ..) (le_max_right ..)))
  exact abs_le.2 ⟨by linarith [k ν ν' Y], by linarith [k ν' ν Y]⟩

theorem Theta.Config.dist_tensor {K : Lin} [Tensor K] [Complete K] [IsRich K] {n m : ℕ} {c c' : Fin n → Config K (Fin m)} (h : ∀ b Y, dist ((c b).count Y) ((c' b).count Y) ≤ ε / (n + 1))
    (e : 0 < ε) (p : Fin m → _) (Y) : dist (((tensor c).comap p).count Y) (((tensor c').comap p).count Y) ≤ ε := by
  have a := ((Below.tensor fun b Y => sub_le_iff_le_add'.1 (abs_le.1 (h b Y)).2).mono (sum_share_le n e.le)).comap p Y
  have b := ((Below.tensor fun b Y => neg_le_sub_iff_le_add.1 (abs_le.1 (h b Y)).1).mono (sum_share_le n e.le)).comap p Y
  exact abs_le.2 ⟨by linarith, by linarith⟩

abbrev Theta.Test.reorder {k : Lin} (T : Test k I A) (ν : Fin T.m → ℝ) : Test k I A := { T with order := ν }

theorem Theta.Test.near_order {k : Lin} (K : Lin) [Tensor K] [Complete K] [IsRich K] (T : Test k I A) (d) (s : Fin T.n → ℝ) (e : 0 < ε) : ∀ᶠ ν in 𝓝 T.order, ∀ {x : I → Family K A},
    (∀ b, (x (T.label b) (T.degree b)).Grows d (s b)) → ∀ Y, dist (((T.reorder ν).config x).count Y) ((T.config x).count Y) ≤ ε :=
  (eventually_all.2 fun b => Config.near_order K T.site T.order d (s b) (ε := ε / (T.n + 1)) (by positivity)).mono fun _ h _ g =>
    Config.dist_tensor (fun b => h b (g b)) e fun a => (T.factor a, a)

theorem Theta.Test.continuous_of_bot {k K : Lin} [Tensor K] {x : I → Family K A} (h : ∀ T : Test k I A, Continuous fun ν => ((T.reorder ν).config x).count ⊥) (T : Test k I A) (Y : Fin T.m → K.Sub Unit) :
    Continuous fun ν => ((T.reorder ν).config x).count Y := by
  let c := Config.tensor fun b => x (T.label b) (T.degree b)
  have r (a) : Continuous fun ν : ℝ × ℝ => rk (c.ker (T.factor a, T.site a, ν.1) ⊓ c.ker (T.factor a, T.site a, ν.2)) := by
    refine ((h ⟨T.n, T.label, T.degree, T.degree_pos, 2, fun _ => T.factor a, fun _ => T.site a, 0, ⊥⟩).comp (f := fun ν : ℝ × ℝ => ![ν.1, ν.2]) (by fun_prop)).congr fun ν => ?_
    exact (Config.count_eq fun _ => Class.bot _).trans (congrArg rk (eq_of_forall_le_iff fun X => by rw [Config.le_sol, Fin.forall_fin_two]; simp [Test.config, c]))
  let δ (q : (Fin T.m → ℝ) × (Fin T.m → ℝ)) := ∑ a, exc (c.ker (T.factor a, T.site a, q.1 a)) (c.ker (T.factor a, T.site a, q.2 a))
  have : Continuous δ := continuous_finsetSum _ fun a _ => by
    simpa [excess_eq_rank_sub_rank_inf₂] using ((r a).comp (f := fun q : (Fin T.m → ℝ) × (Fin T.m → ℝ) => (q.1 a, q.1 a)) (by fun_prop)).fun_sub ((r a).comp (f := fun q => (q.1 a, q.2 a)) (by fun_prop))
  have k (ν ν') : ((T.reorder ν).config x).count Y ≤ ((T.reorder ν').config x).count Y + δ (ν, ν') := by
    simpa using! c.count_comap_le_add (fun a => (T.factor a, T.site a, ν a)) (fun a => (T.factor a, T.site a, ν' a)) Y Y
  have z (ν) : δ (ν, ν) = 0 := by simp [δ]
  clear_value δ
  exact continuous_iff_continuousAt.2 fun ν => tendsto_of_tendsto_of_tendsto_of_le_of_le (Continuous.tendsto' (by exact continuous_const.sub (by fun_prop)) _ _ (by simp [z]))
    (Continuous.tendsto' (by fun_prop) _ _ (by simp [z])) (fun ν' => sub_le_iff_le_add.2 (k ν ν')) (k · ν)

variable [Datum]

namespace CM
variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) [HasAdic W] {w : ℝ}

theorem family_rescale (p : 0 < w) (s g B γ t) : (family W s g B γ t w).Equiv ((family W s g B γ 0).scale t w) := fun α _ q Y =>
  ((polarised s g B).family_scale W γ t p (fun a => (torsion g (q a).1, (q a).2)) Y).trans <| .trans (by simp)
    ((polarised s g B).family_scale W γ 0 (mul_pos t.exp_pos p) (fun a => (torsion g (q a).1, Real.exp t * (q a).2)) Y).symm

variable [Finite α] (a : α → D) {ν : α → ℝ} {ν' : I → α → ℝ}

theorem grows_far (p : 0 < w) (g B l) : (far W g B l w).Grows (card Abelian.Ix - 1) (w ^ card Abelian.Ix * (polarised ∅ 1 1).size) where
  anti a _ _ h := (le_max_iff.1 h).elim (Polarised.ker_anti W _ _ w _ ·) fun z => le_top.trans (Polarised.ker_of_nonpos W _ _ w _ z).ge
  exc_le a _ _ z h := size_eq (s := ∅) (g := g * l.1) (by simp) B l.2 ▸ Polarised.excess_ker_le W _ _ p _ z h

theorem count_near_label (p : 0 < w) (q : α → D × ℝ) (l) (e : 0 < ε) : ∀ᶠ l' in 𝓝 l, ∀ g B Y,
    dist (((far W g B l' w).comap q).count Y) (((far W g B l w).comap q).count Y) ≤ ε := by
  filter_upwards [(Continuous.tendsto' (f := fun x : CM.Label => (l.1⁻¹ * x.1, x.2 - l.2)) (by fun_prop) l (1, 0) (by simp)).eventually (family_near W p q ∅ e),
    (Continuous.tendsto' (f := fun x : CM.Label => (x.1⁻¹ * l.1, l.2 - x.2)) (by fun_prop) l (1, 0) (by simp)).eventually (family_near W p q ∅ e)] with x u v g B Y
  specialize u (by simp) (g * l.1) (by simp) B 1 l.2 Y
  specialize v (by simp) (g * x.1) (by simp) B 1 x.2 Y
  simp only [mul_assoc, mul_inv_cancel_left, add_sub_cancel] at u v
  exact abs_le.2 ⟨by unfold far; linarith, by unfold far; linarith⟩

theorem count_near {l : CM.Label} {l'} {t : ℝ} {t' : I → ℝ} (hl : Tendsto l' f (𝓝 l)) (ht : Tendsto t' f (𝓝 t)) (h : Tendsto ν' f (𝓝 ν)) (e : 0 < ε) : ∀ᶠ i in f, ∀ g B Y,
    dist (((far W g B (l' i) (t' i).exp).comap fun k => (a k, ν' i k)).count Y) (((far W g B l t.exp).comap fun k => (a k, ν k)).count Y) ≤ ε := by
  have k (t : ℝ) (g B l) (ν : α → ℝ) (Y) :
      ((far W g B l t.exp).comap fun k => (a k, ν k)).count Y = ((far W g B (l.1, l.2 + t) 1).comap fun k => (a k, (-t).exp * ν k)).count Y := by
    rw [far, far, family_rescale W t.exp_pos, family_rescale W one_pos]; simp [Family.scale, Real.exp_add, Real.exp_neg, mul_assoc]
  filter_upwards [(ht.neg.rexp.smul h).eventually (Config.near_order L a _ _ _ (half_pos e) |>.mono fun _ h g B l => h (grows_far W one_pos g B l)),
    (hl.fst_nhds.prodMk_nhds (hl.snd_nhds.add ht)).eventually (count_near_label W one_pos (fun k => (a k, (-t).exp * ν k)) _ (half_pos e))] with i u v g B Y
  rw [k, k, ← add_halves ε]
  exact (dist_triangle ..).trans (add_le_add (u g B _ Y) (v g B Y))

end CM

namespace TrueCover
variable {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] (C : TrueCover O) (T : C.Test)

theorem countAt_vary (q : T.Param) (e : 0 < ε) : ∀ᶠ r in 𝓝 q, ∀ g B z, dist ((T.vary r).countAt (far O.W g B) z) ((T.vary q).countAt (far O.W g B) z) ≤ ε := by
  have p : 0 < ε / (T.n + 1) := by positivity
  filter_upwards [eventually_all.2 fun b => count_near O.W T.site (l' := fun r : T.Param => (r.1 b).1) (t' := fun r => (r.1 b).2)
    (Continuous.tendsto (by fun_prop) q) (Continuous.tendsto (by fun_prop) q) (continuous_snd.tendsto q) p] with r u g B z
  exact Config.dist_tensor (u · g B) e (fun a => (T.factor a, a)) _

variable [Legs.Claims O.W] [C.Large]

theorem continuous_genericCount : Continuous fun q => C.genericCount (T.vary q) := continuous_iff_continuousAt.2 fun q => Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun _ e =>
  (C.countAt_vary T q e).mono fun _ h => le_of_tendsto' ((C.tendsto_generic _).dist (C.tendsto_generic _)) fun _ => h ..

theorem continuous_reorder : Continuous fun ν => C.genericCount (T.reorder ν) :=
  ((C.continuous_genericCount T).comp (.prodMk_right (T.param 0).1)).congr fun ν => by simp only [Function.comp, Test.vary, Test.param, Real.exp_log (T.degree_pos _)]

theorem continuous_cmCount (x g) : Continuous fun q => C.cmCount x g (T.vary q) := continuous_iff_continuousAt.2 fun q => Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun _ e =>
  (C.countAt_vary T q e).mono fun _ h => le_of_tendsto' ((C.tendsto_cmCount x g _).dist (C.tendsto_cmCount x g _)) fun _ => h ..

end TrueCover
end SteinbergForms
