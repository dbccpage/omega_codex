import Gln.GaussianModel.RankTwo.SecondReduction.Series.Sheaves.BoundedMatrices

noncomputable section
namespace RankTwoForms.Integers
open GaussianFoundations hiding red
open GaussianFoundations.Galois Maass Lin.Sub Filter Topology ValuedField Square

variable {ι μ ν : Type} [Finite ι] [Finite μ] [Finite ν] {θ d : ℝ} {S : Set Site}

section
variable {K : Lin} [Tensor K] [ValuedField K]

theorem map_preact_copair (a : K.Map μ ν) (c : K.Map ι ν) (Z : K.Mod ν) :
    (ball 0 ⊓ (a.copair (-c)).submodulePreimage Z).map .fst = ball 0 ⊓ a.submodulePreimage (c.act (ball 0) ⊔ Z) ∧
      (ball 0 ⊓ (a.copair (-c)).submodulePreimage Z).map .snd = ball 0 ⊓ c.submodulePreimage (a.act (ball 0) ⊔ Z) := by
  have r (x y) : ((a.copair (-c)).submodulePreimage Z).Rel x y ↔ sub.onMap a x - sub.onMap c y ∈ Z := by simp [Lin.Sub.Rel, mem_preact, sub_eq_add_neg]
  have s (Y : K.Mod ν) (z) : z ∈ Y ⊔ Z ↔ ∃ y ∈ Y, z - y ∈ Z := by simp [Lin.Sub.mem_sup, ← eq_sub_iff_add_eq']
  rw [← ball_prod]
  constructor <;> ext <;> simp only [mem_map_fst, mem_map_snd, rel_inf, rel_prod, r, Lin.Sub.mem_inf, mem_preact, s, mem_act]
  · simp [and_assoc]
  · simp [sub_mem_comm_iff (a := sub.onMap c _)]; tauto

theorem len_preact_pow_le {c : K.Map Unit ν} {E C : K.Sub Unit} (e : On S E) (o : On Sᶜ C) (r : Nat.card ν * (1 - rk E) = 1)
    (i : c.act (ball 0) ≤ ball 0) (m : Indep c.graph C) :
    len (ball 0 ⊓ c.submodulePreimage ((lat C ⊔ ball θ).pow ν ⊔ sub (E.pow ν))) (lat C ⊔ ball θ) ≤ len (ball 0) (c.act (ball 0) ⊔ (sub (E.pow ν) ⊔ ball θ)) := by
  have k : c.image C ≤ C.pow ν := Lin.Map.image_le_iff.2 fun x h => by
    have := map_inf_pow m .fst
    rw [c.graph_total, top_inf_eq, pow_unit] at this
    obtain ⟨y, h⟩ := mem_map_fst.1 (this.ge h)
    rw [rel_inf, Lin.Map.rel_graph] at h
    exact Lin.Map.mem_preimage.2 (h.1 ▸ Lin.Sub.mem_pow.2 fun i => Lin.Sub.mem_pow.1 h.2 (.inr i))
  have l : lat C ⊔ ball θ ≤ c.submodulePreimage ((lat C ⊔ ball θ).pow ν ⊔ sub (E.pow ν)) := by
    rw [← act_le_iff, act_sup, pow_sup, ← lat_pow, ball_pow]
    exact le_sup_of_le_left (sup_le_sup (le_lat_iff.2 ⟨by simpa, by grw [lat_le_ball, i]⟩) (by grw [act_ball, i]; simp))
  have b : ball θ ≤ (lat C ⊔ ball θ).pow ν := by simp [pow_sup]
  have x := len_eq_of_le_right (ball 0) l
  have y := Taylor.len_sup_pow (Y := (ball 0 : K.Mod Unit).pow ν) (Z := (lat C ⊔ ball θ).pow ν) e (by simp) (by sites) (.pow (by within))
  rw [len_pow _ _ (by within), mul_left_comm, ← mul_assoc, r, ball_pow] at y
  have z : sub (E.pow ν) ⊔ ball θ ≤ (lat C ⊔ ball θ).pow ν ⊔ sub (E.pow ν) := by order
  generalize (lat C ⊔ ball θ).pow ν ⊔ sub (E.pow ν) = Z at *
  have w : ball 0 ≲ Z := ball_within (le_sup_right.trans z) 0
  rw [len_preact (i.trans_within w)] at x
  linarith [len_eq_of_le_left i Z w, len_mono_right (ball 0) (sup_le_sup_left z (c.act (ball 0))) (le_rfl.within_sup.trans_le le_sup_right)]

theorem staircase_of_len {C : ℝ → K.Sub Unit} {M : K.Mod Unit} (m : Monotone C) (z : ∀ t < 0, C t = ⊥) (p : 0 < d) (l : M ≤ ball 0)
    (up : ∀ s t, 0 < s → s < t → M ≤ sub (C t) ⊔ ball s) (h : ∀ θ > 0, len (ball 0) (M ⊔ ball θ) ≤ d - ∫ t in 0..d, rk (C t)) :
    (∀ t, sub (C t) ⊓ ball t ≤ M ∧ M ≤ sub (C t) ⊔ ball t) ∧ d - ∫ t in 0..d, rk (C t) ≤ len (ball 0) (M ⊔ ball d) := by
  have r : Monotone fun s => rk (C s) := fun _ _ l => rk_mono (m l)
  replace up (t) : M ≤ sub (C t) ⊔ ball t := by
    obtain k | k := le_or_gt t 0
    · exact le_sup_of_le_right (l.trans (ball_le_ball k))
    have : Continuous fun s => sub (C t) ⊔ ball s := by unfold ball; fun_prop
    exact ge_of_tendsto (this.continuousWithinAt (s := .Iio t)) (mem_of_superset (Ioo_mem_nhdsLT k) fun s h => up s t h.1 h.2)
  have key {N : K.Mod Unit} (l : N ≤ ball 0) (up : ∀ t, N ≤ sub (C t) ⊔ ball t) : d - ∫ t in 0..d, rk (C t) ≤ len (ball 0) (N ⊔ ball d) := by
    have a := len_eq_of_le_left l (ball d) (by simp)
    rw [len_ball_ball p.le, len_ball l p.le] at a
    have := intervalIntegral.integral_mono_ae p.le (intervalIntegrable_rk_lead N 0 d) r.intervalIntegrable <|
      (r.countable_not_continuousAt.ae_notMem _).mono fun s c => ge_of_tendsto ((not_not.1 c).continuousWithinAt (s := .Ioi s)) <|
        eventually_nhdsWithin_of_forall fun t k => by simpa using rk_mono (lead_le_of_le_sup_ball (up t) k)
    simp at a; linarith
  refine ⟨fun t => ⟨?_, up t⟩, key l up⟩
  obtain k | k := lt_or_ge t 0
  · simp [z t k]
  have b : sub (C t) ⊓ ball t ≤ ball 0 := inf_le_of_right_le (ball_le_ball k)
  have a := key (sup_le b l) fun s => sup_le ((le_total t s).elim (fun k => inf_le_of_left_le (le_sup_of_le_left (sub.mono (m k))))
    fun k => inf_le_of_right_le (le_sup_of_le_right (ball_le_ball k))) (up s)
  refine le_of_forall_le_sup_ball (fun s => le_trans (le_of_len b.within_sup ?_) (sup_le_sup_left (ball_le_ball (le_max_left s d)) _)) b.within
  have x := len_eq_of_le_left b (M ⊔ ball (max s d)) le_rfl.within_sup
  rw [← sup_assoc] at x
  linarith [h (max s d) (by positivity), len_mono_right _ (sup_le_sup_left (ball_le_ball (le_max_right s d)) (sub (C t) ⊓ ball t ⊔ M)) le_rfl.within_sup]

end

namespace HugePrime
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] {W : AllFields τ L}
  (Φ : HugePrime Q W) {κ : ℕ → Type} [∀ n, Finite (κ n)] {P : Probes Q} {a : ∀ n, L.Map μ (κ n)} {c : ∀ n, L.Map ι (κ n)}

theorem limMod_ball_inf (M : ℕ → Φ.K.Mod ι) : Φ.pow.limMod (fun n => ball 0 ⊓ M n) = Φ.pow.limMod M :=
  Φ.pow.limMod_congr scale_one (.of_forall fun _ => by order)

theorem ball_le_preact (b : L.Map μ ν) (Y n u) : ball θ ≤ (Φ.baseSubspaceEmb.onMap b).submodulePreimage (Y ⊔ Φ.modulus P n u θ) :=
  (le_sup_right.trans (le_preact ((Φ.act_baseSubspaceEmb_ball _).trans_le (lat_le_ball _)) _ θ)).trans (preact_mono _ le_sup_right)

theorem len_preact_baseSubspaceEmb (b : L.Map μ ν) (Y n u) :
    len (ball 0) ((Φ.baseSubspaceEmb.onMap b).submodulePreimage (Y ⊔ Φ.modulus P n u θ)) = len (lat (Φ.old b.range)) (Y ⊔ Φ.modulus P n u θ) := by
  rw [len_preact (((Φ.act_baseSubspaceEmb_ball b).trans_le (lat_le_ball _)).within_sup.trans_le le_sup_right), act_baseSubspaceEmb_ball]

variable (y : P.IsBasis c)
include y

theorem len_modulus_add_le {n} {H H' : L.Sub (κ n)} (l : H ≤ ((P.F n).T P.w).pow _) (l' : H' ≤ ((P.F n).T P.w).pow _) (u) (p : 0 < θ) :
    len (lat (Φ.old H)) (lat (Φ.old H') ⊔ Φ.modulus P n u θ) + len (lat (Φ.old H')) (Φ.modulus P n u θ) ≤ θ * Nat.card ι := by
  rw [← len_sup_eq _ _ _ (sup_le (lat_le_ball _) (lat_le_ball _)).within_sup, ← lat_embed_sup, ← mul_excMod _ _ p]
  grw [reducedExcess_le_excess _ _ p, Φ.excess_far_J_le_card y (sup_le l l')]

theorem rk_lim_fraction (a : ∀ n, L.Map μ (κ n)) (u) : rk (Φ.pow.lim fun n => Φ.far (fun t => fraction (a n) (c n) ((P.J n t).pow _)) u) ≤ Nat.card μ := by
  refine (le_of_tendsto_of_tendsto' (Φ.pow.tendsto_rk _)
    ((tendsto_one_div_add_atTop_nhds_zero_nat.const_add (Nat.card μ : ℝ)).mono_left Nat.hyperfilter_le_atTop) fun n => ?_).trans_eq (add_zero _)
  have := Φ.le_len_basis y n u one_pos
  grw [← mul_excMod _ _ one_pos, reducedExcess_le_excess _ _ one_pos, le_sup_right (a := (a n).range) (b := (c n).range), ← range_copair, ← baseSubspaceEmb_apply] at this
  simp only [fraction]
  rw [far_preimage (by have := P.isFn n; is_fn), Φ.far_pow (P.isFn n), Lin.Map.rk_preimage]
  simp at this ⊢; linarith

variable (x : P.IsMatrix a)
include x

theorem map_lim_fraction (u) (p : 0 < θ) (f : Mat _ ν) : (lat (Φ.pow.lim fun n => Φ.far (fun t => fraction (a n) (c n) ((P.J n t).pow _)) u)).map f ⊔
    (ball θ).map f = Φ.pow.limMod fun n => (ball 0 ⊓ ((Φ.baseSubspaceEmb.onMap (a n)).copair (-Φ.baseSubspaceEmb.onMap (c n))).submodulePreimage (Φ.modulus P n u θ)).map f := by
  rw [← Lin.Sub.map_sup, Φ.lat_lim_fraction y x u p, Φ.pow.limMod_map scale_one f (.of_forall fun _ => inf_le_left), limMod_ball_inf]
  simp only [Hom.onMap_copair, Hom.onMap_neg]

theorem exists_operator (u) : ∃ β : Φ.Star.Map μ ι,
    β.graph = Φ.pow.lim (fun n => Φ.far (fun t => fraction (a n) (c n) ((P.J n t).pow _)) u) ∧ β.act (ball 0) ≤ ball 0 ∧
      ∀ θ > 0, β.act (ball 0) ⊔ ball θ = Φ.pow.limMod fun n => (Φ.baseSubspaceEmb.onMap (c n)).submodulePreimage (lat (Φ.old (a n).range) ⊔ Φ.modulus P n u θ) := by
  have s := Φ.map_lim_fraction y x u one_pos .fst
  have t (θ) (p : 0 < θ) := Φ.map_lim_fraction y x u p .snd
  simp only [ball_map_fst, ball_map_snd, map_preact_copair, limMod_ball_inf, act_baseSubspaceEmb_ball] at s t
  obtain ⟨β, g, h⟩ := exists_integral_graph (Φ.rk_lim_fraction y a u) <| by
    rw [s, ← limMod_ball le_rfl]
    refine Φ.limMod_le_of_len (C := 1) (fun n => Φ.ball_le_preact ..) (.of_forall fun n => ?_)
    rw [inf_idem, len_preact_baseSubspaceEmb]
    linarith [Φ.len_modulus_add_le y (x.range_le n) (y.range_le n) u one_pos, Φ.le_len_basis y n u one_pos]
  exact ⟨β, g, h.trans_le (map_le_ball _ (lat_le_ball _)), by rwa [h]⟩

end HugePrime
end RankTwoForms.Integers
