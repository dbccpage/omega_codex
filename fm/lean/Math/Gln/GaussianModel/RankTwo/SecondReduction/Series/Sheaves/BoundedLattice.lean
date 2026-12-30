import Gln.GaussianModel.RankTwo.SecondReduction.Series.Sheaves.IntegralOperator
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Sheaves.StaircaseGenerators

noncomputable section
namespace RankTwoForms.Integers
open GaussianFoundations hiding red
open GaussianFoundations.Galois Maass Lin.Sub Filter Topology Real ValuedField Square
open GaussianFoundations.Graphs (excessUpToDepth)

variable {ι κ : Type} [Finite ι] [Finite κ] {θ : ℝ} {A : Set Site}

section
variable {K : Lin} [Tensor K] [ValuedField K] {c : K.Map ι κ} {f : K.Map κ ι} {J : K.Sub κ}

theorem exists_projection (e : c.act (ball 0) = lat c.range) (h : Codisjoint (red c.range) (red J)) (r : exc ⊤ J = Nat.card ι) :
    ∃ f : K.Map κ ι, f.graph = fraction 1 c J ∧ f.comp c = 1 ∧ f.ker = J ∧ f.act (ball 0) = ball 0 := by
  have m := map_preact_copair (1 : K.Map κ κ) c (sub J)
  rw [preact_sub, ← fraction, inf_comm, ← lat] at m
  obtain ⟨f, g, a⟩ := exists_integral_graph (X := fraction (1 : K.Map κ κ) c J) (by rw [fraction, Lin.Map.rk_preimage, range_copair]; simp [r]) <| by
    grw [← le_sup_left, m.1, le_inf_iff, ← act_le_iff, act_one, e, ← lat_le_sub J, lat_sup_of_codisjoint h]; simp
  have v (x y) : f x = y ↔ x - c y ∈ J := by rw [← Lin.Map.rel_graph, g]; simp
  refine ⟨f, g, Lin.Map.ext (by simp [v]), by ext; simp [v], ?_⟩
  grw [a, m.2, inf_eq_left, ← act_le_iff, e, lat_le_ball]; simp

theorem preact_eq_act {M} (i : f.comp c = 1) (e : f.act (ball 0) = ball 0) (b : c.act (ball 0) ≤ ball 0) (l : M ≤ sub J) (r : c.range ≤ J) :
    c.submodulePreimage (M ⊔ (sub (f.ker ⊓ J) ⊔ ball θ)) = f.act M ⊔ ball θ := by
  have v (x) : sub.onMap f (sub.onMap c x) = x := by simpa using congr(sub.onMap $i x)
  refine le_antisymm ?_ (sup_le (act_le_iff.2 fun x m => ?_) ((le_sup_right.trans (le_preact b _ θ)).trans (preact_mono _ le_sup_right)))
  · grw [← act_one (c.submodulePreimage _), ← i, act_comp, (act_le_iff (a := c)).2 le_rfl, inf_le_left, act_sup, act_sup, act_ball, e, act_sub, Lin.Map.image_preimage]
    simp
  · rw [mem_preact, mem_preact, ← add_sub_cancel x (sub.onMap c _)]
    refine add_mem (le_sup_left (a := M) m) ((le_sup_of_le_right le_sup_left : sub (f.ker ⊓ J) ≤ _) ?_)
    simpa [v] using sub_mem (sub.mono r (show sub.onMap c (sub.onMap f x) ∈ _ by simp)) (l m)

end

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} (P : Probes Q)

theorem Probes.excess_top_pow_eq_one (n) : exc ⊤ (((P.F n).K (P.φ n)).pow (Fin (P.k n))) = 1 := by
  rw [← pow_top, excess_pow]
  simp [exc, (P.F n).corank_kernel_eq_mass_div_width (P.profile n) (by simpa using (P.m_le n).trans (P.w_le n)), ← mul_div_assoc, P.k_mul]

theorem Probes.exists_section [HasCopies L] (n) (k : A.Countable) (d : Disjoint A (P.F n).sites) : ∃ c : L.Map Unit (Fin (P.k n)), On Aᶜ c.graph ∧
    Neutral c.graph ∧ c.range ≤ ((P.F n).T P.w).pow _ ∧ c.range ⊔ ((P.F n).K (P.φ n)).pow _ = ⊤ := by
  have r : (GaussianFoundations.Integers.constants L).Rich := GaussianFoundations.Integers.rich le_rfl
  have t : ((P.F n).T P.w).pow (Fin (P.k n)) ⊔ ((P.F n).K (P.φ n)).pow _ = ⊤ := by
    rw [← pow_sup, Factor.T_sup_K _ (P.profile n) (by simpa using P.m_le n), pow_top]
  obtain ⟨C, h, l, -, s, e⟩ := r.exists_compl_in (exchangeable_of_constants_le le_rfl (((P.F n).K (P.φ n)).pow (Fin (P.k n)))) (Neutral.pow ((P.F n).neutral_T P.w))
  obtain ⟨c, m, -, rfl⟩ := r.exists_map (ι := Unit) (Class.bot _) h (by simpa [e, exc, t] using P.excess_top_pow_eq_one n)
  replace s : c.range ⊔ ((P.F n).K (P.φ n)).pow _ = ⊤ := by order
  obtain ⟨g, T, f, -, -, d', o⟩ := exists_perm_fresh (P.F n).countable k c.graph
  exact ⟨(perm g).onMap c, by rw [← Hom.map_graph]; exact On.compl o (d.union_right d'), by rwa [← Hom.map_graph, neutral_perm],
    by simpa [On.fixed ((P.F n).on_T _) f] using (perm g).mono l, by simpa [On.fixed ((P.F n).on_K _) f] using congr(perm g $s)⟩

theorem exists_columns [HasCopies L] [HasGeneral L] {V : L.Div} [Minkowski V] (pos : 0 ≤ V) (one : ddeg V = 1) {U : L.Sub κ} {J : Posn → L.Sub κ} {x ε : ℝ}
    (b : Bdl U) (p : 0 ≤ x) (s : SlopesGe 0 ⊥ U (-x)) (c : Continuous J) (e : 0 < ε) (l : ∀ t, exc U (J t) ≤ Nat.card ι) :
    ∃ a : L.Map ι κ, Bdl a.graph ∧ ht a.graph ≤ x * Nat.card ι ∧ a.range ≤ U ∧
      ∀ t v θ, Away (x • V) v → 0 ≤ θ → excessUpToDepth U (J t) v θ ≤ excessUpToDepth a.range (J t) v θ + ε * θ := by
  have q : IsSubbundlePair ⊥ U := ⟨Bdl.bot, b, bot_le⟩
  have q' : IsSubbundlePair ⊥ (⊤ : L.Sub ι) := ⟨Bdl.bot, Bdl.top, bot_le⟩
  obtain ⟨a, -, r, i, h, g⟩ := exists_generators (U := U.prod (⊤ : L.Sub ι)) (J := fun t => (J t).prod ⊤) pos (Bdl.prod b Bdl.top) p
    ((step_eq_right ⟨Bdl.bot, Bdl.prod b Bdl.top, bot_le⟩).1 (by
      simpa [one, (step_eq_right q).2 s, (step_eq_right q').2 ((slopesGe_top ⊥).mono (neg_nonpos.2 p))] using step_prod q q' (-x)))
    (by fun_prop) e Set.countable_empty (by simp) (by simp) ι (by simpa using l) (by simp)
  refine ⟨(Lin.Map.ofMat .fst).comp a, Class.HasMap.comp (Class.HasMap.ofMat _) i.bdl, (ht_ofMat_comp_le _ i.bdl).trans (by simpa [one] using h),
    by simpa using Lin.Sub.map_mono .fst r, fun t v θ o p => ?_⟩
  have := g t v θ o p
  grw [show a.range ≤ (a.range.map .fst).prod ⊤ from le_inf (map_le_iff.1 le_rfl) (by simp)] at this
  simpa [Far.excTo_prod, GaussianFoundations.Crossings.excTo_of_le] using this

namespace HugePrime
variable [Q.Crossings] {W : AllFields τ L} (Φ : HugePrime Q W)

theorem baseResidueEmb_le_red_testSubspace (F : Q.Factor) {ξ : Posn} {ℓ h : ℝ} (l : 0 < ℓ) (p : 0 ≤ h) : Φ.baseResidueEmb (F.K (strip ξ ℓ h)) ≤ red (Φ.probe F (strip ξ ℓ h) 0) := by
  have q := Φ.unit_pos; have w := F.width_pos
  refine excess_eq_zero₂.1 (le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε e => ?_) (exc_nonneg ..))
  have d : 0 < F.width * ε / ℓ := by positivity
  have r := profile_strip (ξ := ξ) (ℓ := ℓ) (add_nonneg p d.le)
  have t : 0 < Φ.unit * exp ξ.1 * (F.width * ε / ℓ) := by positivity
  have k := fib_le_of_le_sup_ball (Φ.lat_le_testSubspace_sup_ball F (ξ := ξ) (ℓ := ℓ) (u := 0) r p t fun σ a => by
    rw [add_zero] at a; rw [depth, strip_of_mem a, mul_add]; gcongr; exact a.1.1.le) t
  have m := F.width_mul_exc_kernel_le (profile_strip (ξ := ξ) (ℓ := ℓ) p) r
  rw [fib_lat, fib_sub] at k; rw [sup_eq_right.2 (strip_mono (by linarith)), mass_strip l.le, mass_strip l.le] at m
  grw [← k, baseResidueEmb_apply, excess_red_baseSubspace]
  exact le_of_mul_le_mul_left (m.trans_eq (by field_simp; ring)) w

variable [Q.Interpolation] [HasCopies L] [HasGeneral L] [Minkowski W.infty] {U : ℕ → L.Sub ι} {x : ℝ}

theorem exists_lattice (v : IsValued Φ.bounded) (k : A.Countable) (d : ∀ n, Disjoint A (P.F n).sites)
    (h : ∀ n, Bdl (U n) ∧ U n ≤ ((P.F n).T P.w).pow ι ∧ SlopesGe 0 ⊥ (U n) (-x)) :
    ∃ f : ∀ n, Φ.K.Map (Fin (P.k n)) Unit, (∀ n, On Aᶜ (f n).graph ∧ (f n).act (ball 0) = ball 0 ∧ (f n).ker = (Φ.probe (P.F n) (P.φ n) 0).pow _) ∧
      ∀ θ : ℝ, ModOver Φ.bounded ((Φ.pow.limMod fun n => ((f n).left ι).act ((lat (Φ.old (U n))).right _)) ⊔ ball θ) := by
  choose c oc nc lc top using fun n => P.exists_section n k (d n)
  choose f graph inv ker act using fun n => exists_projection (c := Φ.baseSubspaceEmb.onMap (c n)) (J := (Φ.probe (P.F n) (P.φ n) 0).pow _)
    (by simp [act_baseSubspaceEmb_ball, ← baseSubspaceEmb_apply]) (codisjoint_iff_le_sup.2 <| by
      have := congr(Φ.baseResidueEmb $(top n)).ge
      rw [Hom.map_sup, Lax.map_pow, Lax.map_top, baseResidueEmb_apply, ← baseSubspaceEmb_apply, Hom.map_image, Lax.map_top] at this
      rw [Lax.map_pow]; exact this.trans (sup_le_sup_left (pow_mono (Φ.baseResidueEmb_le_red_testSubspace _ P.ℓ_pos (div_pos (P.m_pos n) P.ℓ_pos).le)) _)) (by
      rw [← pow_top, excess_pow]; simp [exc, Φ.corank_eq_mass_div_width (P.F n) (P.profile n) (by simpa using (P.m_le n).trans (P.w_le n)), ← mul_div_assoc, P.k_mul])
  refine ⟨f, fun n => ⟨graph n ▸ Class.HasMap.preimage (Class.HasMap.copair Class.HasMap.one (Class.HasMap.neg
    (show On _ _ by rw [← Hom.map_graph]; exact Φ.on_baseSubspace (oc n)))) (Class.pow _ (On.compl (Φ.on_sites_testObject ..) (d n))), act n, ker n⟩, fun θ => ?_⟩
  obtain p | p := le_or_gt θ 0
  · rw [sup_eq_right.2 ((Φ.pow.limMod_le_ball _).trans (ball_le_ball p))]; exact v.modOver_ball θ
  have card (n) : Nat.card (Fin (P.k n) × ι) = Nat.card ι * P.k n := by simp [mul_comm]
  have lU (n) : (U n).right (Fin (P.k n)) ≤ ((P.F n).T P.w).pow _ := by grw [(h n).2.1]; intro _; simp
  obtain ⟨b, y, -⟩ := P.exists_basis W.infty W.infty_nonneg card k d
  choose a ba ha la gen using fun n : ℕ => exists_columns (ε := 1 / (n + 1)) (J := fun t => (P.J n t).pow _) W.infty_nonneg W.degree_infty (Bdl.right (h n).1)
    (abs_nonneg x) (slopesGe_right ((h n).2.2.mono (neg_le_neg (le_abs_self x))) (h n).1) (by have := P.continuous_J n; fun_prop) (by positivity)
    fun t => (excess_mono₃ (lU n) le_rfl).trans (P.excess_pow_T_pow_J_eq_card (card n) t).le
  have m : P.IsMatrix fun n => (c n).left ι := ⟨fun n => (Class.HasMap.left (P := Neutral) (nc n)).1, ⟨0, fun n => (Class.HasMap.left (P := Neutral) (nc n)).2.le⟩,
    fun n => by grw [← pow_left, ← lc n, ← Lin.Map.image_left]; simp⟩
  have B := Class.map (f := .snd) _ (Φ.modOver_preact y (.copair ⟨ba, ⟨_, ha⟩, fun n => (la n).trans (lU n)⟩ m) 0 p v)
  rw [← limMod_ball_inf, ← Φ.pow.limMod_map scale_one _ (.of_forall fun _ => inf_le_left)] at B
  simp only [Hom.onMap_copair, Hom.onMap_neg, map_preact_copair, limMod_ball_inf, act_baseSubspaceEmb_ball] at B
  have i (n) : ((f n).left ι).act (ball 0) = ball 0 := by rw [← ball_left, act_left, act, ball_left]
  have e (n) : ((f n).left ι).act ((lat (Φ.old (U n))).right _) ⊔ ball θ =
      (Φ.baseSubspaceEmb.onMap ((c n).left ι)).submodulePreimage (lat (Φ.old ((U n).right _)) ⊔ Φ.modulus P n 0 θ) := by
    have j : Φ.far (P.J n) 0 = Φ.probe (P.F n) (P.φ n) 0 ⊓ Φ.old ((P.F n).T P.w) := Φ.far_inf (P := ⊤) (P' := ⊤) (by have := P.profile n; is_fn) (by is_fn) 0
    rw [← preact_eq_act (c := Φ.baseSubspaceEmb.onMap ((c n).left ι)) (J := Φ.old (((P.F n).T P.w).pow _))
      (by ext x i; simpa using congr($(inv n) (fun u => x (u, i.2)) i.1)) (i n) ((Φ.act_baseSubspaceEmb_ball _).trans_le (lat_le_ball _))
      (by grw [← lU n, lat_le_sub]; simp [← baseSubspaceEmb_apply]) (by grw [← m.range_le n]; simp [← baseSubspaceEmb_apply]),
      show ((f n).left ι).ker = (f n).ker.left ι by rw [← Lin.Map.preimage_left]; simp]
    simp [modulus, j, ker, pow_inf, ← baseSubspaceEmb_apply]
  rw [← limMod_sup_ball (fun n => by grw [← lat_right, lat_le_ball, i]) p.le]
  simp only [e]
  convert B using 1
  refine le_antisymm (Φ.limMod_le_of_len (C := θ) (fun n => Φ.ball_le_preact ..)
    (.of_forall fun n => ?_)) (Φ.pow.limMod_mono scale_one (.of_forall fun n => by grw [inf_le_left, la n]))
  have w : lat (Φ.old ((U n).right (Fin (P.k n)))) ≲ Φ.modulus P n 0 θ := (lat_le_ball _).within_sup
  have w' := (w.sup .rfl).trans_le (le_sup_right (a := lat (Φ.old (a n).range)))
  refine (len_mono_left inf_le_right _ (w'.submodulePreimage_mono _)).trans ?_
  rw [preact_eq_relPreimage, preact_eq_relPreimage]
  refine (len_relPreimage_le _ _ _ w').trans ?_
  have := le_of_tendsto_of_tendsto (Φ.tendsto_len_modulus P ((U n).right (Fin (P.k n))) n 0 p)
    ((Φ.tendsto_len_modulus P (a n).range n 0 p).add_const (θ * (1 / (n + 1)))) <| by
      filter_upwards [Φ.eventually_unit, Φ.eventually_away (abs_nonneg x)] with i o l
      have := Φ.unit_pos; grw [gen n _ _ _ l (by positivity)]; exact le_of_eq (by field_simp)
  rw [len_sup_of_le le_sup_right]; linarith [len_eq_of_le_left (lat_mono (Φ.auxiliaryOperator_mono (la n))) _ w]

end HugePrime
end RankTwoForms.Integers
