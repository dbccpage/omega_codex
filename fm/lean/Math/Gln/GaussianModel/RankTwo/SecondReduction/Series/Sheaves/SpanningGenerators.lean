import Gln.GaussianModel.RankTwo.SecondReduction.Series.Sheaves.IntegralOperator
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Sheaves.StaircaseGenerators

noncomputable section
namespace RankTwoForms.Integers.HugePrime
open GaussianFoundations hiding red
open GaussianFoundations.Galois Maass Lin.Sub Filter Topology Real ValuedField Square
open GaussianFoundations.Graphs (excessUpToDepth)

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] {W : AllFields τ L}
  (Φ : HugePrime Q W) [HasCopies L] [HasGeneral L] [Minkowski W.infty] {C : ℝ → L.Sub Unit} {d ρ : ℝ} {A T : Set Site}

structure Spanning (C : ℝ → L.Sub Unit) (d r : ℝ) (A T : Set Site) extends Probes Q where
  x : ℝ
  a (n) : L.Map Unit (Fin (k n))
  nonneg : 0 ≤ x
  disjoint (n) : Disjoint (A ∪ T) (F n).sites
  top (n) : (F n).T w = ⊤
  off (n) : On Aᶜ (a n).graph
  envelope (n) : Envelope (x • W.infty) (a n).graph ⊤ (a n).range
  isMatrix : toProbes.IsMatrix a
  long (n : ℕ) (p : PrimePlace L) (u : Posn) (θ) : 0 < Q.unit p → Away (x • W.infty) p.2 → |u.1| ≤ r → 0 ≤ θ → 2 * |r| + 5 ≤ log (p.1 : ℕ) →
    (1 - 1 / (n + 1)) * θ - Q.unit p / Φ.unit * (d - (∫ t in 0..d, rk (C t)) + d * (1 / (n + 1))) ≤
      excessUpToDepth (a n).range ((toProbes.J n (u + p.1.frob)).pow _) p.2 θ
  le {u : Posn} {s t} : |u.1| ≤ r → 0 < s → s < t → ∀ᶠ n in atTop, lat (Φ.old (a n).range) ≤ (lat (Φ.old (C t)) ⊔ ball s).pow _ ⊔ sub ((Φ.far (toProbes.J n) u).pow _)

variable (m : Monotone C) (c : ∀ t, Neutral (C t) ∧ On T (C t)) (z : ∀ t < 0, C t = ⊥) (top : C d = ⊤) (p : 0 < d) (cA : A.Countable) (cT : T.Countable)
include m c z top p cA cT

theorem nonempty_spanning (dis : Disjoint A T) : Nonempty (Φ.Spanning C d ρ A T) := by
  obtain ⟨M, φ, g, level⟩ := Φ.exists_level (|ρ| + 1)
  rw [abs_of_pos (a := |ρ| + 1) (by positivity)] at g
  replace level {u σ : Posn} (l : |u.1| ≤ ρ) (a : u.1 < σ.1) (b : σ.1 < u.1 + 1) (s : ℝ) : Φ.depth (s • φ) σ = s := by
    have := level σ (by grind); simp only [depth, Pi.smul_apply, smul_eq_mul] at this ⊢; linear_combination s * this
  obtain ⟨B, B0, margin⟩ := Q.exists_margin (|ρ| + 1 + 2)
  obtain ⟨F, wide, off⟩ := Q.exists_factor (cA.union cT) (max (B * (d * M)) (2 * (d * mass φ)))
  rw [max_le_iff] at wide
  have w0 := F.width_pos; have M0 := g.zero_le; have q := Φ.unit_pos; have m0 := g.profile.mass_nonneg
  let P : Probes Q := ⟨fun _ => F, (· + 2), 0, F.width, 1, 0, w0, one_pos, le_rfl, fun _ => le_rfl, fun _ => le_mul_of_one_le_right w0.le (by norm_cast; omega),
    fun _ => le_rfl, (tendsto_const_div_atTop_nhds_zero_nat _).comp (tendsto_add_atTop_nat 2)⟩
  have J (n t) : P.J n t = F.K (strip t 1 (P.m n)) := by simp [Probes.J, Probes.φ, P]
  have half (n) : P.m n ≤ F.width / 2 := by simp only [Probes.m, P]; gcongr; simp
  have o (t) : On F.sitesᶜ (C t) := On.compl (c t).2 (off.mono_left Set.subset_union_right).symm
  have oA := off.mono_left Set.subset_union_left
  have δ (n : ℕ) : 0 < d * (1 / (n + 1)) := by positivity
  have last (n : ℕ) : (n + 2 : ℕ) * (d * (1 / (n + 1))) - d * (1 / (n + 1)) = d := by push_cast; field_simp; ring
  let U (n : ℕ) := stair φ C (d * (1 / (n + 1))) F (n + 2)
  have b (n) : Bdl (U n) := stair_mem F (δ n).le (fun _ p => F.bundle_K (g.tame.smul p)) (fun s => (c s).1.1) _
  have s (n) : SlopesGe 0 ⊥ (U n) (-(B * (d * M) * ddeg W.infty)) := slopesGe_stair F (δ n).le g.tame (fun s => ⟨(c s).1, o s⟩)
    (fun s p l => by simpa using (margin ((g.smul p).mono (mul_le_mul_of_nonneg_right l M0))).slopes F wide.1 le_rfl) _ (last n).le
  choose a oa l i h gen using fun n : ℕ => exists_generators (ε := 1 / (n + 1)) (J := fun t => (P.J n t).pow (Fin (P.k n))) W.infty_nonneg (Bdl.pow (b n))
    (by positivity) (slopesGe_pow (s n) (b n)) (by have := P.continuous_J n; fun_prop) (by positivity) cA
    (Class.pow _ (stair_mem F (δ n).le (fun _ _ => On.compl (by simp) oA) (fun s => On.compl (c s).2 dis) _))
    (fun t => Class.pow _ (On.compl (P.on_J n t) oA)) Unit (fun t => by rw [← P.excess_pow_T_pow_J_eq_card (ν := Fin (P.k n)) (n := n) (by simp) t]; gcongr; simp [P]) (by
      have : F.K (d • φ) ≤ U n := le_sup_of_le_right (by rw [show (n + 1 : ℕ) * (d * (1 / (n + 1))) = d by push_cast; field_simp, top, inf_top_eq])
      have e := F.rk_K (g.profile.smul p.le) (by simp; linarith)
      grw [rk_pow, ← this, ← show 1 / 2 ≤ rk (F.K (d • φ)) by simp at e; nlinarith]; simp [P]; linarith [n.cast_nonneg (α := ℝ)])
  refine ⟨P, _, a, by positivity, fun _ => off, fun _ => F.T_width, oa, i, ⟨fun n => (i n).bdl, ⟨_, h⟩, by simp [P]⟩, fun n x u θ x0 aw lu θ0 big => ?_,
    fun {u s t} lu s0 st => ?_⟩
  · have k0 := P.k_pos n; have h0 := P.m_pos n
    have r : Monotone fun s => rk (C s) := fun _ _ l => rk_mono (m l)
    have e := le_excTo_stair F (δ n).le (φ := φ) (θ := θ) (v := x.2) m o (z _ (neg_neg_of_pos (δ n))) (P.on_J n (u + x.1.frob)) k0.le (div_pos x0 q).le
      (fun s p l => by
        have := le_excTo_strip F (u := u) (s := s / Φ.unit) (g.smul p) x0 h0.le (by simp; nlinarith [half n]) (by linarith [le_abs_self ρ])
          (fun σ a b => by rw [eq_div_iff q.ne']; have := level lu a b s; rw [depth] at this; linarith) θ0
        rw [← J, ← P.k_mul n] at this; exact le_of_mul_le_mul_right (by linear_combination this) h0) _ (last n) le_rfl
    have y := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (sub_le_self d (δ n).le) r.intervalIntegrable intervalIntegrable_const fun _ h => r h.2
    rw [← intervalIntegral.integral_interval_sub_left (a := 0) r.intervalIntegrable r.intervalIntegrable, intervalIntegral.integral_const] at y
    have := gen n (u + x.1.frob) x.2 θ aw θ0
    simp only [Far.excTo_pow, top, rk_top, Nat.card_unique, Nat.card_fin, Nat.cast_one, smul_eq_mul] at this e y
    nlinarith [mul_le_mul_of_nonneg_left y (div_pos x0 q).le]
  · filter_upwards [(P.thin.const_mul (Φ.unit * exp (u.1 + 1))).eventually (ge_mem_nhds (a := t - s) (by simpa))] with n (thin : _ * P.m n ≤ _)
    have t0 := (s0.trans st).le; have h0 := P.m_pos n
    have e := Φ.lat_le_testSubspace_sup_ball F (ξ := 0) (u := u) (ℓ := 1) (g.profile.smul t0) h0.le s0 fun σ ⟨⟨a, b⟩, _⟩ => by
      simp only [zero_add, sideOf_one] at a b; rw [level lu a b]; grw [b, thin]; simp
    simp only [probe, shift_strip, zero_add, ← J] at e
    grw [l n, show U n ≤ _ from stair_le_sup F (δ n).le m g.profile t0 _, baseSubspace_pow, lat_pow, lat_embed_sup, e, Lax.map_pow, ← pow_sup]
    exact pow_mono (by order)

variable {Φ} [Q.Interpolation]

theorem Spanning.exists_generator (P : Φ.Spanning C d ρ A T) : ∃ S, S.Countable ∧ Disjoint A S ∧ Nonempty (Φ.Generator C ρ S) := by
  obtain ⟨b, y, hb⟩ := P.exists_basis (ι := Unit) (κ := fun n => Fin (P.k n)) W.infty W.infty_nonneg (by simp) (cA.union cT) P.disjoint
  choose β graph int act using Φ.exists_operator y P.isMatrix
  have q := Φ.unit_pos; have small := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have up {u : Posn} (l : |u.1| ≤ ρ) (s t) (s0 : 0 < s) (st : s < t) : (β u).act (ball 0) ≤ sub (Φ.diag (Φ.old (C t))) ⊔ ball s := by
    grw [← lat_le_sub, ValuedPow.diag_apply, ← Φ.pow.limMod_lat scale_one, ← limMod_sup_ball (fun _ => lat_le_ball _) s0.le]
    refine le_sup_left.trans ((act u s s0).trans_le (Φ.limMod_le_of_len (C := s) (fun _ => le_sup_right) ((P.le l s0 st).mono fun n h => ?_)))
    have r := Φ.corank_eq_mass_div_width (P.F n) (P.profile n) (by simpa using (P.m_le n).trans (P.w_le n)) u
    have e := len_preact_pow_le (θ := s) (c := Φ.baseSubspaceEmb.onMap (b n)) (Φ.on_far (P.isFn n) (P.on_J n) u)
      (Φ.on_baseSubspace (On.compl (c t).2 ((P.disjoint n).mono_left Set.subset_union_right).symm))
      (by unfold Probes.J; simp only [P.top, inf_top_eq, r]; simp [← mul_div_assoc, P.k_mul]) ((Φ.act_baseSubspaceEmb_ball _).trans_le (lat_le_ball _))
      (by rw [← Hom.map_graph]; exact (On.indep_compl (Φ.on_baseSubspace (On.inr (c t).2)) (Φ.on_baseSubspace (hb n).1)).symm)
    refine (len_mono_left (inf_le_inf_left _ (preact_mono _ (sup_le h (sup_le le_sup_right (le_sup_of_le_left (by simp [pow_sup])))))) _
      inf_le_left.within_sup).trans (e.trans ?_)
    have := Φ.len_modulus_add_le y le_rfl (y.range_le n) u s0
    rw [P.top, pow_top, auxiliaryOperator_top, lat_top] at this; rw [act_baseSubspaceEmb_ball]; linarith [Φ.le_len_basis y n u s0]
  have key {u : Posn} (l : |u.1| ≤ ρ) := staircase_of_len (C := fun t => Φ.diag (Φ.old (C t))) (fun _ _ l => Φ.diag.mono (Φ.auxiliaryOperator_mono (m l)))
    (fun t l => by simp [z t l]) p (int u) (up l) fun θ θ0 => by
      have t := Φ.pow.tendsto_len_limMod scale_one (fun _ => ball 0)
        (fun n => (Φ.baseSubspaceEmb.onMap (b n)).submodulePreimage (lat (Φ.old (P.a n).range) ⊔ Φ.modulus P.toProbes n u θ)) θ0
      rw [limMod_ball le_rfl, ← act u θ θ0, sup_right_idem] at t
      have := le_of_tendsto_of_tendsto' t (((small.const_mul (θ + d)).const_add (d - ∫ t in 0..d, rk (C t))).mono_left Nat.hyperfilter_le_atTop) fun n => by
        have a := Φ.len_modulus_add_le y (y.range_le n) (P.isMatrix.range_le n) u θ0
        have e : (1 - 1 / (n + 1)) * θ - (d - (∫ t in 0..d, rk (C t)) + d * (1 / (n + 1))) ≤ _ := ge_of_tendsto (Φ.tendsto_len_modulus P.toProbes (P.a n).range n u θ0) <| by
          filter_upwards [Φ.eventually_unit, Φ.eventually_away P.nonneg, Φ.tendsto_log.eventually_ge_atTop (2 * |ρ| + 5)] with i o a k
          grw [le_div_iff₀ (by positivity), ← P.long n (Φ.p i, Φ.v i) u _ o a l (by positivity) (by simpa using k)]; exact le_of_eq (by ring)
        rw [div_one, mul_one, inf_idem, sup_eq_left.2 (Φ.ball_le_preact ..), len_preact_baseSubspaceEmb]
        rw [Nat.card_unique, Nat.cast_one] at a; linarith
      simpa using this
  obtain ⟨S₁, l₁, c₁, o₁⟩ := On.exists_countable_family P.off
  obtain ⟨S₂, l₂, c₂, o₂⟩ := On.exists_countable_family fun n => On.mono (hb n).1 (Set.compl_subset_compl.2 Set.subset_union_left)
  have o (n t) : On (S₁ ∪ S₂ ∪ ⋃ n, (P.F n).sites) ((P.J n t).pow (Fin (P.k n))) :=
    On.inr (Class.pow _ (On.mono (P.on_J n t) (Set.subset_iUnion (fun n => (P.F n).sites) n)))
  have tr (n t) : Θ.tr t ((P.J n 0).pow (Fin (P.k n))) = (P.J n t).pow _ := by rw [PHom.map_pow _ (P.J_mem n 0), P.tr_J]
  refine ⟨S₁ ∪ S₂ ∪ ⋃ n, (P.F n).sites, (c₁.union c₂).union (Set.countable_iUnion fun n => (P.F n).countable),
    (Set.subset_compl_iff_disjoint_left.1 (Set.union_subset l₁ l₂)).union_right (Set.disjoint_iUnion_right.2 fun n => (P.disjoint n).mono_left Set.subset_union_left),
    ⟨β, fun t l => (key l).1 t, fun u => ?_, fun u => graph u ▸ Φ.bounded_fraction y P.isMatrix u,
      fun t _ p => by simpa only [graph] using (Φ.exact_fraction y P.isMatrix t).sup (.ball p), P.k, P.a, b, fun n => (P.J n 0).pow _,
      by simpa only [tr] using graph, fun n => ⟨On.inl (On.inl (o₁ n)), On.inl (On.inr (o₂ n)), o n 0⟩, fun n => Class.pow _ (P.J_mem n 0), fun n => ?_,
      fun n => (hb n).2.1, fun n => ⟨(P.a n).injective_iff.2 ((relPreimage_bot _).trans (P.envelope n).kernel), (hb n).2.2⟩,
      ⟨P.x, P.nonneg, fun n => ⟨(P.envelope n).bdl, by simpa using (P.envelope n).pole, (P.envelope n).ht_eq⟩⟩, fun e => ?_, _, rfl, fun e => ?_⟩⟩
  · exact graph u ▸ Φ.pow.on_lim (.of_forall fun n => Φ.on_far (P := ⊤) (by have := P.isFn n; unfold Lin.Map.preimage; is_fn)
      (fun _ => Class.HasMap.preimage (Class.HasMap.copair (On.inl (On.inl (o₁ n))) (Class.HasMap.neg (On.inl (On.inr (o₂ n))))) (o n _)) u)
  · have := P.mul_excess_T_J_eq_one n 0; simp [P.top, exc] at this ⊢; linarith
  · filter_upwards [small.eventually (ge_mem_nhds e)] with n l t v θ p
    grw [tr, ← y.general n t v θ p, l]; simp
  · filter_upwards [small.eventually (ge_mem_nhds e), (mul_zero d ▸ small.const_mul d).eventually (ge_mem_nhds e)] with n l l' x u θ o a k p big
    have := (key k).2
    rw [sup_eq_left.2 (by simpa [top] using ((key k).1 d).1)] at this
    simp only [Emb.rk_eq, rk_baseSubspace] at this
    grw [tr, ← P.long n x u θ o (a _ P.nonneg) k p big, l', l, this]

end RankTwoForms.Integers.HugePrime
