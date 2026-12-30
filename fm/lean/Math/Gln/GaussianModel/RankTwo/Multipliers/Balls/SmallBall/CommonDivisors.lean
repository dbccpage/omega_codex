import Gln.GaussianModel.RankTwo.Multipliers.Balls.SmallBall.Radius
import Gln.GaussianModel.RankTwo.Multipliers.Nagata.TermClasses

namespace RankTwoForms.Origin
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Surf SubsystemClass
open Balls (moves_subsystemClassMk exists_share exists_bound)
open Nagata (fam old HasTerms)

variable {K L : Ground} {O : Origin K} {B : Ball} {u : ℕ → ℕ} {H Z : ℕ → Sys (Fun L.k)} {X : ℕ → SubsystemClass (Fun L.k)} {b v : ℝ}

theorem _root_.RankTwoForms.Balls.sq_le_of_terms (t : Tendsto u (hyperfilter ℕ) atTop) (h : ∀ᶠ n in hyperfilter ℕ, L.S.Fixed (Z n) ∧ ‖old u Z n‖ ≤ b) : (fam L u).Rational Z ∧
    ∀ v, (∀ᶠ n in hyperfilter ℕ, dot (old u Z n) (old u Z n) ≤ v) → (fam L u).dot ((fam L u).cls Z) ((fam L u).cls Z) ≤ v := by
  have p := Nagata.unit_eq t L
  obtain ⟨r, -, q⟩ := Varieties.Over.rational_of_terms (𝓕 := fam L u) (a := fun _ => b) (h.mono fun _ h => h.1.isOver) (h.mono fun _ h => h.1) fun i c l =>
    (h.and p).mono fun n ⟨⟨f, h⟩, e⟩ => by
      rw [← inv_mul_le_iff₀' ((fam L u).unit_pos n), e]
      exact (congrArg _ (f.cls_fst i)).ge.trans ((le_abs_self _).trans ((norm_le_pi_norm (old u Z n).1 i).trans ((norm_fst_le _).trans (h.trans l.le))))
  refine ⟨r, fun v h => ?_⟩
  have := q (v / 2) ((h.and p).mono fun n ⟨h, e⟩ => by
    have := e ▸ (fam L u).unit_pos n
    rw [Varieties.vol_eq_dot, Varieties.dot_apply, e]
    refine (congrArg (· / 2) (dot_cls (S := L.S) (Z n) (Z n))).ge.trans ?_
    simp only [Nagata.old, dot_smul_left, dot_smul_right] at h
    field_simp at h; linarith)
  linarith [Varieties.vol_eq_dot ((fam L u).cls Z)]

theorem _root_.RankTwoForms.Balls.dot_le_of_terms {ξ} (t : Tendsto u (hyperfilter ℕ) atTop) (c : (fam L u).Converges H) (l : Tendsto (old u H) (hyperfilter ℕ) (𝓝 ξ))
    (h : ∀ᶠ n in hyperfilter ℕ, L.S.Fixed (Z n) ∧ ‖old u Z n‖ ≤ b) (d : ∀ᶠ n in hyperfilter ℕ, dot ξ (old u Z n) ≤ v) :
    (fam L u).dot ((fam L u).cls H) ((fam L u).cls Z) ≤ v := by
  by_contra! g
  obtain ⟨m, g⟩ := exists_lt_nsmul (mul_pos two_pos (sub_pos.2 g)) (4 * (b * b) + 1)
  have e : ∀ᶠ n in hyperfilter ℕ, L.S.Fixed ((H ^ m * Z) n) ∧ old u (H ^ m * Z) n = (m : ℝ) • old u H n + old u Z n := by
    filter_upwards [h, c.term] with n h (f : L.S.Fixed _)
    exact ⟨(f.pow m).mul h.1, by simp only [Nagata.old, Pi.mul_apply, Pi.pow_apply, cls_mul (f.pow m) h.1, cls_pow f]; module⟩
  have := (Balls.sq_le_of_terms (Z := H ^ m * Z) (b := ‖(m : ℝ) • ξ‖ + 1 + b) t (by
    filter_upwards [e, h, (l.const_smul (m : ℝ)).norm.eventually_le_const (lt_add_one _)] with n e h l
    exact ⟨e.1, e.2 ▸ norm_add_le_of_le l h.2⟩)).2 (m ^ 2 * dot ξ ξ + 1 + 2 * m * v + 4 * (b * b)) (by
    filter_upwards [e, h, d, (((l.dot l).const_mul ((m : ℝ) ^ 2)).add (((tendsto_iff_norm_sub_tendsto_zero.1 l).mul_const b).const_mul (8 * m : ℝ))).eventually_le_const
      (lt_add_one _)] with n e h d l
    have k (α) : dot α (old u Z n) ≤ 4 * (‖α‖ * b) := by grw [le_abs_self (dot _ _), abs_dot_le, h.2]
    have k₁ := mul_le_mul_of_nonneg_left (add_le_add d (k (old u H n - ξ))) m.cast_nonneg
    simp only [e.2, dot_add_left, dot_add_right, dot_smul_left, dot_smul_right, dot_sub_left, dot_comm (old u Z n) (old u H n)] at k₁ ⊢
    linarith [k (old u Z n), mul_le_mul_of_nonneg_right h.2 ((norm_nonneg _).trans h.2)])
  rw [Varieties.cls_mul (c.rational.pow m) (Balls.sq_le_of_terms t h).1, Varieties.cls_pow c.rational, ← ((HasTerms.cls c).limit l).dot_eq t ((HasTerms.cls c).limit l)] at this
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, nsmul_eq_mul, Varieties.dot_comm ((fam L u).cls Z) ((fam L u).cls H)] at this g
  linarith [(Varieties.Nef.cls (𝓕 := fam L u) Z).dot_nonneg (.cls Z)]

theorem Proper.converges_hamming (h : O.Proper B) (z : Centre K L) (t : Tendsto u (hyperfilter ℕ) atTop) : (fam L u).Converges fun n => (O.ham z B (u n)).sub := by
  have f : ∀ᶠ n in hyperfilter ℕ, L.S.Fixed (O.ham z B (u n)).sub := (((h.tendsto_share z).comp t).eventually_const_lt one_pos).mono fun n => (O.fixed_hamming ..).fixed
  have l := (h.tendsto_cls z).comp t
  have r := (Balls.sq_le_of_terms t (f.and (l.norm.eventually_le_const (lt_add_one _)))).1
  obtain ⟨c, p, e⟩ := exists_nonneg_add_of_le (show dot (1, 0) (O.rest z B) ≤ (fam L u).dot (fam L u).rulings ((fam L u).cls fun n => (O.ham z B (u n)).sub) from
    (isClosed_le (continuous_const.dot continuous_id) continuous_const).closure_subset <| Metric.mem_closure_iff.2 fun _ e => by
      obtain ⟨W, j, w, p, d, c⟩ := h.exists_covers z (half_pos e)
      have q : Tendsto (fun n => ((u n / j : ℕ) / u n : ℝ)) (hyperfilter ℕ) (𝓝 (j : ℝ)⁻¹) := by
        simpa only [Function.comp_def, inv_mul_eq_div, Nat.floor_div_eq_div] using
          (tendsto_nat_floor_mul_div_atTop (a := (j : ℝ)⁻¹) (by positivity)).comp (tendsto_natCast_atTop_atTop.comp t)
      exact ⟨_, (HasTerms.rulings.dot_eq t (.pow t w q)).ge.trans
        ((fam L u).nef_rulings.dot_mono (Varieties.Covers.cls_le (𝓕 := fam L u) (c u t) r (w.converges_pow t q).1.rational)), (dist_eq_norm' ..).trans_lt (d.trans_lt (half_lt_self e))⟩)
  rw [Varieties.dot_rulings_cls r, ← Fin.sum_univ_two] at e
  refine r.converges_of_le (e ▸ (tendsto_const_nhds.dot l).add_const c) ((f.and (Nagata.unit_eq t L)).mono fun n ⟨f, e⟩ => ⟨f, ?_⟩)
  rw [e]
  exact le_add_of_le_of_nonneg (le_of_eq (by simp [f.cls_fst]; ring)) p

theorem Small.le_dot_div (h : O.Small B) (z : Centre K L) (t : Tendsto u (hyperfilter ℕ) atTop) (x : L.OverSub X)
    (r : (L.S.V.family.scale u).Rational fun n => (X n).whole) (s : Tendsto (fun n => (X n).share) (hyperfilter ℕ) (𝓝 1)) : letI 𝓕 := L.S.V.family.scale u
    (1 - O.error z B u X) * (2 * O.weight B) ≤ 𝓕.dot (𝓕.cls fun n => (O.ham z B (u n)).sub) (𝓕.cls (fun n => (X n).whole) - 𝓕.cls fun n => (X n).sub) := by
  choose C N A e using fun n => (X n).exists_rep
  obtain rfl := funext e
  simp only [whole_subsystemClassMk, sub_subsystemClassMk] at r ⊢
  obtain ⟨A', l, d, c⟩ := r.exists_converges
  obtain ⟨b, f⟩ := exists_bound t c
  obtain ⟨q, -, i⟩ := Varieties.Limit.tendsto_share r.over (.of_forall l) d
  have m := moves_subsystemClassMk x (f.mono fun n f => ⟨rfl, (fixed_sys.1 f.1).2.1⟩) d
  obtain ⟨σ, s'⟩ := exists_share m.2
  obtain rfl := tendsto_nhds_unique s (m.tendsto_share s')
  have y : ∀ᶠ n in hyperfilter ℕ, L.S.FixedSub (subsystemClassMk (C n) (N n) (A' n)) := m.2.mp (f.mono fun n f y => ⟨y, by simpa using f.1⟩)
  have g : ∀ᶠ n in hyperfilter ℕ, L.S.Fixed (sys (C n) (A' n)) ∧ ‖old u (fun n => sys (C n) (A' n)) n‖ ≤ 4 * b := by
    filter_upwards [y, f, s'.eventually_const_lt one_half_lt_one, (h.proper.tends_one z t).pos] with n y f s p
    refine ⟨by simpa using y.fixed (one_half_pos.trans s), ?_⟩
    have k (i) : (L.S.cls (sys (C n) (A' n))).1 i ≤ 2 * b * u n := by
      have := (div_nonneg y).fst i
      simp only [div, whole_subsystemClassMk, sub_subsystemClassMk, Prod.fst_sub, Prod.smul_fst, Prod.fst_zero, Pi.zero_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
      linarith [(le_abs_self _).trans ((norm_le_pi_norm _ i).trans ((norm_fst_le _).trans f.2)), mul_le_mul_of_nonneg_right s.le ((nef_cls (S := L.S) (sys (C n) (A' n))).fst_nonneg i)]
    rw [Nagata.old, norm_smul, norm_inv, Real.norm_natCast, inv_mul_le_iff₀' p]
    exact (nef_cls _).norm_le.trans (by linarith [k 0, k 1])
  have r' := (Balls.sq_le_of_terms t g).1
  have j : (fam L u).Incl (fun n => sys (C n) (A n)) fun n => sys (C n) (A' n) := by
    refine Varieties.incl_sys (.of_forall fun _ => le_rfl) r'.over (squeeze_zero' (.of_forall fun _ => div_nonneg dist_nonneg (exc_nonneg ..)) ?_
      (zero_div (1 * 1 : ℝ) ▸ d.div (q.mul s') (by simp))) (tendsto_const_nhds.congr' (g.mono fun n g => (div_self (fixed_sys.1 g.1).2.2.1.ne').symm))
    filter_upwards [x, m.2] with n x y
    obtain ⟨-, l, -, -, p⟩ := over_subsystemClassMk.1 x
    have := (over_subsystemClassMk.1 y).2.2.2.2
    refine (div_le_div_of_nonneg_right (b := dist (A' n) (N n ⊓ A n)) ?_ (exc_nonneg ..)).trans_eq (by simp only [Pi.div_apply, share_subsys]; field_simp)
    simpa [dist_comm, ← inf_assoc, l] using dist_inf_inf (C n) (N n ⊓ A n) (C n) (A' n)
  have nef := Varieties.Nef.cls (𝓕 := fam L u) fun n => (O.ham z B (u n)).sub
  have a₁ := nef.dot_mono (i.cls_le c.rational.over r)
  have a₂ := nef.dot_mono (j.cls_le ((x.and (s.eventually_const_lt one_pos)).mono fun n ⟨x, s⟩ => by
    obtain ⟨c, -, -, a, p⟩ := over_subsystemClassMk.1 x
    exact Sys.over_sys.2 ⟨c, a, by simpa [p] using s⟩) r')
  have k := h.proper.converges_hamming z t
  have l := (h.proper.tendsto_cls z).comp t
  have T := ((((HasTerms.cls k).limit l).dot t (.cls c)).add (h.tendsto_dot z t y)).div s' one_ne_zero |>.sub (h.tendsto_dot_div z t)
  have a₃ := le_of_forall_gt_imp_ge_of_dense fun v p => Balls.dot_le_of_terms t k l g ((T.eventually_le_const p).mp (by
    filter_upwards [y, s'.eventually_const_lt one_pos] with n y p
    refine le_trans (le_sub_iff_add_le.2 ((le_div_iff₀ p).2 ?_))
    have := (((Surf.cls_quot_le (O.isIdeal z B (u n)) y rfl).right ((nef_cls _).smul (sub_nonneg.2 y.1.share_le_one))).smul
      (by positivity : 0 ≤ (u n : ℝ)⁻¹)).dot (h.proper.nef_rest z)
    rw [div.eq_1 _ (subsystemClassMk ..)] at this
    simp only [Nagata.old, whole_subsystemClassMk, sub_subsystemClassMk, dot_smul_right, dot_add_right, dot_sub_right] at this ⊢
    linarith))
  rw [m.error_eq, map_sub]
  linarith

end RankTwoForms.Origin
