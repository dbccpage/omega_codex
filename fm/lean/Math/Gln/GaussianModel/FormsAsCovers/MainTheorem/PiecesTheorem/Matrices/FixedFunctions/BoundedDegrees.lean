import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.FixedFunctions.ActionOnSheaves
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.FixedFunctions.ClosedField

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Model Model.Over RamanujanBound
open Free (act act_act act_lim)

variable {K F P : Type} [OpField K] [OpField F] [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {D U : P → ℝ} {ρ : ℝ}

variable (K) in
theorem exists_unit_off [Consts K F] [Serves K F] {Z : Set Site} {J : Site ↪ Site} (d : .range J ⊆ Z) {y : F} (o : Lies Z y) : ∃ c : K, Lies Z c ∧ ‖c‖ ≤ 1 - ‖y‖ ∧ IsUnit (y + emb K F c) := by
  obtain ⟨⟨c, small, u⟩, T, le, count, on⟩ := And.intro (exists_isUnit_add (K := K) y) o.exists_countable
  obtain ⟨g, fix, off⟩ := Free.exists_into count (Nominal.lies c) J
  exact ⟨_, off.mono (Set.union_subset (Set.inter_subset_left.trans le) d), by rwa [Laurent.rank_smul], by
    simpa only [MulSemiringAction.toRingHom_apply, smul_add, on.fixed fix, smul_emb] using u.map (MulSemiringAction.toRingHom 𝔖 _ g)⟩

theorem le_rank_mul (x y : K) : ‖x‖ + ‖y‖ ≤ 1 + ‖x * y‖ := by
  simpa [Mx.rk_unit, Matrix.mul_apply] using Mx.rk_sylvester (.of fun _ _ : Unit => x) (.of fun _ _ : Unit => y)

theorem isContinuous (L : Flat fun _ => M) (big : X.IsBig H) (thick : AreUniformlyThick tripleUltrafilter.1 fun _ => M) (plain : IsPlain M) (a) : IsContinuous L a := fun b c ε p => by
  obtain ⟨δ, z, h⟩ := thick a ε p
  replace h := h.exists.choose_spec
  have u (t : ℝ) (p : 0 < t) : IsConvex (t • H.1) := (convex P).Convex.smul_mem p.le H.2
  have vol : 0 < X.vol ((δ / 2) • H.1) := by rw [X.vol_smul H.2 (half_pos z).le]; exact mul_pos (by positivity) big.pos
  obtain ⟨η, pos, kill⟩ := Y.exists_annihilator (c.add (u _ (half_pos z))) (u _ (half_pos z)) vol (half_pos z)
  refine ⟨_, half_pos pos, fun y m small => ?_⟩
  obtain ⟨y, rfl, t⟩ := (mem_wideSec c).1 m
  obtain ⟨σ, k, null⟩ := exists_slow' (fun _ σ => σ ∈ Y.all.sec (δ • H.1) ∧ 1 - δ ≤ ‖Y.fn σ‖) (fun q σ => ‖y q * Y.fn σ‖)
    (fun _ => let ⟨σ, m, i, _⟩ := Free.exists_scalar Y (u δ z); ⟨σ, m, by linarith [isUnit_iff_rank.1 (i.map Y.fn)]⟩) fun ε p => by
      filter_upwards [t.eventually (Y.eventually_fraction c (u _ (half_pos z)) vol (lt_min p (lt_min (half_pos z) (div_pos pos four_pos)))),
        (tendsto_mk₃ y).eventually_le_const (u := 3 * η / 4) (by linarith)] with q ⟨τ, m, β, n, large, near⟩ l
      rw [sub_le_comm] at large; simp only [le_min_iff] at large near
      obtain ⟨s, k, rank, e⟩ := kill β n (by linarith [norm_le_insert (y q * Y.fn τ) (Y.fn β), rank_mul_le_left (y q) (Y.fn τ)])
      refine ⟨τ * s, ⟨by simpa only [← add_smul, add_halves] using Y.all.mul m k, by rw [map_mul]; linarith [le_rank_mul (Y.fn τ) (Y.fn s)]⟩, ?_⟩
      grw [← near.1, ← rank_mul_le_left (_ - _) (Y.fn s), sub_mul, ← map_mul, e, map_zero, sub_zero, map_mul, mul_assoc]
  obtain ⟨o, eq⟩ : ∃ o, a - δ • (convex P).polar H = o := ⟨_, rfl⟩
  have same : (a - o).1 = δ • H.1 := by rw [← eq, sub_sub_cancel]; rfl
  have wide := Free.seq_mem (s := σ) (fun q => same.symm ▸ (k q).1 : ∀ q, σ q ∈ Y.all.sec ↑(a - o)) (same ▸ u δ z)
  have := plain.space
  have l := Free.le_Rk_of_lim L (ρ := dim M a - ε) (W := (act L a b (mk₃ y)).ker) (fun q => Submodule.fg_range (mul M o a (σ q)).hom) (fun v h => by
    choose x e using h
    rw [← funext e, LinearMap.mem_ker, ← act_lim L (same ▸ (k · |>.1)) wide, act_act L wide m, seq_apply, ← RingHom.map_mul, Pi.mul_def, null_iff.2 null]
    simpa using act_sum L (α := Empty) (b := b) (s := 0) nofun (L.lim o x)) fun x l => .of_forall fun q => by
      have e := congrArg ENNReal.toReal (Rk.add_of_le (le_top (a := (mul M o a (σ q)).hom.range)) bot_le)
      rw [ENNReal.toReal_add (Rk_ne_top Module.Finite.fg_top _) (Rk_ne_top (Submodule.fg_range _) _)] at e
      linarith [e.trans (show _ = dim M a from rfl), le_of_add_le_of_nonneg_right (eq ▸ h δ ⟨z, le_rfl⟩ _ (k q).1 (k q).2 : loss M o a _ ≤ ε) ENNReal.toReal_nonneg]
  have e := Rk.map_add_ker (act L a b (mk₃ y)) ⊤
  rw [Submodule.map_top, top_inf_eq, ← ENNReal.ofReal_toReal (Rk_ne_top (X := ⊤) Module.Finite.fg_top _), show (Rk ⊤ ⊥).toReal = _ from tendsto_nhds_unique (L.tendsto_dim a) tendsto_const_nhds] at e
  refine ENNReal.le_of_add_le_add_right (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_add_self.trans e.le)) (e.trans_le ?_)
  grw [← ENNReal.ofReal_le_of_le_toReal l, ← ENNReal.ofReal_add_le, add_sub_cancel]

variable (Y) in
theorem exists_multiple (c : IsConvex D) (u : IsConvex U) (eff : 0 ≤ U) (big : 0 < X.vol U) (p : 0 < ρ) :
    ∃ m > (0 : ℝ), ∀ η > 0, ∀ᶠ y in Y.nearby D, ∃ τ ∈ Y.all.sec (m • U), ∃ b ∈ Y.all.sec (m • U), 1 - ρ ≤ ‖Y.fn τ‖ ∧ ‖y * Y.fn τ - Y.fn b‖ ≤ η := by
  obtain ⟨E, e, le, z⟩ : ∃ E, IsConvex E ∧ D + U ≤ E ∧ 0 ≤ E := ⟨_, Divisors.sup_mem (c.add u) (Divisors.unit_mem (zero_mem _)), le_sup_left, le_sup_right⟩
  obtain ⟨t, pos, l⟩ := (eventually_mem_nhdsWithin.and ((X.tendsto_vol e u).eventually_le_const (lt_add_of_pos_left _ (mul_pos big (half_pos p))))).exists
  have q := inv_pos.2 (show 0 < t from pos)
  have r : IsConvex (t⁻¹ • U) := (convex P).Convex.smul_mem q.le u
  refine ⟨_, add_pos one_pos q, fun η k => (Y.eventually_fraction c u big (lt_min k (half_pos p))).mono fun y ⟨τ, m, b, n, large, near⟩ => ?_⟩
  obtain ⟨σ, s, β, i, rank, eq⟩ := Free.exists_fraction (s := b) (g := 1) r r (by rw [X.vol_smul u q.le]; positivity) (half_pos p).le <| by
    rw [map_one, Module.End.one_eq_id, Submodule.map_id]
    refine (Free.defect_le (Y.sec_le le n) ..).trans (Free.gap_le r (e.add r) ?_)
    rw [sup_of_le_left (le_add_of_nonneg_left z), show E + t⁻¹ • U = t⁻¹ • (t • E + U) by rw [smul_add, inv_smul_smul₀ (ne_of_gt pos)], X.vol_smul u q.le,
      X.vol_smul (U := t • E + U) (IsConvex.add ((convex P).Convex.smul_mem (le_of_lt pos) e) u) q.le]
    linear_combination t⁻¹ ^ d * l
  rw [add_smul, one_smul]
  refine ⟨_, Y.all.mul m s, β, Y.sec_le (le_add_of_nonneg_left eff) i, by rw [map_mul]; linarith [le_rank_mul (Y.fn τ) (Y.fn σ), min_le_right η (ρ / 2)], ?_⟩
  grw [← one_mul β, ← eq, map_mul, map_mul, ← mul_assoc, ← sub_mul, rank_mul_le_left, near, min_le_left]

namespace NearSectionPair
variable [Consts Y.C F] [Serves Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {L : Flat fun _ => M}

theorem Trivial.eventually_isNear (R : T.Trivial L) (h : T.IsEven L) (big : 0 < X.vol (T.deg 1)) (c : IsConvex D) (p : 0 < ρ) : ∃ n, ∀ η > 0, ∀ᶠ y in Y.nearby D,
    ∀ x ∈ S.fixedElements T.reserved, T.ι x = y → ∀ J : Site ↪ Site, Disjoint (.range J) T.reserved → S.IsNear n ρ η (still J x) := by
  obtain ⟨m, z, frac⟩ := exists_multiple Y c (T.isConvex zero_le_one) (T.nonneg zero_le_one) big (half_pos p)
  rw [← Submodule.coe_smul, ← map_smul, show m • (1 : ℝ × ℝ) = (m, m) by ext <;> simp] at frac
  obtain ⟨n, lt, few⟩ := ((eventually_gt_atTop m).and (((tendsto_const_nhds (x := 2 * m)).div_atTop tendsto_id).eventually_le_const (half_pos p))).exists
  refine ⟨n, fun η q => (frac (η / 10) (by positivity)).mono ?_⟩
  rintro _ ⟨τ, a, b, mem, large, near⟩ x fixed rfl J d
  have jets {s} (k : s ∈ Y.all.sec (T.deg (m, m))) : ∃ z, (R.standard h).Jets m (still J (Y.fn s)) z := by
    rw [still_apply, ← map_move J Y.fn fn_smul]
    have mem (_ : ℕ × ℕ × ℕ) : QuaternionForms.move J s ∈ Y.all.sec (T.deg (m, m)) := let ⟨g, e⟩ := exists_move_eq J s; e ▸ Y.hasSwaps.copy g k
    exact (R.jets_seq ⟨z.le, z.le⟩ mem (lies_pi.2 fun _ => lies_off d s)).imp fun _ j =>
      j.standard h (Free.seq_mem mem (T.isConvex j.1)) (lies_mk₃ fun _ => (lies_off d s).of fun g e => (fn_smul g _).symm.trans (congrArg _ e))
  obtain ⟨⟨u, ju⟩, ⟨v, jv⟩, y, exact, close⟩ := And.intro (jets a) (And.intro (jets mem) (Exchange.mem_fixedElements.1 fixed J d (η / 20) (by positivity)))
  have sub : T.reservedᶜ ⊆ S.Bᶜ := Set.compl_subset_compl.2 fun _ m => .inl (.inr m)
  have ratio : ‖still J x * u - v‖ ≤ η / 5 := by
    have step {A : Type} [OpField A] (x y u v : A) : ‖x * u - v‖ ≤ ‖x - y‖ + ‖y * u - v‖ := by grw [norm_sub_le_norm_sub_add_norm_sub _ (y * u), ← sub_mul, rank_mul_le_left]
    grw [step _ y, ju.norm_le jv z.le (Exchange.isMirrored (d.subset_compl_right.trans sub) (exact.1.mono sub) exact.2) exact.1, step _ (up T.ι (still J x)), ← map_sub, OpHom.rank_map,
      norm_sub_rev y, show up T.ι (still J x) = still J (T.ι x) by rw [still_apply, up_mk, map_move J T.ι T.ι.map_smul']; rfl, ← map_mul, ← map_sub, norm_still]
    linarith
  obtain ⟨c, off, small, unit⟩ := exists_unit_off (Up Y.C) d.subset_compl_right ju.lies
  have const := R.jets_const off
  have jc : (R.standard h).Jets m _ _ := .raise ⟨T.emb_mem c, (emb _ Y.flat.Fn).lies_iff.2 off, const.poly, fun {n} l => const.2 (by simpa [Prod.le_def]) (by simp)⟩ le_rfl z.le
  have sum := Standard.Jets.le_norm (W := R.standard h) ⟨add_mem ju.mem jc.mem, (lying _ _).add_mem ju.lies jc.lies, ju.poly.add jc.poly, fun l x => by
    rw [Standard.act_add _ (by simpa using ju.mem) (by simpa using jc.mem), LinearMap.add_apply, LinearMap.map_add, ju.eq l, jc.eq l, add_smul]⟩ z.le
  obtain ⟨⟨w, e⟩, r, reg⟩ := And.intro (isUnit_iff_rank.2 ((Laurent.rank_le_one _).antisymm ((isUnit_iff_rank.1 unit).ge.trans sum))) (OpField.regular c)
  obtain ⟨g, fix, far⟩ : ∃ g : 𝔖, g • c = c ∧ Lies T.reservedᶜ (g • (1 - r * c)) := by
    obtain ⟨U, le, count, on⟩ := off.exists_countable
    exact (Free.exists_into count (Nominal.lies _) J).imp fun _ => .imp on.fixed (·.mono (Set.union_subset (Set.inter_subset_left.trans le) d.subset_compl_right))
  have size : 1 - ρ / 2 ≤ ‖g • (1 - r * c)‖ := by
    rw [Laurent.rank_smul]; rw [norm_still] at small; linarith [norm_sub_norm_le 1 (r * c), rank_mul_le_right r c, norm_one (α := Up Y.C)]
  have zero : c * g • (1 - r * c) = 0 := by nth_rw 1 [← fix]; rw [← smul_mul', mul_one_sub, ← mul_assoc, reg, sub_self, smul_zero]
  generalize g • (1 - r * c) = t at far size zero
  have poly := (Exchange.const_spec (S := S) Set.subset_union_left d far).1
  have same : u * emb _ _ t = w * emb _ _ t := by rw [e, add_mul, ← map_mul, zero, map_zero, add_zero]
  obtain ⟨y, q, p, k, l, e⟩ := Exchange.isNear (ρ := ρ / 2) (D := m) (p := u * emb _ _ t) (y := still J x - (still J x * u - v) * w⁻¹.1) (d.subset_compl_right.trans sub)
    (lies_mk₃ fun _ => (lies_off d x).mono sub) (exact.2 (η / 5) (by positivity)) (close.le.trans (by linarith)) (by simpa using ju.poly.mul poly)
    (by rw [sub_mul, mul_assoc _ w⁻¹.1]; nth_rw 2 [same]; simpa [sub_mul, mul_assoc] using jv.poly.mul poly) (by rw [← still_apply, sub_sub_cancel]; exact (rank_mul_le_left ..).trans ratio)
    (by rwa [same, rank_unit_mul w.isUnit, OpHom.rank_map]) z.le lt
  exact ⟨y, q, p, k, by dsimp at few; linarith, by rwa [mul_div_cancel₀ _ (by norm_num)] at e⟩

end FormsAsCovers.Summit.Prime.Yoneda.NearSectionPair
