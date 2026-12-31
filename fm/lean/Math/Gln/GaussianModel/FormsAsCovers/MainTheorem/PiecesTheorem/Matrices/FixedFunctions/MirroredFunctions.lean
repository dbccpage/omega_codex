import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.FixedFunctions.ExchangedGraph

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology MulOpposite Model
open GaussianFoundations.TestsBoundedBy (spare)

local notation "I" => ℕ × ℕ × ℕ

variable {K F : Type} [OpField K] [OpField F] [Consts K F] {u v w : ℝ × ℝ} {ε η ρ n D : ℝ} {x y z p q : Up F} {g : 𝔖} {Z : Set Site} {J : Site ↪ Site}

theorem Pads.IsPoly.copy {S : Twin K F} (h : S.IsPoly v z) (fix : ∀ t ∈ S.A, g t = t) : S.IsPoly v (g • z) := by
  have out {g : 𝔖} (fix : ∀ t ∈ S.A, g t = t) (q c) : spare g • comb K (ev <| S.E q ·) c = comb K (ev <| S.E q ·) (spare g • c ·) := by
    simp only [comb_eq, Finset.smul_sum, smul_mul', spare_ev, smul_emb, (S.lies_E ..).fixed fix]
  have has {g : 𝔖} (fix : ∀ t ∈ S.A, g t = t) {v c} (a : S.Has v c) : S.Has v (spare g • c · ·) := fun q l => by
    simpa only [Pads.cut, smul_mul', spare_ev, (S.lies_V ..).fixed fix, (lies_range_odd_oddEmbedding _).fixed (g := spare g) (by simp)] using congrArg (spare g • ·) (a q l)
  have inv (t) (m : t ∈ S.A) : g⁻¹ t = t := Equiv.Perm.inv_eq_iff_eq.2 (fix t m).symm
  rintro w _ ⟨c, a, rfl⟩
  obtain ⟨⟨z, rfl⟩, d, b, e⟩ := And.intro (mk₃_surjective z) (h ⟨_, has inv a, rfl⟩)
  have back (x : K) : spare g • spare g⁻¹ • x = x := by simp
  refine ⟨_, has fix b, ?_⟩
  rw [smul_mk₃, Pads.out_apply, Pads.out_apply, smul_vec]
  simpa only [smul_mul', spare_ev, out fix, back] using vec_spare g (e.trans (smul_vec ..))

theorem vec_along {z w : ℕ → I → F} (h : ∀ l, vec K (z l) = vec K (w l)) : ∀ᶠ ℓ in slow, vec K (fun q => z (ℓ q) q) = vec K fun q => w (ℓ q) q := by
  choose y a p k e using fun l => vec_eq_zero.1 ((map_sub ..).trans (sub_eq_zero.2 (h l)))
  filter_upwards [along_eq (.of_forall p), along_eq (.of_forall k)] with ℓ p k
  exact vec_eq_vec (vec_eq_zero.2 ⟨_, _, p.symm.trans (mk_rep _), k.symm.trans (mk_rep _), fun q => e _ q⟩)

theorem along_congr {x y : ℕ → Up F} (h : Tendsto (fun l => ‖x l - y l‖) atTop (𝓝 0)) : ∀ᶠ ℓ in slow, along ℓ x = along ℓ y :=
  (eventually_countable_forall.2 fun n : ℕ => slow_le (fun l => tendsto_mk₃ (rep (x l) - rep (y l)))
    (by simpa only [RingHom.map_sub, mk_rep] using h.eventually_le_const (Nat.one_div_pos_of_nat (n := n)))).mono fun ℓ h => by
      rw [← sub_eq_zero, along, along, ← RingHom.map_sub, ← norm_le_zero_iff]; exact ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun n => h n _ (tendsto_mk₃ _)

theorem along_mul (x y : ℕ → Up F) : ∀ᶠ ℓ in slow, along ℓ (fun l => x l * y l) = along ℓ x * along ℓ y :=
  (along_eq (x := fun l => x l * y l) (a := fun l => rep (x l) * rep (y l)) (.of_forall fun _ => by rw [RingHom.map_mul, mk_rep, mk_rep])).mono fun _ e => e.trans (mk₃.map_mul ..)

namespace Exchange
variable (S : Exchange K F)

structure Mirrors (n : ℝ) (x q p : Up F) : Prop where
  den : S.IsPoly (n, n) q
  num : S.IsPoly (n, n) p
  eq ⦃w : ℝ × ℝ⦄ ⦃a⦄ : a ∈ S.O w → S.Θ (p • a) = x • S.Θ (q • a)

def IsNear (n ρ η : ℝ) (x : Up F) : Prop := ∃ y q p, S.Mirrors n y q p ∧ 1 - ρ ≤ ‖q‖ ∧ ‖x - y‖ ≤ η ∧ ‖x * q - p‖ ≤ η

def IsMirrored (x : Up F) : Prop := ∀ ρ > 0, ∃ n q, S.Mirrors n x q (x * q) ∧ 1 - ρ ≤ ‖q‖

theorem eventually_isMirrored {x : ℕ → Up F} (h : ∀ ρ > 0, ∃ n, ∀ η > 0, ∀ᶠ l in atTop, S.IsNear n ρ η (x l)) : ∀ᶠ ℓ in slow, S.IsMirrored (along ℓ x) := by
  suffices ∀ ρ > 0, ∀ᶠ ℓ in slow, ∃ n q, S.Mirrors n (along ℓ x) q (along ℓ x * q) ∧ 1 - ρ ≤ ‖q‖ from
    (eventually_countable_forall.2 fun n : ℕ => this _ (Nat.one_div_pos_of_nat (n := n))).mono fun _ h ρ p =>
      let ⟨k, l⟩ := exists_nat_one_div_lt p; let ⟨n, q, m, e⟩ := h k; ⟨n, q, m, by linarith⟩
  intro ρ pos
  obtain ⟨n, h⟩ := h ρ pos
  let W := {t : Up F × Up F × Up F // S.Mirrors n t.1 t.2.1 t.2.2 ∧ 1 - ρ ≤ ‖t.2.1‖}
  have : Nonempty W := let ⟨_, y, q, p, m, l, _⟩ := (h 1 one_pos).exists; ⟨(y, q, p), m, l⟩
  have : Unbounded (atTop : Filter ℕ) := ⟨_, tendsto_id⟩
  obtain ⟨t, lim⟩ := Free.exists_tendsto (l := atTop) (ℓ := 𝓝 (0 : ℝ)) (fun l (t : W) => max ‖x l - t.1.1‖ ‖x l * t.1.2.1 - t.1.2.2‖) fun V m => by
    obtain ⟨η, z, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 m
    exact (h η z).mono fun l ⟨y, q, p, m, k, e⟩ => ⟨⟨(y, q, p), m, k⟩, sub (mem_closedBall_zero_iff.2 ((abs_of_nonneg (by positivity)).trans_le (max_le_iff.2 e)))⟩
  obtain ⟨y, q, p, m, large, lim⟩ : ∃ y q p : ℕ → Up F, (∀ l, S.Mirrors n (y l) (q l) (p l)) ∧ (∀ l, 1 - ρ ≤ ‖q l‖) ∧
    Tendsto (fun l => max ‖x l - y l‖ ‖x l * q l - p l‖) atTop (𝓝 0) := ⟨_, _, _, (t · |>.2.1), (t · |>.2.2), lim⟩
  have poly {q : ℕ → Up F} (h : ∀ l, S.IsPoly (n, n) (q l)) {w a} (m : a ∈ S.upTo w) : ∃ c : ℕ → S.Coeffs, (∀ l, S.Has ((n, n) + w) (c l) ∧ S.out (c l) = q l • a) ∧
      ∀ᶠ ℓ in slow, S.out (fun i => c (ℓ i) i) = along ℓ q • a := by
    choose c e using fun l => h l m
    obtain ⟨a, rfl⟩ := vec_surjective a
    exact ⟨c, e, (vec_along fun l => ((e l).2.trans (congrArg (· • _) (mk_rep _).symm)).trans (smul_vec ..)).mono fun _ e => e.trans (smul_vec ..).symm⟩
  have val {v c} (h : S.Has v c) := Θ_eq ⟨_, _, _, S.hasPair_lift h 1, S.both_lift one_pos c, rfl⟩
  have each {w a} (k : a ∈ S.upTo w) : ∀ᶠ ℓ in slow, along ℓ q • a ∈ S.upTo ((n, n) + w) ∧ along ℓ p • a ∈ S.upTo ((n, n) + w) ∧
      S.Θ (along ℓ p • a) = along ℓ y • S.Θ (along ℓ q • a) := by
    obtain ⟨⟨c, hc, s⟩, d, hd, t⟩ := And.intro (poly (m · |>.den) k) (poly (m · |>.num) k)
    filter_upwards [s, t, vec_along fun l => ((val (hd l).1).symm.trans (by
      rw [(hd l).2, (m l).eq (S.mem_O (v := w + (1, 1)).2 ⟨1, one_pos, by simpa⟩), ← (hc l).2, val (hc l).1, mk_rep] :
        _ = mk₃ (rep (y l)) • S.both (S.swap (S.lift 1 (c l))))).trans (smul_vec ..)] with ℓ s t e
    have a : S.Has _ fun i => c (ℓ i) i := fun i => (hc _).1 i
    have b : S.Has _ fun i => d (ℓ i) i := fun i => (hd _).1 i
    exact ⟨⟨_, a, s⟩, ⟨_, b, t⟩, by rw [← s, ← t, val a, val b]; exact e.trans (smul_vec ..).symm⟩
  choose G gen using fun w : ℚ × ℚ => S.upTo_fg (w.1, w.2)
  filter_upwards [eventually_countable_forall.2 fun w => (eventually_all_finset (G w)).2 fun a m => each ((gen w).le (Submodule.subset_span m)), along_mul x q,
    along_congr (squeeze_zero (fun _ => norm_nonneg _) (fun _ => le_max_left ..) lim), along_congr (squeeze_zero (fun _ => norm_nonneg _) (fun _ => le_max_right ..) lim),
    slow_le (r := ρ) (fun l => (tendsto_mk₃ (rep (q l))).const_sub 1) (.of_forall fun l => by rw [mk_rep]; linarith [large l])] with ℓ all mul ey ep rank
  refine ⟨n, along ℓ q, ?_, sub_le_comm.1 (rank _ ((tendsto_mk₃ _).const_sub 1))⟩
  rw [← mul, ep, ey]
  generalize along ℓ q = q, along ℓ p = p, along ℓ y = y at all
  have up {w a} (m : a ∈ S.upTo w) : a ∈ S.O (w + (1, 1)) := S.mem_O.2 ⟨1, one_pos, by simpa⟩
  replace all {w a} (m : a ∈ S.O w) : q • a ∈ S.upTo ((n, n) + w) ∧ p • a ∈ S.upTo ((n, n) + w) ∧ S.Θ (p • a) = y • S.Θ (q • a) := by
    obtain ⟨δ, z, m⟩ := S.mem_O.1 m
    obtain ⟨⟨i, hi⟩, j, hj⟩ := And.intro (exists_rat_btwn (sub_lt_self w.1 z)) (exists_rat_btwn (sub_lt_self w.2 z))
    have le := S.upTo_mono (add_le_add (le_refl (n, n)) (show ((i : ℝ), (j : ℝ)) ≤ w from ⟨hi.2.le, hj.2.le⟩))
    refine Submodule.span_induction (fun a m => (all (i, j) a m).imp (le ·) (.imp_left (le ·))) (by simp [Θ_zero]) (fun _ _ _ _ a b => ?_) (fun c _ _ a => ?_)
      ((gen (i, j)).ge (S.upTo_mono (a := w - (δ, δ)) ⟨hi.1.le, hj.1.le⟩ m))
    · rw [smul_add, smul_add, S.Θ_add (up a.1) (up b.1), S.Θ_add (up a.2.1) (up b.2.1), a.2.2, b.2.2, smul_add]; exact ⟨add_mem a.1 b.1, add_mem a.2.1 b.2.1, rfl⟩
    · rw [← op_unop c, smul_comm q, smul_comm p, S.Θ_smul (up a.1), S.Θ_smul (up a.2.1), a.2.2, smul_comm y]; exact ⟨Submodule.smul_mem _ _ a.1, Submodule.smul_mem _ _ a.2.1, rfl⟩
  exact ⟨Pads.isPoly_of fun _ _ m => (all m).1, Pads.isPoly_of fun _ _ m => (all m).2.1, fun _ _ m => (all m).2.2⟩

variable {S}

theorem norm_le {N : Type} [AddCommGroup N] [Module (Up K)ᵐᵒᵖ N] (h : S.IsPoly u q) (φ : S.O v →ₗ[(Up K)ᵐᵒᵖ] N) (k : ∀ a, φ a = 0 → y • S.Θ (q • a.1) = 0) (p : 0 ≤ ε)
    (l : Rk φ.range ⊥ ≤ .ofReal ε) : ‖y‖ * area (u + v) + ‖q‖ * area v ≤ area (u + v) + ε := by
  let X := S.mirror (u + v) (times K y).ker
  have a := (S.toPads.norm_le y (u + v)).trans (le_trans (b := Rk (S.mirror (u + v) ⊤) X) (by rw [Rk_mirror, inf_top_eq]) (Rk.mono_left (X' := S.O (u + v)) fun _ => And.left))
  have b : .ofReal (‖q‖ * area v) ≤ .ofReal ε + Rk X ⊥ := by
    grw [S.toPads.norm_le, ← Rk.map_bot, Rk.triangle _ X, ← l, Rk.range_left,
      show (S.O v).map (times K q) = (times K q ∘ₗ (S.O v).subtype).range by rw [LinearMap.range_comp, Submodule.range_subtype], Rk.range_left]
    exact add_le_add (Rk.anti_right fun a z => ⟨h.mem a.2, k a z⟩) le_rfl
  have A := area_nonneg (u + v); have B := area_nonneg v
  have k := add_le_add a b
  rwa [add_left_comm, Rk.add_of_le (fun _ => And.left) bot_le, S.Rk_O, add_comm (ENNReal.ofReal ε), ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add A p,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at k

variable [Serves K F] (d : .range J ⊆ S.Bᶜ)
include d

theorem exists_mirrors (o : Lies S.Bᶜ x) (z : 0 < n) (p : 0 ≤ ρ) (h : Rk (S.O (n, n)) ((S.O (n, n)).comap (times K x)) ≤ .ofReal (ρ * area (n, n))) :
    ∃ q p, S.Mirrors n x q p ∧ 1 - ρ ≤ ‖q‖ := by
  obtain ⟨q, p, a, b, e, l⟩ := S.exists_mirror d o (n, n)
  have A : 0 < area (n, n) := by unfold area; positivity
  replace l := add_le_ofReal h l
  rw [← Rk.self_inf, Rk.add_of_le inf_le_left bot_le, S.Rk_O, ENNReal.ofReal_le_ofReal_iff (by positivity)] at l
  exact ⟨q, p, ⟨a, b, e⟩, by nlinarith⟩

theorem isMirrored (o : Lies S.Bᶜ x) (h : ∀ ε > 0, S.Agrees ε x x) : S.IsMirrored x := fun ρ z => by
  obtain ⟨n, l, pos⟩ := ((h ρ z).2.and (eventually_gt_atTop 0)).exists
  obtain ⟨q, p, m, large⟩ := exists_mirrors d o pos z.le (le_trans (Rk.anti_right fun _ m => by exact m.2.1) l)
  obtain rfl : x * q = p := sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_gt_imp_ge_of_dense fun ε p => by simpa using (h ε p).norm_le m.1 m.2 m.3))
  exact ⟨n, q, m, large⟩

theorem isNear (o : Lies S.Bᶜ x) (h : S.Agrees η z z) (near : ‖x - z‖ ≤ η) (a : S.IsPoly (D, D) p) (b : S.IsPoly (D, D) (y * p)) (l : ‖x - y‖ ≤ η) (big : 1 - ρ ≤ ‖p‖)
    (D0 : 0 ≤ D) (lt : D < n) : S.IsNear n (ρ + 2 * D / n) (5 * η) x := by
  obtain ⟨T, sub, count, on⟩ := o.exists_countable
  obtain ⟨g, fix, far⟩ := Free.exists_into (count.union S.countable) (Nominal.lies y) J
  have close : ‖x - g • y‖ ≤ η := by rwa [← on.fixed (g := g) (fix · <| .inl ·), ← smul_sub, rank_smul]
  have pos := D0.trans_lt lt
  have ρ0 : 0 ≤ ρ := by linarith [Laurent.rank_le_one p]
  have mem {z w} (a : S.IsPoly (D, D) z) (m : w ∈ S.O (n - D, n - D)) : (g • z) • w ∈ S.O (n, n) := by simpa using (a.copy (fix · <| .inr ·)).mem m
  obtain ⟨q, r, m, large⟩ := exists_mirrors (ρ := ρ + 2 * D / n) d (far.mono (Set.union_subset (Set.inter_subset_left.trans (Set.union_subset sub S.disjoint.subset_compl_right)) d)) pos
    (by positivity) <| (Rk.anti_right (Y' := (S.O (n - D, n - D)).map (times K (g • p))) (by
      rintro _ ⟨w, m, rfl⟩; simpa only [Submodule.mem_comap, DistribSMul.toLinearMap_apply, ← mul_smul, ← smul_mul'] using mem b m)).trans <|
        (Pads.Rk_sub (by rintro _ ⟨w, m, rfl⟩; exact mem a m) (S.Rk_O _).le (mul_nonneg (norm_nonneg _) (area_nonneg _)) ((S.toPads.norm_le ..).trans (Rk.map_bot ..).ge)).trans <|
          ENNReal.ofReal_le_ofReal (by
            rw [rank_smul, area_diag pos.le, area_diag (sub_nonneg.2 lt.le)]; grw [← big]; field_simp; nlinarith [mul_nonneg (mul_nonneg ρ0 D0) (show 0 ≤ 2 * n - D by linarith)])
  have k := h.norm_le m.1 m.2 m.3
  refine ⟨_, q, r, m, large, by linarith [h.1], ?_⟩
  grw [norm_sub_le_norm_sub_add_norm_sub (x * q) (z * q) r, ← sub_mul, rank_mul_le_left, k, norm_sub_le_norm_sub_add_norm_sub z x, norm_sub_rev z x, near, close]
  linarith [h.1]

end FormsAsCovers.Summit.Prime.Yoneda.Exchange
