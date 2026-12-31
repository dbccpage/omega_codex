import Gln.GaussianModel.RankTwo.Multipliers.SharedClass.BigLineBundle
import Gln.GaussianModel.RankTwo.Multipliers.SharedClass.PowerJets

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Filter Topology Roofs

variable {K : Ground}

theorem Surf.Fixed.deg_le {X α} {η : ℝ} (x : K.S.Fixed X) (h : ‖K.S.cls X - α‖ ≤ η) (i) : K.S.V.family.deg (fun _ => X) i ≤ α.1 i + η :=
  x.cls_fst i ▸ sub_le_iff_le_add'.1 (le_of_abs_le ((norm_le_pi_norm _ i).trans ((norm_fst_le _).trans h)))

theorem Origin.eventually_remembers (O : Origin K) {b D} {δ : ℝ} (n : Surf.Nef ((b, D) : K.S.SystemClass₂)) (n' : Surf.Nef (b, -D)) (big : 0 < Surf.dot (b, D) (b, D))
    (b1 : ∀ i, 1 ≤ b i) (d0 : 0 < δ) : ∃ η ∈ Set.Ioc (0 : ℝ) (1 / 32), ∃ ε ∈ Set.Ioc 0 η, ∀ᶠ B in atTop, ∀ᶠ k : ℕ in atTop, ∀ ⦃A θ X⦄, O.Stage B A η k θ →
      (∀ i, b i + 1 ≤ A) → K.S.Fixed X → ‖K.S.cls X - (b, D)‖ < ε → ∃ᶠ u in often (hyperfilter ℕ : Filter ℕ), ∀ᶠ T in O.lineBundleFatPointFilter B u,
        letI L := bundle u (fun _ => X) ^ k ^ 22; ‖(K.scaled u).cls (T.jets L) - (K.scaled u).cls L‖ ≤ 2 * (1 / k ^ 2) * (A * k ^ 22) + 3 * δ * k ^ 22 := by
  have small {c} (f : ℝ → ℝ) (h : f 0 < c) (k : Continuous f) : ∀ᶠ ε in 𝓝[>] 0, f ε ≤ c := nhdsWithin_le_nhds (k.continuousAt.eventually_le_const h)
  obtain ⟨η, ⟨e0, e1⟩, tiny⟩ := (Eventually.and (Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by positivity)) ((small (c := δ ^ 2)
    (fun η => letI r := 20 * (b 0 + b 1) * η; ((2 * b 0 + 2 * b 1 + 2) * r) ^ 2 + 2 * (2 * b 0 + 2 * b 1 + 1) * r) (by simp [d0]) (by fun_prop)).and
      (small (c := δ) (20 * (b 0 + b 1) * ·) (by simpa) (by fun_prop)))).exists
  obtain ⟨L, Ξ, q, l, ξ, thin, ahead, room, near, v, v'⟩ := n.exists_root (η := η / 4) (v := 4 * b 0 * b 1 - η) n' big (by positivity) (by simp [Surf.dot]; linarith)
  obtain ⟨ε, p, around⟩ := Metric.eventually_nhds_iff.1 (((tendsto_id.sub_const _).eventually room.eventually).and
    ((((tendsto_id.add_const _).dot (tendsto_id.add_const _)).div_const 2).eventually_const_lt v))
  refine ⟨η / 4, ⟨by positivity, by linarith⟩, min ε (η / 4), ⟨by positivity, min_le_right ..⟩,
    (O.eventually_seed (c := η / 100) l ξ ahead v' (20 * (b 0 + b 1)) (by positivity) (by linarith)).mono fun B seed => ?_⟩
  filter_upwards [(tendsto_pow_atTop (α := ℕ) (n := 22) (by simp)).eventually seed, eventually_gt_atTop 0] with k seed k0 A θ X h top x lt
  obtain ⟨lt, lt'⟩ := lt_min_iff.1 lt
  obtain ⟨room, v⟩ := around (dist_eq_norm (K.S.cls X) _ ▸ lt)
  have prec : K.S.V.family.Precedes ((fun _ => L) ^ (q + 2)) fun _ => X :=
    Surf.Ahead.precedes (X := L ^ (q + 2)) (by simpa [Surf.cls_pow l] using room) (l.pow _) x
  refine seed.mp ?_
  filter_upwards [(prec.pow (l.pow _) x (k ^ 22)).often (.pow (l.pow _) _) (.pow x _) (half_pos h.pos), often_of_slow (slow_pos.and slow_tendsto),
    h.mild (b := fun i => b i + η) x (fun i => by linarith [x.deg_le lt'.le i]) fun i => by linarith [top i],
    h.mild (b := fun _ => η) l (fun i => by have := l.deg_le (α := 0) (by simpa using thin.le) i; simp at this; linarith) fun i => by linarith [top i, b1 i]]
    with u ⟨R, incl, tight⟩ ⟨pos, top⟩ large little ⟨d, mem, P, p, var, seed⟩
  simp only [map_pow] at incl tight
  push_cast at seed
  have ⟨y, z⟩ := And.intro (Rational.line_bundle x pos top).rational (Rational.line_bundle ξ pos top).rational
  refine seed.length_jets_le mem (fun L R l r i => ?_) p (by convert O.keeps p (mul_pos (by positivity) mem.1) var using 1; ring) ((Rational.line_bundle l pos top).pow _)
    (z.pow _) (by rwa [pow_right_comm]) tight h.pos (fun _ t => (large t).mono fun _ h => h.2) (fun _ t => (little t).mono fun _ h => h.2) (by positivity) b1 e0.le e1 d0.le
    tiny (fun i => ?_) ?_
  · filter_upwards [eventually_line l, eventually_line r] with T l r using ⟨l.rational_jets.over, l.toServes.incl r.toServes i⟩
  · rw [deg_pow y, deg_pow z, Rational.deg_bundle x pos top, Rational.deg_bundle ξ pos top]
    push_cast
    exact ⟨by linear_combination k ^ 22 * (ξ.deg_le near.le i + 3 / 4 * e0.le), by linear_combination k ^ 22 * (x.deg_le lt'.le i + 3 / 4 * e0.le)⟩
  · simp only [id, Surf.dot_add_left, Surf.dot_add_right, Surf.dot_cls, ← dot_apply] at v
    rw [cls_pow y, cls_pow z, ← smul_add, vol_smul, vol_eq_dot]
    simp only [map_add, LinearMap.add_apply, Rational.dot_bundle x pos top x, Rational.dot_bundle x pos top ξ, Rational.dot_bundle ξ pos top x,
      Rational.dot_bundle ξ pos top ξ, Fintype.card_fin, Nat.cast_pow]
    linear_combination k ^ 44 * v.le

theorem MovingFatPoint₂.Trim.exists_tame {O : Origin K} {B u} {T : MovingFatPoint₂ O B u} {X H} {τ κ : ℝ} (t : T.Trim X H) (x : (K.scaled u).Rational (T.jets X)) (m : (K.scaled u).Mild H τ κ) :
    ∃ G, (K.scaled u).Converges G ∧ ‖(K.scaled u).cls (T.jets X) - (K.scaled u).cls G‖ ≤ κ * τ ∧ (K.scaled u).NormLe G (trimConst * τ) ∧
      (∃ r, ∀ᶠ n in hyperfilter ℕ, (G n).size ≤ r * (G n).rank) ∧ ∀ B', O.variation B' u G ≤ O.variation B' u (T.jets X) + 2 * κ := by
  obtain ⟨Q, G, g, norm, near, up, down⟩ := m.exists_near
  obtain ⟨r, size⟩ := m.size
  refine ⟨G, g, t.cls x ▸ m.length_le (.cls G) up (down H m.rational (.of_forall fun n => ⟨_, _, _, (H n).sys_source, (H n).sys_source,
    (dist_self _).trans_le (mul_nonneg (sq_nonneg _) (H n).rank_nonneg)⟩)), norm, ⟨|r| * (1 + κ), ?_⟩, fun B' => ?_⟩
  · filter_upwards [near, size] with n h s
    have ⟨a, b⟩ := And.intro h.2.size_eq h.2.symm.rank_le
    have ⟨_, _⟩ := And.intro (rk_nonneg (Q n)) (H n).rank_nonneg
    simp only [Sys.size_mul, Sys.rank_mul, Sys.size_sys, Sys.rank_sys, excess_bot₂] at a b
    linear_combination rk (Q n) * (s + (H n).rank * le_abs_self r) + |r| * b - a
  obtain ⟨A, a⟩ := Filter.skolem.1 (near.mono fun n h => Sys.Near.exists_kernel (N := (G n).source) (A := (G n).kernel) (by simpa only [Sys.sys_source] using h.2))
  have q := near.mono fun _ h => h.1
  have := le_of_abs_le (O.variation_le_add B' u (N := fun n => (G n).source) (A := fun n => (G n).kernel) (by simpa using g.rational.over)
    ((a.and (t.over.mul (box_of_const q).even.over)).mono fun _ h => (congrArg (Sys.Over · _ _) h.1.1).mpr h.2) (a.mono fun _ h => h.2))
  rw [O.variation_congr B' u (Q := H * fun n => sys (Q n) ⊥) (a.mono fun _ h => h.1)] at this
  simp only [Sys.sys_source] at this
  linear_combination this + O.variation_mul_const_le (B := B') (u := u) t.over q + t.variation B' u

end RankTwoForms
