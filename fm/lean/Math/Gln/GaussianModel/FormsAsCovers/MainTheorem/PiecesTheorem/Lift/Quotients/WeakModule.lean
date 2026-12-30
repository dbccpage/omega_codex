import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Quotients.Spans
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Cells.WeakAndSocle

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Prime.Inner

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Model.Over Matrix Tests.Filtration
open scoped ENNReal

variable {B : Ground} {P : Type} [Limit.Divisors P] {d : ℕ} [NeZero d] {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {u : Deg H} {R S : Inner Y H A}
  (h : B.SplitsAt tripleUltrafilter) (c : B.Cell tripleUltrafilter)

local notation "𝐡" => Tests.Space.polar H

set_option maxHeartbeats 800000 in
theorem isWeak_of (m) [Algebra ℚ (Op (c.Λ m).L)] (thick : R.IsThick) (p : R.Poles h) {κ : Robustness.Ranks.Kind (Y.all.deg H)} (cv : Limit.IsConvex u.1)
    (slow : ∀ a : Deg H, Limit.IsConvex a.1 → ∀ e > (0 : ℝ), ∀ᶠ θ : ℝ in 𝓝[>] 0, Mx.rk (R.act (a + θ • u) (a + θ • u) 1) - Mx.rk (R.act a a 1) ≤ e)
    (units : κ.U = {x | ∃ (g : Deg H) (s : Y.Ring), s ∈ Y.all.sec g ∧ IsUnit s ∧ Y.all.of g s = x}) (pole : ∀ z ∈ κ.unit, ∃ s, p.Mem z.g s ∧ Y.all.value z.x = s)
    (kill : ∀ {a : Deg H}, Limit.IsConvex a.1 → ∀ z ∈ κ.kill, Limit.IsConvex (a + z.g).1 → (R.module h c m).act a (a + z.g) z.x = 0) :
    Generic.IsWeak (Y.all.rich H) κ u (R.module h c m) :=
  have lat {a : Deg H} (p : Limit.IsConvex a.1) : IsLat (Op (c.Λ m).L) ((R.module h c m).obj a) :=
    have : IsLat (Op (c.Λ m).L) ((R.cone h c m).val p).range := .of_fg ((R.cone h c m).range_val p ▸ Mx.fg_img _)
    .of_equiv (LinearEquiv.ofInjective _ ((R.cone h c m).val_injective p))
  have fin {a : Deg H} (p : Limit.IsConvex a.1) : RamanujanBound.elen ((R.module h c m).obj a) ≠ ∞ := (Rk.map_eq ((R.cone h c m).val_injective p) ⊤ ⊥).symm.trans_ne (Rk.ne_top _ _)
  { finite := fin
    solid := fun p z => have := lat p; le_bot_iff.1 (saturated_bot ((gauge_eq ..).symm.trans z))
    compact := fun _ _ _ p q z => by have := lat p; simp only [gauge_eq]; exact exists_finset_inf (fun i => have := lat (q i); saturated_bot.comap _) z
    unit := by
      rintro a _ - z n rfl
      obtain ⟨s, k, e⟩ := pole z n
      rw [(R.cone h c m).act_eq (by rw [add_sub_cancel_left]; exact z.mem)]; simp only [e]; exact Poles.bijective c m k a
    kill := kill
    central := fun {θ} z => let ⟨s, k, n⟩ := Y.exists_central (Limit.Divisors.smul_mem z.le cv)
      ⟨⟨Y.all.of (θ • u) s, Subring.mem_center_iff.2 fun x => DirectSum.Decomposition.inductionOn (Y.all.deg H) (motive := (Commute · _)) (.zero_left _)
        (fun {g} x => by obtain ⟨t, m, e⟩ := exists_of x.2; rw [← e, commute_iff_eq, ← of_mul (g' := θ • u) m k rfl, ← of_mul (g := θ • u) k m (add_comm ..), Subring.mem_center_iff.1 s.2])
        (fun _ _ => .add_left) x⟩, units.ge ⟨θ • u, _, k, n, rfl⟩, of_mem ..⟩
    thick := fun {a ε} (p : Limit.IsConvex a.1) z => by
      obtain ⟨e, -, pos, le⟩ := ENNReal.lt_iff_exists_real_btwn.1 z
      replace pos := div_pos (ENNReal.ofReal_pos.1 pos) three_pos
      obtain ⟨γ, k, z⟩ := ((thick c a _ pos).and self_mem_nhdsWithin).exists
      filter_upwards [slow a p _ pos, eventually_slight u z, self_mem_nhdsWithin] with θ near y (l : 0 < θ) s i mem
      have q : Limit.IsConvex (a + θ • u).1 := Limit.Divisors.add_mem p (Limit.Divisors.smul_mem l.le cv); have up := isConvex_add p (le_of_lt z) rfl
      have unit : IsUnit (Y.all.value s) := by obtain ⟨_, _, k, u, rfl⟩ := units.le i; rwa [value_of k]
      obtain ⟨s, n, rfl⟩ := exists_of mem
      rw [value_of n] at unit
      obtain ⟨t, v, w⟩ := Y.exists_central y.2
      replace v : t.1 ∈ Y.all.sec ↑(a + γ • 𝐡 - (a + θ • u)) := by rwa [add_sub_add_left_eq_sub]
      have J : Joins a (a + γ • 𝐡) fun _ => t.1 * s := ⟨p, up, fun _ => Y.all.mul_mem_sub (mem_step n a) v⟩
      specialize k m _ _ _ (.inl rfl) rfl J ((w.mul unit).map (Y.seq.comp (Pi.constRingHom ..)))
      rw [Robustness.Hodge.kernelCokernelLength₂, gauge_eq, gauge_eq, show Y.all.of (θ • u) s = Y.all.of (a + θ • u - a) s by rw [add_sub_cancel_left]]
      refine le_trans ((ENNReal.le_ofReal_iff_toReal_le (ENNReal.add_ne_top.2 ⟨Rk_row_ne_top (fin p) _ _, Rk_row_ne_top (fin q) _ _⟩) (by linarith)).2 (ENNReal.toReal_add_le.trans ?_)) le.le
      rw [ker_eq (fin p), coker_eq (fin q)]
      linarith [show Mx.rk (R.act (a + θ • u) (a + θ • u) 1) - Mx.rk (R.act a a 1) ≤ _ from near, R.dim_module h c m p, R.dim_module h c m q, R.dim_module h c m up, R.reach_module h c m J,
        reach_le_right (a := a) (s := t.1 * s) (fin up), reach_mul_le (fin p) (mem_step n a) v] }

set_option maxHeartbeats 800000 in
theorem eventually_rank_act_sub_le_of_isWeak {m} [Algebra ℚ (Op (c.Λ m).L)] {κ} (w : Generic.IsWeak (Y.all.rich H) κ u (S.module h c m)) {π : S.Map R} (full : Lift.IsFull π) (cv : Limit.IsConvex u.1) (a : Deg H)
    (p : Limit.IsConvex a.1) (e : ℝ) (pos : 0 < e) : ∀ᶠ θ : ℝ in 𝓝[>] 0, Mx.rk (R.act (a + θ • u) (a + θ • u) 1) - Mx.rk (R.act a a 1) ≤ e := by
  filter_upwards [w.thick p (ENNReal.ofReal_pos.2 pos), self_mem_nhdsWithin] with θ k (l : 0 < θ)
  obtain ⟨z, unit, mem⟩ := w.central l
  have q : Limit.IsConvex (a + θ • u).1 := Limit.Divisors.add_mem p (Limit.Divisors.smul_mem l.le cv)
  replace k := le_add_self.trans (k z unit mem)
  obtain ⟨s, n, eq⟩ := exists_of (show z.1 ∈ Y.all.deg H (a + θ • u - a) by rwa [add_sub_cancel_left])
  generalize a + θ • u = b at *
  have j : Joins a b fun _ => s := ⟨p, q, fun _ => n⟩
  replace k := ENNReal.toReal_le_of_le_ofReal pos.le k
  rw [gauge_eq, ← eq, coker_eq (w.finite q), ← reach_one, S.reach_module h c m j, S.reach_module h c m (Lift.joins_self q)] at k
  have size {a : Deg H} (p : Limit.IsConvex a.1) : Mx.rk (R.act a a 1) = Mx.rk (c.mat m (π.app a)) := by
    rw [← R.dim_module h c m p, ← reach_one, R.reach_module h c m (Lift.joins_self p), Mx.rk, Mx.rk, full.img h p]
  have key := rk_frobenius (c.mat m (π.app b)) (S.on c m b b fun _ => 1) (S.on c m a b fun _ => s)
  rw [Matrix.mul_assoc, Lift.on_mul h j (Lift.joins_self q), one_mul, Lift.map_on h π j,
    (Lift.mat_mul h c m (fun x y => (π.isLocal x y q).1) (S.isLocal (Lift.joins_self q))).trans (congrArg _ (π.one q))] at key
  linarith only [key, k, size p, size q, Mx.rk_mul_le_right (R.on c m a b fun _ => s) (c.mat m (π.app a))]

end FormsAsCovers.Summit.Prime.Inner
