import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.Main

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Robustness.Exact
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes GenericFibreTheory.Rational Finset Filter Topology Transport Transport.Frame
open FormsAsCovers.Summit.Model (dim reach)
open FormsAsCovers.Summit.Model.Over (Kernels)
open FormsAsCovers.Language.Thick (coh)
open Grand.Limit (Divisors)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {h : Deg H} {E : Y.Cx H} {D : Set (P → ℝ)} {c K : ℝ}

set_option maxHeartbeats 1000000 in
theorem exists_limit {w ε : ℕ → ℝ} {F : ℕ → Y.Cx H} {M : ℕ → Y.Mod H} (big : X.IsBig H) (am : IsAmple (Y.all.rich H) h) (t : IsThick E) (nonneg : ∀ Z ∈ D, 0 ≤ Z) (l : d + 1 ≤ K)
    (ε0 : ∀ n, 0 < ε n) (zero : Tendsto (fun q => ε q.1) tripleUltrafilter.1 (𝓝 0)) (m : ∀ n, Frame.Scales (w n) (F n) (M n)) (below : ∀ n, Below (Y.all.rich H) h c (w n) (F n) E)
    (reg : ∀ n {a}, Dom (Y.all.rich H) ((26 * K) • h) a → w n * irreg (F n) a ≤ ε n) (field : ∀ n {a}, Dom (Y.all.rich H) (K • h) a → offField (M n) a < .ofReal (ε n))
    (kill : ∀ n (g : Deg H), g.1 ∈ D → ∀ a, (coh 0 (F n)).act a (a + g) (Y.all.of g 1) = 0) :
    ∃ (L : Model.Over.Flat (M ·.1)) (R : Rounding (Y.flat.all.axes H) {a | Dom (Y.flat.all.rich H) (K • h) a} L.mod), Model.Over.AreUniformlyThick tripleUltrafilter.1 (M ·.1) ∧ IsFine D (K • h) R.cx ∧
      (∀ a, Dom (Y.all.rich H) (K • h) a → Tendsto (fun q => w q.1 * (F q.1).obj.chi a) tripleUltrafilter.1 (𝓝 (R.cx.obj.chi a))) ∧ Within h (coneLimitCostConstant d c) R.cx E := by
  have K0 : 0 < K := d.cast_add_one_pos.trans_le l
  have c0 := (below 0).nonneg; have w0 n := (below n).pos; have := size_nonneg h E; have := slope_pos d
  have bound {K a} (m : Dom (Y.all.rich H) (K • h) a) n : w n * len ((coh 0 (F n)).obj a) ≤ cost d K * (c * size h E) := by
    have := w0 n; have := cost_twist_constant_pos d K; grw [len_le_row, row_le am.nef m, mul_left_comm, (below n).size]
  have wide {a} (m : Dom (Y.all.rich H) (K • h) a) := m.of_le (y := 26 * K) am.nef (by linarith)
  have near n a (i : Dom (Y.all.rich H) (K • h) a) : w n * irreg (F n) a ≤ ε n ∧ NearEven (M n) a ⌈cost d K * (c * size h E) + 1⌉₊ (ε n) := ⟨reg n (wide i),
    nearEven_of_lt (field n i) ((ENNReal.ofReal_toReal ((m n).3 a)).ge.trans (ENNReal.ofReal_le_natCast.2 ((((m n).dim_eq a).trans_le (bound i n)).trans (by grw [← Nat.le_ceil]; simp))))⟩
  have thick := areThick (M := fun q : ℕ × ℕ × ℕ => M q.1) am t (fun _ => m _) (fun _ => below _) (fun _ => (ε0 _).le) zero fun q a i => near q.1 a (i.of_le am.nef l)
  obtain ⟨L⟩ := Model.Over.nonempty_flat (M := fun q => M q.1) big (fun a => let ⟨K, i⟩ := (am.eventually a).exists
    ⟨_, fun q => (ENNReal.ofReal_toReal ((m _).3 a)).ge.trans (ENNReal.ofReal_le_natCast.2 ((((m _).dim_eq a).trans_le (bound i _)).trans (Nat.le_ceil _)))⟩) thick
  obtain ⟨R⟩ := L.rounding (am.smul K0) fun 𝔸 _ a i => by
    have k n := (m n).gap_le fun p l => (le_div_iff₀' (w0 n)).2 (reg n ((i p l).congr (smul_smul ..) rfl))
    refine squeeze_zero (fun _ => (k _).1) (fun q => (k _).2.trans ?_) (mul_zero (defectConstantCost d) ▸ zero.const_mul _)
    rw [mul_left_comm, mul_div_cancel₀ _ (w0 _).ne']
  have kernels θ (i : θ ∈ Set.Ioc (0 : ℝ) 1) n (j : n ∈ range (d + 1)) : Kernels L.mod (n • h) ((θ / 2) • h) (c * (thinAt h θ E + θ * size h E)) := by
    obtain ⟨δ, δ0, nef⟩ := id am
    have p := half_pos i.1
    refine kernels_flat L (fun _ => (ε0 _).le) zero (fun q => (near q.1 _ (dom_row (v := 0) am.nef j l (.zero (by simpa using am.nef))).1).2) big (mul_pos p δ0)
      (am.smul p).nef fun q => ((m _).kernels (below _) i.1.le i.2 (.refl (am.smul i.1).nef) j).1.anti ((m _).3 _) ?_
    rw [show θ • h - ((θ / 2) • h + (θ / 2 * δ) • (convex P).polar H) = (θ / 2) • (h - δ • (convex P).polar H) by module]
    exact (Y.all.rich H).nef.smul_mem p.le nef
  have total {f : ℕ → ℝ} {y} (l : ∀ n ∈ range (d + 1), f n ≤ y) : ∑ n ∈ range (d + 1), f n ≤ (d + 1) * y := by simpa using sum_le_card_nsmul _ _ _ l
  have small : size h R.cx ≤ (d + 1) * (c * size h E) := (size_eq_sum ..).trans_le <| total fun n j =>
    (R.row_eq (dom_row (v := 0) am.nef j l (.zero (by simpa using am.nef))).1).trans_le <| le_of_tendsto' (L.tendsto_dim _) fun q => by
      have := w0 q.1
      grw [(m _).dim_eq, len_le_row, ← (below q.1).size, size_eq_sum, ← single_le_sum (fun _ _ => Tests.Mods.row_nonneg) j]
  refine ⟨L, R, thick, ⟨R.regular fun _ => id, R.isThick am l fun η p => ?_, R.isOver (fun a i => isOver_flat L (fun _ => (ε0 _).le) zero fun q => (near q.1 a i).2) ?_⟩,
    fun a i => ?_, ?_, fun θ i => ?_, fun θ i Z pos dom => ?_⟩
  · have two : Tendsto (fun θ : ℝ => 2 * θ) (𝓝[>] 0) (𝓝[>] 0) := by simpa using TendstoNhdsWithinIoi.const_mul (two_pos (α := ℝ)) (tendsto_id (x := 𝓝[>] (0 : ℝ)))
    filter_upwards [two.eventually (Ioc_mem_nhdsGT one_pos), two.eventually ((((t.tendsto am.nef).add
      ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const (size h E))).const_mul c).eventually_le_const (u := η) (by simpa))] with θ i le n j
    simpa only [mul_div_cancel_left₀ θ two_ne_zero] using (kernels _ i n j).mono le
  · intro Z mem a i b _ e
    obtain ⟨g, rfl⟩ := (Equiv.addLeft a).surjective b
    obtain rfl : Z = g.1 := add_left_cancel e
    have one := nonneg _ mem
    rw [← add_sub_cancel_left a g] at one
    refine (L.reach_mod (Y.flat.all.one one)).trans ?_
    rw [map_one, ← map_one Y.seq]
    refine tendsto_nhds_unique (L.tendsto_reach (s := 1) fun _ => Y.all.one one) (squeeze_zero (fun _ => Model.reach_nonneg) (fun q => ?_) zero)
    rw [(m _).reach_eq, add_sub_cancel_left, Pi.one_apply, kill _ g mem]
    simpa using (ε0 _).le
  · rw [R.chi_eq i]
    refine (L.tendsto_dim a).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun q => (dist_comm ..).trans_le ?_) zero)
    have := w0 q.1
    change |w q.1 * (F q.1).obj.chi a - _| ≤ _
    grw [(m _).dim_eq, ← mul_sub, abs_mul, abs_of_pos this, abs_chi_le, (near _ a i).1]
  · grw [small, coneLimitCostConstant, ← sub_nonneg]; ring_nf; positivity
  · have := thin_nonneg (injective Y H) h (θ • h) E; have := i.1
    grw [R.thinAt_le am l (half_pos i.1).le (by linarith [i.2]) (by positivity) (kernels θ i), small, coneLimitCostConstant, ← sub_nonneg]; ring_nf; positivity
  have := loss_nonneg h Z (Y.all.of Z 1) E; have := i.1
  refine (loss_eq_sum ..).trans_le ((total (y := c * (along h Z E + θ * size h E)) fun n j => ?_).trans (by rw [coneLimitCostConstant, ← sub_nonneg]; ring_nf; positivity))
  obtain ⟨a, b⟩ := dom_row am.nef j l (dom.of_le am.nef i.2)
  rw [← add_sub_cancel_left (n • h) Z] at pos
  have e := L.reach_mod (Y.flat.all.one pos)
  rw [map_one, ← map_one Y.seq, reach, add_sub_cancel_left, ← gauge_eq, ← erank_eq] at e
  rw [R.lossAt_eq a b, e]
  exact le_of_tendsto' (((L.tendsto_dim _).add (L.tendsto_dim _)).sub ((L.tendsto_reach (s := 1) fun _ => Y.all.one pos).const_mul 2))
    fun q => ((m _).loss_le j Z 1).trans ((below _).loss _ i.1.le i.2 dom)

end FormsAsCovers.Summit.Robustness.Exact
