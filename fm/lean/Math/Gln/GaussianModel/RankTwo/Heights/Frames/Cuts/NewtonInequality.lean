import Gln.GaussianModel.RankTwo.Heights.Frames.Cuts.GeneratingSubsystems
import Gln.GaussianModel.RankTwo.Foundations.Cuts.NewtonInequalityAtDepth

noncomputable section
namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Set ValuedField Points Cuts

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E}
  {X : Sys (Fun E)} {V V' : Multiset Member} {n : ℕ} {i : Fin 2} {η θ c δ D w ε : ℝ} {T : Set Site}

namespace Cuts

theorem inf_sup_source {L : Lin} [Tensor L] {N A B : L.Sub Unit} (n : On T N) (a : On T A) (b : On Tᶜ B) : N ⊓ (N ⊓ A ⊔ B) = N ⊓ (A ⊔ B) := by
  simpa using RankTwoForms.inf_inf_sup n a (Class.top _) b

variable (S j) in
theorem exists_block (s) (c : T.Countable) : ∃ (B : _) (U : Set Site), U.Countable ∧ Disjoint T U ∧ On U B ∧ sys ⊤ B = prod S j s := by
  obtain ⟨N, B, U, u, d, -, b, e⟩ := (prod S j s).exists_off c
  obtain rfl : N = ⊤ := eq_of_le_of_rk_le le_top (by simpa using (congrArg Sys.size e).ge)
  exact ⟨B, U, u, d, b, e⟩

variable (S j) in
theorem exists_count (v : Plain δ δ (Pi.single i D) V) (d : 0 < D) (p : 0 ≤ w) : ∃ n : ℕ, n * (prod S j V).rank * D ∈ Icc (w - δ) w := by
  have r : 0 < (prod S j V).rank * D := by rw [rank_prod]; positivity
  have : (prod S j V).rank * D ≤ δ := by
    have h := (v.le_sum i).trans (Multiset.sum_le_card_nsmul _ δ (Multiset.forall_mem_map_iff.2 fun m u => v.scale_le m u i))
    have k : (V.card : ℝ) + 1 ≤ 2 ^ V.card := mod_cast Nat.lt_two_pow_self
    rw [rank_prod, inv_pow, inv_mul_le_iff₀ (by positivity)]
    simp at h; nlinarith [v.nonneg]
  refine ⟨⌊w / ((prod S j V).rank * D)⌋₊, ?_, ?_⟩
  · linarith [(div_lt_iff₀ r).1 (Nat.lt_floor_add_one (w / ((prod S j V).rank * D)))]
  · rw [mul_assoc, ← le_div_iff₀ r]; exact Nat.floor_le (by positivity)

variable [Complete E] [IsRich E]

theorem exists_rep (x : X.Over (surface S j).const (surface S j).field) (c : T.Countable) :
    ∃ (N A : _) (U : Set Site), U.Countable ∧ Disjoint T U ∧ On U N ∧ On U A ∧ sys (Fun.const E N) A = X := by
  obtain ⟨N, A, U, u, d, n, a, rfl⟩ := X.exists_off c
  obtain ⟨N, -, rfl⟩ := surface_const S j ▸ (Sys.over_sys.1 x).1
  exact ⟨N, A, U, u, d, by simpa using n, a, rfl⟩

theorem exists_blade (x : X.Over (surface S j).const (surface S j).field) (V) : ∃ U T N A B g, Blade X (prod S j V) U T N A B g ∧ U.Countable ∧ T.Countable := by
  obtain ⟨N, A, U, u, -, n, a, e⟩ := exists_rep x countable_empty
  obtain ⟨B, T, t, d, b, f⟩ := exists_block S j V u
  obtain ⟨g, h, -⟩ := exists_spare ℕ u t u d
  exact ⟨U, T, N, A, B, g, ⟨h, n, a, b, e, f⟩, u, t⟩

end Cuts

namespace Legs
variable [Complete E] [IsRich E] {𝓛 : Legs S j}

theorem Cuttable.widens (h : 𝓛.Cuttable η η θ n X (prod S j V)) (x : X.Over (surface S j).const (surface S j).field) (p : 0 < θ) (e0 : 0 ≤ η)
    (l : n * (prod S j V).rank ∈ Icc ((1 - 2 * η) * c) c) : 𝓛.Widens θ (4 * η) c V X := by
  obtain ⟨U, T, N, A, B, g, b, cU, cT⟩ := exists_blade x V
  obtain ⟨J, le, o, share, good⟩ := h b
  replace o := o _ (On.inl b.source) (Class.sup _ (On.inl b.kernel) (On.inr b.blade))
  refine (good.of_le (by linarith)).mono fun u gen Y y Z r ξ μ m0 z bal => ?_
  obtain ⟨A', a, oa⟩ := 𝓛.exists_values_on u (Sys.over_sys.1 (b.left ▸ x)).2.1 b.kernel
  obtain ⟨B', v, ov⟩ := 𝓛.exists_values_on u (Sys.over_sys.1 (b.right ▸ over_prod S j V)).2.1 b.blade
  have := a.hasLim; have := v.hasLim
  have ra := b.left ▸ a.reduces N
  have rv : 𝓛.Reduces u (prod S j V) (sampledSystem₂ ⊤ B') := by simpa [b.right] using v.reduces ⊤
  have x0 := x.pos; have v0 := (over_prod S j V).pos
  have c0 : 0 ≤ c := le_trans (by positivity) l.2
  have ka := ra.isLattice.hasRank Huge.w_mem; have kv := rv.isLattice.hasRank Huge.w_mem
  have mean {Z : Samp 𝓛.K 𝓛.Q.P} {r} (h : Z.HasRank 𝓛.Q.w r) : 𝓛.Q.w Z.rank = r := by
    have := Z.surplus_sub_shortfall 𝓛.Q.w r
    rw [h.le, h.ge, Weight.IsMean.mass_eq] at this; linarith
  have r0 : 0 ≤ r := mean z ▸ 𝓛.Q.w.nonneg (fun _ => exc_nonneg ..)
  replace bal := (((𝓛.reduces_plain u V).close rv).mul_left Z).balancedAt bal
  refine ((ra.close y).mul_left Z).balancedAt ?_
  have k := b.toSpare.newton_hullAt (J := lat (𝓛.emb u J)) cU cT ((𝓛.emb u).on b.source) oa (Class.top _) ov (by have := (𝓛.emb u).on o; sites)
    (lat_mono (le_inf ((𝓛.emb u).mono le) le_top)) (by simp) ka.le kv.le z.le (.range n) θ 0 μ
  have rel := (𝓛.Q.w.shareAt_le_share θ (lat_mono ((𝓛.emb u).mono le)) fun z => A' z ⊔ B' z).trans_eq (by rw [span_lat, (a.sup v).share_emb Huge.w_mem])
  have gen := (gen.share a).trans (𝓛.Q.w.shareAt_mono le_rfl (Z := cut g (lat (𝓛.emb u J)) (.range n) (lat (𝓛.emb u N))) (by
    rw [SitedFieldEmbedding.map_cut]; exact le_cut_iff.2 ⟨lat_mono cut_le, fun k m => (lat_mono (cut_le_act m)).trans (move_lat ..).ge⟩) cut_le A')
  have top := ((Z * sampledSystem₂ ⊤ B').hullAt_le_hull 𝓛.Q.w θ μ).trans (Samp.hull_le_mul ..)
  rw [← Sys.rank_sys, b.left] at gen
  simp only [Samp.BalancedAt, mean (z.mul kv), mean (z.mul ka)] at bal top ⊢
  simp only [rk_top, Nat.card_unique, Nat.cast_one, div_one, one_pow, Finset.card_range, zero_add, inf_top_eq, Weight.IsMean.mass_eq, mul_comm _ Z] at k
  have up := (Z * sampledSystem₂ (𝓛.emb u N) A').hullAt_mono 𝓛.Q.w (le_refl θ) (mul_le_mul_of_nonneg_right l.2 m0)
  have low : 0 ≤ Z.hullAt 𝓛.Q.w θ 0 := Weight.hullAt_nonneg ..
  have := sub_nonneg.2 l.2
  have x : 0 ≤ ξ * (μ * r) := nonneg_of_mul_nonneg_left (by linarith only [bal, top]) v0
  linear_combination k + up + X.rank * low + X.rank * (n : ℝ) * bal + r * (n : ℝ) * (prod S j V).rank * μ * gen + r * (n : ℝ) * μ * (rel + share) +
    X.rank * r * μ * (l.1 + 2 * η * l.2) + X.rank * (c - (n : ℝ) * (prod S j V).rank) * x

theorem Widens.add (h : 𝓛.Widens θ η c V X) (x : X.Over (surface S j).const (surface S j).field) (p : 0 < θ) (c0 : 0 ≤ c) (V') :
    𝓛.Widens θ η c (V' + V) (prod S j V' * X) := Likely.mono h fun u h Y y Z r ξ μ m z bal => by
  obtain ⟨Y', y'⟩ := 𝓛.exists_reduces u x
  have k := (𝓛.isLattice_plain u V').hasRank Huge.w_mem
  refine ((((𝓛.reduces_plain u V').mul y').close y).mul_left Z).balancedAt ?_
  rw [Huge.plain_add] at bal
  rw [← mul_assoc, mul_comm Z] at bal ⊢
  exact h Y' y' _ _ ξ μ m (k.mul z) bal

theorem _root_.RankTwoForms.Heights.Plain.exists_isBlock (v : Plain δ δ (Pi.single i D) V) (l : 2 * δ ≤ ε) :
    ∃ s t, V = s + t ∧ IsBlock i ε D t ∧ Degrees S j (fun _ => ε) (prod S j s) := by
  obtain ⟨t, e, h⟩ := v.directions
  have : δ ≤ ε := by linarith [v.nonneg]
  exact ⟨t i.rev, t i, by fin_cases i <;> simp [e, add_comm], ⟨by simpa using (h i).1.mono l this, (h i).2.trans this⟩, (h _).1.degrees.mono (by simpa)⟩

theorem widens_of_cuttable {a H} (v : IsBlock i δ D V) (x : X.Over (surface S j).const (surface S j).field) (e0 : 0 < η) (e1 : η ≤ 1 / 2) (h0 : 0 < H) (d0 : 0 < D)
    (l : η * H ≤ a) (d : δ ≤ η / 4 * (η * H)) (h : ∀ n : ℕ, n * (prod S j V).rank * D ≤ (1 - η / 2 / 2) * a →
      𝓛.Cuttable (η / 4) (η / 2 / 2) (η / 2 / 2 * H) n X (prod S j V)) (V') : 𝓛.Widens (η * H) η (a / D) (V' + V) (prod S j V' * X) := by
  have p := mul_pos e0 h0
  have a0 := p.trans_le l
  obtain ⟨n, m⟩ := exists_count S j v.toPlain d0 (mul_nonneg (by linarith : 0 ≤ 1 - η / 2 / 2) a0.le)
  have := ((h n m.2).mono (θ' := η * H) (η' := η / 4) (by positivity) (by linarith) (by linarith)).widens (c := a / D) x p (by positivity)
    ⟨by rw [← mul_div_assoc, div_le_iff₀ d0]; linear_combination m.1 + d + η / 4 * l, by rw [le_div_iff₀ d0]; linarith [m.2, mul_pos e0 a0]⟩
  rw [mul_div_cancel₀ _ four_ne_zero] at this
  exact this.add x p (by positivity) V'

theorem hasWidths (b : 𝓛.HasBases) : 𝓛.HasWidths where
  plain := ((𝓛.cuttable_mul_prod b).half.half.slack 8 1).mono fun η ζ e0 e1 z0 _ ⟨ξ, x0, zx, xe, z8, cut⟩ H σ m A hA => by
    have s0 := m.1; have h0 := s0.trans_le m.2
    obtain ⟨d, cut, ⟨d0, d1⟩, -, d2⟩ := ((cut H σ m A (le_trans (by gcongr) hA) (min (η / 4) (η * σ / 4)) (by positivity)).and
      ((small (ε := η / 4 * (η * H))).and (small (ε := η * σ / 4)))).exists
    filter_upwards [small (half_pos d0)] with δ ⟨_, l⟩ i a u s V h v
    obtain ⟨V', V, rfl, v, k⟩ := v.exists_isBlock (S := S) (j := j) (ε := d) (by linarith)
    obtain ⟨t, e, h⟩ := h.directions
    have : 8 * ζ * σ ≤ ξ * σ := by gcongr; linarith
    have := mul_pos z0 s0
    obtain ⟨T, under, cut⟩ := cut i a ⟨by linarith [u.1, mul_pos e0 h0], u.2⟩ (t i) V (by simpa using (h i).1.mono (ζ' := ξ * σ) (δ' := d) (by linarith) (by linarith))
      ((h i).2.trans (by linarith)) v
    have : 0 ≤ a / A := div_nonneg ((mul_pos e0 h0).le.trans u.1) ((div_pos h0 z0).le.trans hA)
    have o := under.over.mul (over_prod S j (t i))
    refine ⟨_, ((h i.rev).1.degrees.mul (k.mul under.degrees)).mono fun _ => ?_, Likely.mono
      (widens_of_cuttable v o e0 e1 h0 ((div_pos h0 z0).trans_le hA) u.1 d1 (fun n w => (cut n w).of_le (min_le_left ..)) V') fun u w Y y Z r ξ μ m z bal => ?_⟩
    · simp only [single_rev, Pi.single_zero, Pi.zero_apply]; nlinarith [min_le_right (η / 4) (η * σ / 4)]
    obtain ⟨Y', y'⟩ := 𝓛.exists_reduces u (k.over.mul o)
    rw [show prod S j (t i.rev) * (prod S j V' * T) * prod S j s = prod S j V' * (T * prod S j (t i)) * prod S j (t i.rev + t i.rev) by
      rw [show s = t i + t i.rev by fin_cases i <;> simp [e, add_comm], prod_add, prod_add]; ac_rfl] at y
    exact (((y'.mul (𝓛.reduces_plain u _)).close y).mul_left Z).balancedAt (mul_assoc Z .. ▸ (𝓛.isLattice_plain u _).balancedAt (w Y' y' Z r ξ μ m z bal))
  thin := 𝓛.cuttable_thin.half.half.mono fun η ζ e0 e1 z0 _ cut H h0 τ t0 z p A hA => by
    obtain ⟨d, cut, ⟨d0, d1⟩, -, d2⟩ := ((cut H h0 τ t0 A hA (η / 4) (by positivity)).and ((small (ε := η / 4 * (η * H))).and (small (half_pos p)))).exists
    obtain ⟨y, y0, _⟩ := b d d0 d d0
    filter_upwards [small (half_pos d0), small y0] with δ ⟨q, l⟩ ⟨_, ly⟩ i a u X V x under v
    obtain ⟨V', V, rfl, v, k⟩ := v.exists_isBlock (S := S) (j := j) (ε := d) (by linarith)
    obtain ⟨O, cut, base⟩ := (((cut δ q i a ⟨by linarith [u.1, mul_pos e0 h0], u.2⟩ X V x (under.mono (by linarith) fun _ => le_rfl) v).filter_mono (𝓛.antitone_first_parameter ly)).and
      (𝓛.eventually_isBaseAt ∅)).exists
    exact ⟨_, (k.mul base.isUpperBaseAt_of_isBaseAt.degrees).mono fun _ => by linarith, (mul_assoc _ _ X).symm ▸
      widens_of_cuttable v (base.over.mul under.over) e0 e1 h0 ((div_pos h0 z0).trans_le hA) u.1 d1 cut V'⟩

theorem Cuttable.everywhere (h : 𝓛.Cuttable η η θ n X (prod S j V)) (x : X.Over (surface S j).const (surface S j).field) (p : 0 < θ) :
    𝓛.Likely η fun u => ∀ N M : Space 𝓛.K 𝓛.Q.P, N.Valid → M.Valid → 𝓛.Reduces u X N.toSample₂ → 𝓛.Reduces u (prod S j V) M.toSample₂ →
      Disjoint N.sites M.sites → ∀ T : Set Site, T.Countable → ∃ (U : Set Site) (J : _) (g : ℕ → _), U.Countable ∧ Disjoint T U ∧
        Spare (N.sites ∪ U) M.sites g ∧ (∀ k, Disjoint T (g k '' M.sites)) ∧ J ≤ N.source ∧ On (N.sites ∪ U ∪ M.sites) J ∧
        (∀ v ∈ 𝓛.means, v.share (N * M).kernel J ≤ η * (N * M).rank) ∧ (1 - η) * θ ≤ N.share 𝓛.Q.w (fun _ => θ) (lat (cut g J (.range n) N.source)) := by
  obtain ⟨U, T, C, A, B, g, b, cU, cT⟩ := exists_blade x V
  obtain ⟨J, le, o, share, good⟩ := h b
  refine good.mono fun u gen N M vn vm rn rm d W cW => ?_
  have r := Huge.Holds.rank_eq ⟨vn, rn.isLattice⟩; have r' := Huge.Holds.rank_eq ⟨vm, rm.isLattice⟩
  have rep {C A} {N : Space 𝓛.K 𝓛.Q.P} (n : N.Valid) (h : 𝓛.Reduces u (sys (Fun.const E C) A) N.toSample₂) :
      ∃ a, 𝓛.emb u (perm a C) = N.source ∧ 𝓛.Values u (perm a (Fun.const E C ⊓ A)) fun z => N.source ⊓ N.kernel z := by
    obtain ⟨A', v, e⟩ := Huge.reduces_iff.1 h
    have := v.hasLim; have := n.hasLim
    obtain ⟨a, e, f⟩ := sample_eq_iff.1 e
    exact ⟨a, by rw [SitedFieldEmbedding.map_perm, e], by simpa only [f] using ((Huge.Values.const C).inf v).perm a⟩
  obtain ⟨⟨a, ea, va⟩, c, ec, vc⟩ := And.intro (rep vn (b.left ▸ rn)) (rep (C := ⊤) (A := B) vm (by simpa [b.right]))
  replace vc : 𝓛.Values u (perm c B) M.kernel := by simpa [← ec] using vc
  obtain ⟨π, off, eq⟩ := exists_move (U := fun k => cond k U T) (V := fun k => cond k N.sites M.sites) (fun k => cond k a c) (by simp [*]) b.disjoint d cU (cW.union vm.countable)
  replace off : ∀ s ∈ U, π s ∈ W ∪ M.sites → π s ∈ N.sites := fun s m n => by simpa [m, b.disjoint.notMem_of_mem_left m] using off s m n
  replace eq := And.intro (eq true) (eq false)
  dsimp only [cond] at eq
  have oc := on_of_values vc vm.countable vm.kernel_on
  rw [← perm_eq eq.1 b.source ((𝓛.emb u).on_iff.1 (ea ▸ vn.source_on)) rfl] at ea
  rw [← perm_eq eq.1 (Class.inf _ ((Fun.const E).on b.source) b.kernel) (on_of_values va vn.countable fun z => Class.inf _ vn.source_on (vn.kernel_on z)) rfl] at va
  rw [← perm_eq eq.2 b.blade oc rfl] at vc
  rw [on_perm] at oc
  replace o := o _ (On.inl b.source) (Class.sup _ (On.inl b.kernel) (On.inr (On.inter b.blade oc)))
  have c' := (cU.image π).mono (sdiff_subset (t := N.sites))
  have i (s) (m : s ∈ U) : π s ∈ N.sites ∪ π '' U \ N.sites := by simp [m]
  have i' (s) (m : s ∈ T ∩ c ⁻¹' M.sites) : π s ∈ M.sites := eq.2 s m ▸ m.2
  have far : Disjoint (W ∪ M.sites) (π '' U \ N.sites) := disjoint_right.2 fun _ ⟨⟨s, m, e⟩, n⟩ k => n (e ▸ off s m (e ▸ k))
  obtain ⟨g', spare, avoid⟩ := exists_spare ℕ (vn.countable.union c') vm.countable cW (d.union_left (far.symm.mono_right subset_union_right))
  obtain ⟨ρ, fix, conj⟩ := (b.toCopies.mono subset_rfl (inter_subset_left (t := c ⁻¹' M.sites))).exists_perm (g' := fun k => π⁻¹ * g' k * π)
    ⟨fun k s m => by simp [spare.fix k _ (i s m)], b.disjoint.mono_right inter_subset_left, fun k l n => disjoint_image_image fun s m t m' e =>
      (spare.pairwise n).ne_of_mem ⟨_, i' s m, rfl⟩ ⟨_, i' t m', rfl⟩ (by simpa using e)⟩ cU (cT.mono inter_subset_left)
  refine ⟨_, 𝓛.emb u (perm π J), g', c', far.mono_left subset_union_left, spare, avoid, ea ▸ (𝓛.emb u).mono ((perm π).mono le),
    (𝓛.emb u).on (On.mono (On.image o π) (image_subset_iff.2 fun s m => m.imp (i s) (i' s))), fun v m => ?_, ?_⟩
  · refine le_trans (b := v.share (fun z => N.source ⊓ N.kernel z ⊔ M.kernel z) (𝓛.emb u (perm π J)))
      (v.mono fun z => by simp only [Space.mul_kernel]; gcongr; exact inf_le_right) (((va.sup vc).share_emb m _).trans_le ?_)
    rw [SitedFieldEmbedding.map_perm, ← Hom.map_sup, Emb.excess_hom_eq, excess_eq_rank_sub_rank_inf₂, ← inf_of_le_left ((Fun.const E).mono le), inf_assoc,
      inf_sup_source ((Fun.const E).on b.source) b.kernel (On.compl b.blade b.disjoint), ← inf_assoc, ← excess_eq_rank_sub_rank_inf₂, inf_of_le_left ((Fun.const E).mono le), Space.mul_rank, r, r']
    exact share
  have k := (gen.congr (A' := Fun.const E C ⊓ A) p (Sys.over_sys.1 (b.left ▸ x)).2.1 (by simp)).perm ρ
  rw [(on_iff cU).1 (Class.inf _ ((Fun.const E).on b.source) b.kernel) ρ fix, (on_iff cU).1 b.source ρ fix] at k
  replace k := (k.perm π).share va
  rw [show perm π (perm ρ (cut g J (.range n) C)) = cut g' (perm π J) (.range n) (perm π C) by
    simp only [cut_eq, Hom.map_inf, Hom.map_finsetInf, conj _ o, (on_iff cU).1 b.source ρ fix]; simp [perm_mul],
    ← va.share_emb Huge.w_mem, SitedFieldEmbedding.map_cut, ea, Weight.shareAt, Weight.lenShare_vanish_inf (M := N.lat) _ ((lat_mono cut_le).trans inf_le_left) inf_le_left,
    Weight.share_inf_kernel _ le_rfl, vn.mean_share, le_div_iff₀ p] at k
  rw [Space.share, le_div_iff₀ vn.rank_pos]
  linarith

theorem hasCuts (𝓛 : Legs S j) : 𝓛.HasCuts := (𝓛.cuttable_plain.half.and (moderate_le 2 1)).mono fun η ζ e0 e1 z0 _ ⟨cut, l⟩ H τ ⟨t0, t1⟩ r hr A hA => by
  have h0 := pos_of_mul_pos_right (t0.trans_le t1) z0.le
  have p := mul_pos e0 h0
  filter_upwards [cut H τ ⟨t0, by nlinarith⟩ r hr A hA η e0] with z cut y y0
  filter_upwards [cut y y0, small (ε := η / 2 * (η * H))] with δ cut ⟨_, d⟩ i a u s V h seed across v
  have a0 := p.trans_le u.1
  obtain ⟨n, m⟩ := exists_count S j v.toPlain ((div_pos h0 z0).trans_le hA) (mul_nonneg (by linarith : 0 ≤ 1 - η / 2) a0.le)
  filter_upwards [cut i a ⟨by linarith [u.1], u.2⟩ s V h seed across v, 𝓛.eventually_isBaseAt ∅] with O cut base
  refine (((cut n m.2).mono (θ' := H) (η' := η) (by positivity) (by nlinarith) (by linarith)).everywhere (base.over.mul (over_prod ..)) h0).mono
    fun _ h N M vn vm rn rm dis T t => ?_
  obtain ⟨U, J, g, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := h N M vn vm rn rm dis T t
  refine ⟨U, J, g, n, h₁, h₂, h₃, h₄, h₅, h₆, h₇, ?_, h₈⟩
  rw [Huge.Holds.rank_eq ⟨vm, rm.isLattice⟩]
  exact ⟨by linear_combination m.1 + d + η / 2 * u.1, by linarith [m.2, mul_pos e0 a0]⟩

end Legs
end RankTwoForms.Heights
