import Gln.GaussianModel.SteinbergRankThree.GaussPoints.PeriodicPointCount.SimpleZeros
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.OrderCalculus.IsolatedZeroTubes
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Uniqueness.FibreCellsPackings

noncomputable section
namespace SteinbergRankThree.Gauss.Count
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Finset Fibre
open scoped NNReal ENNReal

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓜 : Model W σ} {R : 𝓜.S.Laws} {δ δ' : ℝ} {V : Set Gt}

theorem Sparse.anti {s t} (h : Sparse V t) (l : s ⊆ t) : Sparse V s := fun y m g v i => h y (l m) g v (l i)

def usual (x : Place W σ) (V : Set Gt) : Filter (ℕ × G × CMPoint) :=
  .comk (fun T => ∃ C, ∀ᶠ n in atTop, ∀ t, Sparse V t → (∀ y ∈ t, ∃ γ, Periodic x.𝒟.emb x.s n γ y ∧ (n, γ, y) ∈ T) → #t ≤ C * (x.p : ℝ) ^ (3 * n))
    ⟨0, .of_forall (by simp +contextual [eq_empty_iff_forall_notMem])⟩
    (fun _ ⟨C, h⟩ _ l => ⟨C, h.mono fun _ h t s k => h t s fun y m => (k y m).imp fun _ => .imp_right (@l _)⟩) fun T ⟨C, h⟩ _ ⟨D, k⟩ => ⟨C + D, by
      classical
      filter_upwards [h, k] with n h k t s all
      rw [← t.card_filter_add_card_filter_not fun y => ∃ γ, Periodic x.𝒟.emb x.s n γ y ∧ (n, γ, y) ∈ T, Nat.cast_add, add_mul]
      exact add_le_add (h _ (s.anti (filter_subset ..)) (by simp)) (k _ (s.anti (filter_subset ..)) (by grind))⟩

variable {x : Place W σ} {P : ℕ × G × CMPoint → Prop}

theorem eventually_usual : (∀ᶠ q in usual x V, P q) ↔
    ∃ C, ∀ᶠ n in atTop, ∀ t, Sparse V t → (∀ y ∈ t, ∃ γ, Periodic x.𝒟.emb x.s n γ y ∧ ¬P (n, γ, y)) → #t ≤ C * (x.p : ℝ) ^ (3 * n) := .rfl

theorem usual_of_forall (h : ∀ᶠ n in atTop, ∀ γ y, Periodic x.𝒟.emb x.s n γ y → P (n, γ, y)) : ∀ᶠ q in usual x V, P q :=
  eventually_usual.2 ⟨0, h.mono fun n h t _ k => by simp [show t = ∅ by grind]⟩

theorem steady_of_translates {𝓢 : Setting 𝓜 x} {l : Filter 𝓢.B.Rat} {A A'} {O : Set Gt} (s : Steady l A' δ') (c : IsCompact O)
    (h : ∀ (z : 𝓢.B.Pt) y, z.gap y A ≤ δ → ∃ u ∈ O, (z.move 𝓢.ρ u).gap y A' ≤ δ') : Steady l A δ := fun ⟨C, Y⟩ ε e => by
  have third : 0 < ε / 3 := by positivity
  obtain ⟨N, -, fin, cover⟩ := (c.image (f := fun u => 𝓢.ρ.toAction u⁻¹ C) ((𝓢.ρ.toAction.continuous C).comp continuous_inv)).finite_cover_balls third
  filter_upwards [fin.eventually_all.2 fun D _ => s (D, Y) _ third] with y s z z' near le
  obtain ⟨u, m, near⟩ := h z y near
  obtain ⟨D, i, d : dist (𝓢.ρ.toAction u⁻¹ C) D < _⟩ := Set.mem_iUnion₂.1 (cover ⟨u, m, rfl⟩)
  rw [← (𝓢.ρ.toAction u).dist_eq, Action.apply_inv_apply] at d
  have k : z'.type (𝓢.ρ.toAction u D, Y) ≤ z.type (𝓢.ρ.toAction u D, Y) + ε / 3 :=
    s D i (z.move 𝓢.ρ u) (z'.move 𝓢.ρ u) near fun t => le (𝓢.ρ.toAction u t.1, t.2)
  linarith [(abs_le.1 (z.abs_type_sub C (𝓢.ρ.toAction u D) Y)).1, (abs_le.1 (z'.abs_type_sub C (𝓢.ρ.toAction u D) Y)).2]

theorem excess_lt_add_of_ord_ne_zero {𝓢 : Setting 𝓜 x} {w : 𝓢.B.Arc} {y y' : 𝓢.B.Rat} {A} (a : w.ord δ A (y.x A) ≠ 0) (b : w.ord δ' A (y'.x A) ≠ 0) :
    exc (y.x A) (y'.x A) < δ + δ' := by
  rw [← w.centre.j.excess_hom_eq]
  exact (excess_triangle₄ _ (w.centre.x A) _).trans_lt (add_lt_add (Arc.ord_ne_zero.1 a) ((w.centre.gap_swap ..).trans_lt (Arc.ord_ne_zero.1 b)))

theorem Kernel.eventually_steady (k : Kernel R) (sep : 𝓜.Separated) {O : Set G} (c : IsCompact O) (v : V ∈ 𝓝 1) (lt : δ < k.a / 2) :
    ∀ᶠ x in sound W σ, ∀ (𝓢 : Setting 𝓜 x) (_ : Multiplicity 𝓢.V), Steady (map (𝓢.cm ·.2.2) (usual x V ⊓ 𝓟 {q | q.2.1 ∈ O})) (𝓢.old k.B) δ := by
  have a := k.pos
  obtain ⟨d⟩ := k.nonempty_diagonal (ε := k.a / 100) (by positivity)
  let f (γ : G) := tr 𝓜 (G.toGt γ) k.B
  have cont : Continuous f := ((tr 𝓜).continuous _).comp G.isOpenEmbedding_toGt.continuous
  obtain ⟨N, -, cover⟩ := c.elim_nhds_subcover (fun g => {γ | dist (f γ) (f g) ≤ k.a / 100}) fun g _ =>
    cont.tendsto g (Metric.closedBall_mem_nhds _ (by positivity))
  choose U u zeros using fun g => d.exists_zeros (G.toGt g)
  obtain ⟨k', fine, sep⟩ := exists_separating R sep (inter_mem v ((biInter_finset_mem N).2 fun g _ => u g))
  choose! C C' zeros using fun g (m : g ∈ N) => zeros g k' fun _ i => Set.mem_iInter₂.1 (fine i).2 g m
  obtain ⟨D, -, slow⟩ := exists_plain d.isSlim (d.pos.trans_le d.le_excess_top)
  have a' := k'.pos
  filter_upwards [sep, (eventually_all_finset N).2 zeros,
    k.eventually_translate ⟨{k'.B}, isCompact_singleton, by simp [k'.isSlim], k'.a / 20, by positivity⟩] with x sep zeros move 𝓢 M
  refine steady_of_translates (O := k.O) (fun t ε e => ?_) k.compact fun z y l => (move 𝓢 z y (l.trans_lt lt)).imp fun _ h => ⟨h.1, h.2 _ rfl⟩
  suffices ∀ g ∈ N, ∀ᶠ q in usual x V, dist (f q.2.1) (f g) ≤ k.a / 100 →
      ∀ z z' : 𝓢.B.Pt, z.gap (𝓢.cm q.2.2) (𝓢.old k'.B) ≤ k'.a / 20 → z.type ≤ z'.type → z'.type t ≤ z.type t + ε from
    eventually_map.2 <| eventually_inf_principal.2 <| ((eventually_all_finset N).2 this).mono fun q h m =>
      let ⟨g, i, l⟩ := Set.mem_iUnion₂.1 (cover m); h g i l
  intro g m
  have fin : (plain 𝓢 k'.B).Finite 𝓢.V := by simpa [Action.one_apply] using k'.finite_plain 𝓢 1
  obtain ⟨E, fast⟩ := Within.of_finite (k.finite_plain 𝓢 (G.toGt g))
  obtain ⟨B, norm⟩ := Within.exists_norm 𝓢 (C g * (D + |E|))
  obtain ⟨L, card⟩ := (𝓢.hasCells M).exists_card_le (I := CMPoint) (δ := k'.a / 20) (δ' := k'.a / 10) 𝓢.hasPackings fin
    (fun _ => k'.isOrder 𝓢 (by linarith) _) (by linarith) t e B
  refine eventually_usual.2 ⟨L, (zeros g m).mono fun n zeros s sparse bad => ?_⟩
  push Not at bad
  choose! γ per close bad using bad
  obtain ⟨e, o, zeros⟩ := zeros 𝓢 0
  simp only [zpow_zero, OneMemClass.coe_one, 𝓜.act.one_apply] at o zeros
  have q : (1 : ℝ) ≤ x.p ^ (3 * n) := one_le_pow₀ (mod_cast x.prime.out.one_le)
  let τ : ℝ≥0 := ⟨((x.p : ℝ) ^ (3 * n))⁻¹, by positivity⟩
  have w := (((slow 𝓢 (x.frobenius ^ n).1).add (fast.mono ((le_abs_self E).trans (le_mul_of_one_le_right (abs_nonneg E) q)))).smul (C g)).smul τ
  rw [x.exp_frobenius, show (τ : ℝ) * _ = C g * (D + |E|) by change _⁻¹ * _ = _; field_simp] at w
  rw [mul_comm, ← inv_mul_le_iff₀ (by positivity)]
  refine card s 𝓢.cm τ _ _ ⟨inv_pos.2 (one_pos.trans_le q), inv_le_one_of_one_le₀ q⟩ w.1 ((fin.smul (C' g)).smul τ) (norm _ w)
    ⟨τ • e, fun y => τ • C' g • (·.ord (k'.a / 5) (𝓢.old k'.B) ((𝓢.cm y).x (𝓢.old k'.B))), o.smul τ, fun y i y' j ne => ?_, fun y i => ?_⟩ bad
  · refine inf_eq_zero_iff.2 fun w b => by_contra fun a => ?_
    simp only [Pi.smul_apply] at a b
    have one := mem_of_mem_nhds integral_mem
    obtain ⟨u, v, eq⟩ := sep 𝓢 (per y i).1 (per y' j).1 1 one 1 one <| by
      rw [one_smul, one_smul]
      exact (excess_lt_add_of_ord_ne_zero (right_ne_zero_of_smul (right_ne_zero_of_smul a)) (right_ne_zero_of_smul (right_ne_zero_of_smul b))).le.trans (by linarith)
    rw [one_smul, one_smul] at eq
    exact ne ((sparse y i u v.1 (eq ▸ j)).symm.trans eq)
  refine ⟨((k'.isOrder 𝓢 (by linarith) _).smul _).smul τ, fun w => mul_le_mul' le_rfl ?_,
    fun w ne => mul_le_mul' le_rfl (zeros (per y i) (close y i) w (right_ne_zero_of_smul (a := τ) ne)).2⟩
  exact (eq_or_ne _ 0).elim (fun z => z.trans_le bot_le) fun ne => (zeros (per y i) (close y i) w ne).1

end SteinbergRankThree.Gauss.Count
