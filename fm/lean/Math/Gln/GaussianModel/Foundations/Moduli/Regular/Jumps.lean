import Gln.GaussianModel.Foundations.Moduli.Regular.Limit

noncomputable section
namespace GaussianFoundations.Moduli.Regular
open Lin.Sub Sheaf Places Filter Topology Set MeasureTheory Rules GaussianFoundations.Flow Graphs

variable {L Ω : Lin} [World L] [Sheaves L] [Places L] [Tensor Ω] {ι : Type} [Finite ι] {B X Y : L.Sub ι} {ε r : ℝ}

section
variable {Z : Flow} (c : Curve L Z)

theorem excMod_thin (a : c.Alg B) (hε : 0 < ε) :
    ∃ δ > 0, ∀ {z α}, Thin δ z α → ∀ᶠ y : c.Point in c.generic, excMod (y.graph α) B (y (c.tr z B)) ≤ ε * mass α := by
  obtain ⟨δ, p, h⟩ := c.exists_drift_le a hε
  refine ⟨δ / 2, half_pos p, fun {z α} t => ?_⟩
  replace t := t.shift z⁻¹
  rw [mul_inv_cancel] at t
  filter_upwards [Curve.fine, c.eventually_smul (c.excMod_graph_le a a t.1 fun σ n =>
    h _ (by rw [← dist_inv_inv, inv_inv, inv_one]; linarith [t.3 n.ne']) _ (by linarith [t.2 σ]))] with y f k
  have := (excMod_congr (f.graph_shift z _) ..).ge.trans (k z)
  rwa [shift_shift, inv_mul_cancel, shift_one, integral_shift] at this

theorem thin_layer (a : c.Alg B) (b : Bdl B) (o : On c.σ.sitesᶜ B) (hε : 0 < ε) : ∃ δ > 0, ∀ {z α φ} (k), Thin δ z α → IsProfile φ →
    exc (c.σ.Γ k (sheaf B) ⊓ (c.K k φ).left ι) ((c.K k (φ + α)).left ι ⊔ (c.tr z B).right (Fin k)) ≤ ε * mass α := by
  refine (excMod_thin c a hε).imp fun δ h => ⟨h.1, fun {z α φ} k t p => ?_⟩
  have m := c.σ.const_Γ k (sheaf B)
  obtain ⟨y, h, f, d, d'⟩ := ((h.2 t).and (c.fine.and ((c.eventually_dom (c.alg_tr z a)).and (c.eventually_dom (c.alg_of_const m))))).exists
  have q := p.add t.1; have r := f.regular t.1
  have l := c.σ.vanLaws.layer (c.σ.dom_sheaf (c.reg_of_alg a) o) (y.const _) (y.on (c.on_tr z o)) (f.regular p) (f.regular q)
    (.of_forall (y.graph_mono (le_add_of_nonneg_right t.1.1))) k
  have := f.dom_K p k; have := f.dom_K q k
  rw [← y.graph_sub, add_sub_cancel_left, ← excMod_eq r.integrable r.nonneg b (y.isBundle_point_apply _)] at l
  rw [← y.emb.exc_apply_apply (by in_class) (by in_class)]
  simpa (disch := in_class) [f.apply_K, y.map_const m] using l.trans h

theorem thin_layer_leg {B : L.Sub Unit} (a : c.Alg B) (b : Bdl B) (hε : 0 < ε) : ∃ δ > 0, ∀ {z α φ} (F : Rules.Factor c.square), On F.sitesᶜ B →
    Thin δ z α → IsProfile φ → F.width * exc (F.Γ B ⊓ F.K φ) (F.K (φ + α) ⊔ c.tr z B) ≤ ε * mass α := by
  refine (excMod_thin c a hε).imp fun δ h => ⟨h.1, fun {z α φ} F o t p => ?_⟩
  obtain ⟨y, k, d, d', e, h⟩ := (F.val_K.and <| (c.square.eventually_dom (c.alg_tr z a)).and <|
    (c.square.eventually_dom (c.square.const_alg (F.const_Γ B))).and <| (c.square.val_const (F.const_Γ B)).and ((h.2 t).comap _)).exists
  obtain ⟨_, e₁⟩ := k _ p; obtain ⟨_, e₂⟩ := k _ (p.add t.1)
  rw [← (c.square.val y).exc_apply_apply (by in_class) (by in_class), PHom.map_inf _ d' ‹_›, PHom.map_sup _ ‹_› d, e, e₁, e₂, c.square.graph_add y p t.1, sup_comm]
  rw [← c.square_graph y t.1] at h
  exact (F.excess_le_length (c.reg_of_alg a) b o (c.square.const_val d) (y.1.on (c.on_tr z o)) _ _).trans h

theorem card_jumps (a : c.Alg X) (b : Bdl X) (o : On c.σ.sitesᶜ X) (a' : c.Alg Y) (b' : Bdl Y) (o' : On c.σ.sitesᶜ Y) (hε : 0 < ε) (hr : 0 < r) :
    ∃ M : ℝ, ∀ {Ω : Lin} [Tensor Ω] (x : c.Valued Ω) {I : Type} [Fintype I] (z : I → Z),
      (Pairwise fun i j => ∀ s t, dist s (z i) ≤ r → dist t (z j) ≤ r → s⁻¹ * t ∉ c.periods x) →
      (∀ i, exc (x (c.tr (z i) X)) (x (c.tr (z i) Y)) ≤ exc X Y - 4 * ε) → Fintype.card I ≤ M := by
  obtain ⟨δ, p, h⟩ := thin_layer c a b o hε; obtain ⟨δ', p', h'⟩ := thin_layer c a' b' o' hε
  obtain ⟨α, d, d', dr⟩ := ((c.square.eventually_diagonal p).and ((c.square.eventually_diagonal p').and (c.square.eventually_diagonal hr))).exists
  refine ⟨(ε + ht X + ht Y) / (ε * mass α), fun {Ω} _ x I _ z far jump => (le_div_iff₀ (mul_pos hε d.mass_pos)).2 ?_⟩
  have q i := d.thin.1.shift (z i)
  have thin {δ} (d : c.square.Diagonal δ α) i : Thin δ (z i) (Z.shift (z i) α) := by simpa using d.thin.shift (z i)
  have m i : (c.graph (Z.shift (z i) α)).mass = mass α := (c.mass_graph (q i)).trans (mass_shift _)
  have t := c.tendsto_corank (x := fun _ => x) (by simp) (fun i => isCompact_closedBall (z i) r)
    (fun i => c.pureOn_graph (q i) fun _ => (thin dr i).3) fun i j n s u t v e => far n s t u v (c.meet_self.1 e)
  simp only [m, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at t
  suffices (rk (X ⊔ Y) - ε) * (Fintype.card I * mass α) ≤ ε + ht X + ht Y + ∑ _ : I, mass α * (rk (X ⊔ Y) - 2 * ε) by
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at this; linarith
  have dom {B : L.Sub ι} (a : c.Alg B := by in_class) (o : On c.σ.sitesᶜ B := by in_class) := c.σ.dom_sheaf (c.reg_of_alg a) o
  refine le_of_tendsto (t.const_mul _) ((Fibres.enough (σ := c.σ) (B := X ⊔ Y) ⟨c.reg_of_alg (by in_class), by in_class, by in_class⟩ hε).mono fun k E => ?_)
  have oK φ := x.on (c.alg_K k φ) (c.on_K k φ)
  specialize E x c.σ.sites (inter fun i => x (c.K k (Z.shift (z i) α))) (by in_class) (by in_class)
  have const (B : L.Sub ι) := c.σ.const_Γ k (sheaf B)
  have near : exc (x (c.σ.Γ k (sheaf (X ⊔ Y)))) (x (c.σ.Γ k (sheaf X)) ⊔ x (c.σ.Γ k (sheaf Y))) ≤ ht X + ht Y := by
    have s := Bdl.sup b b'
    have e := rk_sup_add_inf (c.σ.Γ k (sheaf X)) (c.σ.Γ k (sheaf Y))
    rw [← c.σ.Γ_inf k dom dom, ← sheaf_inf b b'] at e
    grw [← x.map_sup (const _) (const _), x.exc_point_le₂ (x.le (const _)) (x.le (by in_class)),
      excess_of_ge₂ (sup_le (c.σ.Γ_mono dom dom (sheaf_mono s le_sup_left)) (c.σ.Γ_mono dom dom (sheaf_mono s le_sup_right)))]
    have l := add_le_add (add_le_add (c.σ.le_rk_Γ (k := k) (dom a)) (c.σ.le_rk_Γ (k := k) (dom a')))
      (add_le_add (c.σ.rk_Γ_le (k := k) (dom (B := X ⊔ Y))) (c.σ.rk_Γ_le (k := k) (dom (B := X ⊓ Y))))
    simp only [sat_sheaf, height_sheaf, b, b', s, Bdl.inf b b'] at l
    linear_combination l - e + k * rk_sup_add_inf X Y
  have each i : exc (x (c.σ.Γ k (sheaf X)) ⊔ x (c.σ.Γ k (sheaf Y))) ((x (c.K k (Z.shift (z i) α))).left ι) ≤ mass α * (rk (X ⊔ Y) - 2 * ε) := by
    specialize h k (thin d i) .zero; specialize h' k (thin d' i) .zero; specialize jump i
    rw [c.K_zero, left_top, inf_top_eq, zero_add, mass_shift] at h h'
    have cork := le_max_left .. |>.trans (c.rk_K (q i) k).ge
    rw [integral_shift, ← mass, ← x.rk_eq (c.alg_K _ _)] at cork
    have aK := c.alg_K k (Z.shift (z i) α); have oK' := c.on_K k (Z.shift (z i) α); specialize oK (Z.shift (z i) α)
    generalize c.K k (Z.shift (z i) α) = K at *
    have val {B : L.Sub ι} (a : c.Alg B) := x.exc_point_le₂ (x.le (const B)) (Class.sup _ (Class.left _ aK) (Class.right _ (c.alg_tr (z i) a)))
    replace h := (val a).trans h; replace h' := (val a').trans h'
    rw [x.map_left_sup_right aK (c.alg_tr _ ‹_›) (On.indep_compl oK' (c.on_tr _ ‹_›))] at h h'
    have e := rk_left_sup_right (On.indep_compl oK (Class.sup _ (x.on (c.alg_tr (z i) a) (c.on_tr _ o)) (x.on (c.alg_tr (z i) a') (c.on_tr _ o'))))
    have s := (excess_sup_sup ..).trans (add_le_add h h')
    rw [← sup_sup_distrib_left, ← right_sup] at s
    refine (excess_triangle₄ ..).trans ((add_le_add s (excess_of_ge₂ le_sup_left).le).trans ?_)
    rw [exc, exc, x.rk_eq (c.alg_tr _ a'), c.rk_tr] at jump
    rw [e, rk_left, Nat.card_fin]
    linarith [mul_le_mul_of_nonneg_left jump d.mass_pos.le, mul_le_mul_of_nonneg_left cork (rk_nonneg (x (c.tr (z i) X) ⊔ x (c.tr (z i) Y)))]
  have sum := (excess_mono₃ (Finset.le_inf fun _ _ => le_rfl) le_rfl).trans ((exc_finsetInf_le_sum₂ ..).trans (Finset.sum_le_sum (s := .univ) fun i _ => each i))
  rw [← left_finsetInf, ← inter_eq_inf] at sum
  have := E.trans ((excess_triangle₄ ..).trans (add_le_add near sum))
  unfold Curve.K at this; linarith

end

theorem exists_bound_on_jumps (c : SmoothCurve L) (a : c.Alg X) (a' : c.Alg Y) (hε : 0 < ε) : ∃ M : ℝ, ∀ {Ω : Lin} [Tensor Ω] {x : c.Valued Ω} {ℓ},
    c.Free ℓ x → volume {ξ ∈ Icc 0 ℓ | exc (x (c.flow ξ X)) (x (c.flow ξ Y)) < exc X Y - ε} ≤ .ofReal M := by
  have p : 0 < ε / 8 := by positivity
  obtain ⟨A, (e : c.Expr A), d⟩ := Metric.mem_closure_iff.1 a _ p
  obtain ⟨B, (e' : c.Expr B), d'⟩ := Metric.mem_closure_iff.1 a' _ p
  have near {X A : L.Sub ι} (d : dist X A < ε / 8) : ∀ᶠ u in 𝓝 1, dist (c.tr u X) A < ε / 8 :=
    (((c.continuous_tr X).dist continuous_const).tendsto 1).eventually_lt_const (by simpa)
  obtain ⟨r, hr, small⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 ((near d).and (near d'))
  obtain ⟨S, n, o, o'⟩ := Site.exists_large ((eventually_on A).and (eventually_on B))
  obtain ⟨g, dis⟩ := Site.exists_disjoint n c.σ.countable
  have b := c.alg_of_expr e; have b' := c.alg_of_expr e'
  obtain ⟨M, h⟩ := card_jumps c.toCurve (c.alg_perm.2 b) (Invariant.bdl_perm g (c.isBundle_of_expr e)) (On.compl (On.image o g) dis) (c.alg_perm.2 b')
    (Invariant.bdl_perm g (c.isBundle_of_expr e')) (On.compl (On.image o' g) dis) p (r := r / 3) (by positivity)
  refine ⟨r + M * r, fun {Ω _ x ℓ} f => ?_⟩
  set s := (Finset.Iic ⌊ℓ / r⌋₊).filter fun i : ℕ => i * r ≤ ℓ - r ∧ exc (x (c.flow (i * r) A)) (x (c.flow (i * r) B)) ≤ exc A B - 4 * (ε / 8)
  have mem (i : s) := (Finset.mem_filter.1 i.2).2
  replace h := h x (fun i : s => line.real (i.1 * r)) (fun i j n u v du dv m => n ?_) fun i => by
    simpa only [c.tr_perm, x.map_perm g (c.alg_tr _ b), x.map_perm g (c.alg_tr _ b'), Emb.excess_hom_eq] using (mem i).2
  · refine (measure_mono (t := Icc (ℓ - r) ℓ ∪ ⋃ i ∈ s, Icc (i * r) (i * r + r)) fun ξ m => (le_total (ℓ - r) ξ).imp (⟨·, m.1.2⟩) fun l => ?_).trans ?_
    · have l₁ := (le_div_iff₀ hr).1 (Nat.floor_le (div_nonneg m.1.1 hr.le))
      have l₂ := (div_lt_iff₀ hr).1 (Nat.lt_floor_add_one (ξ / r))
      refine mem_biUnion (Finset.mem_filter.2 ⟨Finset.mem_Iic.2 (by gcongr; exact m.1.2), l₁.trans l, ?_⟩) ⟨l₁, by linarith⟩
      obtain ⟨k, k'⟩ := @small (line.real ξ * (line.real (⌊ξ / r⌋₊ * r))⁻¹) (by
        simp only [Metric.mem_closedBall, line.dist_eq, pos_mul, pos_inv, pos_real, pos_one, abs_le]; constructor <;> linarith)
      rw [← (c.flow (⌊ξ / r⌋₊ * r)).dist_eq (c.alg_tr _ ‹_›) ‹_›, c.tr_tr, inv_mul_cancel_right] at k k'
      have tri {K : Lin} [Ranked K] (X Y A B : K.Sub ι) : exc A B ≤ dist X A + exc X Y + dist Y B := by
        linarith [excess_triangle₄ A X B, excess_triangle₄ X Y B, excess_le_dist₂ A X, excess_le_dist₂ Y B, dist_comm A X]
      grw [tri (x (c.flow ξ X)) (x (c.flow ξ Y)), x.dist_le (c.alg_tr _ a) (c.alg_tr _ b), x.dist_le (c.alg_tr _ a') (c.alg_tr _ b')]
      linarith [tri A B X Y, dist_comm A X, dist_comm B Y, m.2]
    · grw [measure_union_le, measure_biUnion_finset_le, ← h, ENNReal.ofReal_add hr.le (by positivity)]
      simp [ENNReal.ofReal_mul]
  · rw [line.dist_eq, pos_real, abs_le] at du dv
    have : 0 ≤ i.1 * r ∧ 0 ≤ j.1 * r := by constructor <;> positivity
    obtain rfl := f.eq_of_mem (abs_le.2 ⟨by linarith [(mem i).1], by linarith [(mem j).1]⟩) m
    have k {i j : ℕ} (l : i * r < (j + 1) * r) : i ≤ j := Nat.lt_succ_iff.1 (by exact_mod_cast lt_of_mul_lt_mul_right l hr.le)
    exact Subtype.ext (le_antisymm (k (by linarith)) (k (by linarith)))

end GaussianFoundations.Moduli.Regular
