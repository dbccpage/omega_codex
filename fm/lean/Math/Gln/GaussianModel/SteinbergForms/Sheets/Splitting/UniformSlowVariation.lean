import Gln.GaussianModel.MaassForms.TwoLegs.FixedLeg.ConstantOnOrbits

noncomputable section

namespace SteinbergForms.Sheets.Split
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Sheaf Places Graphs Filter Topology MeasureTheory Set
open GaussianFoundations.Fibres (corank sec)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : GaussianFoundations.Flow} {I : Type} {ε δ a : ℝ}

section
variable {X Y N N' : L.Sub Unit} {v : L.Place}

theorem mul_excAt_le (h : 0 ≤ a) : a * excessAtDepth X Y v a ≤ excessUpToDepth X Y v (2 * a) := calc
  _ = ∫ _ in Ioc a (2 * a), excessAtDepth X Y v a := by simp [two_mul, h]
  _ ≤ ∫ b in Ioc a (2 * a), excessAtDepth X Y v b :=
    setIntegral_mono_on (by simp) (integrableOn_excessAtDepth ..) measurableSet_Ioc fun _ m => monotone_excAt _ _ _ m.1.le
  _ ≤ _ := setIntegral_mono_set (integrableOn_excessAtDepth ..) (.of_forall fun _ => by simp) (Ioc_subset_Ioc_left h).eventuallyLE

theorem excAt_le_of_excTo {X₁ Y₁ X₂ Y₂ : L.Sub Unit} (p : 0 < a) (h : excessUpToDepth X Y v (2 * a) ≤ excessUpToDepth X₁ Y₁ v (2 * a) + excessUpToDepth X₂ Y₂ v (2 * a)) :
    excessAtDepth X Y v a ≤ 2 * (excessAtDepth X₁ Y₁ v (2 * a) + excessAtDepth X₂ Y₂ v (2 * a)) := by
  have q : 0 ≤ 2 * a := by positivity
  refine le_of_mul_le_mul_left ?_ p
  linarith [mul_excAt_le (X := X) (Y := Y) (v := v) p.le, excessUpToDepth_le_mul X₁ Y₁ v q, excessUpToDepth_le_mul X₂ Y₂ v q]

theorem excAt_inf_const (n : Neutral N) (n' : Neutral N') (p : 0 < a) (X : L.Sub Unit) :
    excessAtDepth X (N ⊓ N') v a ≤ 2 * (excessAtDepth X N v (2 * a) + excessAtDepth X N' v (2 * a)) := by
  refine Degrees.dense.induction (P := fun X => excessAtDepth X (N ⊓ N') v a ≤ 2 * (excessAtDepth X N v (2 * a) + excessAtDepth X N' v (2 * a)))
    (fun X (b : Bdl X) => excAt_le_of_excTo p ?_) (isClosed_le (by fun_prop) (by fun_prop)) X
  have h : 0 ≤ 2 * a := by positivity
  rw [excTo_eq b n.1 _ h, excTo_eq b n'.1 _ h, excTo_eq b (Bdl.inf n.1 n'.1) _ h, sheaf_inf n.1 n'.1]
  have := lenTo_mono (sup_le_sup (le_sup_right (a := sheaf X) (b := sheaf N)) (le_sup_right (a := sheaf X) (b := sheaf N'))) v (le_refl (2 * a))
  rw [← sheaf_sup n n', lenTo_sheaf (Bdl.sup n.1 n'.1) _ h] at this
  linarith [lenTo_sup_add_inf (sheaf X ⊔ sheaf N) (sheaf X ⊔ sheaf N') v (2 * a),
    lenTo_mono (sup_inf_le (a := sheaf X) (b := sheaf N) (c := sheaf N')) v (le_refl (2 * a)), congrArg (· * (2 * a)) (rk_sup_add_inf N N')]

theorem excAt_sup_const (n : Neutral N) (n' : Neutral N') (p : 0 < a) (X : L.Sub Unit) :
    excessAtDepth (N ⊔ N') X v a ≤ 2 * (excessAtDepth N X v (2 * a) + excessAtDepth N' X v (2 * a)) := by
  refine Degrees.dense.induction (P := fun X => excessAtDepth (N ⊔ N') X v a ≤ 2 * (excessAtDepth N X v (2 * a) + excessAtDepth N' X v (2 * a)))
    (fun X (b : Bdl X) => excAt_le_of_excTo p ?_) (isClosed_le (by fun_prop) (by fun_prop)) X
  have h : 0 ≤ 2 * a := by positivity
  rw [excTo_eq n.1 b _ h, excTo_eq n'.1 b _ h, excTo_eq (Bdl.sup n.1 n'.1) b _ h, sheaf_sup n n', sup_sup_distrib_right]
  linarith [lenTo_sup_add_inf (sheaf N ⊔ sheaf X) (sheaf N' ⊔ sheaf X) v (2 * a), lenTo_sheaf b v h,
    lenTo_mono (le_inf (le_sup_right (a := sheaf N) (b := sheaf X)) (le_sup_right (a := sheaf N'))) v (le_refl (2 * a))]

variable (c : Curve L Z)

theorem drift_lattice (x : c.Alg X) (y : c.Alg Y) (p : 0 < a) :
    max (c.drift (X ⊓ Y) (X ⊓ Y) a) (c.drift (X ⊔ Y) (X ⊔ Y) a) ≤ 2 * (c.drift X X (2 * a) + c.drift Y Y (2 * a)) := by
  have ev {X : L.Sub Unit} (x : c.Alg X) : ∀ᶠ y : c.Point in c.generic, ∀ v, 0 < y.unit v → ∀ a,
      c.drift X X a = excessAtDepth X (y (c.tr (y.offset v) X)) v (y.unit v * a) ∧ c.drift X X a = excessAtDepth (y (c.tr (y.offset v) X)) X v (y.unit v * a) := by
    filter_upwards [c.eventually_drift x x, c.eventually_dom x] with y h d v p a
    rw [excessAtDepth_swap X, y.emb.rk_eq (y.dom_tr _ d), c.rk_tr, add_sub_cancel_right, and_self]
    simpa using (h v p 1 (y.offset v) a).symm
  obtain ⟨z, v, ⟨d, d', e₁, e₂, e₃, e₄⟩, u, -⟩ := c.exists_drift x x ((c.eventually_dom x).and <| (c.eventually_dom y).and <| (ev x).and <| (ev y).and <|
    (ev (Class.inf _ x y)).and (ev (Class.sup _ x y)))
  have n (X : L.Sub Unit) : Neutral (z (c.tr (z.offset v) X)) := c.C.neutral (z.const _)
  have m {X Y X' Y' : L.Sub Unit} {a} (l : X ≤ X') (l' : Y' ≤ Y) : excessAtDepth X Y v a ≤ excessAtDepth X' Y' v a := by
    simpa [excess_eq_zero₂.2 l, excess_eq_zero₂.2 l'] using excessAtDepth_le X Y X' Y' v a
  refine max_le ?_ ?_
  · rw [(e₁ v u _).1, (e₂ v u _).1, (e₃ v u _).1, PHom.map_inf _ x y, z.emb.map_inf (z.dom_tr _ d) (z.dom_tr _ d'), mul_left_comm]
    exact (excAt_inf_const (n X) (n Y) (mul_pos u p) _).trans (mul_le_mul_of_nonneg_left (add_le_add (m inf_le_left le_rfl) (m inf_le_right le_rfl)) two_pos.le)
  · rw [(e₁ v u _).2, (e₂ v u _).2, (e₄ v u _).2, PHom.map_sup _ x y, z.emb.map_sup (z.dom_tr _ d) (z.dom_tr _ d'), mul_left_comm]
    exact (excAt_sup_const (n X) (n Y) (mul_pos u p) _).trans (mul_le_mul_of_nonneg_left (add_le_add (m le_rfl le_sup_left) (m le_rfl le_sup_right)) two_pos.le)

end

variable (c : Curve L Z) {X Y D : I → L.Sub Unit}

structure IsUniformlySlow (X : I → L.Sub Unit) : Prop where
  alg (i) : c.Alg (X i)
  off (i) : On c.σ.sitesᶜ (X i)
  drift : ∀ ε > 0, ∃ δ > 0, ∀ i, c.drift (X i) (X i) δ ≤ ε
  near : ∀ ε > 0, ∃ δ > 0, ∀ i u, dist u 1 ≤ δ → dist (c.tr u (X i)) (X i) ≤ ε

def Still (ε δ : ℝ) (X : L.Sub Unit) : Prop := ∀ u, |Z.pos u| ≤ δ → c.drift X (c.tr u X) δ ≤ ε

variable {c}

namespace IsUniformlySlow

theorem const {X : L.Sub Unit} (a : c.Alg X) (o : On c.σ.sitesᶜ X) : IsUniformlySlow c fun _ : I => X where
  alg _ := a
  off _ := o
  drift _ p := (c.exists_drift_le a p).imp fun _ h => ⟨h.1, fun _ => by simpa using h.2 1 (by simpa using h.1) _ le_rfl⟩
  near _ p := (Metric.nhds_basis_closedBall.eventually_iff.1 (Metric.tendsto_nhds.1 ((c.continuous_tr X).tendsto 1) _ p)).imp
    fun _ h => ⟨h.1, fun _ u l => by simpa using (h.2 l).le⟩

theorem tr (h : IsUniformlySlow c X) {u : I → Z} (p : ∀ i, 0 ≤ Z.pos (u i)) : IsUniformlySlow c fun i => c.tr (u i) (X i) where
  alg i := c.alg_tr _ (h.alg i)
  off i := c.on_tr _ (h.off i)
  drift ε e := (h.drift ε e).imp fun δ k => ⟨k.1, fun i => by
    have a := c.alg_tr (u i) (h.alg i)
    exact (c.monotone_drift a a (le_mul_of_one_le_left k.1.le (Real.one_le_exp (p i)))).trans ((c.drift_tr (h.alg i) (h.alg i) _ _).trans_le (k.2 i))⟩
  near ε e := (h.near ε e).imp fun δ k => ⟨k.1, fun i z l => by
    have := k.2 i (u i * z * (u i)⁻¹) (by rw [← dist_mul_right _ _ (u i)]; simpa using (dist_mul_left (u i) z 1).trans_le l)
    rw [← (c.tr (u i)).dist_eq (c.alg_tr _ (h.alg i)) (h.alg i)] at this
    simpa using this⟩

theorem drift_lattice (h : IsUniformlySlow c X) (k : IsUniformlySlow c Y) (e : 0 < ε) :
    ∃ δ > 0, ∀ i, c.drift (X i ⊓ Y i) (X i ⊓ Y i) δ ≤ ε ∧ c.drift (X i ⊔ Y i) (X i ⊔ Y i) δ ≤ ε := by
  obtain ⟨⟨a, p, x⟩, b, q, y⟩ := And.intro (h.drift (ε / 4) (by positivity)) (k.drift (ε / 4) (by positivity))
  refine ⟨min a b / 2, by positivity, fun i => max_le_iff.1 ((Split.drift_lattice c (h.alg i) (k.alg i) (by positivity)).trans ?_)⟩
  rw [mul_div_cancel₀ _ two_ne_zero]
  linarith [x i, y i, c.monotone_drift (h.alg i) (h.alg i) (min_le_left a b), c.monotone_drift (k.alg i) (k.alg i) (min_le_right a b)]

theorem near_lattice (h : IsUniformlySlow c X) (k : IsUniformlySlow c Y) (e : 0 < ε) :
    ∃ δ > 0, ∀ i u, dist u 1 ≤ δ → dist (c.tr u (X i)) (X i) + dist (c.tr u (Y i)) (Y i) ≤ ε := by
  obtain ⟨⟨a, p, x⟩, b, q, y⟩ := And.intro (h.near _ (half_pos e)) (k.near _ (half_pos e))
  exact ⟨min a b, by positivity, fun i u l => by linarith [x i u (le_min_iff.1 l).1, y i u (le_min_iff.1 l).2]⟩

theorem inf (h : IsUniformlySlow c X) (k : IsUniformlySlow c Y) : IsUniformlySlow c fun i => X i ⊓ Y i :=
  ⟨fun i => Class.inf _ (h.alg i) (k.alg i), fun i => Class.inf _ (h.off i) (k.off i), fun _ e => (h.drift_lattice k e).imp fun _ l => ⟨l.1, (l.2 · |>.1)⟩,
    fun _ e => (h.near_lattice k e).imp fun _ l => ⟨l.1, fun i u d => by rw [PHom.map_inf _ (h.alg i) (k.alg i)]; exact (dist_inf_inf ..).trans (l.2 i u d)⟩⟩

theorem sup (h : IsUniformlySlow c X) (k : IsUniformlySlow c Y) : IsUniformlySlow c fun i => X i ⊔ Y i :=
  ⟨fun i => Class.sup _ (h.alg i) (k.alg i), fun i => Class.sup _ (h.off i) (k.off i), fun _ e => (h.drift_lattice k e).imp fun _ l => ⟨l.1, (l.2 · |>.2)⟩,
    fun _ e => (h.near_lattice k e).imp fun _ l => ⟨l.1, fun i u d => by rw [PHom.map_sup _ (h.alg i) (k.alg i)]; exact (dist_sup_sup ..).trans (l.2 i u d)⟩⟩

theorem exists_invariant (h : IsUniformlySlow c D) {A : I → L.Sub Unit} (l : ∀ i g, Z.pos g = 0 → A i ≤ c.tr g (D i)) (e : 0 < ε) :
    ∃ X, IsUniformlySlow c X ∧ ∀ i, A i ≤ X i ∧ X i ≤ D i ∧ ∀ g, Z.pos g = 0 → exc (X i) (c.tr g (X i)) ≤ ε := by
  have key (n : ℕ) : ∃ X, IsUniformlySlow c X ∧ ∀ i, (∀ g, Z.pos g = 0 → A i ≤ c.tr g (X i)) ∧ X i ≤ D i ∧
      ((∀ g, Z.pos g = 0 → exc (X i) (c.tr g (X i)) ≤ ε) ∨ rk (X i) ≤ 1 - n * ε) := by
    induction n with
    | zero => exact ⟨D, h, fun i => ⟨l i, le_rfl, .inr (by simpa using rk_le_one _)⟩⟩
    | succ n ih =>
      obtain ⟨X, x, k⟩ := ih
      have (i : I) : ∃ g, Z.pos g = 0 ∧ ((∀ u, Z.pos u = 0 → exc (X i ⊓ c.tr g (X i)) (c.tr u (X i ⊓ c.tr g (X i))) ≤ ε) ∨
          rk (X i ⊓ c.tr g (X i)) ≤ 1 - (n + 1 : ℕ) * ε) := by
        by_cases s : ∀ g, Z.pos g = 0 → exc (X i) (c.tr g (X i)) ≤ ε
        · exact ⟨1, by simp, .inl (by simpa using s)⟩
        have := (k i).2.2.resolve_left s
        push Not at s
        exact s.imp fun g s => ⟨s.1, .inr (by rw [excess_eq_rank_sub_rank_inf₂] at s; push_cast; linarith [s.2])⟩
      choose g z r using this
      refine ⟨_, x.inf (x.tr fun i => (z i).ge), fun i => ⟨fun u p => ?_, inf_le_of_left_le (k i).2.1, r i⟩⟩
      rw [PHom.map_inf _ (x.alg i) (c.alg_tr _ (x.alg i)), c.tr_tr]
      exact le_inf ((k i).1 _ p) ((k i).1 _ (by simp [Z.pos_mul, z, p]))
  obtain ⟨n, big⟩ := exists_lt_nsmul e 1
  obtain ⟨X, x, k⟩ := key n
  exact ⟨X, x, fun i => ⟨by simpa using (k i).1 1, (k i).2.1, (k i).2.2.resolve_right (by rw [nsmul_eq_mul] at big; linarith [rk_nonneg (X i)])⟩⟩

theorem still (h : IsUniformlySlow c X) (e : 0 < ε) (inv : ∀ i g, Z.pos g = 0 → exc (X i) (c.tr g (X i)) ≤ ε) : ∀ᶠ δ in 𝓝[>] 0, ∀ i, Still c (3 * ε) δ (X i) := by
  obtain ⟨⟨a, p, x⟩, b, q, y⟩ := And.intro (h.drift _ e) (h.near _ e)
  filter_upwards [Ioc_mem_nhdsGT p, Ioc_mem_nhdsGT q] with δ l l' i u small
  have m := h.alg i
  have d := y i (Z.real (Z.pos u)) (by simpa using (Z.dist_real (Z.pos u) 0).trans_le (by simpa using small.trans l'.2))
  rw [← (c.tr (Z.phase u)).dist_eq (c.alg_tr _ m) m, c.tr_tr, Z.real_mul_phase, dist_comm] at d
  linarith [c.drift_le m (c.alg_tr u m) m m δ, excess_self₃ (X i), c.monotone_drift m m l.2, x i, inv i (Z.phase u) (by simp),
    excess_triangle₄ (X i) (c.tr (Z.phase u) (X i)) (c.tr u (X i)), (excess_le_dist₂ ..).trans d]

end IsUniformlySlow

variable (Z) in
def cell (δ : ℝ) : Z → ℝ := {u | |Z.pos u| < δ}.indicator fun _ => δ

theorem isOpen_abs_pos_lt₂ (δ : ℝ) : IsOpen {u : Z | |Z.pos u| < δ} := isOpen_lt (by fun_prop) continuous_const

theorem isBounded_abs_pos_lt (δ : ℝ) : Bornology.IsBounded {u : Z | |Z.pos u| < δ} :=
  (Maass.Legs.Frozen.isBounded_pos_preimage_Ioo (-δ) δ).subset fun _ h => abs_lt.1 h

theorem isProfile_cell (p : 0 < δ) : IsProfile (cell Z δ) := Maass.Legs.Frozen.isProfile_indicator (isOpen_abs_pos_lt₂ δ).measurableSet (isBounded_abs_pos_lt δ) p

theorem cell_pos (p : 0 < δ) : 0 < ∫ u, cell Z δ u := by
  rw [cell, integral_indicator_const _ (isOpen_abs_pos_lt₂ δ).measurableSet]
  exact mul_pos (ENNReal.toReal_pos ((isOpen_abs_pos_lt₂ δ).measure_ne_zero _ ⟨1, by simpa⟩) (isBounded_abs_pos_lt δ).measure_lt_top.ne) p

theorem shift_cell {g : Z} (h : Z.pos g = 0) : Z.shift g (cell Z δ) = cell Z δ := by ext; simp [Flow.shift, cell, indicator, Z.pos_mul, h]

theorem Still.values {X : L.Sub Unit} (h : Still c ε δ X) (a : c.Alg X) (b : Bdl X) (o : On c.σ.sitesᶜ X) (p : 0 < δ) (k) :
    exc (sec c.σ k X) (c.K k (cell Z δ) ⊔ X.pow _) ≤ ε * ∫ u, cell Z δ u := by
  refine (c.exc_sections_le_of_drift_le a a b o o (isProfile_cell p) (fun z n => ?_) k).trans_eq' ?_
  · have m := mem_of_indicator_ne_zero n.ne'
    rw [cell, indicator_of_mem m]; exact h _ (by simpa using le_of_lt m)
  rw [← excess_reindex (e := .prodPUnit _), reindex_sup]
  congr 2 <;> ext <;> simp [Function.comp_def]

theorem Still.of_dist {X Y : L.Sub Unit} (h : Still c ε δ X) (x : c.Alg X) (y : c.Alg Y) (l : dist Y X ≤ a) : Still c (ε + a) δ Y := fun u s => by
  grw [c.drift_le y (c.alg_tr u y) x (c.alg_tr u x), (c.tr u).exc_apply_apply x y, ← dist_eq_excess_add_excess, l, h u s]

end SteinbergForms.Sheets.Split
