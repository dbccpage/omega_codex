import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Reductions

noncomputable section
namespace RankTwoForms.Prevaluation
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Maass.Reduction.ValuationRanks.Valuations
open Maass.Adic (Scalars)

variable {L K k : Lin} [Tensor L] [Tensor K] [Tensor k] {ι κ : Type} [Finite ι] [Finite κ] {ϖ : Prevaluation L} {x : Galois.Point L K} {y : Galois.Point L k}

private theorem value_mul {a b a' b'} (h : HasValue x.toSpec (Scalars.val a) (Scalars.val a')) (h' : HasValue x.toSpec (Scalars.val b) (Scalars.val b')) :
    HasValue x.toSpec (Scalars.val (a * b)) (Scalars.val (a' * b')) := h.comp h'

private theorem smul_one_eq (z : Scalars L) : z • 1 = Scalars.val z := by simp [smul_def]

private theorem integral_eq {f g : ℝ → ℝ} (m : Monotone f) (a : ∀ s, g s ≤ f s) (b : ∀ s t, s < t → f s ≤ g t) : ∫ t in 0..1, g t = ∫ t in 0..1, f t :=
  intervalIntegral.integral_congr_ae <| (m.countable_not_continuousAt.ae_notMem _).mono fun t c _ => (a t).antisymm <|
    le_of_tendsto (Tendsto.mono_left (not_not.1 c) (nhdsWithin_le_nhds (s := .Iio t))) (eventually_nhdsWithin_of_forall (b · t))

variable [Complete L]

theorem Reduces.exists_factor (hx : ϖ.Reduces atTop x) (hy : ϖ.Reduces (𝓝[>] 0) y) (o : Reduction.Onto x) :
    ∃ z : Galois.Point K k, ∀ {ι : Type} [Finite ι] (X : L.Sub ι), z (x X) = y X := by
  have le {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {X Y} (h : x X ≤ (x Y).comap f) : y X ≤ (y Y).comap f := by
    have m := ϖ.monotone_count (f.comp .fst + .snd) (X.prod Y)
    have e {N : Lin} (X : N.Sub ι) (Y : N.Sub κ) : (X.prod Y).map (f.comp .fst + .snd) = X.map f ⊔ Y := by
      ext; rw [Lin.Sub.mem_sup]
      exact ⟨fun ⟨u, m, e⟩ => ⟨_, ⟨_, m.1, rfl⟩, _, m.2, by simpa using e⟩, fun ⟨_, ⟨u, m, e⟩, w, n, e'⟩ => ⟨Sum.elim u w, by simp_all⟩⟩
    have := le_of_tendsto' (hy.tendsto ..) (m.ge_of_tendsto (hx.tendsto ..))
    simp only [Lax.map_prod, e, sup_of_le_right (map_le_iff.2 h)] at this
    exact map_le_iff.1 (sup_eq_right.1 (eq_of_le_of_rk_le le_sup_right (by simpa using this)).symm)
  choose lift q using @o
  have e {ι : Type} [Finite ι] {X : K.Sub ι} {Y} (h : X = x Y) : y (lift X) = y Y :=
    le_antisymm (by simpa using le (f := 1) (X := lift X) (Y := Y) (by simp [q, h])) (by simpa using le (f := 1) (X := Y) (Y := lift X) (by simp [q, h]))
  exact ⟨⟨⟨⟨fun X => y (lift X), (e (Y := ⊤) (by simp)).trans (by simp), (e (Y := ⊥) (by simp)).trans (by simp), fun h => le (by simpa [q])⟩,
    fun X => by simpa using congrArg rk (q X)⟩, fun g X => (e (Y := perm g (lift X)) (by simp [q])).trans (by simp)⟩, fun _ => e rfl⟩

variable (ϖ) in
theorem r_coarser {w : Prevaluation L} (e : ∀ s, w s = ϖ s) (i : ∀ {ι κ : Type} [Finite ι] [Finite κ] {a : L.Map ι κ}, pol ϖ.val a ≤ 0 → pol w.val a ≤ 0)
    (a : L.Map ι κ) (s) : w.r s a ≤ ϖ.r s a ∧ ∀ t, s < t → ϖ.r s a ≤ w.r t a := by
  obtain ⟨c, h⟩ := ϖ.exists_smith a s
  have u : w.r s (a.comp (1 - c.comp a)) ≤ 0 := by rw [r, e]; exact i h.rest
  have v : w.r (-s) c ≤ 0 := by rw [r, e]; exact i h.r_inv
  refine ⟨?_, fun t l => ?_⟩
  · have := w.r_le_add_rk s a (a.comp (1 - c.comp a))
    rw [show a - a.comp (1 - c.comp a) = a.comp (c.comp a) by ext1; simp, h.rk_eq] at this; linarith
  · rw [← h.rk_source, ← w.r_proj (s := -s + t) (i h.source) (by simp [h.inv]) (by linarith)]; linarith [w.r_comp (-s) t a c]

variable (ϖ) in
theorem exists_proper : ∃ (K : Lin) (_ : Tensor K) (_ : Complete K) (w : Prevaluation K) (x : Galois.Point L K), Reduction.Onto x ∧ w.Proper ∧
    (∀ {ι : Type} [Finite ι] (Y : K.Sub ι), w.const Y ↔ ∃ X, ϖ.const X ∧ x X = Y) ∧ (∀ s, x (Scalars.val (ϖ s)).graph = (Scalars.val (w s)).graph) ∧
      ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub ι) {θ}, 0 < θ → w.test θ f (x X) = ϖ.test θ f X := by
  have small : IsEnd (𝓝[>] 0) := .inl rfl; have large : IsEnd atTop := .inr rfl
  obtain ⟨K, _, _, _, x, ox, cx, hx⟩ := ϖ.exists_reduces large
  obtain ⟨k, _, _, rich, y, oy, cy, hy⟩ := ϖ.exists_reduces small
  obtain ⟨z, q⟩ := hx.exists_factor hy ox
  have int {ι κ : Type} [Finite ι] [Finite κ] {a : L.Map ι κ} (h : pol ϖ.val a ≤ 0) := hy.integral (ϖ.tendsto_r_neg small h)
  have pole {ι κ : Type} [Finite ι] [Finite κ] {a : L.Map ι κ} {a'} (h : HasValue x.toSpec a a') : pol z.toSpec a' = pol y.toSpec a := by
    rw [pol, poles, ← h, q]; rfl
  have number (c : Scalars L) (s) (h : ϖ.r s (c • 1 : L.Map Unit Unit) ≤ 0) : ∃ c', HasValue x.toSpec (Scalars.val c) (Scalars.val c') := by
    rw [smul_one_eq] at h
    obtain ⟨c', v⟩ := exists_value (hx.integral (a := Scalars.val c) (tendsto_nhds_of_eventually_eq ((eventually_ge_atTop (-s)).mono fun η l =>
      ((ϖ.r_mono _ (by linarith)).trans h).antisymm (by simp))))
    exact ⟨⟨c', show On ∅ _ from v ▸ x.on c.on_val⟩, v⟩
  choose p v using fun s => number (ϖ s) s (by simp [r_at_zero])
  have inv (s) : p s ≠ 0 ∧ HasValue x.toSpec (Scalars.val (ϖ s)⁻¹) (Scalars.val (p s)⁻¹) := by
    obtain ⟨c, h⟩ := number (ϖ s)⁻¹ (-s) (by simp [r_at_zero])
    have e : p s * c = 1 := Scalars.val_injective ((value_mul (v s) h).unique (by rw [mul_inv_cancel₀ (by simp)]; exact .one))
    exact ⟨left_ne_zero_of_mul_eq_one e, inv_eq_of_mul_eq_one_right e ▸ h⟩
  let u : Prevaluation L := ⟨k, y, ϖ.const, cy, ϖ, ϖ.ne_zero, fun s t => int (ϖ.mul_le s t), fun s t => int (ϖ.le_mul s t), fun {s} l => by
    have := tendsto_nhds_unique (hy.tendsto .snd (Scalars.val (ϖ s)).graph) (tendsto_nhds_of_eventually_eq (x := 0) (by
      filter_upwards [Ioo_mem_nhdsGT l] with η m
      rw [count_eq, ϖ.rOn_graph _ m.1, ← smul_one_eq, r_smul, ϖ.r_of_nonpos pol_one.le (by linarith [m.2])]))
    exact .of_le fun a b m => (Lin.Sub.mem_bot.1 ((rk_eq_zero.1 this).le (mem_map_snd.2 ⟨a, m⟩))).symm⟩
  let w : Prevaluation K := ⟨k, z, cx.emb.range,
    ⟨cx.rich.range _, fun X => by obtain ⟨X, rfl⟩ := ox X; exact cx.value_mem_overfield X, by
      rintro _ _ _ _ ⟨X, a, rfl⟩ ⟨Y, b, rfl⟩
      exact (x.rk_sup_le X Y).trans ((cy.rk_sup a b).trans (by rw [← q, ← q]; rfl))⟩, p, fun s => (inv s).1,
    fun s t => by
      rw [div_eq_mul_inv, pole (value_mul (value_mul (v s) (v t)) (inv _).2), ← div_eq_mul_inv]; exact u.mul_le s t,
    fun s t => by
      rw [div_eq_mul_inv, mul_inv, pole (value_mul (v _) (value_mul (inv s).2 (inv t).2)), ← mul_inv, ← div_eq_mul_inv]; exact u.le_mul s t,
    fun l => by rw [HasValue, ← v, q]; exact u.zero l⟩
  have near {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X s) : w.count s f (x X) ≤ ϖ.count s f X ∧ ∀ t, s < t → ϖ.count s f X ≤ w.count t f (x X) := by
    have h := ϖ.isProj X
    obtain ⟨e, k⟩ := exists_value (hx.integral (ϖ.tendsto_r_neg large h.pol))
    have i : e.comp e = e := (k.comp k).unique (k.congr fun _ => (h.fix (h.mem _)).symm)
    have j : w.IsProj (x X) e := h.range_value k ▸ ⟨(pole k).trans_le (int h.pol), by simp, fun m => by
      obtain ⟨a, -, rfl⟩ := Lin.Map.mem_image.1 m; exact congr($i a)⟩
    have (s : ℝ) : w.count s f (x X) = u.r s ((Lin.Map.ofMat f).comp (ϖ.proj X)) := by
      rw [count_eq, w.rOn_eq _ _ j]; exact pole ((inv s).2.diag.comp (k.mat_comp f))
    simp only [this]; rw [count_eq]; exact ϖ.r_coarser (w := u) (fun _ => rfl) int _ s
  have lim {ι κ : Type} [Finite ι] [Finite κ] {l c A} {a : K.Map ι κ} (e : IsEnd l) (g : x A = a.graph) (t : Tendsto (ϖ.count · .snd A) l (𝓝 c)) :
      Tendsto (w.r · a) l (𝓝 c) :=
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' (t.comp (e.mul one_half_pos)) t (e.pos.mono fun s p => (near _ _ _).2 s (by linarith))
      (.of_forall fun s => (near _ _ s).1)).congr' (e.pos.mono fun s p => by simp only [g, count_eq, w.rOn_graph _ p])
  refine ⟨K, _, ‹_›, w, x, ox, ⟨fun Y => (oy Y).elim fun X e => ⟨x X, (q X).trans e⟩, rich, fun {_ _ _ _ a a'} h => ?_, fun {_ _ _ _ a} _ => ?_⟩,
    fun _ => .rfl, v, fun f X θ p => ?_⟩
  · obtain ⟨A, g⟩ := ox a.graph
    have := lim small g (hy.tendsto _ _)
    rw [← q, g] at this; rwa [Lin.Map.range, Lin.Map.image, relImage_top, ← h]
  · obtain ⟨A, g⟩ := ox a.graph
    have := lim large g (hx.tendsto _ _)
    rwa [g, ← relImage_top] at this
  · exact integral_eq (fun _ _ l => ϖ.monotone_count f X (mul_le_mul_of_nonneg_right l p.le)) (fun _ => (near f X _).1)
      fun _ _ l => (near f X _).2 _ (mul_lt_mul_of_pos_right l p)

end RankTwoForms.Prevaluation
