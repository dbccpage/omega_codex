import Gln.GaussianModel.RankTwo.Descent.Frames.Defs
import Gln.GaussianModel.MaassForms.Variety.StableHull.Main

namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology

namespace Variety
variable {Ω : Lin} [Tensor Ω] (V : Variety Ω (Fin 2)) {X : Sys Ω} {x y z ε Λ : ℝ} {P : Sys Ω × ℝ → Prop}

variable {V} in
theorem IsPad.mono {t t' δ κ} (h : V.IsPad t z ε X κ) (s : t' ⊆ t) (l : ε ≤ δ) : V.IsPad t' z δ X κ :=
  ⟨h.box.imp fun _ h => ⟨h.1.mono l l, h.2⟩, h.pos, fun p m o n => (h.hull p (s m) o n).trans l⟩

theorem eventually_pads : (∀ᶠ p in V.pads z, P p) ↔ ∃ t, ∃ ε > 0, ∀ T κ, V.IsPad t z ε T κ → P (T, κ) := by
  classical
  rw [pads, (hasBasis_biInf_principal' ?_ ⟨(∅, 1), one_pos⟩).eventually_iff]
  · simp
  exact fun p a q b => ⟨(p.1 ∪ q.1, min p.2 q.2), lt_min a b, fun _ h => h.mono (by simp) (by simp), fun _ h => h.mono (by simp) (by simp)⟩

theorem pads_isPad (t z) (e : 0 < ε) : ∀ᶠ p in V.pads z, V.IsPad t z ε p.1 p.2 := V.eventually_pads.2 ⟨t, ε, e, fun _ _ => id⟩

theorem pads_neBot (p : 0 < z) : (V.pads z).NeBot := forall_mem_nonempty_iff_neBot.1 fun _ m =>
  have ⟨t, _, e, h⟩ := V.eventually_pads.1 m
  have ⟨B, κ, b, k, f⟩ := V.exists_pad t (fun _ => p) e
  ⟨_, h _ κ ⟨⟨B, b, rfl⟩, k, f⟩⟩

theorem pads_over (z) : ∀ᶠ p in V.pads z, p.1.Over V.const V.field ∧ 0 < p.2 :=
  (V.pads_isPad ∅ z one_pos).mono fun _ ⟨⟨_, b, e⟩, p, _⟩ => ⟨e ▸ .prod fun i _ => b.over i, p⟩

theorem tendsto_pads (z) (x : X.Over V.const V.field) (l : 0 ≤ Λ) :
    Tendsto (fun p => (p.1 * X).hull V.const (Λ * p.2) / p.2) (V.pads z) (𝓝 (V.hull X (fun _ => z) Λ)) :=
  Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun _ e => (V.pads_isPad {(X, Λ)} z e).mono fun _ h => h.hull (X, Λ) (by simp) x l

theorem tendsto_pads_one (p : 0 < z) (l : 0 ≤ Λ) : Tendsto (fun p => p.1.hull V.const (Λ * p.2) / p.2) (V.pads z) (𝓝 (min (z ^ 2) Λ)) := by
  simpa [V.hull_one (fun _ => p) l] using V.tendsto_pads z .one l

end Variety

namespace Varieties
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {z ε Λ : ℝ}

private theorem tendsto_term {n} {X : Sys (Ω n)} (x : X.Over (𝓕.const n) (𝓕.field n)) (l : 0 ≤ Λ) (z) :
    Tendsto (fun p => (p.1 * X).hull (𝓕.const n) (Λ * (p.2 * 𝓕.unit n ^ 2)) / (p.2 * 𝓕.unit n ^ 2)) ((𝓕.term n).pads (z * 𝓕.unit n))
      (𝓝 (Stable.termHull 𝓕 n X (fun _ => z) Λ)) :=
  (((𝓕.term n).tendsto_pads _ x (Λ := Λ * 𝓕.unit n ^ 2) (by positivity)).div_const (𝓕.unit n ^ 2)).congr fun p => by rw [div_div, mul_assoc, mul_comm p.2]

theorem termHull_mem {n} {X : Sys (Ω n)} (x : X.Over (𝓕.const n) (𝓕.field n)) (p : 0 < z) (l : 0 ≤ Λ) : Stable.termHull 𝓕 n X (fun _ => z) Λ ∈ Set.Icc 0 Λ :=
  have u := 𝓕.unit_pos n
  have := (𝓕.term n).pads_neBot (mul_pos p u)
  isClosed_Icc.mem_of_tendsto (tendsto_term x l z) (((𝓕.term n).pads_over _).mono fun _ ⟨o, _⟩ =>
    ⟨div_nonneg (Sys.hull_nonneg (by positivity)) (by positivity), (div_le_iff₀ (by positivity)).2 ((o.mul x).hull_le (by positivity))⟩)

variable [∀ n, Complete (Ω n)] {α : Type} [Countable α] {X : α → ∀ n, Sys (Ω n)}

theorem exists_auxiliarySystem_of_terms (x : ∀ j, 𝓕.Over (X j)) (z0 : 0 < z) : ∃ c : ∀ n, Sys (Ω n) × ℝ → Prop, (∀ n, ∀ᶠ p in (𝓕.term n).pads (z * 𝓕.unit n), c n p) ∧
    ∀ (T : ∀ n, Sys (Ω n)) (u : I → ℝ), (∀ n, c n (T n, u n)) → letI κ n := u n * 𝓕.unit n ^ 2
      𝓕.IsPad T κ (fun _ => z) ∧ (∀ j, 𝓕.Absorbed (T * X j) κ) ∧ ∀ j, ∀ Λ ≥ 0, 𝓕.hullIn (T * X j) κ Λ = 𝓕.hullAt (X j) (fun _ => z) Λ := by
  obtain ⟨D, c, d⟩ := TopologicalSpace.exists_countable_dense NNReal
  have := c.to_subtype
  have a0 (_ : Fin 2) := z0
  let Y : Option α → ∀ n, Sys (Ω n) := fun j => j.elim 1 X
  have y : ∀ j, 𝓕.Over (Y j) := Option.rec .one x
  obtain ⟨f, tf⟩ := 𝓕.unbounded.out
  obtain ⟨s, ts⟩ := exists_seq_tendsto (atTop : Filter (Finset (Option α × D)))
  have mem (j) : ∀ᶠ n in 𝓕.𝒰, j ∈ s (f n) := ((ts.comp tf).eventually_ge_atTop {j}).mono (by simp)
  obtain ⟨η, e0, te, -⟩ := exists_slow_pos (l := (𝓕.𝒰 : Filter I)) (p := fun _ _ => True) (by simp)
  refine ⟨fun n p => letI κ := p.2 * 𝓕.unit n ^ 2; (𝓕.term n).IsPad ∅ (z * 𝓕.unit n) (min (η n * 𝓕.unit n) (η n)) p.1 p.2 ∧
    ∀ j ∈ s (f n), (Y j.1 n).Over (𝓕.const n) (𝓕.field n) → dist ((p.1 * Y j.1 n).hull (𝓕.const n) (j.2 * κ) / κ) (Stable.termHull 𝓕 n (Y j.1 n) (fun _ => z) j.2) < η n ∧
      ∃ (W : _) (t : Fin 2 → ℝ), (∀ i, 0 < t i) ∧ Height.IsBox (𝓕.term n).height W (fun i => t i * 𝓕.unit n) (η n * 𝓕.unit n) (η n) ∧
        (p.1 * (Y j.1 n * ∏ i, W i)).hull (𝓕.const n) (j.2 * (∏ i, t i) * κ) / κ ≤ (1 + 2 * η n) * ∏ i, t i, fun n => ?_, fun T u h => ?_⟩
  · refine ((𝓕.term n).pads_isPad _ _ (lt_min (mul_pos (e0 n) (𝓕.unit_pos n)) (e0 n))).and ((eventually_all_finset _).2 fun j _ => eventually_imp_distrib_left.2 fun o => ?_)
    obtain ⟨W, t, t0, w, h⟩ := Stable.exists_large n o a0 j.2.1.coe_nonneg (e0 n)
    have := Finset.prod_pos (s := .univ) fun i _ => t0 i
    filter_upwards [Metric.tendsto_nhds.1 (tendsto_term o j.2.1.coe_nonneg z) _ (e0 n), (tendsto_term (o.mul (.prod fun i _ => w.over i))
      (by positivity) z).eventually_le_const (h.trans_lt (show _ < (1 + 2 * η n) * ∏ i, t i by gcongr; linarith [e0 n]))] with p a b using ⟨a, W, t, t0, w, b⟩
  have k (n) : 0 < u n * 𝓕.unit n ^ 2 := mul_pos (h n).1.pos (pow_pos (𝓕.unit_pos n) _)
  have b : 𝓕.Box T fun _ => z := fun ε e => (te.eventually_le_const e).mono fun n l => (h n).1.box.imp fun _ h =>
    ⟨h.1.mono (min_le_of_left_le (mul_le_mul_of_nonneg_right l (𝓕.unit_pos n).le)) (min_le_of_right_le l), h.2⟩
  have eq (j Λ) (l : 0 ≤ Λ) : 𝓕.hullIn (T * Y j) (fun n => u n * 𝓕.unit n ^ 2) Λ = 𝓕.hullAt (Y j) (fun _ => z) Λ := by
    obtain ⟨S, κ, t, g⟩ := exists_isPad y a0
    have cont {T κ} (t : 𝓕.Over T) (p) := (continuousOn_hullIn (κ := κ) (t.mul (y j)) p).comp_continuous NNReal.continuous_coe NNReal.coe_nonneg
    refine (congrFun ((cont b.even.over k).ext_on d (cont t.box.even.over t.unit_pos) fun L m => (((g j).2 L L.2).trans ?_).symm) ⟨Λ, l⟩).trans ((g j).2 Λ l)
    exact 𝓕.lim_eq ((tendsto_hullIn (b.even.over.mul (y j)) k L.2).congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg)
      (by filter_upwards [mem (j, ⟨L, m⟩), y j] with n m y using ((h n).2 _ m y).1.le) te))
  have full := eq none (∏ _ : Fin 2, z) (by positivity)
  rw [show Y none = 1 from rfl, mul_one, hullAt_one a0 (by positivity), min_self] at full
  have ab (j) := absorbed_of_mean b a0 k full (y j) fun Λ l ε e => by
    obtain ⟨L, m, lt⟩ := d.exists_ge ⟨Λ, l.le⟩
    filter_upwards [mem (j, ⟨L, m⟩), y j, te.eventually_le_const (half_pos e)] with n m y le
    obtain ⟨W, t, t0, w, h⟩ := ((h n).2 _ m y).2
    have := mul_pos (k n) (Finset.prod_pos (s := .univ) fun i _ => t0 i)
    refine ⟨W, t, t0, w.mono (mul_le_mul_of_nonneg_right (by linarith) (𝓕.unit_pos n).le) (by linarith),
      (Sys.hull_mono (by positivity) (mul_le_mul_of_nonneg_right (show Λ ≤ L from lt) this.le)).trans ?_⟩
    dsimp only at h
    rw [div_le_iff₀ (k n), mul_assoc (L : ℝ), mul_comm (∏ i, t i), ← mul_assoc (T n)] at h
    nlinarith
  exact ⟨⟨a0, k, b, full, by simpa [Y] using ab none⟩, fun j => ab (some j), fun j => eq (some j)⟩

theorem eventually_pads {P : ∀ n, Sys (Ω n) × ℝ → Prop} (x : ∀ j, 𝓕.Over (X j)) (p : 0 < z)
    (h : ∀ T κ, 𝓕.IsPad T κ (fun _ => z) → (∀ j, 𝓕.Absorbed (T * X j) κ) → (∀ j, ∀ Λ ≥ 0, 𝓕.hullIn (T * X j) κ Λ = 𝓕.hullAt (X j) (fun _ => z) Λ) →
      ∀ᶠ n in 𝓕.𝒰, P n (T n, κ n / 𝓕.unit n ^ 2)) : ∀ᶠ n in 𝓕.𝒰, ∀ᶠ p in (𝓕.term n).pads (z * 𝓕.unit n), P n p := by
  obtain ⟨c, late, good⟩ := exists_auxiliarySystem_of_terms x p
  have pick (n) : ∃ q, c n q ∧ (P n q → ∀ᶠ p in (𝓕.term n).pads (z * 𝓕.unit n), P n p) := by
    have := (𝓕.term n).pads_neBot (mul_pos p (𝓕.unit_pos n))
    by_cases e : ∀ᶠ p in (𝓕.term n).pads (z * 𝓕.unit n), P n p
    · exact (late n).exists.imp fun _ h => ⟨h, fun _ => e⟩
    · exact ((not_eventually.1 e).and_eventually (late n)).exists.imp fun _ h => ⟨h.2, h.1.elim⟩
  choose q m f using pick
  obtain ⟨t, a, e⟩ := good (fun n => (q n).1) (fun n => (q n).2) m
  exact (h _ _ t a e).mono fun n h => f n (by simpa [(𝓕.unit_pos n).ne'] using h)

end Varieties

theorem Variety.pads_of_family {Ω : Lin} [Tensor Ω] [Complete Ω] (V : Variety Ω (Fin 2)) {α : Type} [Countable α] {X : α → ℕ → Sys Ω} {P : Sys Ω × ℝ → Prop} {z : ℝ}
    (x : ∀ j, V.family.Over (X j)) (p : 0 < z)
    (h : ∀ T κ, V.family.IsPad T κ (fun _ => z) → (∀ j, V.family.Absorbed (T * X j) κ) → ∀ᶠ n in V.family.𝒰, P (T n, κ n)) : ∀ᶠ p in V.pads z, P p := by
  simpa using Varieties.eventually_pads (P := fun _ => P) x p fun T κ t a _ => by simpa using h T κ t a

end Maass
