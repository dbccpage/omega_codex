import Gln.GaussianModel.RankTwo.SignComparison.Defs
import Gln.GaussianModel.RankTwo.Descent.Frames.EmbeddingLemmaFamily
import Gln.GaussianModel.RankTwo.SignComparison.Twist.Scaling.StableHullBlocks

noncomputable section
namespace RankTwoForms.Same.Twist.Solve
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Surf
variable {k k' : Lin} [Tensor k] [Complete k] [Tensor k'] [Complete k'] {T : Surf k} {T' : Surf k'} {f : SitedFieldEmbedding k k'} {X Y : ℕ → Sys (Fun k)} {α β : T.SystemClass₂}
  {d : Fin 2 → ℝ} {z z' ε Λ : ℝ}

theorem approaches_map (h : T.IsChange T' f) (x : T.Approaches X α) : T'.Approaches (fun n => Fun.sys f.toPoint (X n)) (h.cl α) := by
  refine ⟨fun n => h.fixed (x.fixed n), ((h.cl.continuous.tendsto _).comp x.tendsto).congr fun n => h.cl_cls (x.fixed n),
    fun ε p => (x.tails ε p).imp fun Λ ⟨l, t⟩ => ⟨l, t.mono fun n t i => ?_⟩⟩
  rw [← h.cl_cls (x.fixed n), ← h.toChange_sys, h.toChange.tilt_sys i (x.fixed n).over.exists.choose_spec l]
  exact t i

theorem line_map (h : T.IsChange T' f) (x : T.V.family.Line X) : T'.V.family.Line fun n => Fun.sys f.toPoint (X n) :=
  (x.map h.toChange.family).congr (.of_forall fun _ => h.toChange_sys _)

theorem dot_eq (x : T.Approaches X α) (y : T.Approaches Y β) : T.V.family.dot (T.V.family.cls X) (T.V.family.cls Y) = dot α β := by
  refine tendsto_nhds_unique (x.converges.tendsto_dot y.converges) ?_
  have : Continuous fun p : T.SystemClass₂ × T.SystemClass₂ => dot p.1 p.2 := by fun_prop
  exact ((this.tendsto _).comp (x.tendsto.prodMk_nhds y.tendsto)).congr fun n => by simp [T.dot_cls, Varieties.dot_apply]; rfl

theorem deg_eq (x : T.Approaches X α) : T.V.family.deg X = α.1 := by
  have := x.converges.rational
  ext; simp [← x.proj, Varieties.degree_cls this]

theorem le_hull {τ : ℝ} (l : T.V.family.Line X) (x : T.Approaches X α) (p : ∀ i, 0 ≤ d i) (q : 0 ≤ Λ) (t : 0 < τ) (e : 0 < ε) :
    ∀ᶠ n in hyperfilter ℕ, min ((α.1 0 + d 0) * (α.1 1 + d 1) - ‖α.2‖ ^ 2) Λ - ε ≤ T.V.hull (X n) (d · + τ) Λ := by
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt e (Λ + 2)
  obtain ⟨δ, δ0, h⟩ := T.V.family.hullAt_le_hull_mul η0
  obtain ⟨B, b⟩ := T.V.family.exists_box p
  obtain ⟨C, c⟩ := T.V.family.exists_box (a := fun _ => τ) fun _ => t.le
  have y := mul_pos δ0 t
  have ev (n) : ∀ᶠ m in hyperfilter ℕ, T.V.hull (X n * B m) (fun _ => δ * τ) Λ < T.V.hull (X n) (d · + τ) Λ + η * Λ + η := by
    have o := (x.fixed n).over.exists.choose_spec
    have o' := (x.fixed n).over.mul b.even.over
    refine (Scale.tendsto_hull o' y q).eventually_lt_const (lt_add_of_le_of_pos ((h o' c (fun _ => ⟨y, le_rfl⟩) q).trans_eq ?_) η0)
    rw [mul_assoc, mul_comm _ (B * C), ← Heights.ExactFrameFilter.hull_eq_family (V := T.V) (Z := X n) o (b.mul c) (fun i => add_pos_of_nonneg_of_pos (p i) t) q]; rfl
  choose m hi box using fun n : ℕ => ((ev n).and (b (1 / (n + 1)) (by positivity))).exists
  replace box : T.V.family.Box (B ∘ m) d := fun ε e =>
    ((tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop).eventually_le_const e).mono fun n l =>
      (box n).imp fun _ h => ⟨h.1.mono (by simpa using l) l, h.2⟩
  have v : T.V.family.vol (T.V.family.cls (X * B ∘ m)) = (α.1 0 + d 0) * (α.1 1 + d 1) - ‖α.2‖ ^ 2 := by
    rw [Varieties.cls_mul l.rational box.even.rational, box.cls_eq, Varieties.vol_eq_dot]
    simp [dot_eq x x, show ∀ i, T.V.family.dot (T.V.family.cls X) (T.V.family.ruling i) = _ from fun _ => Varieties.dot_comm .., Varieties.dot_ruling,
      Varieties.degree_ruling, Varieties.degree_cls l.rational, deg_eq x, dot_self]; ring
  replace l := l.mul box.line
  have lo := Varieties.hull_le_hullAt l.over (fun _ => y) q
  rw [l.hull_eq q, v] at lo
  filter_upwards [(Scale.tendsto_hull l.over y q).eventually_const_lt (sub_lt_self _ η0)] with n (h : _ < T.V.hull (X n * B (m n)) _ _)
  linarith [hi n]

theorem embeds_mul {ν} (l : T.V.family.Line X) (m : T.V.family.Line Y) (x : T.Approaches X (fun _ => z, ν)) (y : T.Approaches Y (fun _ => z, -ν)) (lt : 2 * z < z')
    (e : 0 < ε) : ∀ᶠ n in hyperfilter ℕ, ∀ᶠ p in T.V.pads z', Sys.Embeds T.V.const ε (X n * Y n) p.1 := by
  have even := l.even.mul m.even
  rw [deg_eq x, deg_eq y] at even
  rw [← mul_one z']
  refine even.embeds ?_ (fun _ => by simp; linarith) e
  rw [(l.mul m).hull_eq (by simpa using sq_nonneg _), Varieties.cls_mul l.rational m.rational, Varieties.vol_eq_dot]
  simp [dot_eq x x, dot_eq x y, dot_eq y x, dot_eq y y, dot]; linarith

end RankTwoForms.Same.Twist.Solve
