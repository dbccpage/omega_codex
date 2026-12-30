import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Frame.NarrowSamples
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.RandomBranchSample.Basic
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.RandomBranchSample.HeightsCongruences

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

namespace Frame

open CatZeroCone EuclideanCone CompleteMetricLattice
open scoped RealInnerProductSpace NNReal

open Function

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {A y R : ℝ → G.Sub} {σ t ε θ : ℝ} {Q : Set ℕ}

theorem isSample_left (h : IsSample P σ t y) : IsSample P σ t fun u => G.tensor.left (y u) := by
  rw [G.left_eq]
  exact ⟨h.pos, h.tame.map _, h.height.mono fun _ h => h.map _, by simpa only [Embedding.val_sub] using h.le_val,
    fun R hR => by simpa only [G.left_eq, G.rename_rename_sub] using h.semistable_rename (IndexRelabelling.even.trans IndexRelabelling.even) hR⟩

theorem closes_narrow (h : Closes P σ t y A R) : Closes P σ t (fun u => G.tensor.left (y u)) A fun u => narrow (R u) := by
  refine ⟨h.rational.map _, h.relVal_le.mono fun u le => ?_, by simpa only [narrow, Embedding.val_sub] using h.val_le⟩
  rwa [← (G.rename (Move.both IndexRelabelling.even (.refl ℕ))).relVal_sub, InfHomClass.map_inf, Sample.both_left, Sample.both_right,
    G.rename_refl, ← G.left_eq] at le

theorem closes_word {α : Type} (Φ : Word α) : ∃ C : ℝ, ∀ {σ t : ℝ} {y : ℝ → G.Sub} {A R : α → ℝ → G.Sub}, IsSample P σ t y →
    (∀ a, Closes P σ t y (A a) (R a)) → Closes P (C * σ) t y (fun u => Φ.eval (A · u)) fun u => Φ.eval (R · u) := by
  induction Φ with
  | var a => exact ⟨1, fun _ h => by simpa using h a⟩
  | bot => exact ⟨0, fun {_ t y _ _} _ _ => by simpa using Closes.of_rational (P := P) Algebraic.bot t y⟩
  | top => exact ⟨0, fun {_ t y _ _} _ _ => by simpa using Closes.of_rational (P := P) Algebraic.top t y⟩
  | sup _ _ i j =>
    obtain ⟨⟨a, i⟩, b, j⟩ := And.intro i j
    exact ⟨2 * (a + b + 1), fun hy h => ((i hy h).sup (j hy h) hy).mono hy.pos (by linarith)⟩
  | inf _ _ i j =>
    obtain ⟨⟨a, i⟩, b, j⟩ := And.intro i j
    exact ⟨2 * (a + b + 1), fun hy h => ((i hy h).inf (j hy h) hy).mono hy.pos (by linarith)⟩

variable (P A) in
structure Samples where
  σ : ℕ → ℝ
  t : ℕ → ℝ
  y : ℕ → ℝ → G.Sub
  R : ℕ → ℝ → ℝ → G.Sub
  tendsto : Tendsto σ atTop (𝓝[>] 0)
  sample : ∀ m, IsSample P (σ m) (t m) (y m)
  closes : ∀ m v, Closes P (σ m) (t m) (y m) (fun u => A (u + v)) (R m v)
  room : ∀ m v u, ∃ V, R m v u = narrow (narrow V)

theorem nonempty_samples (h : Closable P A) : Nonempty (Samples P A) := by
  choose t y sample R closes using fun m : ℕ => h _ (Nat.one_div_pos_of_nat (n := m))
  exact ⟨⟨_, t, _, _, tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall fun _ => mem_Ioi.2 Nat.one_div_pos_of_nat⟩,
    fun m => isSample_left (isSample_left (sample m)), fun m v => closes_narrow (closes_narrow (closes m v)), fun _ _ _ => ⟨_, rfl⟩⟩⟩

namespace Samples

variable (T : Samples P A)

theorem small (pos : 0 < ε) : ∀ᶠ m in atTop, T.σ m ∈ Ioc 0 ε := T.tendsto.eventually (Ioc_mem_nhdsGT pos)

theorem exchange {κ : Type} (Φ : Word (ℕ × ℕ × κ)) (pos : 0 < ε) : ∀ᶠ m in atTop, ∀ (c : κ → ℝ) (o : ℕ) (level : ℕ → ℕ) (w : ℕ → ℝ),
    level o = m → ∀ᶠ x in atTop, |val (Φ.eval (branchLetter (fun s v => T.R (level s) (v - w s) (w s + x)) c)) -
      val (Φ.eval (branchLetter (update (fun s v => T.R (level s) (v - w s) (w s + x)) o fun v => G.tensor.right (A (v + x))) c))| ≤ ε := by
  obtain ⟨C, hC⟩ := closes_word (G := G) (P := P) Φ
  filter_upwards [((T.tendsto.mono_right nhdsWithin_le_nhds).const_mul (C + 2)).eventually_le_const (u := ε) (by simpa using pos)]
    with m small c o level w eq
  obtain ⟨k, own, other⟩ := exists_isolate G o
  have hy := T.sample m
  have := (hC (A := fun a u => branchLetter (update (fun s v => T.R (level s) (v - w s) (w s + (u - w o))) o
      fun v => G.tensor.right (A (v + (u - w o)))) c a)
    (R := fun a u => k.sub (branchLetter (fun s v => T.R (level s) (v - w s) (w s + (u - w o))) c a)) hy fun ⟨s, e, j⟩ => by
      have comm (a u : ℝ) : a + (u - w o) = u + (a - w o) := by ring
      by_cases same : s = o
      · simp only [branchLetter, same, update_self, own, place_right, add_sub_cancel, eq, comm (c j)]
        exact (T.closes m _).rename _
      · simp only [branchLetter, update_of_ne same, other s same, comm (w s)]
        exact (Closes.of_rational (((T.closes _ _).rational.shift _).map _) _ _).mono hy.pos hy.nonneg).abs_val_sub_le hy
  filter_upwards [(IsRange.tendsto_add atTop (w o)).eventually this] with x le
  simp only [add_sub_cancel_right, ← Word.map_eval, Embedding.val_sub] at le
  exact le.trans (by linarith)

variable (hε : 0 < ε) (hθ : 0 < θ) (inv : ∀ᶠ u in atTop, InvariantAt P Q ε θ A u) (v : ℝ)

include inv in
theorem height_given : ∀ᶠ u in atTop, NearHeight (A (u + v)) ε (exp v / θ * exp u) :=
  ((IsRange.tendsto_add atTop v).eventually inv).mono fun u h => h.height.mono le_rfl (le_of_eq (by rw [exp_add]; ring))

include hε inv in
theorem dist_le {v' : ℝ} (near : v' ∈ Icc v (v + θ)) : ∀ᶠ m in atTop, ∀ᶠ x in atTop, dist (T.R m v x) (T.R m v' x) ≤ 100 * ε := by
  filter_upwards [T.small hε] with m small
  filter_upwards [(T.closes m v).dist_le (T.closes m v') (T.sample m), (IsRange.tendsto_add atTop v).eventually inv] with x le h
  linarith [h.dist_le (x + v') ⟨by linarith [near.1], by linarith [near.2]⟩, small.2]

include hε hθ inv

theorem height (base : G.HasBaseCurve P) :
    ∀ᶠ m in atTop, ∀ᶠ x in atTop, ∃ S : G.Sub, S.DegGE (-(100 / θ / ε * exp v) * exp x) ∧ dist (T.R m v x) S ≤ 100 * ε := by
  obtain ⟨g, hg⟩ := exists_rename_eq_narrow G ((Move.both IndexRelabelling.even (.refl ℕ)).trans IndexRelabelling.even)
  filter_upwards [T.small (ε := min ε (exp v / θ)) (by positivity)] with m small
  filter_upwards [(T.closes m v).nearHeight base (T.sample m) hε small (height_given inv v)] with x h
  obtain ⟨V, hV⟩ := T.room m v x
  have back : (G.rename g).sub (G.tensor.left (T.R m v x)) = T.R m v x := by
    rw [hV, G.left_eq]; exact (congrArg _ (G.rename_rename_sub ..)).trans (hg _)
  obtain ⟨S, near, deg⟩ := h.map (G.rename g)
  exact ⟨S, ⟨deg.1, le_of_eq_of_le (by ring) deg.2⟩, by rwa [back, dist_comm] at near⟩

theorem distAt_le (base : G.HasBaseCurve P) {p : ℕ} (mem : p ∈ Q) (large : max θ⁻¹ (exp (1 / (ε * θ ^ 2))) ≤ p) :
    ∀ᶠ m in atTop, ∀ᶠ x in atTop, distAt P p (θ * exp v * exp x) (T.R m v x) (T.R m (v + log p) x) ≤ 100 * √ε := by
  have big := log_le_log (exp_pos _) (le_of_max_le_right large)
  rw [log_exp] at big
  filter_upwards [T.small (ε := min ε (exp v / θ)) (by positivity)] with m small
  refine (T.closes m v).distAt_le base (T.sample m) (T.closes m _) hε (by positivity) small ?_ (height_given inv v) ?_
  · calc exp v / θ = ε * (θ * exp v * (1 / (ε * θ ^ 2))) := by field_simp
      _ ≤ _ := by gcongr
  · filter_upwards [(IsRange.tendsto_add atTop v).eventually inv] with x h
    rw [mul_assoc, ← exp_add, add_comm v x, ← add_assoc]
    exact h.distAt_le p mem (le_of_max_le_left large)

end Samples

end Frame

end FontaineMazurTheory.Monodromy
