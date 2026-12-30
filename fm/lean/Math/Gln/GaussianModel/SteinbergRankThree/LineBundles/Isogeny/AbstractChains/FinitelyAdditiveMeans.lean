import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.AbstractChains.Defs
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Cone.Extension
noncomputable section
namespace SteinbergRankThree.Isogeny
open MeasureTheory Asymptotics
variable {X Y : Type} {w φ ψ : X → ℝ} {w' : Y → ℝ} {a b : ℝ}

abbrev Tame (w φ : X → ℝ) : Prop := φ =O[⊤] w

theorem Tame.of_le (h : Tame w ψ) (l : ∀ x, |φ x| ≤ ψ x) : Tame w φ := (IsBigO.of_norm_le l).trans h

theorem Tame.bounded (h : Tame w φ) (p : ∀ x, 1 ≤ w x) : ∃ C, ∀ x, |φ x| ≤ C * w x := by
  simpa [isBigO_top, fun x => abs_of_nonneg (zero_le_one.trans (p x))] using h

def growth {E : Type} [NormedAddCommGroup E] (x : E) : ℝ := (1 + ‖x‖) ^ 8

theorem one_le_growth {E : Type} [NormedAddCommGroup E] (x : E) : 1 ≤ growth x := one_le_pow₀ (by simp)

theorem Tame.of_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {φ : E → ℝ} (n : ℕ) (c : Continuous φ)
    (h : ∀ (t : ℝ) x, φ (t • x) = t ^ n * φ x) (l : n ≤ 8 := by norm_num) : Tame growth φ := by
  obtain ⟨C, k⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn c.continuousOn
  refine isBigO_top.2 ⟨C, fun x => ?_⟩
  have p : 0 < 1 + ‖x‖ := by positivity
  conv_lhs => rw [← smul_inv_smul₀ p.ne' x, h, norm_mul]
  rw [mul_comm C, growth, norm_pow, norm_pow, Real.norm_of_nonneg p.le]
  gcongr
  · simp
  · exact k _ (by simp [norm_smul, abs_of_pos p, inv_mul_le_iff₀ p])

structure Mean (w : X → ℝ) where
  val : (X → ℝ) →ₗ[ℝ] ℝ
  one_le (x) : 1 ≤ w x
  one : val 1 = 1
  nonneg {φ : X → ℝ} : Tame w φ → (∀ x, 0 ≤ φ x) → 0 ≤ val φ

namespace Mean
variable {μ : Mean w}

def Has (μ : Mean w) (φ : X → ℝ) (a : ℝ) : Prop := Tame w φ ∧ μ.val φ = a

theorem has (μ : Mean w) (h : Tame w φ) : μ.Has φ (μ.val φ) := ⟨h, rfl⟩

namespace Has

theorem add (h : μ.Has φ a) (k : μ.Has ψ b) : μ.Has (fun x => φ x + ψ x) (a + b) := ⟨h.1.add k.1, h.2 ▸ k.2 ▸ μ.val.map_add φ ψ⟩
theorem sub (h : μ.Has φ a) (k : μ.Has ψ b) : μ.Has (fun x => φ x - ψ x) (a - b) := ⟨h.1.sub k.1, h.2 ▸ k.2 ▸ μ.val.map_sub φ ψ⟩
theorem mul (h : μ.Has φ a) (t : ℝ) : μ.Has (fun x => t * φ x) (t * a) := ⟨h.1.const_mul_left t, h.2 ▸ μ.val.map_smul t φ⟩
theorem congr (h : μ.Has φ a) (e : ∀ x, φ x = ψ x) : μ.Has ψ a := funext e ▸ h
theorem nonneg (h : μ.Has φ a) (l : ∀ x, 0 ≤ φ x) : 0 ≤ a := h.2 ▸ μ.nonneg h.1 l
theorem le (h : μ.Has φ a) (k : μ.Has ψ b) (l : ∀ x, φ x ≤ ψ x) : a ≤ b := sub_nonneg.1 ((k.sub h).nonneg fun x => sub_nonneg.2 (l x))

end Has

theorem const (μ : Mean w) (a : ℝ) : μ.Has (fun _ => a) a := by
  simpa using Has.mul (μ := μ) ⟨Tame.of_le (isBigO_refl w _) (by simpa using μ.one_le), μ.one⟩ a

theorem Has.sum {J : Type} (s : Finset J) {φ : J → X → ℝ} {a : J → ℝ} (h : ∀ j, μ.Has (φ j) (a j)) :
    μ.Has (fun x => ∑ j ∈ s, φ j x) (∑ j ∈ s, a j) := by
  induction s using Finset.cons_induction with
  | empty => exact μ.const 0
  | cons j s _ i => simpa using (h j).add i

def dirac (x : X) (p : ∀ x, 1 ≤ w x) : Mean w := ⟨.proj x, p, rfl, fun _ l => l x⟩

def map (μ : Mean w) (u : X → Y) (p : ∀ y, 1 ≤ w' y) (h : Tame w fun x => w' (u x)) : Mean w' where
  val := μ.val ∘ₗ .funLeft ℝ ℝ u
  one_le := p
  one := μ.one
  nonneg t l := μ.nonneg ((t.comp_tendsto (k := u) Filter.tendsto_top).trans h) fun _ => l _

theorem tame_val {μ : Y → Mean w} (p : ∀ x, 1 ≤ w x) (h : Tame w' fun y => (μ y).val w) (t : Tame w φ) : Tame w' fun y => (μ y).val φ := by
  obtain ⟨C, k⟩ := t.bounded p
  refine .of_le (h.const_mul_left C) fun y => ?_
  have H := ((μ y).has (isBigO_refl w _)).mul C
  exact abs_le.2 ⟨neg_le_iff_add_nonneg.2 ((((μ y).has t).add H).nonneg fun x => neg_le_iff_add_nonneg.1 (abs_le.1 (k x)).1),
    ((μ y).has t).le H fun x => (abs_le.1 (k x)).2⟩

def bind (E : Mean w') (μ : Y → Mean w) (p : ∀ x, 1 ≤ w x) (h : Tame w' fun y => (μ y).val w) : Mean w where
  val := E.val ∘ₗ .pi fun y => (μ y).val
  one_le := p
  one := (congrArg E.val (funext fun y => (μ y).one)).trans E.one
  nonneg t l := E.nonneg (tame_val p h t) fun y => (μ y).nonneg t l

theorem exists_integral [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P] (p : ∀ x, 1 ≤ w x) (i : Integrable w P) :
    ∃ μ : Mean w, ∀ φ, Integrable φ P → μ.val φ = ∫ x, φ x ∂P := by
  let V : Submodule ℝ (X → ℝ) :=
    { carrier := {φ | ∃ ψ, Integrable ψ P ∧ ∀ x, |φ x| ≤ ψ x}
      add_mem' := fun ⟨a, i, h⟩ ⟨b, j, k⟩ => ⟨_, i.add j, fun x => (abs_add_le _ _).trans (add_le_add (h x) (k x))⟩
      zero_mem' := ⟨0, by simp, by simp⟩
      smul_mem' := fun t φ ⟨a, i, h⟩ => ⟨_, i.const_mul |t|, fun x => by simpa using mul_le_mul_of_nonneg_left (h x) (abs_nonneg t)⟩ }
  let U : Submodule ℝ V := ⟨⟨⟨{φ | Integrable φ.1 P}, Integrable.add⟩, integrable_zero ..⟩, fun t _ h => Integrable.smul t h⟩
  let I : U →ₗ[ℝ] ℝ := ⟨⟨fun φ => ∫ x, φ.1.1 x ∂P, fun a b => integral_add a.2 b.2⟩, fun t _ => integral_smul t _⟩
  let K : PointedCone ℝ V := (PointedCone.positive ℝ (X → ℝ)).comap V.subtype
  have m {φ} (i : Integrable φ P) : φ ∈ V := ⟨_, i.abs, fun _ => le_rfl⟩
  obtain ⟨g, e, n⟩ := riesz_extension K ⟨U, I⟩ (fun φ h => integral_nonneg h)
    fun ⟨φ, ψ, i, h⟩ => ⟨⟨⟨ψ, m i⟩, i⟩, fun x => show 0 ≤ ψ x + φ x by linarith [(abs_le.1 (h x)).1]⟩
  obtain ⟨g, rfl⟩ := g.exists_extend
  have e φ (i : Integrable φ P) : g φ = ∫ x, φ x ∂P := e ⟨⟨φ, m i⟩, i⟩
  exact ⟨⟨g, p, (e _ (integrable_const 1)).trans (by simp), fun {φ} t l => let ⟨C, k⟩ := t.bounded p; n ⟨φ, _, i.const_mul C, k⟩ l⟩, e⟩

theorem exists_law {J : Type} [Fintype J] {φ : J → X → ℝ} (μ : Mean w) (t : ∀ j, Tame w (φ j)) (u : Y → X)
    (h : ∀ x, (φ · x) ∈ closure (Set.range fun y => (φ · (u y)))) {ε : ℝ} (e : 0 < ε) :
    ∃ L : Law Y, ∀ j, dist (L.mean fun y => φ j (u y)) (μ.val (φ j)) < ε := by
  classical
  have : (fun j => μ.val (φ j)) ∈ closure (convexHull ℝ (Set.range fun y => (φ · (u y)))) := by
    by_contra n
    obtain ⟨f, c, l, r⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _).closure isClosed_closure n
    have e v : f v = ∑ j, f (fun i => if j = i then 1 else 0) * v j := by simpa [mul_comm] using f.toLinearMap.pi_apply_eq_sum_univ v
    refine r.not_ge ((e _).trans_le ((Has.sum _ fun j => (μ.has (t j)).mul _).le (μ.const c) fun x => ?_))
    exact (e _).ge.trans (l _ (closure_mono (subset_convexHull ℝ _) (h x))).le
  obtain ⟨v, o, d⟩ := Metric.mem_closure_iff.1 this ε e
  obtain ⟨Ω, _, p, z, n, s, m, rfl⟩ := mem_convexHull_iff_exists_fintype.1 o
  choose y k using m
  exact ⟨⟨Ω, p, y, n, s⟩, fun j => by simpa [dist_comm, Law.mean, ← k] using (dist_pi_lt_iff e).1 d j⟩

end Mean
