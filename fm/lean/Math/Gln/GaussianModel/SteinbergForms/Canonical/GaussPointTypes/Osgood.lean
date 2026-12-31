import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular

noncomputable section
namespace SteinbergForms.Canonical.Types
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Set

variable {Z Z' I ι κ : Type} [TopologicalSpace Z] [TopologicalSpace Z'] [Finite ι] [Finite κ] {G : Set Z} {ε θ₀ : ℝ}

variable (Z) in
def ample : Filter Z where
  sets := {s | Dense (interior s)}
  univ_sets := by simp
  sets_of_superset h l := h.mono (interior_mono l)
  inter_sets h k := by simpa using h.inter_of_isOpen_left k isOpen_interior

theorem tendsto_ample {f : Z → Z'} (c : Continuous f) (o : IsOpenMap f) : Tendsto f (ample Z) (ample Z') :=
  fun _ h => (Dense.preimage h o).mono (preimage_interior_subset_interior_preimage c)

theorem exists_of_ample {α : Type} {f : α → Z} {p : Z → Prop} (d : DenseRange f) (h : ∀ᶠ z in ample Z, p z) [Nonempty Z] : ∃ a, p (f a) :=
  (d.exists_mem_open isOpen_interior (Dense.nonempty h)).imp fun _ m => interior_subset m

variable [BaireSpace Z]

theorem osgood {J : Type} (g : G ∈ residual Z) {f : J → Z → ℝ} (s : ℕ → Set J) (c : ∀ n, ∀ j ∈ s n, ContinuousOn (f j) G) (e : 0 < ε)
    (h : ∀ z ∈ G, ∃ n r, ∀ j ∈ s n, |f j z - r| ≤ ε / 4) : ∀ᶠ z in residual Z, ∃ n, ∃ U ∈ 𝓝 z, ∀ j ∈ s n, ∀ x ∈ U ∩ G, ∀ y ∈ U ∩ G, f j x ≤ f j y + ε := by
  obtain ⟨H, l, gδ, d⟩ := mem_residual.1 g
  let C (p : ℕ × ℚ) := {z ∈ G | ∀ j ∈ s p.1, |f j z - p.2| ≤ ε / 2}
  refine mem_of_superset (residual_of_dense_open (isOpen_iUnion fun _ => isOpen_interior)
    (gδ.dense_iUnion_interior_of_closed d (f := fun p => _root_.closure (C p)) (fun _ => isClosed_closure) fun z m => ?_)) (iUnion_subset fun p z m => ?_)
  · obtain ⟨n, r, h⟩ := h z (l m)
    obtain ⟨q, k⟩ := exists_rat_near r (div_pos e four_pos)
    exact mem_iUnion.2 ⟨(n, q), subset_closure ⟨l m, fun j i => (abs_sub_le _ r _).trans (by linarith [h j i])⟩⟩
  refine ⟨p.1, _, mem_interior_iff_mem_nhds.1 m, fun j i x a y b => ?_⟩
  have k {x} (a : x ∈ _root_.closure (C p) ∩ G) : |f j x - p.2| ≤ ε / 2 :=
    ContinuousWithinAt.closure_le (f := fun x => |f j x - p.2|) a.1 (((c _ j i x a.2).mono (sep_subset ..)).sub continuousWithinAt_const).abs
      continuousWithinAt_const fun _ m => m.2 j i
  linarith [abs_le.1 (k a), abs_le.1 (k b)]

variable {Ω : I → Lin} [∀ i, Tensor (Ω i)] [∀ i, ValuedField (Ω i)] {M : I → ℝ}

variable (M) in
structure ConvergesWithoutRankLoss (f : Mat ι κ) (X : ∀ i, (Ω i).Sub ι) : Prop where
  tendsto : ∀ θ > 0, ∃ r, Tendsto (fun i => test (θ * M i) f (X i)) (comap M atTop) (𝓝 r)
  loss : ∀ ε > 0, ∃ D > 0, ∀ᶠ i in comap M atTop, rk ((X i).map f) ≤ test (D * M i) f (X i) + ε

theorem uniform (g : G ∈ residual Z) (pos : ∀ i, 0 < M i) {f : Mat ι Unit} {X : Z → ∀ i, (Ω i).Sub ι} (h : ∀ z ∈ G, ConvergesWithoutRankLoss M f (X z))
    (c : ∀ i, ∀ θ > 0, ContinuousOn (fun z => test θ f (X z i)) G) (e : 0 < ε) (p : 0 < θ₀) : ∀ᶠ z in residual Z, ∀ᶠ U in (𝓝 z).smallSets,
      ∀ᶠ i in comap M atTop, ∀ θ ≥ θ₀, ∀ x ∈ U ∩ G, ∀ y ∈ U ∩ G, test (θ * M i) f (X x i) ≤ test (θ * M i) f (X y i) + ε := by
  have basis := (atTop_hasAntitoneBasis_of_archimedean (R := ℝ)).1.comap M
  have one (q : {q : ℚ // (0 : ℝ) < q}) := osgood g (f := fun i z => test (q * M i) f (X z i)) (fun n => {i | n ≤ M i})
    (fun _ i _ => c i _ (mul_pos q.2 (pos i))) (half_pos e) fun z m =>
      let ⟨r, t⟩ := (h z m).tendsto _ q.2
      (basis.eventually_iff.1 (t (Metric.closedBall_mem_nhds r (by positivity)))).imp fun _ k => ⟨r, k.2⟩
  have tail := osgood g (f := fun (j : I × ℝ) z => test (j.2 * M j.1) f (X z j.1)) (fun n => {j | n ≤ M j.1 ∧ n < j.2})
    (fun n j m => c _ _ (mul_pos (n.cast_nonneg.trans_lt m.2) (pos _))) e fun z m => by
      obtain ⟨D, D0, l⟩ := (h z m).loss (ε / 8) (by positivity)
      obtain ⟨r, t⟩ := (h z m).tendsto D D0
      obtain ⟨n, -, k⟩ := basis.eventually_iff.1 (l.and (Metric.tendsto_nhds.1 t (ε / 8) (by positivity)))
      refine ⟨max n ⌈D⌉₊, r, fun ⟨i, θ⟩ m => ?_⟩
      simp only [Nat.cast_max, max_le_iff, max_lt_iff] at m
      have le := mul_le_mul_of_nonneg_right ((Nat.le_ceil D).trans m.2.2.le) (pos i).le
      obtain ⟨a, b⟩ := k m.1.1
      have q := mul_pos D0 (pos i)
      rw [Real.dist_eq, abs_lt] at b
      exact abs_le.2 ⟨by linarith [test_mono f (X z i) le], by linarith [test_le_rk_map f (X z i) (q.trans_le le)]⟩
  filter_upwards [eventually_countable_forall.2 one, tail] with z one ⟨n, U, u, tail⟩
  have mid : ∀ᶠ U in (𝓝 z).smallSets, ∀ᶠ i in comap M atTop, ∀ θ ∈ Icc θ₀ n, ∀ x ∈ U ∩ G, ∀ y ∈ U ∩ G, test (θ * M i) f (X x i) ≤ test (θ * M i) f (X y i) + ε := by
    refine isCompact_Icc.induction_on (s := Icc θ₀ n) (by simp) (fun _ _ l h => h.mono fun _ h => h.mono fun _ h θ m => h θ (l m))
      (fun _ _ h k => (h.and k).mono fun _ h => (h.1.and h.2).mono fun _ h θ m => m.elim (h.1 θ) (h.2 θ)) fun θ m => ?_
    have θ0 := p.trans_le m.1
    obtain ⟨q, lo, hi⟩ := exists_rat_btwn (show θ / (1 + ε / 2) < θ from div_lt_self θ0 (by linarith))
    have q0 := lt_trans (by positivity : 0 < θ / (1 + ε / 2)) lo
    obtain ⟨n, U, u, k⟩ := one ⟨q, q0⟩
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hi ((div_lt_iff₀ (by positivity)).1 lo)), eventually_smallSets.2 ⟨U, u, fun V l =>
      basis.eventually_iff.2 ⟨n, trivial, fun i big t ⟨a, b⟩ x mx y my => ?_⟩⟩⟩
    have := pos i
    have le := mul_le_mul_of_nonneg_right a this.le
    have slow := mul_sub_test_le f (X x i) le
    rw [mul_right_comm, mul_right_comm t, mul_le_mul_iff_left₀ this] at slow
    have r : rk ((X x i).map f) ≤ 1 := by simpa using rk_le_card ((X x i).map f)
    have t0 := q0.trans_le a
    have : test (t * M i) f (X x i) - test (q * M i) f (X x i) ≤ ε / 2 :=
      le_of_mul_le_mul_left (by nlinarith [test_nonneg (θ := t * M i) f (X x i)]) q0
    linarith [k i big x ⟨l mx.1, mx.2⟩ y ⟨l my.1, my.2⟩, test_mono f (X y i) le]
  filter_upwards [mid, eventually_smallSets_subset.2 u] with V mid l
  filter_upwards [mid, basis.mem_of_mem (i := n) trivial] with i mid big θ a x mx y my
  obtain b | b := le_or_gt θ n
  exacts [mid θ ⟨a, b⟩ x mx y my, tail (i, θ) ⟨big, b⟩ x ⟨l mx.1, mx.2⟩ y ⟨l my.1, my.2⟩]

structure Closed (P : ∀ {ι : Type} [Finite ι], (∀ i, (Ω i).Sub ι) → Prop) : Prop where
  top {ι : Type} [Finite ι] : P (ι := ι) fun _ => ⊤
  inf {ι : Type} [Finite ι] {X Y : ∀ i, (Ω i).Sub ι} : P X → P Y → P fun i => X i ⊓ Y i
  map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X} : P X → P fun i => (X i).map f
  comap {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X} : P X → P fun i => (X i).comap f
  perm {ι : Type} [Finite ι] (g : Equiv.Perm Site) {X : ∀ i, (Ω i).Sub ι} : P X → P fun i => perm g (X i)

namespace Closed
variable {P : ∀ {ι : Type} [Finite ι], (∀ i, (Ω i).Sub ι) → Prop} (h : Closed P) {α : Type} {X : α → ∀ i, (Ω i).Sub ι}
include h

theorem finsetInf (F : Finset α) (k : ∀ a, P (X a)) : P fun i => F.inf (X · i) := by
  induction F using Finset.cons_induction with
  | empty => exact h.top
  | cons a F _ m => simpa using h.inf (k a) m

theorem pi [Finite α] (k : ∀ a, P (X a)) : P fun i => .pi (X · i) := by
  have := Fintype.ofFinite α
  convert h.finsetInf .univ fun a => h.comap (.pull (a, ·)) (k a) using 2
  ext; simp [Function.comp_def]

end Closed
end SteinbergForms.Canonical.Types
