import Gln.GaussianModel.RationalPoints.Construction.Configurations.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
namespace GaussianFoundations.Points.Construction.WeightedConfiguration
open Finset Zeros.Spectrum Filter Topology
open Zeros (Spectrum)
open Rules (mass comass)
open scoped RealInnerProductSpace
variable {Z : Flow} {S : Spectrum Z} {I : Type*} {s t : Finset I} {i : I} {g : WeightedConfiguration S I} {x : I → Z → ℝ} {δ b : I → ℝ} {a : ℝ}

theorem spread_nonneg (V : Submodule ℝ S.N) : 0 ≤ spread V := abs_nonneg _

theorem Spare.mono {δ'} (h : g.Spare s δ) (l : ∀ i ∈ s, δ' i ≤ δ i) : g.Spare s δ' :=
  ⟨h.1, h.2.imp fun _ h => ⟨h.1, fun i m => by linarith [h.2 i m, l i m]⟩⟩

theorem Spare.subset (h : g.Spare s δ) (l : t ⊆ s) : g.Spare t δ :=
  ⟨fun i a j b => h.1 i (l a) j (l b), h.2.imp fun _ k => ⟨fun i a j b => k.1 i (l a) j (l b), fun i a => lt_of_le_of_lt
    (add_le_add (sum_le_sum_of_subset_of_nonneg l fun j b _ => add_nonneg (h.1 i (l a) j b).profile.mass_nonneg (k.1 i (l a) j b).nonneg.1) le_rfl) (k.2 i (l a))⟩⟩

theorem Spare.lt (h : g.Spare s δ) (a : i ∈ s) : δ i < g.w i := h.2.elim fun _ k => lt_of_le_of_lt
  (le_add_of_nonneg_left (sum_nonneg fun j b => add_nonneg (h.1 i a j b).profile.mass_nonneg (k.1 i a j b).nonneg.1)) (k.2 i a)

theorem exists_spare (h : g.Room s) : ∃ ε > 0, g.Spare s fun _ => ε := by
  obtain ⟨d, m, k, l⟩ := h
  obtain ⟨ε, p, e⟩ := (s.eventually_all.2 fun i a => eventually_lt_nhds (lt_sub_iff_add_lt'.2 (l i a))).exists_gt (a := 0)
  exact ⟨ε, p, d, m, k, fun i a => lt_sub_iff_add_lt'.1 (e i a)⟩

theorem room_of_disjoint {u u' : I → I → Z → ℝ} (d : ∀ i j, S.Divisor (g.ψ i j)) (adj : ∀ i j, Z.adj (u i j + u' i j) = u j i + u' j i)
    (h : ∀ i j, Smooth (u i j) ∧ S.Principal (g.ψ i j + u i j)) (h' : ∀ i j, Smooth (u' i j) ∧ S.Principal (g.ψ i j + u' i j))
    (disjoint : ∀ i j z, u i j z = 0 ∨ u' i j z = 0) (l : ∀ i ∈ s, ∑ j ∈ s, (mass (g.ψ i j) + mass (u i j + u' i j)) < g.w i) : g.Room s :=
  ⟨fun i _ j _ => d i j, fun i j => mass (u i j + u' i j), fun i _ j _ => ⟨_, ((h i j).1.add (h' i j).1).profile, le_rfl, by simp only [← adj i j, Rules.mass_adj, le_rfl],
    fun z => (disjoint i j z).elim (⟨_, (h i j).1, le_add_of_nonneg_right (h' i j).1.2, ·, (h i j).2⟩)
      (⟨_, (h' i j).1, le_add_of_nonneg_left (h i j).1.2, ·, (h' i j).2⟩)⟩, by simpa using l⟩

theorem Spare.extend (h : g.Spare s δ) (d : ∀ i ∈ s, S.Divisor (x i)) (m : ∀ i ∈ s, S.Margin (x i) (δ i) (b i)) (l : ∑ i ∈ s, b i < a) :
    (g.extend s x a).Room s.insertNone := by
  obtain ⟨e, n, k, r⟩ := h
  refine ⟨?_, Option.elim' (Option.elim' 0 b) fun i => Option.elim' (δ i) (n i), ?_, ?_⟩ <;> simp only [forall_mem_insertNone]
  · exact ⟨⟨.zero, fun i a => (d i a).adj⟩, fun i a => ⟨d i a, e i a⟩⟩
  · exact ⟨⟨Principal.zero.margin, fun i a => (m i a).adj⟩, fun i a => ⟨m i a, k i a⟩⟩
  · exact ⟨by simp [WeightedConfiguration.extend, sum_add_distrib, Rules.mass_adj]; linarith, fun i a => by simp [WeightedConfiguration.extend]; linarith [r i a]⟩

variable [S.Growth]

theorem eventually_room (h : g.Room s) (d : ∀ i ∈ s, S.Divisor (x i)) : ∀ᶠ a in atTop, (g.extend s x a).Room s.insertNone := by
  obtain ⟨ε, p, h⟩ := exists_spare h
  choose! b m using fun i a => exists_margin (S := S) (d i a).test p
  exact (eventually_gt_atTop _).mono fun _ => h.extend d m

theorem exists_margin_norm (V : Submodule ℝ S.N) [FiniteDimensional ℝ V] :
    ∃ C > 0, ∀ f, S.FinTest f → S.classOf f ∈ V → S.Margin f (C * ‖S.classOf f‖) (C * ‖S.classOf f‖) := by
  let B := stdOrthonormalBasis ℝ V
  choose ψ d e _ using fun k => exists_divisor_low (B k).1 0 one_pos
  have one (k) : ∃ C ≥ 0, ∀ t : ℝ, S.Margin (t • ψ k) (|t| * C) (|t| * C) := by
    obtain ⟨a, p⟩ := exists_margin (S := S) (d k).test one_pos
    obtain ⟨b, q⟩ := exists_margin (S := S) (d k).test.neg one_pos
    refine ⟨1 ⊔ a ⊔ b, by simp, fun t => ?_⟩
    rcases abs_choice t with h | h
    · simpa only [h] using (p.mono (b := 1 ⊔ a ⊔ b) (b' := 1 ⊔ a ⊔ b) (by simp) (by simp)).smul (abs_nonneg t)
    · simpa only [h, neg_smul_neg] using (q.mono (b := 1 ⊔ a ⊔ b) (b' := 1 ⊔ a ⊔ b) (by simp) (by simp)).smul (abs_nonneg t)
  choose C p m using one
  refine ⟨∑ k, C k + 1, add_pos_of_nonneg_of_pos (sum_nonneg fun k _ => p k) one_pos, fun f t v => ?_⟩
  have l : ∑ k, |⟪B k, ⟨_, v⟩⟫| * C k ≤ (∑ k, C k + 1) * ‖S.classOf f‖ := by
    grw [← zero_le_one (α := ℝ), add_zero, sum_mul]
    exact sum_le_sum fun k _ => by have := p k; grw [abs_real_inner_le_norm, B.norm_eq_one]; simp [mul_comm]
  have fin := FinTest.sum (s := univ) fun k _ => (d k).fin.smul ⟪B k, ⟨_, v⟩⟫
  refine ((Margin.sum fun k _ => m k _).mono l l).congr t.test ?_
  rw [← t.val_classOf, ← fin.val_classOf, classOf_sum fun k _ => (d k).fin.smul _]
  simpa [classOf_smul (d _).fin, e] using congrArg (·.1.val) (B.sum_repr' ⟨_, v⟩)

theorem margin_spread {V : Submodule ℝ S.N} [FiniteDimensional ℝ V] {f} (t : S.FinTest f) (m : S.classOf f ∈ V) (p : 0 < a) :
    S.Margin f a (spread V * ‖S.classOf f‖ ^ 2 / a) := by
  suffices h : ∃ C, ∀ f, S.FinTest f → S.classOf f ∈ V → ∀ δ > 0, S.Margin f δ (C * ‖S.classOf f‖ ^ 2 / δ) from
    (Classical.epsilon_spec h f t m a p).mono le_rfl (by gcongr; exact le_abs_self _)
  obtain ⟨u, -, unit⟩ := N.exists_central V
  obtain ⟨C, pC, h⟩ := exists_margin_norm u.ideal
  refine ⟨C ^ 2, fun f t m δ p => ?_⟩
  by_cases e : S.classOf f = 0
  · exact (t.principal e).margin.mono p.le (by positivity)
  have pos := norm_pos_iff.2 e
  obtain ⟨z, q⟩ : ∃ z : Z, Z.exp z = (δ / (C * ‖S.classOf f‖)) ^ 2 :=
    ⟨Z.real (Real.log ((δ / (C * ‖S.classOf f‖)) ^ 2)), .trans (by simp) (Real.exp_log (by positivity))⟩
  have := (h _ (t.shift z) ⟨N.shift z (S.classOf f), by simp [classOf_shift t, N.mul_shift, unit _ m]⟩).shift z⁻¹
  rw [classOf_shift t, N.norm_shift, Z.exp_inv, q, Real.sqrt_sq (by positivity)] at this
  convert this using 1
  · ext; simp [Flow.shift]
  all_goals field_simp

end GaussianFoundations.Points.Construction.WeightedConfiguration
