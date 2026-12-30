import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.TotalSpace.InnerDivisors
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.Kernels.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Factors.Defs

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit
open GaussianFoundations Grand Grand.Limit Filter Topology Set
open FormsAsCovers.Cover.Model (Special)

namespace Diagonal.True.Footed
variable {L : Lin} [World L] [Arith L] {n d : ℕ} [HasField n] [NeZero n] {P α : Type} [Divisors P] [Fintype α] {𝓖 : Grand.Setting L n} {X : Summit.Model P d}
  {turn : (α → Special n) → P → P} {R : Footed 𝓖 X turn} {u v : P → ℝ}

theorem IsInner.same (a : R.IsInner u) (e : u = v := by module) : R.IsInner v := e ▸ a

theorem Comes.exists_abs_le (a : R.Comes u) : ∃ M > 0, ∀ p, |u p| ≤ M * R.size p := by
  obtain ⟨w, c, rfl⟩ := a
  obtain ⟨M, l⟩ := Divisors.exists_le c
  refine ⟨|M| + 1, by positivity, fun p => ?_⟩
  obtain ⟨q, e⟩ | e := R.map.isPull.apply p <;> simp only [size, e]
  exacts [(l q).trans (mul_le_mul_of_nonneg_right ((le_abs_self M).trans (lt_add_one _).le) (majorant_pos q).le), by simp]

variable (R) in
structure Both (π : P → P) (u : P → ℝ) : Prop where
  comes : R.Comes u
  inner : R.IsInner u ∧ R.IsInner (u ∘ π)

variable {π : P → P}

theorem IsInner.both (a : R.IsInner u) (b : R.IsInner (u ∘ π)) : R.Both π u := ⟨a.1, a, b⟩

namespace Both

theorem same (a : R.Both π u) (e : u = v := by module) : R.Both π v := e ▸ a

theorem add (a : R.Both π u) (b : R.Both π v) : R.Both π (u + v) := (a.2.1.add b.2.1).both (a.2.2.add b.2.2)

theorem sup (a : R.Both π u) (b : R.Both π v) : R.Both π (u ⊔ v) := (a.2.1.sup b.2.1).both (a.2.2.sup b.2.2)

theorem smul (a : R.Both π u) {t : ℝ} (z : 0 ≤ t) : R.Both π (t • u) := (a.2.1.smul z).both (a.2.2.smul z)

theorem of_limit [l : Fact (R.size ∘ π ≤ R.size)] (h : ∀ ε > 0, ∃ v, R.Both π v ∧ ∀ p, |u p - v p| ≤ ε * R.size p) : R.Both π u :=
  (IsInner.of_limit fun ε z => (h ε z).imp fun _ => .imp_left (·.2.1)).both
    (.of_limit fun ε z => let ⟨_, a, b⟩ := h ε z; ⟨_, a.2.2, fun p => (b _).trans (mul_le_mul_of_nonneg_left (l.1 p) z.le)⟩)

end Both

variable [Fact (R.size ∘ π ≤ R.size)]
variable (size : R.Both π R.size)
include size

theorem exists_absorb {G : ℕ → P → ℝ} (k : ∀ j, R.Both π (G j) ∧ 0 ≤ G j) : ∃ W, ∀ j, ∃ x > (0 : ℝ), R.Both π (W - x • G j) ∧ 0 ≤ W - x • G j := by
  choose M M0 le using fun j => (k j).1.1.exists_abs_le
  have x0 (j) : 0 < (1 / 2) ^ j / M j := div_pos (by positivity) (M0 j)
  have sum {f : ℕ → P → ℝ} (h : ∀ j, R.Both π (f j) ∧ ∀ p, ‖f j p‖ ≤ (1 / 2) ^ j * R.size p) : R.Both π fun p => ∑' j, f j p := .of_limit fun ε z => by
    obtain ⟨m, l⟩ := ((tendsto_sum_nat_add fun j => (1 / 2 : ℝ) ^ j).eventually_le_const z).exists
    refine ⟨∑ j ∈ .range m, f j, Finset.sum_induction _ _ (fun _ _ => .add) (size.smul le_rfl).same fun j _ => (h j).1, fun p => ?_⟩
    rw [← ((summable_geometric_two.mul_right _).of_norm_bounded (h · |>.2 p)).sum_add_tsum_nat_add m, Finset.sum_apply, add_sub_cancel_left]
    exact (tsum_of_norm_bounded (((summable_nat_add_iff m).2 summable_geometric_two).hasSum.mul_right _) fun j => (h _).2 p).trans
      (mul_le_mul_of_nonneg_right l (by simpa using (norm_nonneg _).trans ((h 0).2 p)))
  have each (j p) : ‖(1 / 2) ^ j / M j * G j p‖ ≤ (1 / 2) ^ j * R.size p := by
    have := M0 j; grw [Real.norm_eq_abs, abs_mul, le, abs_of_pos (x0 j), ← mul_assoc, div_mul_cancel₀ _ this.ne']
  refine ⟨fun p => ∑' j, (1 / 2) ^ j / M j * G j p, fun i => ⟨_, x0 i, ?_⟩⟩
  have y0 (j) : 0 ≤ if j = i then 0 else (1 / 2) ^ j / M j := ite_nonneg le_rfl (x0 j).le
  rw [show (fun p => ∑' j, (1 / 2) ^ j / M j * G j p) - ((1 / 2) ^ i / M i) • G i = fun p => ∑' j, (if j = i then 0 else (1 / 2) ^ j / M j) * G j p from funext fun p =>
    sub_eq_of_eq_add' (by simpa only [ite_mul, zero_mul] using! ((summable_geometric_two.mul_right _).of_norm_bounded (each · p)).tsum_eq_add_tsum_ite i)]
  exact ⟨sum fun j => ⟨(k j).1.smul (y0 j), fun p => le_trans (by split; exacts [by rw [zero_mul, norm_zero]; exact norm_nonneg _, le_rfl]) (each j p)⟩,
    fun p => tsum_nonneg fun j => mul_nonneg (y0 j) ((k j).2 p)⟩

theorem exists_equations {V : ℕ → P → ℝ} (k : ∀ j, R.Both π (-V j)) : ∃ W, R.Both π W ∧ R.size ≤ W ∧ ∀ ⦃Z⦄, ∀ κ > (0 : ℝ), R.Both π (Z - κ • W) → κ • W ≤ Z → ∀ j, ∀ ε > (0 : ℝ),
    ∀ᶠ x : ℝ in 𝓝[>] 0, (convex P).Dominates (ε • Z) (x • (V j)⁺) ∧ R.Both π (ε • Z - x • (V j)⁺) ∧ (ε * κ) • R.size ≤ ε • Z - x • (V j)⁺ := by
  choose M M0 le using fun j => (k j).1.exists_abs_le
  have part (j) : R.Both π (-V j)⁺ := (k j).sup (size.smul le_rfl).same
  have eq (j) : (-V j)⁺ = (V j)⁺ - V j := (sub_eq_of_eq_add' (eq_add_of_sub_eq (posPart_sub_negPart (V j)))).symm
  have big (j) : (V j)⁺ ≤ (-V j)⁺ + -V j + (2 * M j) • R.size := fun p => by have := (abs_le.1 (le j p)).1; rw [eq]; dsimp at this ⊢; linarith only [this]
  have twice (j) := size.smul (mul_pos two_pos (M0 j)).le
  have all (j) := And.intro (((part j).add (k j)).add (twice j)) ((posPart_nonneg _).trans (big j))
  obtain ⟨W, key⟩ := exists_absorb size all
  refine ⟨W + R.size, ?_, ?_, fun Z κ κ0 rest l j ε ε0 => ?_⟩
  · obtain ⟨x, z, a, -⟩ := key 0; exact ((a.add ((all 0).1.smul z.le)).add size).same
  · obtain ⟨x, z, -, a⟩ := key 0; exact le_add_of_nonneg_left ((smul_nonneg z.le (all 0).2).trans (sub_nonneg.1 a))
  obtain ⟨y, y0, a, pos⟩ := key j
  filter_upwards [Ioc_mem_nhdsGT (show 0 < ε * κ * y by positivity)] with x ⟨x0, x1⟩
  have most := (((rest.smul ε0.le).add ((a.add size).smul (mul_pos ε0 κ0).le)).add ((all j).1.smul (sub_nonneg.2 x1))).add ((twice j).smul x0.le)
  have less : R.Both π (ε • Z - x • (V j)⁺) := (most.add ((k j).smul (mul_pos two_pos x0).le)).same (by rw [eq]; module)
  have more : R.Both π (ε • Z + x • (V j)⁺) := (most.add ((part j).smul (mul_pos two_pos x0).le)).same (by rw [eq]; module)
  refine ⟨⟨more.1.convex, less.1.convex⟩, less, ?_⟩
  grw [← l, ← sub_nonneg.1 pos, ← big j, smul_le_smul_of_nonneg_right x1 (posPart_nonneg (V j))]; exact le_of_eq (by module)

end Diagonal.True.Footed

end FormsAsCovers.Summit
