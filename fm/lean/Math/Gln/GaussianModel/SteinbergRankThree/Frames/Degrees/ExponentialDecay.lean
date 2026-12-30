import Gln.GaussianModel.SteinbergRankThree.Frames.Degrees.StableRadius
import Gln.GaussianModel.SteinbergRankThree.Frames.Degrees.MixtureBounds.Submodularity

noncomputable section

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hulls Filter Topology Hodge Twisted Finset

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var) [v.Pointed]
  {N M K M' K' A B C Y : Ω.Sub Unit} {R R₀ : Set Site} {r b η t γ : ℝ}

namespace TwistedKernelSorting

theorem exists_insert {α : Type*} [Lattice α] {p : α → Prop} {g : α → ℝ} {u C : α} {E : ℕ → α} {k : ℕ} (le : ∀ {x}, p x → x ≤ u)
    (h : ∀ {x y}, p x → p y → p (x ⊔ y) ∧ p (x ⊓ y) ∧ g x + g y ≤ g (x ⊔ y) + g (x ⊓ y)) (c : p C) (e : ∀ j, p (E j))
    (top : ∀ j ≥ k, E j = u) : ∃ B : ℕ → α, (∀ j, p (B j)) ∧ (∀ j ≥ k + 1, B j = u) ∧
      ∑ j ∈ range k, g (E j) + g C ≤ ∑ j ∈ range (k + 1), g (B j) ∧ ∀ j, E (j + 1) ⊓ (E j ⊔ C) ≤ B (j + 1) := by
  let D (j : ℕ) : α := j.rec C (E · ⊔ ·)
  have d (j) : p (D j) ∧ C ≤ D j ∧ ∑ i ∈ range j, g (E i) + g C ≤ ∑ i ∈ range j, g (E i ⊓ D i) + g (D j) := by
    induction j with
    | zero => exact ⟨c, le_rfl, le_rfl⟩
    | succ j i =>
      have := h (e j) i.1
      exact ⟨this.1, le_sup_of_le_right i.2.1, by simp only [sum_range_succ, show D (j + 1) = E j ⊔ D j from rfl]; linarith [i.2.2, this.2.2]⟩
  refine ⟨fun j => E j ⊓ D j, fun j => (h (e j) (d j).1).2.1, fun | j + 1, l => ?_, ?_, fun j => inf_le_inf_left _ (sup_le_sup_left (d j).2.1 _)⟩
  · show E (j + 1) ⊓ (E j ⊔ D j) = u
    rw [top j (by omega), top _ (by omega), inf_sup_self]
  · simpa only [sum_range_succ, top k le_rfl, inf_of_le_right (le (d k).1)] using (d k).2.2

structure Ker (N M K B : Ω.Sub Unit) : Prop where
  ge : M ⊓ N ⊓ K ≤ B
  le : B ≤ M ⊓ N
  tame : Tame v.variety (sys (M ⊓ N) B)

def gap (r : ℝ) (N M K B : Ω.Sub Unit) : ℝ := exc (M ⊓ N) B * (v.H ⬝ v.variety.cls (sys M K) + r) - v.H ⬝ v.variety.chern (sys (M ⊓ N) B)

variable {v}

namespace Ker
variable (h : Ker v N M K B)
include h

theorem sup_inf (c : Ker v N M K C) : Ker v N M K (B ⊔ C) ∧ Ker v N M K (B ⊓ C) ∧
    gap v r N M K B + gap v r N M K C ≤ gap v r N M K (B ⊔ C) + gap v r N M K (B ⊓ C) := by
  have e : exc (M ⊓ N) (B ⊔ C) + exc (M ⊓ N) (B ⊓ C) = exc (M ⊓ N) B + exc (M ⊓ N) C := by
    rw [excess_of_ge₂ h.le, excess_of_ge₂ c.le, excess_of_ge₂ (sup_le h.le c.le), excess_of_ge₂ (inf_le_of_left_le h.le)]
    linarith [rk_sup_add_inf B C]
  have ⟨s, i, l⟩ := h.tame.sup_inf c.tame e
  refine ⟨⟨le_sup_of_le_left h.ge, sup_le h.le c.le, s⟩, ⟨le_inf h.ge c.ge, inf_le_of_left_le h.le, i⟩, ?_⟩
  have l := v.tower.nef_H.dot_le l
  simp only [dot_add] at l
  unfold gap
  linear_combination l - (v.H ⬝ v.variety.cls (sys M K) + r) * e

theorem excess_inf_le_mul_rank (l : Y ≤ N) (y : On R Y) (m : On Rᶜ M) (k : On Rᶜ K) : exc (M ⊓ Y) B ≤ exc M K * rk Y := by
  rw [← excess_inf_eq_mul_rk₂ m k (by rwa [compl_compl]), ← excess_inf_right_of_le₂ (inf_le_inf_left M l) K]
  exact excess_mono₃ le_rfl h.ge

theorem move {g} (n : perm g N = N) :
    Ker v N (perm g M) (perm g K) (perm g B) ∧ gap v r N (perm g M) (perm g K) (perm g B) = gap v r N M K B := by
  have e : perm g M ⊓ N = perm g (M ⊓ N) := by simp [n]
  refine ⟨⟨?_, ?_, by simpa only [e, sys_perm] using h.tame⟩, by simp only [gap, ← Sys.rank_sys, e, sys_perm]⟩
  · rw [e, ← Hom.map_inf]; gcongr; exact h.ge
  · rw [e]; gcongr; exact h.le

theorem extend (z : v.variety.Finite (sys M K)) (z' : v.variety.Finite (sys M' K')) (n : On R N) (m : On R M) (k : On R K) (o : On R B)
    (m' : On Rᶜ M') (k' : On Rᶜ K') : letI E := M ⊓ M' ⊓ N ⊓ (B ⊔ K')
    Ker v N (M ⊓ M') (K ⊔ K') E ∧ exc M' K' * gap v r N M K B ≤ gap v r N (M ⊓ M') (K ⊔ K') E := by
  have s := Class.inf _ m n
  have ⟨t, e⟩ := h.tame.mul z'
  rw [sys_mul s o m' k', inf_right_comm] at t e
  have ⟨c, f, _⟩ := tame_sys.1 t
  have ⟨t, l⟩ := t.congr (Class.inf _ (v.const_le c) f) (inf_left_idem ..)
  refine ⟨⟨le_inf inf_le_left ?_, inf_le_left, t⟩, ?_⟩
  · rw [inf_right_comm M, kernel_inf_sup s k m' k']
    exact sup_le_sup (inf_le_of_left_le h.ge) (inf_le_of_right_le inf_le_right)
  · have l := v.tower.nef_H.dot_le (l.trans_eq e)
    simp only [dot_add, dot_smul, Sys.rank_sys] at l
    have x := excess_inf_sup_of_on_compl₂ s o m' k'
    rw [inf_right_comm] at x
    rw [gap, gap, excess_self_inf₃, x, ← sys_mul m k m' k', Variety.cls_mul z z', dot_add]
    linear_combination l

theorem gap_le (z : v.Flat (sys M K) b η) (c : v.const N) (f : v.field Y) (l : Y ≤ N) (p : 0 ≤ r) (n : On R N) (y : On R Y) (m : On Rᶜ M)
    (k : On Rᶜ K) : gap v r N M K B ≤ exc M K * (exc N Y * (r - v.stableRadius (sys N Y) r) + 2 * rk N * η) + 2 * (b + r) * exc (M ⊓ Y) B := by
  have br := add_nonneg z.nonneg p
  have ⟨s, a, fin⟩ := tame_sys.1 h.tame
  have n' : On Rᶜᶜ N := by rwa [compl_compl]
  have y' : On Rᶜᶜ Y := by rwa [compl_compl]
  have q := stableRadius_quot (v := v) s (Class.sup _ (Sys.over_sys.1 z.finite.over).2.1 f) a br
  rw [excess_inf_sup_of_on_compl₂ m k n' y', ← sys_mul m k n' y', kernel_inf_sup m k n' y', inf_of_le_right l, sup_comm, excess_sup_eq_add₅,
    inf_right_comm M K, excess_eq_zero₂.2 h.ge, sup_of_le_left h.ge] at q
  have u : exc (M ⊓ N) B * v.stableRadius (sys (M ⊓ N) B) (b + r) ≤ exc (M ⊓ N) B * (v.H ⬝ v.variety.cls (sys (M ⊓ N) B)) := by
    obtain e | q := (exc_nonneg (M ⊓ N) B).eq_or_lt
    · simp [← e]
    · exact mul_le_mul_of_nonneg_left (stableRadius_le_dot (fin q) br) q.le
  have w : exc N Y * (b - η + v.stableRadius (sys N Y) r) ≤ exc N Y * v.stableRadius (sys M K * sys N Y) (b + r) := by
    obtain e | q := (exc_nonneg N Y).eq_or_lt
    · simp [← e]
    · gcongr; linarith [stableRadius_mul (v := v) z.finite.over (Sys.over_sys.2 ⟨c, f, q⟩) z.nonneg p, z.le_stableRadius]
  have := z.error_nonneg
  have := exc_nonneg M K
  rw [gap, Variety.chern, dot_smul, Sys.rank_sys]
  linear_combination q + u + exc M K * w + mul_le_mul_of_nonneg_left z.dot_le (exc_nonneg (M ⊓ N) B) + η * h.excess_inf_le_mul_rank le_rfl n m k +
    (exc M K * η) * excess_le_rk₂ N Y

theorem exists_sorted (z : v.variety.Finite (sys M K)) (p : IsPetridis v.field R (t * exc M K) A M B Y) (t0 : 0 ≤ t) (cn : v.const N) (l : Y ≤ N)
    (c : R₀.Countable) (d : Disjoint R₀ R) (n : On R₀ N) (y : On R₀ Y) (ok : On R K) (ob : On (R₀ ∪ R) B) (lo : exc M K * γ ≤ gap v r N M K B)
    (k : ℕ) : ∃ (M' K' : _) (E : ℕ → Ω.Sub Unit), sys M' K' = sys M K ^ k ∧ On R₀ᶜ M' ∧ On R₀ᶜ K' ∧ (∀ j, Ker v N M' K' (E j)) ∧
      (∀ j ≥ k, E j = M' ⊓ N) ∧ exc M' K' * (k * γ) ≤ ∑ j ∈ range k, gap v r N M' K' (E j) ∧
      ∀ j, exc (M' ⊓ Y) (E j) ≤ exc M' K' * rk Y * (2 ^ k * t ^ j) := by
  have om := p.on_factor
  induction k with
  | zero =>
    refine ⟨⊤, ⊥, fun _ => N, rfl, Class.top _, Class.bot _, fun _ => ⟨by simp, by simp, ?_⟩, by simp, by simp, fun j => ?_⟩
    · simp [tame_sys]; exact ⟨cn, v.const_le cn⟩
    · have := rk_nonneg Y; rw [top_inf_eq, excess_eq_zero₂.2 l]; simp; positivity
  | succ k i =>
    obtain ⟨M', K', E, e, m', k', ker, top, sum, err, fm, fk, fe⟩ : ∃ (M' K' : _) (E : ℕ → Ω.Sub Unit), sys M' K' = sys M K ^ k ∧ On R₀ᶜ M' ∧
        On R₀ᶜ K' ∧ (∀ j, Ker v N M' K' (E j)) ∧ (∀ j ≥ k, E j = M' ⊓ N) ∧ exc M' K' * (k * γ) ≤ ∑ j ∈ range k, gap v r N M' K' (E j) ∧
        (∀ j, exc (M' ⊓ Y) (E j) ≤ exc M' K' * rk Y * (2 ^ k * t ^ j)) ∧ On Rᶜ M' ∧ On Rᶜ K' ∧ ∀ j, On Rᶜ (E j) := by
      obtain ⟨M', K', E, e, m', k', ker, top, sum, err⟩ := i
      obtain ⟨U, u, a₁, a₂, a₃⟩ := Site.exists_large ((eventually_on M').and ((eventually_on K').and (eventually_countable_forall.2 (eventually_on <| E ·))))
      obtain ⟨g, f, a⟩ := exists_perm_disjoint c u p.countable d.symm
      have o {X : Ω.Sub Unit} (x : On U X) : On Rᶜ (perm g X) := On.compl (On.image x g) a
      have o' {X : Ω.Sub Unit} (x : On R₀ᶜ X) : On R₀ᶜ (perm g X) := by simpa only [g.image_compl, Site.image_of_fix f] using On.image x g
      have mv (j) := (ker j).move (r := r) (On.fixed n f)
      refine ⟨perm g M', perm g K', fun j => perm g (E j), by simpa, o' m', o' k', fun j => (mv j).1, fun j l => by simp [top j l, On.fixed n f],
        by simpa [(mv _).2], fun j => ?_, o a₁, o a₂, fun j => o (a₃ j)⟩
      nth_rw 1 [← On.fixed y f]
      simpa only [← Hom.map_inf, ← Sys.rank_sys, sys_perm] using err j
    have z' : v.variety.Finite (sys M' K') := e ▸ z.pow k
    have om' : On Rᶜᶜ M := by rwa [compl_compl]
    have ok' : On Rᶜᶜ K := by rwa [compl_compl]
    have old (j) := (ker j).extend (r := r) z' z (On.compl n d.symm) fm fk (fe j) om' ok'
    have off {X : Ω.Sub Unit} (a : On R₀ᶜ X) (b : On Rᶜ X) : On (R₀ ∪ R)ᶜ X := Set.compl_union .. ▸ On.inter a b
    have new := h.extend (r := r) z z' (On.inl n) (On.inr om) (On.inr ok) ob (off m' fm) (off k' fk)
    rw [inf_comm M M', sup_comm K K'] at new
    obtain ⟨F, f, top', sum', le⟩ := exists_insert (k := k) Ker.le (sup_inf (r := r)) new.1 (fun j => (old j).1) fun j l =>
      inf_of_le_left (le_sup_of_le_left (top j l ▸ inf_le_inf_right _ inf_le_left))
    have m₂ := Class.inf _ m' (On.compl om d)
    have k₂ := Class.sup _ k' (On.compl ok d)
    have rank := excess_inf_sup_of_on_compl₂ fm fk om' ok'
    have := exc_nonneg M K
    have := exc_nonneg M' K'
    refine ⟨_, _, F, by rw [← sys_mul fm fk om' ok', e, pow_succ], m₂, k₂, f, top', ?_, fun | 0 => ?_ | j + 1 => ?_⟩
    · have s := sum_le_sum (s := range k) fun j _ => (old j).2
      rw [← mul_sum] at s
      rw [rank]; push_cast
      linear_combination sum' + s + new.2 + exc M K * sum + exc M' K' * lo
    · exact ((f 0).excess_inf_le_mul_rank l y m₂ k₂).trans (le_mul_of_one_le_right (mul_nonneg (exc_nonneg ..) (rk_nonneg _)) (by simp [one_le_pow₀]))
    have s : M' ⊓ M ⊓ Y ≤ M' ⊓ M ⊓ N := inf_le_inf_left _ l
    have a : exc (M' ⊓ M ⊓ Y) (M' ⊓ M ⊓ N ⊓ (E j ⊔ K) ⊔ M' ⊓ M ⊓ N ⊓ (B ⊔ K')) ≤ t * exc M K * exc (M' ⊓ Y) (E j) := by
      have q := p.exc_le_petridis v.rich_field Set.subset_union_right (On.inl y) ob (v.const_le (Sys.over_sys.1 z'.over).1) (off m' fm)
        (tame_sys.1 (ker j).tame).2.1 (fe j)
      have i : E j ⊓ M ≤ M' ⊓ M ⊓ N := inf_right_comm M' N M ▸ inf_le_inf_right M (ker j).le
      rw [inf_comm Y, inf_right_comm M', ← excess_inf_right_of_le₂ s, ← inf_sup_assoc_of_le _ i] at q
      exact (excess_mono₃ le_rfl (sup_le (le_sup_of_le_right (inf_le_inf_left _ le_sup_left))
        (le_sup_of_le_left (le_inf i (inf_le_of_left_le le_sup_left))))).trans q
    refine (excess_mono₃ le_rfl (le j)).trans ((excess_inf_le₂ ..).trans ?_)
    have x := excess_inf_sup_of_on_compl₂ (Class.inf _ fm p.off) (fe (j + 1)) om' ok'
    rw [inf_right_comm] at x
    rw [excess_inf_right_of_le₂ s, x, rank]
    linear_combination a + exc M K * err (j + 1) + (t * exc M K) * err j

end Ker
end TwistedKernelSorting
end SteinbergRankThree.Surface.Var
