import Gln.GaussianModel.SteinbergForms.Leaf.Lists.WeightBounds
import Gln.GaussianModel.SteinbergForms.Leaf.Weight.CutoffIdeal

noncomputable section

namespace SteinbergForms.Leaf.Grids

open Finset Filter Topology Matrix
open Potential (lg powNeg_neg_log log_div₂)
open SteinbergRankThree.Datum (ℓ)
open Roots (log)
open Filling (Divisor)
open scoped NNReal

variable [SteinbergRankThree.Datum] {m : ℕ} {ι : Type} {v : Vertex m} {V : Finset Rim} {A : Annulus} {U : Set (Pt (m + 1))} {r : ℝ≥0} {d : Side → ℝ}
  {W : Finset (Fin 2 × (Fin (m + 1) → ℚ_[ℓ]))} {D : Divisor (m + 1)} {β : Rim →₀ ℝ} {w : Pt (m + 1) → ℝ≥0} {f : ι → Pt (m + 1) → ℝ≥0} {s : Finset ι}

theorem period_prod (h : ∀ i ∈ s, IsPeriod U (f i)) : IsPeriod U fun z => ∏ i ∈ s, f i z := prod_fn s f ▸ prod_induction _ (IsPeriod U) (fun _ _ => .mul) (.const 1) h

theorem period_sup (h : ∀ i, IsPeriod U (f i)) : IsPeriod U fun z => s.sup (f · z) :=
  (s.sup_induction (p := IsPeriod U) (.const 0) (fun _ a _ => a.sup) fun i _ => h i).congr fun _ _ => Finset.sup_apply ..

theorem period_rpow (h : IsPeriod U w) {e : ℝ} (p : 0 ≤ e) : IsPeriod U (w · ^ e) := p.eq_or_lt.elim (fun e => by simpa [← e] using .const 1) h.rpow

theorem period_ratio (s : Steady U) {k l} (p : Above U (·.wall k l)) (a) : IsPeriod U fun z => ‖z.form k a‖₊ / z.wall k l := by
  obtain ⟨t, o, _, h⟩ := s.size
  exact (IsPeriod.sum (s := {()}) (b := pw (min 1 t)) (r := 1) (fun _ _ => .ratio a p) (fun z i => negPower_anti (min_le_min_left _ (h z i).1)) (by simpa)).congr
    fun z i => by simp [Shtuka.wall_eq (s.log_ne i)]

theorem period_bound (hW : HasPoles W D) (nef : ∀ c, β c < 0 → A.Misses c) (p : 0 < r) (le : ∀ k ∈ sides V, d k ∈ Set.Icc 0 (Sum.elim (Divisor.deg D) β k)) :
    ∃ (B : _) (g : Side → _), IsPeriod (A.zone 0 W r) B ∧ (∀ k, IsPeriod (A.zone 0 W r) (g k) ∧ ∀ (X : Grid v V) a, IsPeriod (A.zone 0 W r) (X.dist k a * g k)) ∧
      ∀ z ∈ A.zone 0 W r, v.bound D β z = B z * ∏ k ∈ sides V, g k z ^ d k := by
  classical
  choose l mem using hW.sides
  have s := zone_steady A W r
  have ab {x} (i : x ∈ W) : Above (A.zone 0 W r) (·.wall x.1 x.2) := ⟨r, p, fun _ h => h.2 _ i⟩
  let g : Side → Pt (m + 1) → ℝ≥0 := Sum.elim (fun k z => v.metric k z / z.wall k (l k)) fun c z => c.size z.base
  have G : ∀ k, IsPeriod (A.zone 0 W r) (g k) := fun
    | .inl k => (period_sup (s := univ) fun i => period_ratio s (ab (mem k)) (v.row k i)).congr fun z i => by simp [g, metric_eq v (s.log_ne i), NNReal.finset_sup_div]
    | .inr c => .sup (.dist _) (.const _)
  have R {k a b} (i : (k, a) ∈ W) (j : (k, b) ∈ W) (e : ℝ) : IsPeriod (A.zone 0 W r) fun z => pw (-(e * (v.green (k, a) z - v.green (k, b) z))) := by
    wlog o : 0 ≤ e generalizing a b e; · exact (this j i (-e) (by linarith)).congr fun _ _ => by ring_nf
    refine (period_rpow (period_ratio s (ab i) (algebraMap ℚ_[ℓ] _ ∘ b)) o).congr fun z h => ?_
    obtain ⟨x, y⟩ := And.intro ((ab i).pos h) ((ab j).pos h)
    simp only [← Shtuka.wall_eq (s.log_ne h), ← powNeg_neg_mul_log (div_pos y x), Vertex.green]
    rw [log_div₂ y.ne' x.ne', log_div₂ (metric_pos v (s.log_ne h) k).ne' x.ne', log_div₂ (metric_pos v (s.log_ne h) k).ne' y.ne']; ring_nf
  have S (c : Rim) : IsPeriod (A.zone 0 W r) (c.size ·.base ^ β c) := (le_or_gt 0 (β c)).elim (period_rpow (G (.inr c))) fun n =>
    ((IsPeriod.inv ⟨_, negPower_pos _, fun z i => nef c n _ i.1⟩).rpow (neg_pos.2 n)).congr fun z i => by simp [Rim.size, nef c n _ i.1, NNReal.rpow_neg, NNReal.inv_rpow]
  refine ⟨_, g, ((period_prod fun x i => R (hW.mem x i) (mem _) (D x)).mul (period_prod (s := β.support \ V) fun c _ => S c)).mul
    (period_prod fun k i => period_rpow (G k) (sub_nonneg.2 (le k i).2)), fun k => ⟨G k, fun X a => ?_⟩, fun z i => ?_⟩
  · obtain k | c := k
    exacts [(period_ratio s (ab (mem k)) _).congr fun z i => (div_mul_div_cancel₀ (metric_pos v (s.log_ne i) k).ne').symm,
      (IsPeriod.dist _).congr fun z _ => (div_mul_cancel₀ _ (c.size_pos _).ne').symm]
  have P : ∀ k, 0 < g k z := fun | .inl k => div_pos (metric_pos v (s.log_ne i) k) ((ab (mem k)).pos i) | .inr c => c.size_pos _
  rw [bound_eq v (s.log_ne i) fun x j => (ab (hW.mem x j)).pos i]
  simp only [Pi.mul_apply, ← powNeg_neg_mul_log (P _), ← powNeg_neg_mul_log (Rim.size_pos ..), ← negPower_neg_sum, ← pw_add, level, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
    sub_mul, sum_sub_distrib]
  rw [sum_deg fun k => v.green (k, l k) z, sum_subset (subset_union_left (s₁ := β.support) (s₂ := V)) (by simp +contextual), ← sdiff_union_self_eq_union,
    sum_union sdiff_disjoint, sides, sum_disjSum]
  congr 1; simp only [g, Sum.elim_inl, Sum.elim_inr, Vertex.green]; ring

variable (X : Grid v V)

theorem period_size (hW : HasPoles W D) (nef : ∀ c, β c < 0 → A.Misses c) (p : 0 < r) {e : ℝ} (o : 0 < e)
    (le : ∀ k ∈ sides V, d k * e ∈ Set.Icc 0 (Sum.elim (Divisor.deg D) β k)) (a) : IsPeriod (A.zone 0 W r) fun z => v.bound D β z * max a (X.size d z) ^ e := by
  obtain ⟨B, g, b, G, eq⟩ := period_bound (v := v) hW nef p le
  have := X.count_pos
  refine (((b.mul (period_prod fun k i => period_rpow (G k).1 (le k i).1)).mul (.const (a ^ e))).sup (period_sup (s := univ) fun i => b.mul <|
    period_prod fun k j => period_prod (s := univ) fun a _ => period_rpow ((G k).2 X (i, a)) (div_nonneg (le k j).1 X.count.cast_nonneg))).congr fun z i => ?_
  have M := NNReal.monotone_rpow_of_nonneg o.le
  rw [M.map_max, mul_max, Grid.size, apply_sup_eq_sup_comp_of_linearOrder _ M (NNReal.zero_rpow o.ne'), NNReal.mul_finset_sup, eq z i]
  rw [Pi.sup_apply]; refine congrArg (max _) (sup_congr (α := ℝ≥0) rfl fun j _ => ?_)
  simp [NNReal.mul_rpow, prod_mul_distrib, ← NNReal.rpow_mul_natCast, this.ne', ← NNReal.finsetProd_rpow, ← NNReal.rpow_mul, div_mul_eq_mul_div]; ring

theorem vertical_dist (k a) (q : ℚ) : Vertical fun z => max (pw q) (X.dist k a z) := vertical_iff.2 fun Y y => by
  have b := y.bounded
  suffices ∃ f g, Gens (Leading Y) Y f ∧ Gens (Leading Y) Y g ∧ Above Y g ∧ ∀ z ∈ Y, X.dist k a z = f z / g z by
    obtain ⟨f, g, F, G, p, e⟩ := this
    exact ⟨_, g, ((Gens.pw q).mul G).sup F, G, ((Above.const (negPower_pos q)).mul p).mono fun _ _ => le_sup_left, p, fun z i => by
      simp [e z i, ← max_div_div_right, (p.pos i).ne']⟩
  obtain k | c := k
  · have F (a) : Gens (Leading Y) Y fun z => ‖z.form k a‖₊ * univ.sup (z.factor k) :=
      (Gens.finsetSup (s := univ) fun i _ => .single (b.leading_column k i a)).congr fun z i => by simp [Shtuka.leg_column (b.log_ne i), NNReal.mul_finset_sup]
    have P : Above Y fun z => univ.sup (z.factor k) := (b.le_factor k).imp fun _ => .imp_right fun h z i => (h z i).elim fun j => le_sup_of_le (mem_univ j)
    obtain ⟨U, s, l⟩ := b.exists_steady
    exact ⟨_, _, F _, (Gens.finsetSup (s := univ) fun i _ => F (v.row k i)).congr fun z i => by simp [metric_eq v (b.log_ne i), NNReal.finset_sup_mul],
      ((above_metric v s k).subset l).mul P, fun z i => (mul_div_mul_right _ _ (P.pos i).ne').symm⟩
  have F (y) : Gens (Leading Y) Y (‖·.base - y‖₊) := by simpa using Gens.single (Y := Y) (b.leading_coord y)
  exact ⟨_, _, F _, (F c.centre).sup (.pw c.depth), ⟨_, negPower_pos _, fun _ _ => le_sup_right⟩, fun _ _ => rfl⟩

theorem special_ge (k a) (q : ℚ) : Special {z | pw q ≤ X.dist k a z} := by
  simpa [one_pos.not_ge] using (Vertical.pw q).special (vertical_dist X k a (q + 1))

end SteinbergForms.Leaf.Grids
