import Gln.GaussianModel.RankTwo.Descent.Frames.Absorption
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.CostMonotonicity
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.Family

namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Varieties

namespace Variety
variable {Ω : Lin} [Tensor Ω] [Complete Ω] (V : Variety Ω (Fin 2)) {x y z ε : ℝ} {P Q : Sys Ω × ℝ → Prop}

theorem exists_fits_pads (h : ∀ᶠ p in V.pads z, P p) : ∃ X : Sys Ω, X.Over V.const V.field ∧ ∀ {T κ B}, V.family.IsPad T κ (fun _ => z) → V.family.Box B 1 →
    V.family.Fits B (T * fun _ => X) κ → ∀ᶠ n in V.family.𝒰, P (T n, κ n) := by
  obtain ⟨s, ε, e, h⟩ := V.eventually_pads.1 h
  obtain ⟨X, x, d⟩ := Sys.exists_common_multiple V.const V.field s Prod.fst
  refine ⟨X, x, fun {T κ B} t b f => ?_⟩
  suffices ∀ᶠ n in V.family.𝒰, ∀ p ∈ s, p.1.Over V.const V.field → 0 ≤ p.2 → |(T n * p.1).hull V.const (p.2 * κ n) / κ n - V.hull p.1 (fun _ => z) p.2| ≤ ε by
    filter_upwards [this, t.box ε e] with n a b using h _ _ ⟨by simpa using! b, t.unit_pos n, a⟩
  simp only [eventually_all_finset, eventually_imp_distrib_left]
  intro p m o l
  obtain ⟨Z, z, rfl⟩ := d p m o
  have o' := t.box.even.over.mul (V.modest o).over
  rw [← V.hullAt_family, ← t.hullIn_eq_hullAt b (Fits.of_mul (by rwa [mul_assoc]) b.even.over o' (V.modest z).over t.unit_pos) (V.modest o) l]
  exact Metric.nhds_basis_closedBall.tendsto_right_iff.1 (tendsto_hullIn o' t.unit_pos l) ε e

theorem exists_absorbed_pads (h : ∀ᶠ p in V.pads z, P p) : ∃ X, V.family.Over X ∧ ∀ {T κ}, V.family.IsPad T κ (fun _ => z) → V.family.Absorbed (T * X) κ →
    ∀ᶠ n in V.family.𝒰, P (T n, κ n) := by
  obtain ⟨X, x, h⟩ := V.exists_fits_pads h
  obtain ⟨B, b⟩ := V.family.exists_box (a := 1) (by simp)
  obtain ⟨Y, y, all⟩ := exists_absorbed_all fun m : ℕ => (V.modest x).over.mul (b.even.over.pow m)
  exact ⟨Y, y, fun t a => h t b ((V.modest x).fits t b (all t a))⟩

theorem exists_split_pad (x0 : 0 ≤ x) (y0 : 0 < y) (e : 0 < ε) (p : ∀ᶠ p in V.pads (y + x), P p) (q : ∀ᶠ q in V.pads y, Q q) :
    ∃ B T κ, Height.IsBox V.height B (fun _ => x) ε ε ∧ P (T * ∏ i, B i, κ) ∧ Q (T, κ) := by
  obtain ⟨X, ox, p⟩ := V.exists_absorbed_pads p
  obtain ⟨Y, oy, q⟩ := V.exists_absorbed_pads q
  obtain ⟨B, b⟩ := V.family.exists_box fun _ => x0
  obtain ⟨T, w, a⟩ := Varieties.exists_pad (X := ![B, B * X, Y]) (𝓕 := V.family) (fun j => by fin_cases j; exacts [b.even.over, b.even.over.mul ox, oy]) fun _ => y0
  obtain ⟨n, ⟨W, v, f⟩, h⟩ := ((b ε e).and ((p (show V.family.IsPad _ _ ((fun _ => y) + fun _ => x) from w ▸ T.isPad_mul b (a 0)) (mul_assoc T.sys B X ▸ a 1)).and
    (q (w ▸ T.isPad) (a 2)))).exists
  exact ⟨W, T.sys n, T.κ n, by simpa using! v, f ▸ h⟩

end Variety

theorem Varieties.Box.hullAt_eq {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {X a} {z Λ : ℝ}
    (x : 𝓕.Box X a) (p : 0 < z) (l : 0 ≤ Λ) : 𝓕.hullAt X (fun _ => z) Λ = min (∏ i, (z + a i)) Λ := by
  have key (y) (m : y ∈ Set.Ioo 0 z) : min (∏ i, (z - y + a i)) Λ ≤ 𝓕.hullAt X (fun _ => z) Λ ∧ 𝓕.hullAt X (fun _ => z) Λ ≤ min (∏ i, (z + a i)) Λ := by
    obtain ⟨c, late, f⟩ := exists_auxiliarySystem_of_terms (fun _ : Unit => x.even.over) p
    obtain ⟨c', highIterateCombination_smul, f'⟩ := exists_auxiliarySystem_of_terms (fun _ : Unit => x.even.over) m.1
    obtain ⟨η, e0, te, -⟩ := exists_slow_pos (l := (𝓕.𝒰 : Filter I)) (p := fun _ _ => True) (by simp)
    choose B T u b h h' using fun n => (𝓕.term n).exists_split_pad (P := c n) (mul_pos (sub_pos.2 m.2) (𝓕.unit_pos n)).le (mul_pos m.1 (𝓕.unit_pos n))
      (lt_min (mul_pos (e0 n) (𝓕.unit_pos n)) (e0 n)) (by simpa [← add_mul] using late n) (highIterateCombination_smul n)
    have v : 𝓕.Box (fun n => ∏ i, B n i) fun _ => z - y := fun ε e => (te.eventually_le_const e).mono fun n l =>
      ⟨_, (b n).mono (min_le_of_left_le (mul_le_mul_of_nonneg_right l (𝓕.unit_pos n).le)) (min_le_of_right_le l), rfl⟩
    obtain ⟨t, ab, e⟩ := f _ _ h
    have o := t.box.even.mul x.even
    have n := Finset.prod_nonneg (s := .univ) fun i _ => o.nonneg i
    rw [← e () Λ l, ← (v.mul x).hull_eq (a := fun i => z - y + a i) l]
    refine ⟨((f' _ _ h').1.hull_le (v.mul x).even.over l).trans_eq (by rw [← mul_assoc]; rfl), le_min ?_ (hullIn_le o.over t.unit_pos l)⟩
    exact (hullIn_mono o.over t.unit_pos l (le_max_left ..)).trans (((ab ()).even t.unit_pos o (le_max_right ..)).trans_le (hullIn_le o.over t.unit_pos n))
  refine (key _ ⟨half_pos p, half_lt_self p⟩).2.antisymm (le_of_tendsto (x := 𝓝[>] (0 : ℝ)) ?_ (mem_of_superset (Ioo_mem_nhdsGT p) fun y m => (key y m).1))
  exact (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {x y z : ℝ} {P : Sys Ω × ℝ → Prop}

theorem Variety.pads_mul (V : Variety Ω (Fin 2)) (x0 : 0 < x) (y0 : 0 < y) (h : ∀ᶠ p in V.pads (x + y), P p) : ∀ᶠ p in V.pads x, ∀ᶠ q in V.pads y, P (p.1 * q.1, q.2) := by
  obtain ⟨X, o, h⟩ := V.exists_absorbed_pads h
  refine V.pads_of_family (fun _ : Unit => o) x0 fun T _ t _ => ?_
  have ot := t.box.even.over
  simpa using Varieties.eventually_pads (P := fun n q => P (T n * q.1, q.2)) (X := ![T, T * X]) (Fin.forall_fin_two.2 ⟨ot, ot.mul o⟩) y0 fun S κ s a e => by
    have full := (e 0 (∏ _ : Fin 2, (x + y)) (by positivity)).trans (t.box.hullAt_eq y0 (by positivity))
    simpa using h (T := T * S) ⟨fun _ => add_pos x0 y0, s.unit_pos, t.box.mul s.box, by simpa [mul_comm, add_comm] using full, mul_comm S T ▸ a 0⟩
      (by rw [mul_comm T, mul_assoc]; exact a 1)

theorem _root_.RankTwoForms.Change.tendsto_pads {Ω' : Lin} [Tensor Ω'] [Complete Ω'] {V : Variety Ω (Fin 2)} {V' : Variety Ω' (Fin 2)} (e : RankTwoForms.Change V V') (p : 0 < z) :
    Tendsto (fun p => (e.sys p.1, p.2)) (V.pads z) (V'.pads z) := fun s m => by
  obtain ⟨X, x, h⟩ := V'.exists_fits_pads m
  choose Y y C c0 cost using fun j : ℕ => e.exists_hull_le x (Nat.one_div_pos_of_nat (n := j))
  obtain ⟨Z, oz, swallows⟩ := exists_swallows (Over.one (𝓕 := V.family))
  obtain ⟨B, b⟩ := V.family.exists_box (a := 1) (by simp)
  refine V.pads_of_family (X := fun j : Option (ℕ × ℕ) => j.elim (1 * Z) fun j => (fun _ => Y j.1) * B ^ j.2)
    (Option.rec (Over.one.mul oz) fun j => (V.modest (y j.1)).over.mul (b.even.over.pow _)) p fun T κ t a => ?_
  have t' := e.family.isPad t (by simpa using swallows t (a none))
  have b' := e.family.box b
  refine h t' b' fun ε e0 => ?_
  obtain ⟨j, j0⟩ := exists_nat_one_div_lt (show 0 < ε / 2 / (1 + 1 / ε) by positivity)
  obtain ⟨δ, d0, small⟩ := Degree.exists_small (fun δ => max ((1 + C j) * δ - ε / 2) (δ * (1 + 1 / ε) - 1)) (b := 0) (by simpa)
  rw [max_lt_iff] at small
  rw [lt_div_iff₀ (by positivity)] at j0
  filter_upwards [e.family.fits t.box.even.over (V.modest (y j)).over b.even.over t.unit_pos ((V.modest (y j)).fits t b fun m => a (some (j, m))) δ d0] with m few
  have o := t'.box.even.over
  have ob := b'.even.over.pow m
  have ox := (o.mul (V'.modest x).over).mul ob
  have oy := (o.mul (e.family.over (V.modest (y j)).over)).mul ob
  have m0 : (0 : ℝ) ≤ m ^ 2 := by positivity
  have m1 : (0 : ℝ) ≤ m ^ 2 / ε := by positivity
  have lim {W} (w : V'.family.Over W) := tendsto_hullIn w t.unit_pos (add_nonneg m0 m1)
  have key := le_of_tendsto_of_tendsto ((lim ox).sub (lim (o.mul ob))) ((((lim oy).sub (lim (o.mul ob))).const_mul (C j)).add_const (1 / (j + 1 : ℝ) * (m ^ 2 + m ^ 2 / ε)))
    ((o.mul ob).mono fun n w => by
      have u := t.unit_pos n
      have := div_le_div_of_nonneg_right (cost j _ w.top _ (mul_nonneg (add_nonneg m0 m1) u.le)) u.le
      simp only [Pi.mul_apply, mul_left_comm X, mul_left_comm (e.sys (Y j)), ← mul_assoc (e.family.sys T n)] at this
      rw [add_div, ← mul_assoc _ _ (κ n), mul_div_cancel_right₀ _ u.ne', mul_div_assoc, sub_div, sub_div] at this
      exact this)
  have lo := (t'.hullIn_box_pow b' m).ge.trans (hullIn_mono (o.mul ob) t.unit_pos m0 (le_add_of_nonneg_right m1))
  have hi := (hullIn_mono oy t.unit_pos (add_nonneg m0 m1) ((le_div_iff₀ d0).2 (by linear_combination m ^ 2 * small.2.le))).trans few
  have more := hullIn_le_mul (o.mul ob) (e.family.over (V.modest (y j)).over) t.unit_pos (add_nonneg m0 m1)
  rw [mul_right_comm] at more
  have := c0 j
  refine (hullIn_mono ox t.unit_pos m1 (le_add_of_nonneg_left m0)).trans ?_
  linear_combination more + key + C j * lo + (1 + C j) * hi + m ^ 2 * small.1.le + m ^ 2 * j0.le

end Maass
