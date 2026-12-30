import Gln.GaussianModel.RankTwo.Descent.DirectImage.AuxiliarySystems.RelativeError
import Gln.GaussianModel.RankTwo.Descent.DirectImage.AuxiliarySystems.GrowthBound
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.Family
import Gln.GaussianModel.RankTwo.GenericSurface.Basic

namespace RankTwoForms.Descent.Image
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Filter Topology
variable {Ω k : Lin} [Tensor Ω] [Complete Ω] [Tensor k] [Complete k] [IsRich k] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin k} {Q : ℕ → Sys (Fun k)} {d z : ℝ}

theorem HasCostSectionBound.exists_grows (h : HasCostSectionBound S f d Q) (q : (family S f).Over Q) (z1 : 1 ≤ z) :
    ∃ B T κ, S.variety.family.Over T ∧ Grows (family S f) B ((S.toMap f).family.sys T) κ (1 + z) ∧
      ∀ Λ ≥ 0, (family S f).hullIn ((S.toMap f).family.sys T * Q) κ Λ ≤ (1 + z + d) ^ 2 := by
  classical
  obtain ⟨B, b⟩ := S.variety.family.exists_box (a := 1) fun _ => zero_le_one
  let E := (S.toMap f).family
  obtain ⟨φ, eq⟩ : ∃ φ : Sys Ω →* Sys (Fun k), ∀ X, (S.toMap f).sys X = φ X := ⟨((Fun.map f).comp S.toFun).sysMap, fun X => by
    obtain ⟨N, A, rfl⟩ := X.exists_rep
    rw [S.toMap_sys, SitedFieldEmbedding.sysMap_sys]; rfl⟩
  have term (ε) (e : 0 < ε) : ∀ᶠ n in hyperfilter ℕ, ∃ (W O : _) (κ : {x : ℝ // 0 < x}), IsBox S z ε W ∧ IsPadAt S ((Finset.range n).image (W * B n ^ ·)) 1 ε O κ ∧
      ∀ Λ ≥ 0, (φ (O * W) * Q n).hull (Fun.const k).range (Λ * κ) ≤ ((z + 1 + d) ^ 2 + ε * z ^ 2 + ε * Λ) * κ := by
    obtain ⟨η, p, h⟩ := h ε e
    obtain ⟨W, -, w, -⟩ := S.exists_pad (a := fun _ => z) ∅ (fun _ => by positivity) (lt_min p e)
    obtain ⟨N, A, r⟩ := (∏ i, W i).exists_rep
    filter_upwards [h z z1 N A ⟨W, w.mono (min_le_of_left_le (by nlinarith)) (by simp), r.symm⟩ ε e] with n h
    obtain ⟨N', A', κ, o, h⟩ := h ((Finset.range n).image (sys N A * B n ^ ·))
    refine ⟨_, _, ⟨κ, o.pos⟩, ⟨W, w.mono (by simp) (by simp), r.symm⟩, o, ?_⟩
    rwa [map_mul, ← eq, ← eq, S.toMap_sys, S.toMap_sys, mul_comm _ (Q n), ← mul_assoc]
  obtain ⟨ε, -, lim, h⟩ := exists_slow_pos term
  obtain ⟨W, h⟩ := h.choice
  obtain ⟨O, h⟩ := h.choice
  obtain ⟨κ, h⟩ := h.choice
  have o : ArePads S (fun n => (Finset.range n).image (W n * B n ^ ·)) 1 O (κ ·) :=
    ⟨fun n => (κ n).2, fun δ e => by filter_upwards [h, lim.eventually_le_const e] with n h using h.2.1.weaken subset_rfl⟩
  have w : S.variety.family.Box W fun _ => z := fun δ e => by
    filter_upwards [h, lim.eventually_le_const e] with n h l using by simpa [IsBox] using! isBox_mono h.1 l
  have t := o.box.mul w
  refine ⟨_, _, _, t.even.over, ⟨by positivity, o.pos, E.box b, E.box t, fun m Λ l => ?_⟩, fun Λ l => ?_⟩
  · have v := w.mul (Stable.box_pow b m)
    rw [show E.sys (O * W) * E.sys B ^ m = E.sys (O * (W * B ^ m)) from funext fun n =>
        show (S.toMap f).sys _ * (S.toMap f).sys _ ^ m = (S.toMap f).sys _ by simp [eq, mul_assoc],
      E.hullIn (o.box.mul v).even.over o.pos l, o.hullIn v.even.over (Nat.hyperfilter_le_atTop ((eventually_gt_atTop m).mono fun n l =>
        Finset.mem_image_of_mem _ (Finset.mem_range.2 l))) Λ l, v.hullAt_eq one_pos l]
    simp [add_assoc]
  · refine (le_of_tendsto_of_tendsto (tendsto_hullIn ((E.box t).even.over.mul q) o.pos l) (((lim.mul_const (z ^ 2)).const_add ((z + 1 + d) ^ 2)).add
      (lim.mul_const Λ)) (h.mono fun n h => (div_le_iff₀ (κ n).2).2 ?_)).trans (by simp [add_comm])
    rw [← eq, ← (S.surf.map f).const_eq] at h
    exact h.2.2 Λ l

theorem deg_le_of_grows (q : (family S f).Over Q) {B T κ : ℕ → _} (g : ∀ m : ℕ, Grows (family S f) (B m) (T m) (κ m) (1 + (m + 1)))
    (few : ∀ m : ℕ, ∀ Λ ≥ 0, (family S f).hullIn (T m * Q) (κ m) Λ ≤ (1 + (m + 1) + d) ^ 2) : (family S f).Rational Q ∧ ∑ i, (family S f).deg Q i ≤ 2 * d := by
  obtain ⟨Z, C, z, size, incl, le⟩ := exists_bounded (g 0).isPad q (few 0)
  obtain ⟨r, deg⟩ := deg_le_of_growth (d := d) z size <| frequently_atTop.2 fun x => by
    replace g := g ⌈x⌉₊; replace few := few ⌈x⌉₊
    refine ⟨1 + (⌈x⌉₊ + 1), by linarith [Nat.le_ceil x], ?_⟩
    generalize (1 + (⌈x⌉₊ + 1) : ℝ) = t at g few
    have o := g.box.even.over
    have p : 0 ≤ 2 * t ^ 2 := by positivity
    exact ⟨_, g.box, (g.isPad.hull_mul_le_hullIn g.one g.fits z size p).trans
      ((((incl.mul_left o).covers (o.mul z) (o.mul q)).hullIn_le (o.mul q) (o.mul z) g.unit_pos p).trans (few _ p))⟩
  exact ⟨(le r).1, (Finset.sum_le_sum fun i _ => (le r).2 i).trans deg⟩

variable (S) in
theorem heightCostBoundsDegree_holds : HeightCostBoundsDegree S := fun k _ _ _ f d Q _ q h => by
  choose _ _ _ _ g few using fun m : ℕ => h.exists_grows (z := m + 1) q (by simp)
  exact deg_le_of_grows q g few

end RankTwoForms.Descent.Image
