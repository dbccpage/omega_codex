import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.DeepModules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.PolytopeRays
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RowPlane

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Whole
open GaussianFoundations GaussianFoundations.Galois Grand Grand.Limit Filter Topology Far.Halves Set Covers Polytopes
open Grand.Variety (late)
open Summit.Transport (IsAmple)
open scoped Grand.Volume
variable {P : Type} [Divisors P] {d n : ℕ} [NeZero d] {X : Summit.Model P d} {L : Lin} [World L] [Arith L] [HasField n] [NeZero n] [NeZero (2 * frank n - 2)]
  {c : Polytopes.Ready L n} (D : Data X c) (H : (convex P).Convex)

structure Data.IsLargeDegreeIndex (j : ℕ) : Prop where
  big : ∃ k ≥ (0 : ℝ), D.total.IsBig (c.Θ.Q D.χ j + k • legs D.χ)
  close (m : ℕ) : D.half.Below (D.π (c.Θ.Q D.χ m)) ((2 : ℝ) • D.π (c.Θ.Q D.χ j))
  below ⦃A : P → ℝ⦄ : IsConvex A → ∃ C > (0 : ℝ), D.half.Below A (C • D.π (c.Θ.Q D.χ j))

theorem Data.eventually_isLargeDegreeIndex : ∀ᶠ j in atTop, D.IsLargeDegreeIndex j := by
  filter_upwards [eventually_big D.shtukas c.Θ, D.hosts.close 2 one_lt_two, D.eventually_below] with j a b k using ⟨a, b, k.1⟩

structure Data.IsWide : Prop where
  deg (j : ℕ) : D.π (c.Θ.Q D.χ j) ∈ Deg H ∧ D.hosts.Z.W j ∈ Deg H
  first : X.first ∈ Deg H
  own : D.π majorant ∈ Deg H
  unit (i : ℕ) : D.unit i ∈ Deg H
  sup (m j : ℕ) (κ r : ℚ) (i : ℕ) : letI A := c.Θ.polar D.χ 1 j κ ((r : ℝ) • majorant) i; IsConvex A → D.π (c.Θ.Q D.χ m ⊔ A) ∈ Deg H

omit [NeZero d] in
theorem Data.eventually_wide : ∀ᶠ H in Summit.Fibres.polars P, D.IsWide H := by
  have mem {u} (k : IsConvex u) := Summit.Fibres.polars_mem (P := P) (u := u) (Submodule.subset_span k)
  filter_upwards [D.eventually_deg, mem X.isConvex_first, mem (D.half.pull Divisors.majorant_mem), eventually_countable_forall.2 fun i => mem (one_smul ℝ (D.unit i) ▸ D.flat_unit i 1),
    eventually_countable_forall.2 fun x : ℕ × ℕ × ℚ × ℚ × ℕ => eventually_imp_distrib_left.2 fun h : IsConvex (c.Θ.polar D.χ 1 x.2.1 x.2.2.1 ((x.2.2.2.1 : ℝ) • majorant) x.2.2.2.2) =>
      mem (D.half.pull (Divisors.sup_mem (D.hosts.convex x.1) h))] with H a b e f k using ⟨a, b, e, f, fun m j κ r i => k (m, j, κ, r, i)⟩

structure PolarisationData where
  (j : ℕ) (κ r : ℚ)
  (h Z : Deg H)
  wide : D.IsWide H
  big : X.IsBig H
  isLate : D.IsLargeDegreeIndex j
  ample : IsAmple (X.self.all.rich H) h
  base : Z.1 ∈ D.bases
  mem : (κ : ℝ) ∈ Ioo 0 1 ∧ (0 : ℝ) ≤ r
  le : h.1 ∈ Icc 0 (D.π ((r : ℝ) • majorant) + Z)
  late : D.total.ExcessTendstoZero (legs D.χ) atTop (c.Θ.polar D.χ 1 j κ ((r : ℝ) • majorant)) fun _ => c.Θ.Q D.χ j

structure Scales where
  N : Level → ℝ
  two (q : Level) : 2 ≤ N q
  top (i : ℕ × ℕ) : Tendsto (N ⟨i, ·⟩) late atTop

namespace PolarisationData
variable {D H} (p : PolarisationData D H) (S : Scales)

abbrev Q : Deg H := ⟨_, (p.wide.deg p.j).1⟩
abbrev ϑ (i : ℕ) : Deg H := ⟨_, p.wide.unit i⟩

theorem cQ : Cvx p.Q := D.half.pull (D.hosts.convex _)
theorem cZ : Cvx p.Z := p.base.1.convex

theorem polar_eq (u i) : c.Θ.polar D.χ 1 p.j p.κ u i = (1 - p.κ : ℝ) • (c.Θ.Q D.χ p.j + u) + (p.κ : ℝ) • fun v => (D.χ v).G (c.Θ.γ 0 - c.Θ.γ i) := by
  rw [Thetas.polar, one_smul _ (c.Θ.γ i)]; congr 4; exact (Set.image_congr fun _ _ => one_smul ..).trans (Set.image_id _)

theorem convex_polar (i) : IsConvex (c.Θ.polar D.χ 1 p.j p.κ ((p.r : ℝ) • majorant) i) := p.polar_eq .. ▸
  Divisors.add_mem (Divisors.smul_mem (sub_nonneg.2 p.mem.1.2.le) (Divisors.add_mem (D.hosts.convex _) (Divisors.smul_mem p.mem.2 Divisors.majorant_mem)))
    (Divisors.unit_mem (Submodule.smul_mem _ _ (D.shtukas.units.unit _)))

theorem vol_pos : 0 < (Data.polarises p.base).vol p.Q := by
  obtain ⟨C, z, l⟩ := p.isLate.below X.isConvex_first
  have pos := ((Data.polarises p.base).vol_pos (a := ⟨_, p.wide.first⟩) X.isConvex_first le_rfl).trans_le ((Data.polarises p.base).vol_mono (b := C • p.Q)
    (fun t k => let ⟨E, i, h⟩ := l t k; (Data.deep p.base E i).imp fun _ => .imp_right fun k => (h.add k).mono (le_of_eq (by push_cast; module))) X.isConvex_first (p.cQ.smul z.le))
  rw [(Data.polarises p.base).vol_smul p.cQ z] at pos
  exact pos_of_mul_pos_right pos (by positivity)

abbrev net : Net D.half (c.Θ.Q D.χ) H where
  Z := p.Z
  mem := D.mem_cone p.base.1
  nonneg := Data.nonneg p.base
  polytope _ h _ := Data.mem_under p.base (D.comes_polytope h)
  h i := (1 - p.κ : ℝ) • (p.Q + p.h) + (p.κ : ℝ) • p.ϑ i.1 - p.Z
  ω i := ⟨_, p.wide.sup i.2 p.j p.κ p.r i.1 (p.convex_polar _)⟩
  ray q := S.N q • p.Z
  ample q := ample_of p.ample (sub_pos.2 p.mem.1.2) (((p.cQ.smul (sub_nonneg.2 p.mem.1.2.le)).add (.of (a := (p.κ : ℝ) • p.ϑ q.1.1) (D.flat_unit ..))).add
    (p.cZ.smul (sub_nonneg.2 (one_le_two.trans (S.two q))))).congr _
  big := p.big
  own _ := ⟨_, Divisors.sup_mem (D.hosts.convex _) (p.convex_polar _), rfl⟩
  le i := ⟨fun _ => le_max_of_le_left (c.Θ.Q_nonneg D.χ _ _), fun _ => le_max_left .., fun v => le_max_of_le_right <| by
    have x := mul_le_mul_of_nonneg_left (p.le.2 v) (sub_nonneg.2 p.mem.1.2.le); have y := mul_nonneg p.mem.1.1.le (Data.nonneg p.base v)
    rw [polar_eq]
    dsimp [Data.unit, LinearMap.funLeft] at x ⊢; linarith only [x, y]⟩
  below a one := by
    obtain ⟨_, k0, big⟩ := p.isLate.big
    have r := map_levels ▸ runs
    filter_upwards [(r.term.mono_right Nat.hyperfilter_le_atTop).eventually (eventually_below D.half D.toModel p.late p.convex_polar (D.hosts.convex _) D.shtukas.convex_legs
      (legs_nonneg D.χ) (D.mem_cone D.comes_legs) k0 big one), r.later fun _ => p.j] with i b l
    refine ⟨i.2, (Half.Below.of_le fun v => ?_).trans ((b.add (.of_le (le_refl (D.π (c.Θ.Q D.χ i.2 - c.Θ.Q D.χ p.j))))).trans (.of_le fun v => ?_))⟩
    all_goals have : c.Θ.Q D.χ p.j (D.pr v) ≤ c.Θ.Q D.χ i.2 (D.pr v) := c.Θ.Q_mono D.χ l _
    · exact (by grind : ∀ x y z : ℝ, z ≤ x → max x y ≤ max y z + (x - z)) _ _ _ this
    · exact (fun x z l => by nlinarith only [l, one] : ∀ x z : ℝ, z ≤ x → a * z + (x - z) ≤ a * x) _ _ this
  margin q := ⌊√(S.N q - 1)⌋₊
  top i := tendsto_nat_floor_atTop.comp (Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ _ (S.top i)))

abbrev plane : Plane (2 * frank n - 2) (p.net S) where
  rest := p.Z
  scale q := S.N q - 1
  eq _ := by module
  mem := ⟨D.mem_cone p.base.1, Data.nonneg p.base⟩
  large q := by linarith only [S.two q]
  margin i θ z := ((Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ (-1) (S.top i))).const_mul_atTop z |>.eventually_ge_atTop 1).mono fun m l =>
    (Nat.floor_le (Real.sqrt_nonneg _)).trans ((le_mul_of_one_le_left (Real.sqrt_nonneg _) l).trans_eq
      ((mul_assoc ..).trans (congrArg _ (Real.mul_self_sqrt (by linarith only [S.two (i, m)])))))
  covers := let ⟨a, z, l⟩ := p.base.2
    ⟨_, Divisors.majorant_mem, a / 2, by positivity, D.majorant_le.trans (add_le_add le_rfl (l.trans_eq (by push_cast; module)))⟩
  other := 0
  low := D.fibration.e
  pos := ⟨D.dim.2⟩
  dim := D.dim.1
  base := Data.hasOrder p.base
  one _ h := D.dim.1.symm ▸ order_top (Divisors.add_mem (D.half.pull h) p.cZ)
  two := by rw [zero_add]; exact order_of_le (Data.hasOrder p.base) (p.cZ.add p.cZ) p.cZ one_le_two (two_smul ..).ge
  deg _ h := let ⟨C, l⟩ := Divisors.exists_le h
    ⟨_, Divisors.smul_mem (abs_nonneg C) Divisors.majorant_mem, Submodule.smul_mem _ |C| p.wide.own,
      fun v => (le_of_abs_le (l v)).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (majorant_pos v).le)⟩
  big := ⟨p.j, p.Q.2, D.hosts.convex _, _, half_pos p.vol_pos, Tendsto.eventually_const_le (half_lt_self p.vol_pos) (by
    simpa [add_smul, add_comm, add_left_comm, add_assoc] using (Data.polarises p.base).tendsto p.cQ one_pos 1)⟩

theorem grows : ∃ U, IsConvex U ∧ X.vol U < X.vol (U + p.Q) := by
  have zero := eq_zero_of_mul_eq_self_left (one_lt_pow₀ one_lt_two (NeZero.ne _)).ne' (((Data.polarises p.base).vol_smul .zero two_pos).symm.trans (congrArg _ (smul_zero _)))
  obtain ⟨N, lt, N0⟩ := ((((Data.polarises p.base).tendsto .zero one_pos 0).eventually_lt ((Data.polarises p.base).tendsto p.cQ one_pos 0)
    (by simpa [zero] using p.vol_pos)).and (eventually_gt_atTop 0)).exists
  exact ⟨N • p.Z.1, p.cZ.smul N0.le, by simpa [add_comm] using (div_lt_div_iff_of_pos_right (by positivity)).1 lt⟩

end PolarisationData

theorem Data.exists_polarisationData : ∀ᶠ κ : ℚ in 𝓝[>] 0, ∀ᶠ j in atTop, ∀ᶠ r : ℚ in 𝓝[>] 0, ∀ ⦃H⦄ ⦃h Z : Deg H⦄, D.IsWide H → X.IsBig H → IsAmple (X.self.all.rich H) h → 0 ≤ h.1 → Z.1 ∈ D.bases →
    ∀ᶠ x : ℝ in 𝓝[>] 0, ∃ p : PolarisationData D H, p.j = j ∧ p.κ = κ ∧ p.r = r ∧ p.h = x • h ∧ p.Z = Z := by
  obtain ⟨C, C0, _, -, close⟩ := D.shtukas.polar_close c.Θ
  obtain ⟨M, M0, low⟩ := D.low (A := majorant) (IsConvex.isDivisor Divisors.majorant_mem)
  have small {y : ℝ} (z : 0 < y) : ∀ᶠ κ : ℚ in 𝓝[>] 0, (κ : ℝ) ∈ Ioo 0 y := (eventually_mem_nhdsWithin.mono fun _ => Rat.cast_pos.2).and
    (nhdsWithin_le_nhds ((Rat.continuous_coe_real.tendsto 0).eventually_lt_const (by simpa)))
  filter_upwards [small one_pos, small (inv_pos.2 C0)] with κ m l
  filter_upwards [close 1 one_pos, D.eventually_isLargeDegreeIndex] with j close late
  filter_upwards [small (div_pos (div_pos m.1 C0) M0)] with r k H h Z wide big am pos base
  replace low := low.self_of_nhds 1 (by simp) (κ / C / M) (k.1.trans k.2).le
  rw [div_mul_cancel₀ _ M0.ne'] at low
  replace close := (close κ ⟨m.1, m.2.le⟩ (by grw [l.2, mul_inv_cancel₀ C0.ne']) ((r : ℝ) • majorant) (IsConvex.isDivisor (Divisors.smul_mem k.1.le Divisors.majorant_mem))
    (fun v => (mul_pos k.1 (majorant_pos v)).le) (low.mono fun v => le_trans (by simpa using mul_le_mul_of_nonneg_right k.2.le (majorant_pos v).le))).1
  obtain ⟨⟨B, le⟩, a, -, size⟩ := And.intro (Divisors.exists_le (u := h.1) am.nef) base.2
  have tiny (t : ℝ) {y : ℝ} (z : 0 < y) : ∀ᶠ x in 𝓝[>] (0 : ℝ), x * t ≤ y := nhdsWithin_le_nhds (((continuous_mul_const t).tendsto 0).eventually_le_const (by simpa))
  filter_upwards [self_mem_nhdsWithin, tiny |B| k.1, tiny (|B| * a) one_pos] with x (x0 : 0 < x) one two
  refine ⟨⟨j, κ, r, x • h, Z, wide, big, late, ample_of am x0 (Cvx.zero.congr (sub_self _).symm) _, base, ⟨m, k.1.le⟩, ⟨smul_nonneg x0.le pos, fun v => ?_⟩, close⟩, by simp⟩
  have up : majorant v ≤ majorant (D.pr v) + a * Z.1 v := (D.majorant_le v).trans (add_le_add le_rfl (size v))
  have := majorant_pos v; have := majorant_pos (D.pr v)
  change x * h.1 v ≤ r * majorant (D.pr v) + Z.1 v
  grw [le_of_abs_le (le v), le_abs_self B, up, ← one]
  linarith only [mul_le_of_le_one_left (Data.nonneg base v) two]
end FormsAsCovers.Summit.Robustness.Whole
