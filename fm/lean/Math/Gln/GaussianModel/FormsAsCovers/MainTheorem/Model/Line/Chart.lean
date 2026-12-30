import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Chart
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Line.Graded
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Line.RiemannSums
import Gln.GaussianModel.FormsAsCovers.FibrePowers.TotalSpace.Fraction
import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Growth.Defs

noncomputable section
namespace FormsAsCovers.Summit.Line
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Set Filter Topology
open Near.Line (steps mem_steps Level pairVal)
open scoped Pointwise

variable {m i d : ℕ} {q : ℚ} {a b c t Λ : ℝ}

def grid (m : ℕ) : AddSubgroup ℚ := .zmultiples (m : ℚ)⁻¹

theorem mem_grid : q ∈ grid m ↔ ∃ j : ℤ, j / m = q := by simp [grid, AddSubgroup.mem_zmultiples_iff, div_eq_mul_inv]

def mesh (m : ℕ) (c : ℝ) : Finset ℚ := steps m ⌈-c * m⌉ ⌊c * m⌋

theorem mem_mesh (p : 0 < m) : q ∈ mesh m c ↔ q ∈ grid m ∧ |(q : ℝ)| ≤ c := mem_steps.trans <| by
  rw [mem_grid, ← exists_and_right]
  exact exists_congr fun j => and_comm.trans (and_congr_right fun e => by simp [← e, abs_le, Int.ceil_le, Int.le_floor, le_div_iff₀, div_le_iff₀, p])

theorem card_mesh (p : 0 ≤ c) : (mesh m c).card ≤ 2 * c * m + 1 := by
  obtain ⟨n, e⟩ := Int.eq_ofNat_of_zero_le (Int.floor_nonneg.2 (mul_nonneg p m.cast_nonneg))
  have l : (n : ℝ) ≤ c * m := by simpa [e] using Int.floor_le (c * m)
  grw [show (mesh m c).card ≤ 2 * n + 1 from Finset.card_image_le.trans (by simp [Int.ceil_neg, e]; omega)]; push_cast; linarith

theorem mesh_add (p : 0 < m) : (mesh m a : Set ℚ) + mesh m b ⊆ mesh m (a + b) := add_subset_iff.2 fun x i y j => by
  rw [Finset.mem_coe, mem_mesh p] at *
  exact ⟨add_mem i.1 j.1, by grw [Rat.cast_add, abs_add_le, i.2, j.2]⟩

variable {K F E : Type} [OpField K] [OpField F] [Consts K F] [HasPoints K F] [Algebra ℚ K] [AddCommGroup E] [Module ℚ E] (R : Rational K F ℚ) (A : Chart K F E d)
  {Q : Val (E × ℚ) → ℝ} {v : (Val (E × ℚ) → ℝ) → ℝ} {N : Set F}

theorem forall_pairVal {p : Val (E × ℚ) → Prop} : (∀ G, p G) ↔ ∀ G υ, p (pairVal G υ) :=
  ⟨fun h _ _ => h _, fun h G => let ⟨_, _, e⟩ := Near.Line.exists_pairVal G; e ▸ h ..⟩

def monomial : AddChar (E × ℚ) R.G := ⟨fun φ => R.x φ.2 * emb F R.G (A.x φ.1), by simp,
  fun _ _ => by simpa [AddChar.map_add_eq_mul] using (R.commute ..).mul_mul_mul_comm ..⟩

def pad (m : ℕ) (Q : Val (E × ℚ) → ℝ) (i : ℕ) : Set R.G := monomial R A '' {φ ∈ (A.grid i).prod (grid m) | ∀ G : Val _, G φ ≤ Q G} * emb F R.G '' A.base i

theorem pad_eq {S : Set ℚ} {D : ℚ → Val E → ℝ} (h : ∀ φ t, (t ∈ grid m ∧ ∀ (G : Val E) υ, G φ + t * υ ≤ Q (pairVal G υ)) ↔ t ∈ S ∧ ∀ G : Val E, G φ ≤ D t G) :
    pad R A m Q i = R.graded S fun t => A.variety.pad (D t) i := by
  refine Set.ext fun z => .trans ⟨?_, ?_⟩ R.mem_graded.symm
  · rintro ⟨_, ⟨φ, ⟨g, l⟩, rfl⟩, _, ⟨s, j, rfl⟩, rfl⟩
    obtain ⟨x, y⟩ := (h φ.1 φ.2).1 ⟨g.2, forall_pairVal.1 l⟩
    exact ⟨_, x, _, ⟨_, ⟨_, ⟨g.1, y⟩, rfl⟩, s, j, rfl⟩, by simp [monomial, mul_assoc]⟩
  · rintro ⟨t, x, _, ⟨_, ⟨φ, ⟨g, l⟩, rfl⟩, s, j, rfl⟩, rfl⟩
    obtain ⟨x, y⟩ := (h φ t).2 ⟨x, l⟩
    exact ⟨_, ⟨(φ, t), ⟨⟨g, x⟩, forall_pairVal.2 y⟩, rfl⟩, _, ⟨s, j, rfl⟩, by simp [monomial, mul_assoc]⟩

theorem pad_box (p : 0 < m) : pad R A m (c • box A.H 1) i = R.graded (mesh m c) fun _ => A.variety.pad (c • A.H) i := pad_eq R A fun φ t => by
  rw [Finset.mem_coe, mem_mesh p, and_assoc, smul_box]
  refine and_congr_right' ⟨fun h => ⟨abs_le'.2 ⟨?_, ?_⟩, fun G => by simpa [box] using h G 0⟩, fun h G υ => add_le_add (by simpa using h.2 G) ?_⟩
  exacts [by simpa [box, A.polytope.toric.map_zero] using h 0 1, by simpa [box, A.polytope.toric.map_zero] using h 0 (-1), by grw [← h.1, ← abs_mul, ← le_abs_self]; simp]

theorem isStable_pad (p : 0 < m) (q : IsPolytope Q) : IsStable K late (A.κ · * m) (pad R A m Q) (riemann A.variety Q m) := fun Λ z => by
  classical
  let S := ((window Q m).filter fun j : ℤ => Level Q (j / m)).image fun j : ℤ => (j / m : ℚ)
  have mem {t} : t ∈ S ↔ t ∈ grid m ∧ Level Q t := by have := @mem_window E _ m Q; simp only [S, mem_grid]; grind
  have e i : pad R A m Q i = R.graded S fun t => A.variety.pad (Near.Line.slice Q t) i := pad_eq R A fun φ t => by
    rw [Finset.mem_coe, mem, and_assoc]
    exact and_congr_right' ⟨fun h => have l := (level_iff q).2 ⟨_, h 0⟩; ⟨l, fun G => ((l.slice q).2 ..).2 (h G)⟩, fun h G => ((h.1.slice q).2 ..).1 (h.2 G)⟩
  convert R.isStable_graded (S := S) (v := fun t => A.variety.vol (Near.Line.slice Q t)) A.κ_pos (fun _ => ENNReal.toReal_nonneg)
    (fun t => A.variety.finite_pad (Near.Line.slice Q t)) (fun t k => A.even (Near.Line.slice Q t) ((mem.1 k).2.slice q).1) (m * Λ)
    (by positivity) using 3
  · simp [mul_assoc]
  · exact e _
  · rw [riemann, (hasSum_area _ Q p).tsum_eq, div_div, Finset.sum_image fun _ _ _ _ => by simp [p.ne'], Finset.sum_filter]; rfl

structure Slow (v : (Val (E × ℚ) → ℝ) → ℝ) where
  volume : IsVolume A.variety v
  J : ℕ → ℕ
  top : Tendsto J late atTop
  stable {Q : Val (E × ℚ) → ℝ} : IsPolytope Q → IsStable K late (fun i => A.κ i * (J i).factorial) (fun i => pad R A (J i).factorial Q i) (v Q)

theorem nonempty_slow (h : IsVolume A.variety v) : Nonempty (Slow R A v) := by
  have : Countable E := have := A.finite; Finsupp.Countable.of_moduleFinite (R := ℚ)
  have : Countable {Q : Val (E × ℚ) → ℝ // IsPolytope Q} := Function.Surjective.countable
    (f := fun s : {s : Finset (E × ℚ) // s.Nonempty} => ⟨_, s.1, s.2, rfl⟩) fun ⟨_, s, h, e⟩ => ⟨⟨s, h⟩, Subtype.ext e.symm⟩
  let I := {Q : Val (E × ℚ) → ℝ // IsPolytope Q} × {Λ : ℚ // (0 : ℝ) < Λ}
  obtain ⟨J, lim⟩ := Powers.exists_tendsto (ℱ := atTop ×ˢ 𝓝 fun c : I => min 1 (v c.1 / c.2.1))
    (f := fun i (j : ℕ) => (j, fun c => excess K ((A.κ i * j.factorial : ℕ) * c.2.1) (pad R A j.factorial c.1 i) ∅)) fun U u => by
      obtain ⟨U, u, V, w, sub⟩ := mem_prod_iff.1 u
      obtain ⟨j, x, y⟩ := (Eventually.and u (factorial_tendsto_atTop.eventually
        ((tendsto_pi_nhds.2 fun c : I => (tendsto_const_nhds (x := (1 : ℝ))).min ((h.lim c.1.2).div_const (c.2.1 : ℝ))).eventually (eventually_mem_nhds_iff.2 w)))).exists
      exact ((tendsto_pi_nhds.2 fun c : I => isStable_pad R A j.factorial_pos c.1.2 _ c.2.2).eventually y).mono fun i y => ⟨j, sub ⟨x, y⟩⟩
  refine ⟨h, J, lim.fst, fun {Q} q Λ p => ?_⟩
  have c : ContinuousAt (fun Λ => min 1 (v Q / Λ)) Λ := by fun_prop (disch := positivity)
  have k {r : ℚ} z := tendsto_pi_nhds.1 lim.snd (⟨Q, q⟩, ⟨r, z⟩)
  refine tendsto_order.2 ⟨fun a l => ?_, fun a l => ?_⟩
  · obtain ⟨x, y, m, sub⟩ := (c.eventually_const_lt l).exists_Ioo_subset
    obtain ⟨r, u, w⟩ := exists_rat_btwn m.2
    exact ((k (p.trans u)).eventually_const_lt (sub ⟨m.1.trans u, w⟩)).mono fun i l => l.trans_le (by dsimp only; gcongr)
  · obtain ⟨x, y, m, sub⟩ := ((eventually_gt_nhds p).and (c.eventually_lt_const l)).exists_Ioo_subset
    obtain ⟨r, u, w⟩ := exists_rat_btwn m.1
    obtain ⟨z, l⟩ := sub ⟨u, w.trans m.2⟩
    exact ((k z).eventually_lt_const l).mono fun i l => l.trans_le' (by dsimp only; gcongr)

namespace Slow
variable {R A} (S : Slow R A v)

abbrev padding : Padding R.G (E × ℚ) where
  finite := have := A.finite; inferInstance
  x := monomial R A
  smul_x g φ := by simp only [monomial, AddChar.coe_mk, smul_mul', R.fixed, ← map_smul, A.smul_x]
  H := box A.H 1
  polytope := by simpa using isPolytope_box A.polytope zero_le_one
  absorbs φ := let ⟨c, p, h⟩ := A.absorbs φ.1; ⟨max c |φ.2|, by positivity, forall_pairVal.2 fun G υ => by
    have := A.variety.H_nonneg G
    rw [box, mul_add]; exact add_le_add (by grw [Near.Line.up_pairVal, ← le_max_left, h]) (by grw [← le_max_right, one_mul, ← abs_mul, ← le_abs_self]; simp)⟩
  grid i := (A.grid i).prod (grid (S.J i).factorial)
  mem_grid φ := (A.mem_grid φ.1).and <| (S.top.eventually_ge_atTop φ.2.den).mono fun i l =>
    let ⟨k, e⟩ := Nat.dvd_factorial φ.2.pos l
    mem_grid.2 ⟨φ.2.num * k, div_eq_of_eq_mul (by positivity) (by simp [e, ← mul_assoc])⟩
  finite_grid i D := ((A.finite_grid i (D <| pairVal · 0)).prod (mesh (S.J i).factorial (max (D (pairVal 0 1)) (D (pairVal 0 (-1))))).finite_toSet).subset fun φ m =>
    ⟨⟨m.1.1, fun G => by simpa using m.2 (pairVal G 0)⟩, (mem_mesh (by positivity)).2 ⟨m.1.2, by grw [← m.2, ← m.2]; simp [abs_eq_max_neg]⟩⟩
  base i := emb F R.G '' A.base i
  finite_base i := (A.finite_base i).image _
  κ i := A.κ i * (S.J i).factorial
  κ_pos i := mul_pos (A.κ_pos i) (by positivity)
  κ_top := tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_right _ (by positivity)) A.κ_top

abbrev pads : Pads K (E × ℚ) := S.padding.pads K

theorem pad_eq : S.pads.pad (c • box A.H 1) i = R.graded (mesh (S.J i).factorial c) fun _ => A.variety.pad (c • A.H) i := pad_box R A (by positivity)

theorem eventually_large (p : 0 < t) (c : ℝ) : ∀ᶠ i in late, c ≤ t * (S.J i).factorial :=
  ((tendsto_natCast_atTop_atTop.comp (factorial_tendsto_atTop.comp S.top)).const_mul_atTop p).eventually_ge_atTop c

theorem excess_le {W} (sub : W ⊆ R.graded (mesh (S.J i).factorial t) fun _ => N) (p : 0 < t) (z : 0 ≤ Λ) (l : 1 ≤ t * (S.J i).factorial) :
    excess K (Λ * (5 * t * (S.J i).factorial)) (tens W (S.pads.pad (t • box A.H 1) i)) (od '' S.pads.pad ((t + t) • box A.H 1) i) ≤
      excess K Λ (tens N (A.variety.pad (t • A.H) i)) (od '' A.variety.pad ((t + t) • A.H) i) := by
  rw [pad_eq, pad_eq, R.od_image_graded]
  exact (excess_mono le_rfl ((tens_mono sub le_rfl).trans (R.tens_graded.trans (R.graded_mono (mesh_add (by positivity))))) le_rfl).trans
    (R.excess_graded z ((card_mesh (by positivity)).trans (by linarith)))

theorem eventually_narrow {U} (u : U ∈ S.pads.sections 0) : ∃ t > 0, ∀ᶠ N in A.variety.sections 0, ∀ m > 0, ∀ W ⊆ R.graded (mesh m t) fun _ => N, W ∈ U := by
  obtain ⟨t, p, ε, z, h⟩ := S.pads.exists_basis u
  refine ⟨t, p, ?_⟩
  filter_upwards [A.variety.eventually_finite 0, (A.variety.tendsto_sections.1 tendsto_id).2 t p (ε / (5 * t + 1)) (by positivity)] with N f k m pos W sub
  refine h _ ((R.finite_graded fun _ => f).subset sub) ?_
  filter_upwards [k, S.eventually_large p 1, (mesh m t).eventually_all.2 fun q _ => S.padding.mem_grid (0, q)] with i k l g
  simp only [Pads.defect, zero_add, two_mul] at k ⊢
  refine (excess_le_mul (c := 5 * t + 1) (by linarith)).trans ((le_div_iff₀' (by positivity)).1 (le_trans (excess_mono ?_ le_rfl le_rfl) ((S.excess_le
    (sub.trans (R.graded_mono fun q m => (mem_mesh (by positivity)).2 ⟨(g q m).2, ((mem_mesh pos).1 m).2⟩)) p (by simp) l).trans k)))
  grw [← le_add_of_nonneg_right (a := 5 * t) zero_le_one]; push_cast; linarith

theorem eventually_ray (p : 0 < t) (z : 0 ≤ b) (le : 16 * b + 24 * t ≤ c * t) : ∀ᶠ i in late, ∀ {e μ δ} (C) (V : Ray K F e μ δ), 1 ≤ μ →
    ∃ ν ≥ 1, ∃ W : Ray K R.G (e + 2) ν δ, (W.prod ⊆ R.graded (mesh (S.J i).factorial t) fun _ => V.prod) ∧
      excess K (|C| * c * ν) (tens (S.pads.pad (b • box A.H 1) i) W.prod) ∅ ≤ excess K (C * μ) (tens (A.variety.pad (b • A.H) i) V.prod) ∅ := by
  filter_upwards [S.eventually_large p 8] with i l e μ δ C V one
  have pos := (S.J i).factorial_pos
  rw [pad_eq]
  generalize (S.J i).factorial = m at *
  obtain ⟨n, x, y⟩ : ∃ n : ℕ, n ≤ t * m / 2 ∧ t * m / 2 < n + 1 := ⟨_, Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
  obtain ⟨W, sub⟩ := R.exists_ray (n := n) V (by positivity) pos (Nat.cast_pos (α := ℝ) |>.1 (by linarith))
  replace sub : W.prod ⊆ R.graded (mesh m t) fun _ => V.prod := sub.trans <| R.graded_mono <| Finset.image_subset_image <|
    Finset.Icc_subset_Icc (Int.ceil_le.2 (by push_cast; linarith)) (Int.le_floor.2 (by push_cast; linarith))
  refine ⟨_, one_le_mul_of_one_le_of_one_le one (by linarith), W, sub, le_trans (excess_mono (le_of_eq (by ring))
    ((tens_mono le_rfl sub).trans (R.tens_graded.trans (R.graded_mono (mesh_add pos)))) (by simp [Rational.graded]))
    ((R.excess_graded (Λ := |C| * μ) (c := c * (n / 2)) (B := ∅) (by positivity) ((card_mesh (by positivity)).trans ?_)).trans (by grw [← le_abs_self]))⟩
  have : 0 < c := pos_of_mul_pos_left (by linarith) p.le
  nlinarith [mul_le_mul_of_nonneg_right le m.cast_nonneg]

theorem tendsto_emb_image_sections : Tendsto (emb F R.G '' ·) (A.variety.sections 0) (S.pads.sections 0) := fun _ u =>
  let ⟨_, p, h⟩ := S.eventually_narrow u
  h.mono fun _ h => h 1 one_pos _ (image_subset_iff.2 fun s m => R.mem_graded.2 ⟨0, (mem_mesh one_pos).2 (by simpa using p.le), s, m, by simp⟩)

theorem axioms : S.pads.Axioms := by
  refine ⟨fun t p => ⟨_, ?_, S.stable (S.pads.polytope.ratCast_smul p.le)⟩, S.tendsto_emb_image_sections.comp A.axioms.narrow, fun u n δ p => ?_⟩
  · have := A.variety.vol_pos
    rw [smul_box, S.volume.box (A.polytope.ratCast_smul p.le) p.le, A.variety.vol_smul A.polytope p.le]; positivity
  obtain ⟨t, z, h⟩ := S.eventually_narrow u
  obtain ⟨e, C, k⟩ := A.axioms.growth h n δ p
  refine ⟨e + 2, |C| * ((16 * n + 24 * t) / t), ?_⟩
  filter_upwards [k, S.eventually_ray z n.cast_nonneg (div_mul_cancel₀ _ z.ne').ge] with i ⟨μ, one, V, m, l⟩ k
  obtain ⟨ν, one, W, sub, le⟩ := k C V one
  exact ⟨ν, one, W, m _ (by positivity) _ sub, le.trans l⟩

theorem vol_eq (q : IsPolytope Q) : S.pads.vol Q = v Q := by
  obtain ⟨Y, e⟩ := S.volume.exists_numbers
  have c : Continuous fun t : ℝ => Y.num ((.of Q + t • .of S.pads.H) ^ (d + 1)) / (d + 1).factorial := by
    simp only [Near.Line.num_add_pow, smul_pow, mul_smul_comm, map_smul]; fun_prop
  refine tendsto_nhds_unique ((S.axioms.tendsto_dim Q).comp tendsto_inv_nat) (((c.tendsto' 0 _ (by simpa using e Q q)).comp tendsto_inv_atTop_nhds_zero_nat).congr fun n => ?_)
  have p := q.add (S.pads.isPolytope_narrow n)
  have k := Chow.of_ratCast_smul S.pads.polytope.toric (n : ℚ)⁻¹
  push_cast at k
  rw [Function.comp, Function.comp, Pads.dim, Pads.Rk_space (X := S.pads) (S.stable p), ← k, ← Chow.of_add q.toric (S.pads.isPolytope_narrow n).toric, e _ p,
    ENNReal.toReal_ofReal (ge_of_tendsto' (S.volume.lim p) fun _ => div_nonneg (tsum_nonneg fun _ => area_nonneg _) (by simp))]

abbrev chart : Chart K R.G (E × ℚ) (d + 1) where
  toPadding := S.padding
  axioms := S.axioms
  even _ q := S.vol_eq q ▸ S.stable q
  numbers := S.volume.exists_numbers.choose
  vol_eq q := (S.vol_eq q).trans (S.volume.exists_numbers.choose_spec _ q).symm

theorem isUniform (h : Rate.IsUniform A.variety) : Rate.IsUniform S.chart.variety := ⟨S.chart.even, fun n δ p => by
  obtain ⟨e, C, h⟩ := h.growth n (δ / 3) (by positivity)
  refine ⟨e + 2, |C| * (16 * n + 24), fun a z => ?_⟩
  have pos : (0 : ℝ) < a := by positivity
  filter_upwards [h a z, S.eventually_large pos 1, S.eventually_ray (b := n * a) (c := 16 * n + 24) pos (by positivity) (by linarith)] with i ⟨μ, one, V, m, l⟩ _ k
  obtain ⟨ν, one, W, sub, le⟩ := k C V one
  simp only [smul_smul, Powers.IsNarrow, ← add_smul] at l m ⊢
  refine ⟨ν, one, W.weaken (by linarith), ?_, (le.trans l).trans (by linarith)⟩
  filter_upwards [m, S.eventually_large pos 1, (mesh (S.J i).factorial a).eventually_all.2 fun q _ => S.padding.mem_grid (0, q)] with j k l g
  have nn : 0 ≤ A.variety.vol ((a : ℝ) • A.H) := ENNReal.toReal_nonneg
  refine (excess_le_mul (c := 3) (by simp)).trans ((le_div_iff₀' three_pos).1 (le_trans (excess_mono ?_ le_rfl le_rfl) ((S.excess_le
    (sub.trans (R.graded_mono fun q m => (mem_mesh (by positivity)).2 ⟨(g q m).2, ((mem_mesh (by positivity)).1 m).2⟩)) pos (mul_nonneg (by simp) nn) l).trans k)))
  rw [show S.chart.variety.vol _ = _ from S.vol_eq (S.pads.polytope.ratCast_smul z.le), smul_box, S.volume.box (A.polytope.ratCast_smul z.le) z.le]
  grw [show (5 : ℝ) ≤ 6 by norm_num]; push_cast; linarith⟩

end Slow
end FormsAsCovers.Summit.Line
