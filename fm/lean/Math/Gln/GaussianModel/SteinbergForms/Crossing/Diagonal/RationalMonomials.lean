import Gln.GaussianModel.SteinbergForms.Crossing.Sections.ThinEdges
import Gln.GaussianModel.SteinbergForms.Canonical.Separation.RationalUnits

noncomputable section
namespace SteinbergForms.Crossing.Diagonal
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Filling
open SteinbergRankThree (Bop)
open Filling.Divisor (deg std volume)
open Cover (Frac)
open scoped SteinbergForms.Cover SteinbergForms.Cover.MeanField
open Cover.Frac (meanGaussValuationCount)
open Cover.Points (toric std_toric)
open Canonical.Labels (Whole clear exprs)
open Sections (Mapping)

variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {G : DimGroup} (μ : Mapping G Y) {J : Type} {τ δ η : ℝ} {D E : Filling.Divisor n}
  {𝒰 : Ultrafilter ℕ} [Unbounded (𝒰 : Filter ℕ)] {x z : Frac Y 𝒰}
set_option linter.unusedSectionVars false

def Pure : Prop := ∃ κ, ∀ {J : Type} [Finite J] {D : Filling.Divisor n} {e : J → Fin 2 → Fin n → ℝ}, 0 ≤ e → (∀ j k, ∑ i, e j k i = deg D k) →
  Cover.HasMonomials (μ.φ.rationalOver (hyperfilter ℕ) κ) D (Cover.monomial <| e ·)

def Ratio (η : ℝ) (p q : Y.Pt → Bop K) : Prop := ∃ A, (exprs μ.V μ.φ.pt).Mem A ∧
  (Y.gauss.mean fun y => exc ((Bop.val (p y)).pair (Bop.val (q y))).range (A y) + rk ((A y).relImage ⊥)) ≤ η

theorem cancel_left (h : IsUnit x) : x⁻¹ * x = 1 := Ring.inverse_mul_cancel _ h

theorem cancel_right (h : IsUnit x) : x * x⁻¹ = 1 := Ring.mul_inverse_cancel _ h

theorem height_toric (t : D ∈ toric n) : Y.gauss.height D = 0 := by
  rw [toric, Finsupp.supported_eq_span_single] at t
  exact (Submodule.span_le (p := LinearMap.ker Y.gauss.height)).2 (by rintro _ ⟨_, ⟨k, i, rfl⟩, rfl⟩; exact Y.gauss_height k i) t

theorem tally_le (x z : Frac Y 𝒰) {s t u} (l : u ≤ s + t) : meanGaussValuationCount u (x * z) ≤ meanGaussValuationCount s x + meanGaussValuationCount t z := Frac.count_mul_le _ x z _ _ _ fun _ => l

theorem le_tally (x z : Frac Y 𝒰) {s t u} (l : s + t ≤ u) : meanGaussValuationCount s x + meanGaussValuationCount t z ≤ 1 + meanGaussValuationCount u (x * z) := Frac.le_count_mul _ x z _ _ _ fun _ => l

theorem above_mul {p} (h : x.Above p) : Whole D z → (x * z).Above p := fun ⟨_, a, e⟩ t l => (tally_le _ _ (s := (p + t) / 2) (t := (t - p) / 2) (by linarith)).trans
  (add_nonpos (h _ (by linarith)) (e ▸ ((Frac.Deep.of_lattice (t := 0) (.of_forall (a · |>.2))).count_eq (by simp; linarith)).le))

theorem exists_whole (m : z ∈ Frac.S Y 𝒰 D) (d : D ∈ toric n) (g : z.Above 0) (p : 0 < τ) (q : 0 < δ) :
    ∃ c, Whole (δ • std n 1) c ∧ Whole (D + δ • std n 1) (z * c) ∧ 1 - τ ≤ meanGaussValuationCount (8 * τ) c := by
  have amp := (Filling.Divisor.ample_std (n := n)).smul (show 0 < δ / 3 by positivity)
  have t := (toric n).smul_mem (δ / 3) (std_toric 1)
  obtain ⟨c, u, v, deep, full⟩ := Frac.exists_narrow (Θ := fun _ => τ) (fun _ => Y.gauss) m amp p fun _ => p
  obtain ⟨ϖ, w, lo, hi⟩ : ∃ ϖ ∈ Frac.exact Y 𝒰 0, meanGaussValuationCount (3 * τ) ϖ ≤ 0 ∧ 1 ≤ meanGaussValuationCount (4 * τ) ϖ := ⟨_, Frac.const_exact fun _ => (Bop.power K (4 * τ)).1, by
    simp [meanGaussValuationCount, Frac.count, Frac.on_const, Cover.Rand.count_mk, Bop.count, (mul_one (Bop.power K _).1 ▸ FilledFibreForms.lattice_power_mul (4 * τ) 1 :), show 3 * τ < 4 * τ by linarith]⟩
  have x : meanGaussValuationCount (2 * τ) (c * ϖ) ≤ 0 := (tally_le _ _ (s := -τ) (by linarith)).trans (add_nonpos (deep.count_eq (by simpa)).le lo)
  obtain ⟨k, a, b, r⟩ := clear (Frac.mul_exact u w (add_zero _)) t t amp (by positivity) x
  obtain ⟨l, a', b', r'⟩ := clear (Frac.mul_exact (Frac.mul_exact v w (add_zero _)) (a.imp fun _ h => ⟨(h.1 · |>.1), h.2⟩) rfl) (add_mem (add_mem d t) t) t amp (half_pos p) <|
    above_mul (p := τ) (fun s l => mul_assoc z .. ▸ (tally_le _ _ (by linarith)).trans (add_nonpos (g (-τ) (by simpa)) x)) a _ (half_lt_self p)
  refine ⟨_, b.mul a', by convert b' using 1; module; simp only [mul_assoc], ?_⟩
  linarith [show _ ≤ meanGaussValuationCount τ c from full, le_tally c ϖ (le_refl (τ + 4 * τ)), le_tally (c * ϖ) k (le_refl (τ + 4 * τ + 2 * τ)),
    le_tally (c * ϖ * k) l (show τ + 4 * τ + 2 * τ + τ / 2 ≤ 8 * τ by linarith)]

theorem exists_wholeSheaves {z : J → Frac Y 𝒰} {D : J → Filling.Divisor n} (h : ∀ j, z j ∈ Frac.S Y 𝒰 (D j) ∧ D j ∈ toric n ∧ (z j).Above 0) (s : Finset J) (p : 0 < τ) (q : 0 < δ) :
    ∃ c, Whole (δ • std n 1) c ∧ (∀ j ∈ s, Whole (D j + δ • std n 1) (z j * c)) ∧ 1 - τ ≤ meanGaussValuationCount (8 * τ) c := by
  induction s using Finset.cons_induction generalizing τ δ with
  | empty => exact (exists_whole (z := (0 : Frac Y 𝒰)) (zero_mem _) (zero_mem _) (fun _ _ => (Frac.count_le_norm ..).trans (by simp)) p q).imp fun _ h => ⟨h.1, by simp, h.2.2⟩
  | cons j s _ ih =>
    obtain ⟨c, a, b, r⟩ := ih (half_pos p) (half_pos q)
    obtain ⟨d, a', b', r'⟩ := exists_whole (Frac.mul_S (h j).1 (Frac.exact_le (a.imp fun _ h => ⟨(h.1 · |>.1), h.2⟩)) rfl)
      (add_mem (h j).2.1 ((toric n).smul_mem _ (std_toric 1))) (above_mul (h j).2.2 a) (half_pos p) (half_pos q)
    refine ⟨c * d, a.mul a', (Finset.forall_mem_cons ..).2 ⟨by convert b' using 1; module; rw [mul_assoc], fun j m => mul_assoc (z j) .. ▸ (b j m).mul a'⟩, ?_⟩
    linarith [le_tally c d (show 8 * (τ / 2) + 8 * (τ / 2) ≤ 8 * τ by linarith)]

structure Raw (D : Filling.Divisor n) (m : J → Filling.Divisor n) (E : Filling.Divisor n) (η : ℝ) (c : Y.Pt → Bop K) (f : J → Y.Pt → Bop K) : Prop where
  pos : 0 ≤ deg E
  den : Y.Integral E c ∧ 1 - η ≤ Y.gauss.length 0 1 c
  num (j : J) : Y.Integral (D + E) (f j) ∧ 1 - η ≤ Y.gauss.rank (f j)
  near (j : J) : ∃ z, Y.Integral (D - m j + E) z ∧ 1 - η ≤ Y.gauss.length 0 1 z ∧ Y.gauss.length 0 1 (f j - z) ≤ η

theorem eventually_ratio {κ} {p q : ℕ → Y.ring} (h : x ∈ μ.φ.rationalOver 𝒰 κ) (e : x * .of 𝒰 p = .of 𝒰 q) (pos : 0 < η) : ∀ᶠ i in 𝒰, Ratio μ (4 * η) (p i) (q i) := by
  obtain ⟨A, m, ⟨near⟩⟩ := h
  obtain ⟨t, k⟩ : ∃ t, (Frac.val x).out = t := ⟨_, rfl⟩
  have few : ‖Cover.Rand.mk 𝒰 (fun _ => Y.gauss.mean) (t * (p · |>.1) - (q · |>.1))‖ ≤ 0 := by simpa [← k, Cover.Rand.of_apply, sub_eq_zero] using congr(Frac.val $e)
  rw [Cover.Rand.norm_mk] at few; rw [k] at near
  filter_upwards [(Cover.tendsto_joint 𝒰 _ _).eventually_le_const (near.trans_lt pos), (Cover.tendsto_joint 𝒰 _ _).eventually_le_const (few.trans_lt pos)] with i near few
  obtain ⟨B, mem, close⟩ := Canonical.Labels.exists_expr μ.φ (m i) _ (half_pos pos)
  refine ⟨B, mem, (Y.gauss.mean.mono (g := fun y => (t i y * (p i).1 y - (q i).1 y).rank + 2 * (dist (Bop.val (t i y)).graph (A i y) + η / 2)) fun y => ?_).trans ?_⟩
  swap; · rw [Weight.map_add, Weight.const_mul, Weight.map_add]; simp at near few ⊢; linarith
  have a : exc ((Bop.val ((p i).1 y)).pair (Bop.val ((q i).1 y))).range (Bop.val (t i y)).graph ≤ (t i y * (p i).1 y - (q i).1 y).rank := by
    rw [← Twigs.excess_preimage₃, Bop.rank, Lin.Map.rk_image]; exact excess_mono₃ le_rfl fun x h => by simpa [sub_eq_zero, Lin.Map.mem_graph] using h
  have b := exc_relImage_le₂ (B y) (Bop.val (t i y)).graph ⊥ ⊥
  rw [show (Bop.val (t i y)).graph.relImage ⊥ = ⊥ from Lin.Map.image_bot _, excess_bot₂, excess_self₃] at b
  linarith [excess_triangle₄ ((Bop.val ((p i).1 y)).pair (Bop.val ((q i).1 y))).range (Bop.val (t i y)).graph (B y), dist_triangle (Bop.val (t i y)).graph (A i y) (B y), close y, excess_le_dist₂ (Bop.val (t i y)).graph (B y), (excess_le_dist₂ (B y) (Bop.val (t i y)).graph).trans_eq (dist_comm ..)]

theorem Pure.exists_rational_ratios_denominator_weight [Fintype J] (pure : Pure μ) {e : J → Fin 2 → Fin n → ℝ} (pos : 0 ≤ e) (d : ∀ j k, ∑ i, e j k i = deg D k) (t : D ∈ toric n) (p : 0 < δ) (q : 0 < η) (E) (o : J) :
    ∃ c f, Raw D (Cover.monomial <| e ·) (δ • std n 1) η c f ∧ ∀ j, ∃ a ∈ Y.forms E, ∃ b ∈ Y.forms E, f j * a =ᶠ[Y.large] f o * b ∧ Ratio μ η (c * a) (c * b) ∧
      volume E * (1 - Y.gauss.rank a) ≤ volume (D + δ • std n 1 + E) - volume E * (1 - η) := by
  obtain ⟨κ, pure⟩ := pure
  obtain ⟨u, unit, h⟩ := pure pos d
  choose s rat mem z form gauss tiny using h
  obtain ⟨τ, τ₀, small⟩ := exists_pos_mul_lt (lt_min q one_pos) 10
  rw [lt_min_iff] at small
  have tor (j) : D - Cover.monomial (e j) ∈ toric n := sub_mem t (Cover.monomial_apply _ ▸ sum_mem fun k _ => sum_mem fun i _ => Finsupp.single_mem_supported _ _ ⟨k, i, rfl⟩)
  obtain ⟨_, w, k, full⟩ := exists_wholeSheaves (z := Sum.elim (u * s ·) z) (D := Sum.elim (fun _ => D) fun j => D - Cover.monomial (e j)) (Sum.rec (fun j => ⟨mem j, t, fun r l => by
    simpa using! (Frac.count_add_le _ _ (u * s j - z j) (z j)).trans (add_nonpos (tiny j 0 r l) ((gauss j).above r l))⟩) fun j => ⟨form j, tor j, (gauss j).above⟩) .univ τ₀ p
  obtain ⟨c, wc, rfl⟩ := id w
  choose f wf ef using fun j => k (.inl j) (by simp); choose g wg eg using fun j => k (.inr j) (by simp)
  simp only [Sum.elim_inl, Sum.elim_inr] at wf ef wg eg
  have big (j) : 1 - τ ≤ meanGaussValuationCount (9 * τ) (Frac.of (hyperfilter ℕ) (g j)) := by
    have := tally_le (z j)⁻¹ (z j * .of _ c) (s := -τ) (t := 9 * τ) (u := 8 * τ) (by linarith)
    rw [← mul_assoc, cancel_left (gauss j).unit, one_mul] at this
    exact eg j ▸ full.trans (this.trans (add_le_of_nonpos_left ((gauss j).above_inv _ (by simpa))))
  have inv (j) : IsUnit (u * s j) := Frac.isUnit_iff_norm.2 <| by
    have a := tally_le (z j)⁻¹ (z j) (s := -1) (t := 1) (u := 0) (by simp)
    have b := Frac.count_add_le (fun _ => Y.gauss) (fun _ => 1) (-(u * s j - z j)) (u * s j)
    rw [cancel_left (gauss j).unit, show meanGaussValuationCount 0 (1 : Frac Y (hyperfilter ℕ)) = 1 by
      rw [meanGaussValuationCount, Frac.count, map_one, ← map_one (Cover.Rand.mk ..), Cover.Rand.count_mk]; simp [Bop.count]] at a
    rw [show Frac.count _ _ (-(u * s j - z j)) = meanGaussValuationCount 1 (u * s j - z j) by simp [-neg_sub, -map_sub, meanGaussValuationCount, Frac.count], neg_sub, sub_add_cancel] at b
    linarith [(gauss j).above_inv (-1) (by simp), tiny j 2 1 one_lt_two, Frac.count_le_norm (fun _ => Y.gauss) (fun _ => 1) (u * s j), show meanGaussValuationCount 1 (z j) ≤ _ from b]
  have long {a} (h : 1 - τ ≤ meanGaussValuationCount (9 * τ) (Frac.of (hyperfilter ℕ) a)) : ∀ᶠ i in hyperfilter ℕ, 1 - η ≤ Y.gauss.length 0 1 (a i).1 :=
    (((Frac.tendsto_count _ (fun _ => Y.gauss) (fun _ => 9 * τ) a).const_mul (1 - 9 * τ)).eventually_const_le (u := 1 - η) (by nlinarith [show _ ≤ Frac.count _ _ _ from h])).mono
      fun _ h => h.trans ((Cover.Flags.le_length _ _ (by linarith)).trans (Cover.Flags.length_anti _ _ _ (by positivity)))
  choose a ma b mb eq rank using fun j i => Y.exists_ore (wf j i).1 (wf o i).1 E
  have ratio (j) := eventually_ratio μ (p := c * fun i => ⟨a j i, _, ma j i⟩) (q := c * fun i => ⟨b j i, _, mb j i⟩)
    (mul_mem ((μ.φ.isRationals _ κ).inv _ (rat o) (unit.mul_left_iff.1 (inv o))) (rat j)) ((inv o).mul_left_cancel (by
      simp only [map_mul, ← mul_assoc]
      rw [mul_assoc u, cancel_right (unit.mul_left_iff.1 (inv o)), mul_one, ← ef, ← ef, ← map_mul, ← map_mul]; exact Frac.of_congr (.of_forall (eq j)))) (div_pos q four_pos)
  obtain ⟨i, den, h⟩ := ((long (full.trans (Frac.count_mono _ _ (.of_forall fun _ => by linarith)))).and (eventually_all.2 fun j => (long (big j)).and ((ratio j).and
    (((Frac.tendsto_rank _ (f j)).eventually_const_le (u := 1 - η) (by
      rw [ef, Frac.norm_unit_mul _ (inv j)]; linarith [full.trans (Frac.count_le_norm ..)])).and
      ((Frac.tendsto_count _ (fun _ => Y.gauss) (fun _ => 1) (f j - g j)).eventually_le_const (q.trans_le' (by
        rw [map_sub, ef, eg, ← sub_mul]; exact above_mul (tiny j 2) w 1 one_lt_two))))))).exists
  have int {D a} (t : D ∈ toric n) (h : a ∈ Y.forms D ∧ ∀ᶠ y in Y.gauss.mean.ae, (a y).lattice ≤ ball 0) : Y.Integral D a :=
    Y.integral_iff.1 ((Y.gauss.vanishes_iff_ae h.1).2 (by simpa [height_toric t] using h.2)).integral
  have narrow := (toric n).smul_mem δ (std_toric 1)
  refine ⟨c i, (f · i), ⟨fun _ => by simpa using p.le, ⟨int narrow (wc i), den⟩, fun j => ⟨int (add_mem t narrow) (wf j i), (h j).2.2.1⟩, fun j => ⟨g j i, int (add_mem (tor j) narrow) (wg j i), (h j).1,
    (Cover.Flags.length_le _ _ zero_le_one).trans (by simpa using (h j).2.2.2)⟩⟩, fun j => ⟨_, ma j i, b j i, by simpa using mb j i, eq j i, by simpa [mul_div_cancel₀] using (h j).2.1, ?_⟩⟩
  have := E.volume_nonneg
  grw [rank, add_sub_cancel_left, ← (h o).2.2.1]

end SteinbergForms.Crossing.Diagonal
