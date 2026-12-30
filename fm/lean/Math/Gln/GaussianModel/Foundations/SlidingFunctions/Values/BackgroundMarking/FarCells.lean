import Gln.GaussianModel.Foundations.SlidingFunctions.Values.BackgroundMarking.Cells
import Gln.GaussianModel.Foundations.SlidingFunctions.Values.Models.Defs

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Cells.Build
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Integers (PrimePlace placesOver window weight_pos)
open Rules (IsOpenProfile mass comass)
open scoped ENNReal

def region (ρ x y r : ℝ) : Set ℝ := Icc (-ρ - r) (ρ + r) \ Ioo (x + r) (y - r)

section
variable {ρ x y r r' ξ ξ' : ℝ}

theorem measurableSet_region : MeasurableSet (region ρ x y r) := measurableSet_Icc.diff measurableSet_Ioo
theorem region_near (h : ξ ∈ region ρ x y r) (l : |ξ' - ξ| ≤ r' - r) : ξ' ∈ region ρ x y r' := by unfold region at *; grind
theorem region_subset (l : r ≤ 0) : region ρ x y r ⊆ Icc (-ρ) ρ := fun _ h => ⟨by linarith [h.1.1], by linarith [h.1.2]⟩

theorem volume_region (l : r ≤ r') : volume (region ρ x y r' \ region ρ x y r) ≤ .ofReal (4 * (r' - r)) := by
  refine (measure_mono (t := Icc (-ρ - r') (-ρ - r) ∪ Icc (ρ + r) (ρ + r') ∪ Icc (x + r) (x + r') ∪ Icc (y - r') (y - r)) (by unfold region; grind)).trans ?_
  grw [measure_union_le, measure_union_le, measure_union_le]; simp; exact le_of_eq (by ring)

end

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Y : Flow} {C : Motives.Curve D Y} {w : ℕ} {ξ u : ℝ}

variable (D) in
def Weighs (G : ℝ) : Prop := ∀ ρ x y ξ, 0 ≤ ρ →
  |(weights D).real {ω | ξ - log ω.1 ∈ region ρ x y 0} - volume.real (region ρ x y 0)| ≤ G * exp (-(ξ - ρ) / 4)

variable (D) in
theorem eventually_weighs : ∀ᶠ G in atTop, Weighs D G := by
  obtain ⟨c, p, h⟩ := weights_interval D
  filter_upwards [eventually_ge_atTop (2 * c)] with G l ρ x y ξ r
  have key {S : Set ℝ} (o : S.OrdConnected) (s : S ⊆ Icc (-ρ) ρ) : |(weights D).real {ω | ξ - log ω.1 ∈ S} - volume.real S| ≤ c * exp (-(ξ - ρ) / 4) := by
    obtain rfl | n := S.eq_empty_or_nonempty
    · simp; positivity
    have a := bddBelow_Icc.mono s; have b := bddAbove_Icc.mono s
    have i := IsConnected.Ioo_csInf_csSup_subset ⟨n, o.isPreconnected⟩ a b; have j := subset_Icc_csInf_csSup a b
    have le := csInf_le_csSup n a b
    have e : volume.real S = (ξ - sInf S) - (ξ - sSup S) := by
      rw [Measure.real, le_antisymm (measure_mono j) (le_of_eq_of_le (by simp) (measure_mono i))]; simp [le]
    rw [e]
    refine (h _ _ {t | ξ - t ∈ S} (by linarith) (fun t m => i ⟨by linarith [m.2], by linarith [m.1]⟩)
      fun t m => ⟨by linarith [(j m).2], by linarith [(j m).1]⟩).trans ?_
    grw [csSup_le n fun _ m => (s m).2]
  have a := key ordConnected_Icc subset_rfl; have b := key (ordConnected_Icc.inter (ordConnected_Ioo (a := x) (b := y))) inter_subset_left
  have e := measureReal_inter_add_sdiff (μ := volume) (s := Icc (-ρ) ρ) (measurableSet_Ioo (a := x) (b := y)) (by simp)
  have f := measureReal_inter_add_sdiff (μ := weights D) (s := {ω | ξ - log ω.1 ∈ Icc (-ρ) ρ}) (measurableSet_prime fun p => ξ - log p ∈ Ioo x y)
    (weights_ne_top (b := ξ + ρ) fun _ m => by linarith [m.1])
  simp only [region, add_zero, sub_zero]
  change (weights D).real {ω | ξ - log ω.1 ∈ Icc (-ρ) ρ ∩ Ioo x y} + (weights D).real {ω | ξ - log ω.1 ∈ Icc (-ρ) ρ \ Ioo x y} = _ at f
  grw [← l]; rw [abs_le] at *; constructor <;> linarith

structure BackgroundData (C : Motives.Curve D Y) (w : ℕ) where
  (ρ x y δ M β ℓ ν E : ℝ)
  (U V : Set Y)
  tiling : Tiling C (region ρ x y (-2 * M⁻¹)) U V ℓ (δ ^ 3 / 8) E
  shape : Shape C (ℓ ^ 2) ν M
  reach (z) : 0 < shape.outer z → z ∈ V
  mark : tiling.I → L.SubspaceFlag
  isMark (i) : C.IsMark β (mark i)
  neutral (i) : (mark i).In (Neutral ·)
  m : SimpleFunc Y L.SubspaceFlag
  m_eq (z) : (∃ i, z ∈ tiling.core i ∧ m z = mark i) ∨ (∀ i, z ∉ tiling.core i) ∧ m z = 0
  δ_pos : 0 < δ
  small : δ ≤ 1 / 10000
  M_pos : 0 < M
  inv_le : M⁻¹ ≤ δ ^ 4
  ℓ_pos : 0 < ℓ
  ℓ_le : ℓ ≤ M⁻¹
  ρ_nonneg : 0 ≤ ρ
  exp_le : exp ρ ≤ M
  one_le : 1 ≤ β
  wide : β * (8 * ρ + 4) ≤ w
  cost : w * (2 * ρ * exp ρ + E) ≤ M
  good (p : Nat.Primes) : M ≤ p → p ∈ C.good
  weighs : Weighs D M

namespace BackgroundData
variable (P : BackgroundData C w)

theorem β_pos : 0 < P.β := one_pos.trans_le P.one_le
theorem le_w : 8 * P.ρ + 4 ≤ w := le_trans (le_mul_of_one_le_left (by linarith [P.ρ_nonneg]) P.one_le) P.wide
theorem β_le : 4 * P.β ≤ w := by linarith [P.wide, mul_nonneg P.β_pos.le P.ρ_nonneg]

theorem scales : 0 < P.M⁻¹ ∧ P.ℓ ^ 2 ≤ P.M⁻¹ ∧ 10000 * P.M⁻¹ ≤ P.δ ^ 3 ∧ 10000 * P.δ ^ 3 ≤ P.δ ^ 2 ∧ 10000 * P.δ ^ 2 ≤ P.δ ∧ 10000 * P.δ ≤ 1 := by
  have h (n) := mul_le_mul_of_nonneg_left P.small (pow_pos P.δ_pos n).le
  refine ⟨inv_pos.2 P.M_pos, (pow_le_of_le_one P.ℓ_pos.le ?_ two_ne_zero).trans P.ℓ_le, ?_, ?_, ?_, ?_⟩ <;> linarith [h 0, h 1, h 2, h 3, P.inv_le, P.ℓ_le]

theorem pos_mem {i z} (h : 0 < P.tiling.ψ i z) : Y.pos z ∈ region P.ρ P.x P.y (-P.M⁻¹) :=
  let ⟨_, a, b⟩ := P.tiling.pos_near h; region_near a (by linarith [P.ℓ_le])

theorem pos_of_ne {z} (h : P.m z ≠ 0) : Y.pos z ∈ region P.ρ P.x P.y (-P.M⁻¹) :=
  let ⟨_, a, _⟩ := (P.m_eq z).resolve_right (h ·.2); P.pos_mem (P.tiling.eq_one a ▸ one_pos)

theorem isMark_m (z) : C.IsMark P.β (P.m z) := by
  obtain ⟨i, -, e⟩ | ⟨-, e⟩ := P.m_eq z <;> rw [e]
  exacts [P.isMark i, ⟨lawSupportedIn_Icc_iff.2 ⟨by simp [Flag.zero_apply, P.β_pos.le], fun t l => by simp [Flag.zero_apply, (P.β_pos.trans l).not_ge]⟩, by simp,
    (isLat_class _).zero⟩]

def bad : Set Y := Y.pos ⁻¹' region P.ρ P.x P.y P.M⁻¹ \ ⋃ i, P.tiling.core i

theorem measurableSet_bad : MeasurableSet P.bad := (Y.measurable_pos measurableSet_region).diff (.iUnion P.tiling.measurable)

theorem volume_bad : volume P.bad ≤ .ofReal (P.δ ^ 3 / 4) := by
  obtain ⟨a, -, b, -⟩ := P.scales
  refine (measure_mono (sdiff_triangle _ (Y.pos ⁻¹' region P.ρ P.x P.y (-2 * P.M⁻¹)) _)).trans ((measure_union_le ..).trans ?_)
  grw [P.tiling.loss, ← preimage_sdiff, Y.volume_preimage_pos (measurableSet_region.diff measurableSet_region), volume_region (by linarith),
    ← ENNReal.ofReal_add (by linarith) (by linarith)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem real_bad : volume.real P.bad ≤ P.δ ^ 3 / 4 := ENNReal.toReal_le_of_le_ofReal (by have := P.δ_pos; positivity) P.volume_bad

theorem integrable_bad : Integrable (P.bad.indicator (1 : Y → ℝ)) :=
  (integrableOn_const (ne_top_of_le_ne_top (by simp) P.volume_bad)).integrable_indicator P.measurableSet_bad

theorem sum_mass : volume.real (region P.ρ P.x P.y 0) - ∑ i, mass (P.tiling.ψ i) ∈ Icc 0 (P.δ ^ 3 / 4) := by
  have h := P.tiling.profiles; have o := h.isOpen_sum .univ; have p := P.scales.1
  have m : MeasurableSet (Y.pos ⁻¹' region P.ρ P.x P.y 0) := Y.measurable_pos measurableSet_region
  have i : Integrable ((Y.pos ⁻¹' region P.ρ P.x P.y 0).indicator (1 : Y → ℝ)) := (integrableOn_const (measure_ne_top_of_subset
    (preimage_mono (region_subset le_rfl)) (by simp [Y.volume_preimage_pos]))).integrable_indicator m
  rw [← h.mass_sum, Measure.real, ← Y.volume_preimage_pos measurableSet_region, ← Measure.real, ← integral_indicator_one m, mass,
    ← integral_sub i o.profile.integrable]
  refine ⟨integral_nonneg fun z => sub_nonneg.2 ?_, le_trans ?_ ((integral_indicator_one P.measurableSet_bad).trans_le P.real_bad)⟩
  · obtain l | l := le_or_gt ((∑ i, P.tiling.ψ i) z) 0
    · exact l.trans (indicator_nonneg (by simp) _)
    obtain ⟨i, -, a, e⟩ := h.sum_apply l
    rw [e, indicator_of_mem (by exact region_near (P.pos_mem a) (by simpa using P.M_pos.le))]; exact P.tiling.le_one ..
  · refine integral_mono (i.sub o.profile.integrable) P.integrable_bad fun z => ?_
    have a : 0 ≤ (∑ i, P.tiling.ψ i) z := o.1 z
    have b : (0 : ℝ) ≤ P.bad.indicator 1 z := indicator_nonneg (by simp) _
    by_cases k : z ∈ Y.pos ⁻¹' region P.ρ P.x P.y 0; swap
    · simp only [indicator_of_notMem k]; linarith
    simp only [indicator_of_mem k, Pi.one_apply]
    by_cases c : z ∈ ⋃ i, P.tiling.core i
    · obtain ⟨i, c⟩ := mem_iUnion.1 c
      linarith [P.tiling.eq_one c, Finset.single_le_sum (fun i _ => (h.1 i).1) (Finset.mem_univ i) z]
    · rw [indicator_of_mem (show z ∈ P.bad from ⟨region_near k (by simpa using P.M_pos.le), c⟩), Pi.one_apply]; linarith

theorem sum_mass_le : ∑ i, mass (P.tiling.ψ i) ≤ 2 * P.ρ := by
  have := measureReal_mono (μ := volume) (region_subset (ρ := P.ρ) (x := P.x) (y := P.y) le_rfl) (by simp)
  rw [Real.volume_real_Icc_of_le (by linarith [P.ρ_nonneg])] at this; linarith [P.sum_mass.1]

abbrev base : Background C w := ⟨_, P.β, P.tiling.ψ, P.mark, 0, P.β_pos, P.tiling.profiles, P.isMark, fun i τ => ⟨(P.neutral i τ).1, (P.neutral i τ).2.le⟩,
  by nlinarith [P.wide, P.β_pos, P.sum_mass_le, P.ρ_nonneg]⟩

abbrev B (t : ℝ) : Background C w := moved P.base (Y.real (-t))

theorem top_eq (t) : (P.B t).top = P.β * ∑ i, mass (P.tiling.ψ i) := by simp [Background.top]

theorem cost_farCell_bound_le_exp_neg (t) : (P.B t).cost ≤ P.M * exp (-t) := by
  have := P.β_pos; have := P.β_le; have hw : (0 : ℝ) < w := by linarith
  have o := P.tiling.profiles.1
  grw [← P.cost, ← P.sum_mass_le, ← P.tiling.energy_le]
  rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have c : comass (P.tiling.ψ i) ≤ mass (P.tiling.ψ i) * exp P.ρ := by
    rw [mul_comm (mass _), mass, ← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun x => mul_nonneg (Y.exp_pos x).le ((o i).1 x)) ((o i).profile.integrable.const_mul _) (.of_forall fun x => ?_)
    obtain k | k := ((o i).1 x).eq_or_lt
    · simp [← k]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.2 (region_subset (by linarith [P.scales.1]) (P.pos_mem k)).2) k.le
  have := Rules.comass_nonneg (o i).profile
  simp only [Rules.comass_shift, C.energy_shift (o i), Y.exp_real, ENNReal.toReal_ofReal_mul _ _ (exp_pos _).le, mul_zero, add_zero]
  grw [← c, show 2 * P.β ≤ w by linarith]; field_simp; rw [mul_add]; gcongr; linarith

open Classical in
def load (ξ : ℝ) : Nat.Primes →₀ ℝ := (Marks.weights (2 * P.ρ + 1) (ξ - P.ρ)).filter fun p => ξ - log p ∈ region P.ρ P.x P.y 0

open Classical in
theorem load_apply (ξ p) : P.load ξ p = if ξ - log p ∈ region P.ρ P.x P.y 0 then log p / p else 0 := by
  simp only [load, Finsupp.filter_apply, Marks.weights_apply]; unfold region; grind

theorem load_nonneg (ξ p) : 0 ≤ P.load ξ p := by rw [load_apply]; split_ifs; exacts [(weight_pos p).le, le_rfl]
theorem mem_of_load {p} (h : P.load ξ p ≠ 0) : ξ - log p ∈ region P.ρ P.x P.y 0 := by_contra fun n => h ((P.load_apply ..).trans (ite_eq_right n))

theorem loads_load (ξ) : loads D (P.load ξ) = (weights D).restrict {ω | ξ - log ω.1 ∈ region P.ρ P.x P.y 0} := by
  ext S m
  rw [Measure.restrict_apply m, weights_apply, loads, Measure.finsetSum_apply, ← tsum_eq_sum (L := .unconditional _) (by simp +contextual)]
  refine tsum_congr fun p => ?_
  rw [Measure.smul_apply, Measure.map_apply measurable_prodMk_left m, load_apply]
  split_ifs with h <;> simp [h]; rfl

theorem degree_near (f : P.M ^ 10 ≤ exp ξ) : |(P.load ξ).degree - ∑ i, mass (P.tiling.ψ i)| ≤ P.δ ^ 2 := by
  have a := P.weighs P.ρ P.x P.y ξ P.ρ_nonneg; have p := P.M_pos
  have b : P.M * exp (-(ξ - P.ρ) / 4) ≤ P.M⁻¹ := le_of_pow_le_pow_left₀ four_ne_zero (by positivity) <| by
    rw [mul_pow, ← exp_nat_mul, show (4 : ℕ) * (-(ξ - P.ρ) / 4) = P.ρ - ξ by push_cast; ring, exp_sub]
    grw [← f, P.exp_le]; field_simp; exact (one_le_exp P.ρ_nonneg).trans P.exp_le
  rw [← loads_real_univ (D := D) (P.load_nonneg ξ), loads_load, measureReal_restrict_apply_univ]
  rw [abs_le] at *; constructor <;> linarith [P.scales, P.sum_mass.1, P.sum_mass.2]

def Good (z : Y) : Prop := (weights D).real {ω | z * (C.frob ω)⁻¹ ∈ P.bad} ≤ P.δ ^ 2

theorem sees {s : Finset Y} (t) (f : P.M ^ 10 ≤ exp ξ) (hu : u ∈ Ioc 0 (P.M⁻¹ ^ 2)) (ne : s.Nonempty)
    (ap : ∀ z ∈ s, ∀ z' ∈ s, ∀ x, 0 < Y.shift (Y.real (-t)) P.shape.outer (x * z⁻¹) → 0 < Y.shift (Y.real (-t)) P.shape.outer (x * z'⁻¹) → z = z')
    (h : ∀ z ∈ s, P.Good z ∧ Y.pos z ∈ Icc ξ (ξ + P.M⁻¹)) (mk : ∀ z, IsMarks D fun ω => P.m (z * (C.frob ω)⁻¹)) :
    (P.B t).Sees (ξ - t) P.δ (fun g : s => Y.shift g.1 (u • Y.shift (Y.real (-t)) P.shape.inner)) (P.load ξ) fun g ω => P.m (g.1 * (C.frob ω)⁻¹) := by
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := P.scales
  obtain ⟨u0, u1⟩ := hu
  have u2 : u ≤ P.δ ^ 2 := by linarith [pow_le_of_le_one s1.le (by linarith) two_ne_zero]
  have := P.β_pos; have := P.M_pos; have := P.shape.mass_pos; have βw : P.β ≤ w := by linarith [P.β_le]
  have o := P.shape.open_inner.shift (Y.real (-t))
  have out {z} (p : 0 < u * P.shape.inner z) : 0 < P.shape.outer z := (pos_of_mul_pos_right p u0.le).trans_le (P.shape.inner_le z)
  have thin z : u * P.shape.inner z ≤ P.δ ^ 2 := by grw [P.shape.inner_le, P.shape.outer_le, mul_one, u2]
  have en (g : Y) : C.energy (Y.shift g (u • Y.shift (Y.real (-t)) P.shape.inner)) ≤ .ofReal (Y.exp g * (u ^ 2 * (exp (-t) * (P.M * mass P.shape.inner)))) := by
    grw [C.energy_shift (o.smul u0.le), C.energy_const_smul o u0, C.energy_shift P.shape.open_inner, P.shape.energy_inner, Y.exp_real,
      ← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (sq_nonneg u), ← ENNReal.ofReal_mul (Y.exp_pos _).le]
  have deg := P.degree_near f
  refine ⟨P.δ_pos, ⟨⟨fun g => (o.smul u0.le).shift _, fun g => ne_top_of_le_ne_top (by simp) (en g),
    fun {g g' z} a b => Subtype.ext (ap _ g.2 _ g'.2 z (out a) (out b))⟩, by linarith, by simp; positivity, fun {g z} p => ?_, fun _ _ => thin _, ?_⟩,
    fun g => ⟨P.load_nonneg ξ, exp_pos _, mk _⟩, fun _ _ => P.isMark_m _, ?_, fun g z => ?_, fun g => ?_⟩
  · have a := P.shape.pos_mem (out p); obtain ⟨-, b, c⟩ := h _ g.2
    simp at a; constructor <;> linarith
  · rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun g _ => (ENNReal.toReal_le_of_le_ofReal (by have := Y.exp_pos g; positivity) (en g)).trans ?_
    simp only [Rules.mass_shift, Rules.mass_smul, Flow.exp]
    grw [show Y.pos g ≤ ξ + 1 by linarith [(h _ g.2).2.2], sub_eq_add_neg, exp_add, exp_add, exp_one_lt_three.le, ← show 3 * P.M⁻¹ ≤ P.δ ^ 2 by linarith]
    field_simp at u1 ⊢; exact u1
  · rw [top_eq]; change |P.β * _ - _| ≤ _; grw [← mul_sub, abs_mul, abs_of_pos P.β_pos, deg, βw, mul_comm]
  · rw [Finset.sum_congr rfl fun p m => ((P.load_apply ξ p).trans (ite_eq_left (P.mem_of_load (Finsupp.mem_support_iff.1 m)))).symm]
    exact mul_le_mul (thin _) (show (P.load ξ).degree ≤ _ by linarith [le_of_abs_le deg, P.sum_mass_le, P.le_w, P.ρ_nonneg])
      (Finset.sum_nonneg fun _ _ => P.load_nonneg ..) (sq_nonneg _)
  obtain ⟨good, g1, g2⟩ := h _ g.2
  have m : MeasurableSet {ω | g.1 * (C.frob ω)⁻¹ ∈ P.bad} := P.measurableSet_bad.preimage (C.measurable_frob.inv.const_mul _)
  refine ⟨indicator _ 1, (integrable_const 1).indicator m, ?_, ?_⟩ <;> rw [loads_load]
  · change P.β * _ ≤ _
    grw [integral_indicator_one m, measureReal_restrict_apply m, measureReal_mono inter_subset_left (weights_ne_top (b := Y.pos g + P.ρ + P.M⁻¹) fun ω k => ?_),
      show _ ≤ _ from good, βw, mul_comm]
    have := k.1.1.1; rw [Y.pos_mul, Y.pos_inv, C.pos_frob] at this; linarith
  filter_upwards [ae_restrict_mem (measurableSet_prime fun p => ξ - log p ∈ region P.ρ P.x P.y 0)] with ω k e
  refine ⟨P.good _ ?_, ?_⟩
  · rw [← exp_log (Integers.prime_pos ω.1)]
    grw [← show ξ - P.ρ ≤ log ω.1 by linarith [k.1.2], exp_sub, ← f, P.exp_le]; field_simp; exact one_le_pow₀ ((one_le_exp P.ρ_nonneg).trans P.exp_le)
  obtain ⟨i, c, eq⟩ | ⟨c, -⟩ := P.m_eq (g * (C.frob ω)⁻¹); swap
  · suffices ω ∈ {ω | g.1 * (C.frob ω)⁻¹ ∈ P.bad} by rw [indicator_of_mem this] at e; exact e.false.elim
    refine ⟨region_near k ?_, by simpa⟩
    rw [Y.pos_mul, Y.pos_inv, C.pos_frob, abs_le]; constructor <;> linarith
  rw [indicator_of_notMem fun n => n.2 (mem_iUnion.2 ⟨i, c⟩)]
  refine ⟨i, (rampDist₁_le_dist ..).trans (by simp [eq]), fun z p => le_of_eq ?_⟩
  have := P.tiling.plateau c (P.reach _ (out p))
  rw [← Y.real_neg, mul_assoc, Y.real_comm, ← mul_assoc, ← mul_assoc, inv_mul_cancel_right, Y.real_neg] at this
  rw [load_apply, ite_eq_left k]; simp [Flow.shift, this]

end GaussianFoundations.SlidingFunctions.Cells.Build.BackgroundData
