import Gln.GaussianModel.Foundations.SlidingFunctions.Values.BackgroundMarking.Colours
import Gln.GaussianModel.Foundations.Motives.Trace.Energy
import Gln.GaussianModel.Foundations.Motives.PolynomialValues.Jets

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Cells.Build
open GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Rules (IsOpenProfile mass comass)
open scoped ENNReal Pointwise
variable {Y : Flow} {Γ : Type} {σ : Y → Γ} {χ : Y → ℝ} {a ι ℓ ν ρ G E : ℝ} {γ : Γ}

def cell (σ : Y → Γ) (χ : Y → ℝ) (a ι : ℝ) (γ : Γ) : Y → ℝ := Trace.part σ γ ((Y.pos ⁻¹' Ioo a (a + ι)).indicator χ)

open Classical in
theorem cell_apply {z} : cell σ χ a ι γ z = if σ z = γ ∧ Y.pos z ∈ Ioo a (a + ι) then χ z else 0 := by
  simp only [cell, Trace.part_apply, indicator_apply, ite_and, mem_preimage]

theorem cell_pos {z} : 0 < cell σ χ a ι γ z ↔ (σ z = γ ∧ Y.pos z ∈ Ioo a (a + ι)) ∧ 0 < χ z := by rw [cell_apply]; grind

theorem IsColour.isOpenProfile_indicator_preimage_pos_Ioo (h : IsColour χ) (a b) : IsOpenProfile ((Y.pos ⁻¹' Ioo a b).indicator χ) := by
  have o := Local.isOpenProfile_constIndicatorProfile_Icc zero_le_one ((isOpen_Ioo (a := a) (b := b)).preimage Y.continuous_pos) (preimage_mono Ioo_subset_Icc_self)
  have e : (Y.pos ⁻¹' Ioo a b).indicator χ = constIndicatorProfile 1 (Y.pos ⁻¹' Ioo a b) ⊓ χ := funext fun z => by
    by_cases m : z ∈ Y.pos ⁻¹' Ioo a b <;> simp [constIndicatorProfile, m, (h.2 z).1, (h.2 z).2]
  exact ⟨indicator_nonneg fun z _ => (h.2 z).1, e ▸ o.lsc.inf h.1.lowerSemicontinuous, ⟨1, forall_mem_range.2 fun z => e ▸ inf_le_of_right_le (h.2 z).2⟩,
    .intro (Y.isCompact_setOf_pos_mem_Icc a b) fun z n => indicator_of_notMem (fun m => n ⟨m.1.le, m.2.le⟩) _⟩

theorem IsColour.isOpen (h : IsColour χ) (c : IsLocallyConstant σ) (a ι γ) : IsOpenProfile (cell σ χ a ι γ) :=
  Trace.isOpenProfile_part c (h.isOpenProfile_indicator_preimage_pos_Ioo ..) γ

variable [Fintype Γ]

theorem IsColour.sum_mass (h : IsColour χ) (c : IsLocallyConstant σ) (a) (p : 0 ≤ ι) : ∑ γ, mass (cell σ χ a ι γ) = ι * ∫ z in unitBand Y 0, χ z := by
  classical
  simp only [mass]
  rw [← integral_finsetSum _ fun γ _ => (h.isOpen c a ι γ).profile.integrable]
  simp only [cell, Trace.part_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [integral_indicator (Y.measurable_pos measurableSet_Ioo), integral_preimage_pos_eq_mul_integral_band h.1.measurable h.2 h.3 measurableSet_Ioo]; simp [p]

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} (C : Motives.Curve D Y)

structure HasSmallCellEnergy (σ : Y → Γ) (ℓ E : ℝ) (χ : Y → ℝ) : Prop extends IsColour χ where
  le (a : ℝ) {ι : ℝ} : ι ∈ Icc (ℓ ^ 2) ℓ → ∑ γ, C.energy (cell σ χ a ι γ) ≤ .ofReal (E * ι * exp a)

structure Shape (ι ν M : ℝ) where
  (outer inner : Y → ℝ)
  open_outer : IsOpenProfile outer
  open_inner : IsOpenProfile inner
  outer_le (z) : outer z ≤ 1
  inner_le (z) : inner z ≤ outer z
  outer_eq {z} : 0 < inner z → outer z = 1
  pos_mem {z} : 0 < outer z → Y.pos z ∈ Ioo 0 ι
  mass_pos : 0 < mass inner
  mass_le : mass outer ≤ (1 + ν) * mass inner
  energy_outer : C.energy outer ≤ .ofReal (M * mass inner)
  energy_inner : C.energy inner ≤ .ofReal (M * mass inner)
  doubling : volume ({z | 0 < outer z}⁻¹ * {z | 0 < outer z}) ≤ .ofReal (M * mass inner)

structure Tiling (J : Set ℝ) (U V : Set Y) (ℓ ν M : ℝ) where
  I : Type
  [fintype : Fintype I]
  ψ : I → Y → ℝ
  core : I → Set Y
  profiles : C.Profiles ψ
  le_one (i z) : ψ i z ≤ 1
  pos_near {i z} : 0 < ψ i z → ∃ ξ ∈ J, |Y.pos z - ξ| ≤ ℓ
  near {i z z'} : 0 < ψ i z → 0 < ψ i z' → z * z'⁻¹ ∈ U
  energy_le : ∑ i, (C.energy (ψ i)).toReal ≤ M
  measurable (i) : MeasurableSet (core i)
  eq_one {i z} : z ∈ core i → ψ i z = 1
  plateau {i z s} : z ∈ core i → s ∈ V → ψ i (s * z) = 1
  loss : volume (Y.pos ⁻¹' J \ ⋃ i, core i) ≤ .ofReal ν

attribute [instance] Tiling.fintype

variable {C}

theorem HasSmallCellEnergy.sum_le (h : HasSmallCellEnergy C σ ℓ E χ) (p : 0 ≤ E) (a) (m : ι ∈ Icc (ℓ ^ 2) ℓ) :
    (∀ γ, C.energy (cell σ χ a ι γ) ≠ ∞) ∧ ∑ γ, (C.energy (cell σ χ a ι γ)).toReal ≤ E * ι * exp a := by
  have f := ENNReal.sum_ne_top.1 (ne_top_of_le_ne_top (by simp) (h.le a m))
  have := (sq_nonneg ℓ).trans m.1
  exact ⟨fun γ => f γ (by simp), ENNReal.toReal_sum f ▸ ENNReal.toReal_le_of_le_ofReal (by positivity) (h.le a m)⟩

variable [Group Γ] {σ : Y →* Γ} {W : Set Y} (P : CellColouring (HasSmallCellEnergy C σ ℓ E) W ν G)

def CellColouring.reach : Set Y := {z | σ z = 1 ∧ Y.pos z ∈ Ioo 0 (ℓ ^ 2) ∧ ∃ s s', 0 < P.outer s ∧ 0 < P.outer s' ∧ z = s * s'⁻¹}

variable (c : IsLocallyConstant σ) (l : ℓ ∈ Ioc 0 1) (e : 0 ≤ E) (n : 0 < ν) (g : 0 < G)
include c l e n g

theorem CellColouring.exists_shape : ∃ A : Shape C (ℓ ^ 2) (2 * ν) ((4 * E + 6) * G), (∀ z, 0 < A.outer z → z ∈ P.reach) ∧
    ∃ u, ∀ z, σ z = 1 → Y.pos z ∈ Ioo 0 (ℓ ^ 2) → A.outer z = P.outer (z * u) := by
  have m : ℓ ^ 2 ∈ Icc (ℓ ^ 2) ℓ := ⟨le_rfl, by nlinarith [l.1, l.2]⟩
  have p := pow_pos l.1 2
  have co := P.smooth_outer.1; have ci := P.smooth_inner.1
  have c1 : IsColour (1 : Y → ℝ) := ⟨continuous_const, by simp, by simp⟩
  obtain ⟨fo, eo⟩ := P.smooth_outer.sum_le e 0 m
  obtain ⟨fi, ei⟩ := P.smooth_inner.sum_le e 0 m
  unfold reach; generalize ℓ ^ 2 = ι at *
  set o := cell σ P.outer 0 ι; set i := cell σ P.inner 0 ι; let b := cell σ 1 (-ι) (2 * ι)
  obtain ⟨γ, -, h⟩ := Finset.exists_lt_of_sum_lt (s := .univ) (g := fun γ => (1 + 2 * ν) * mass (i γ))
    (f := fun γ => mass (o γ) + ν / ((2 * E + 3) * G) * ((C.energy (o γ)).toReal + (C.energy (i γ)).toReal + mass (b γ))) <| by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    grw [eo, ei, co.sum_mass c 0 p.le, ci.sum_mass c 0 p.le, c1.sum_mass c _ (by positivity), P.outer_le]
    have : ν / ((2 * E + 3) * G) * (E * ι + E * ι + 2 * ι) < ν * ι * ∫ z in unitBand Y 0, P.inner z := by grw [← P.le_inner]; field_simp; linarith
    simp [Measure.real]; linarith
  have eq {z} (k : 0 < i γ z) : o γ z = 1 := by rw [cell_pos] at k; exact cell_apply.trans (by rw [ite_eq_left k.1, P.outer_eq k.2])
  have le_one {χ} (h : IsColour χ) z : cell σ χ 0 ι γ z ≤ 1 := by rw [cell_apply]; split_ifs; exacts [(h.2 z).2, zero_le_one]
  have oo := co.isOpen c 0 ι γ; have oi := ci.isOpen c 0 ι γ; have ob := c1.isOpen c (-ι) (2 * ι) γ
  have le z : i γ z ≤ o γ z := (le_or_gt (i γ z) 0).elim (·.trans (oo.1 z)) fun k => eq k ▸ le_one ci z
  have m1 : mass (i γ) ≤ mass (o γ) := Rules.mass_mono oi.profile oo.profile le
  have m2 : 0 ≤ mass (b γ) := Rules.mass_nonneg ob.profile
  have m3 : 0 ≤ ν / ((2 * E + 3) * G) * ((C.energy (o γ)).toReal + (C.energy (i γ)).toReal + mass (b γ)) := by positivity
  have pos : 0 < mass (i γ) := by nlinarith
  have all : (C.energy (o γ)).toReal + (C.energy (i γ)).toReal + mass (b γ) ≤ (4 * E + 6) * G * mass (i γ) :=
    le_of_mul_le_mul_left (a := ν / ((2 * E + 3) * G)) (le_trans (b := 2 * ν * mass (i γ)) (by linarith) (by field_simp; linarith)) (by positivity)
  have n1 := (C.energy (o γ)).toReal_nonneg; have n2 := (C.energy (i γ)).toReal_nonneg
  obtain ⟨x, k⟩ : ∃ x, 0 < o γ x := by by_contra! k; exact (pos.trans_le m1).not_ge (integral_nonpos k)
  obtain ⟨u, u0, u1, u2⟩ : ∃ u, Y.pos u = 0 ∧ σ u = γ ∧ 0 < P.outer u := by
    rw [cell_pos] at k
    refine ⟨Y.phase x, by simp, ?_, co.phase x ▸ k.2⟩
    simpa [Y.phase_apply, k.1.1] using (c.comp_continuous Y.continuous_real).apply_eq_of_preconnectedSpace (-Y.pos x) 0
  have supp {z} (k : 0 < Y.shift u⁻¹ (o γ) z) : (σ z = 1 ∧ Y.pos z ∈ Ioo 0 ι) ∧ 0 < P.outer (z * u) := by simpa [u0, u1] using cell_pos.1 k
  refine ⟨⟨Y.shift u⁻¹ (o γ), Y.shift u⁻¹ (i γ), oo.shift _, oi.shift _, fun _ => le_one co _, fun _ => le _, eq, fun k => (supp k).1.2, by simpa,
    by simp only [Rules.mass_shift]; linarith, ?_, ?_, ?_⟩, fun z k => ⟨(supp k).1.1, (supp k).1.2, _, u, (supp k).2, u2, by simp⟩,
    u, fun z a b => cell_apply.trans (by simp [a, b.1, b.2, u0, u1])⟩
  · rw [C.energy_shift oo, ← ENNReal.ofReal_toReal (fo γ)]; simp only [Flow.exp, Y.pos_inv, u0, neg_zero, exp_zero, ENNReal.ofReal_one, one_mul, Rules.mass_shift]
    gcongr; linarith
  · rw [C.energy_shift oi, ← ENNReal.ofReal_toReal (fi γ)]; simp only [Flow.exp, Y.pos_inv, u0, neg_zero, exp_zero, ENNReal.ofReal_one, one_mul, Rules.mass_shift]
    gcongr; linarith
  · refine ((ob.shift u⁻¹).profile.integrable.measure_le_integral (.of_forall (ob.shift u⁻¹).1) ?_).trans (ENNReal.ofReal_le_ofReal ?_)
    · rintro _ ⟨x, a, y, b, rfl⟩
      obtain ⟨a, a1, a2⟩ := (supp a).1; obtain ⟨b, b1, b2⟩ := (supp b).1
      simp only [map_inv, inv_eq_one, Y.pos_inv] at a a1 a2
      rw [Flow.shift, cell_apply, ite_eq_left]; exacts [le_rfl, ⟨by simp [a, b, u1], by simp [u0]; constructor <;> linarith⟩]
    · change mass _ ≤ _; simp only [Rules.mass_shift]; linarith

theorem CellColouring.exists_tiling {J : Set ℝ} (r : 0 ≤ ρ) (sub : J ⊆ Icc (-ρ) ρ) :
    Nonempty (Tiling C J {z ∈ W | σ z = 1 ∧ |Y.pos z| ≤ ℓ} P.reach ℓ ((2 * ρ + 2) * (ℓ + ν)) ((2 * ρ + 2) * (G * E * exp ρ))) := by
  classical
  have p := l.1
  have m : ℓ ∈ Icc (ℓ ^ 2) ℓ := ⟨by nlinarith [l.2], le_rfl⟩
  have fl (ξ : ℝ) : ⌊ξ / ℓ⌋ * ℓ ≤ ξ ∧ ξ < ⌊ξ / ℓ⌋ * ℓ + ℓ := by
    constructor <;> linarith [Int.sub_floor_div_mul_nonneg ξ p, Int.sub_floor_div_mul_lt ξ p]
  obtain ⟨s, card, mem⟩ : ∃ s : Finset ℤ, s.card * ℓ ≤ 2 * ρ + 2 ∧ ∀ k, k ∈ s ↔ ∃ ξ ∈ J, ⌊ξ / ℓ⌋ = k := by
    refine ⟨{k ∈ Finset.Icc ⌊-ρ / ℓ⌋ ⌊ρ / ℓ⌋ | ∃ ξ ∈ J, ⌊ξ / ℓ⌋ = k}, ?_, fun k => Finset.mem_filter.trans (and_iff_right_of_imp ?_)⟩
    · have : ((Finset.Icc ⌊-ρ / ℓ⌋ ⌊ρ / ℓ⌋).card : ℝ) = ⌊ρ / ℓ⌋ + 1 - ⌊-ρ / ℓ⌋ := mod_cast Int.card_Icc_of_le _ _ (Int.le_add_one (by gcongr; linarith))
      grw [Finset.card_filter_le, this]; linarith [fl ρ, fl (-ρ), l.2]
    · rintro ⟨ξ, m, rfl⟩; obtain ⟨_, _⟩ := sub m; exact Finset.mem_Icc.2 ⟨by gcongr, by gcongr⟩
  let ψ (i : s × Fin P.n × Γ) := cell σ (P.χ i.2.1) (i.1 * ℓ) ℓ i.2.2
  have o i : IsOpenProfile (ψ i) := (P.smooth _).isOpen c ..
  refine ⟨⟨_, ψ, fun i => {z ∈ P.core | ψ i z = 1 ∧ Y.pos z ≤ i.1 * ℓ + ℓ - ℓ ^ 2}, ⟨o, fun i => ((P.smooth _).sum_le e _ m).1 _, fun {i j z} a b => ?_⟩,
    fun i z => ?_, fun {i z} a => ?_, fun {i z z'} a b => ?_, ?_, fun i => P.measurable.inter (((o i).lsc.measurable (.singleton 1)).inter
      (Y.measurable_pos measurableSet_Iic)), fun k => k.2.1, ?_, ?_⟩⟩
  · obtain ⟨⟨a, a1, a2⟩, a3⟩ := cell_pos.1 a; obtain ⟨⟨b, b1, b2⟩, b3⟩ := cell_pos.1 b
    have x : (i.1 : ℤ) < j.1 + 1 := by rify; nlinarith
    have y : (j.1 : ℤ) < i.1 + 1 := by rify; nlinarith
    exact Prod.ext (Subtype.ext (by omega)) (Prod.ext (P.disjoint a3 b3) (a.symm.trans b))
  · simp only [ψ, cell_apply]; split_ifs; exacts [((P.smooth _).mem z).2, zero_le_one]
  · obtain ⟨ξ, m, k⟩ := (mem _).1 i.1.2
    obtain ⟨a, b⟩ := (cell_pos.1 a).1.2
    rw [← k] at a b; exact ⟨ξ, m, abs_le.2 (by constructor <;> linarith [fl ξ])⟩
  · obtain ⟨⟨a, a1, a2⟩, a3⟩ := cell_pos.1 a; obtain ⟨⟨b, b1, b2⟩, b3⟩ := cell_pos.1 b
    exact ⟨P.near a3 b3, by simp [a, b], by rw [Y.pos_mul, Y.pos_inv, abs_le]; constructor <;> linarith⟩
  · simp only [Fintype.sum_prod_type]
    calc _ ≤ ∑ _ : s, ∑ _ : Fin P.n, E * ℓ * exp ρ := by
          gcongr with k _ i
          obtain ⟨ξ, a, b⟩ := (mem _).1 k.2
          exact ((P.smooth i).sum_le e (k * ℓ) m).2.trans (by grw [← b, (fl ξ).1, (sub a).2])
      _ ≤ _ := by simp; grw [← card, P.n_le]; exact le_of_eq (by ring)
  · rintro i z _ ⟨k, one, le⟩ ⟨s1, s2, x, y, a, b, rfl⟩
    obtain ⟨j, e1, e2⟩ := P.plateau k
    obtain ⟨⟨z1, z2, -⟩, z3⟩ := cell_pos.1 (one ▸ one_pos : 0 < ψ i z)
    obtain rfl := P.disjoint z3 (e1 ▸ one_pos)
    exact cell_apply.trans ((ite_eq_left ⟨by rw [map_mul, s1, z1, one_mul], by rw [Y.pos_mul]; constructor <;> linarith [s2.1, s2.2]⟩).trans (e2 _ _ a b))
  · have one (a : ℝ) : volume (Y.pos ⁻¹' ({a} ∪ Ioo (a + ℓ - ℓ ^ 2) (a + ℓ)) ∪ P.coreᶜ ∩ Y.pos ⁻¹' Ioo a (a + ℓ)) ≤ .ofReal (ℓ ^ 2 + ℓ * ν) := by
      have := integral_preimage_pos_eq_mul_integral_band (f := P.coreᶜ.indicator 1) (measurable_one.indicator P.measurable.compl) (fun z => by rw [indicator_apply]; split_ifs <;> simp)
        (by simp [indicator_apply, P.mul_real]) (measurableSet_Ioo (a := a) (b := a + ℓ))
      rw [integral_indicator_one P.measurable.compl, integral_indicator_one P.measurable.compl, measureReal_restrict_apply P.measurable.compl] at this
      grw [measure_union_le, ENNReal.ofReal_add (by positivity) (by positivity), Y.volume_preimage_pos (by measurability), measure_union_le]
      refine add_le_add (by simp) ?_
      rw [← ofReal_measureReal (measure_ne_top_of_subset inter_subset_right (by simp [Y.volume_preimage_pos])), this]
      gcongr; exacts [by simp [p.le], P.loss]
    refine le_trans (measure_mono ?_) ((measure_biUnion_finset_le s _).trans ((Finset.sum_le_sum fun (k : ℤ) _ => one (k * ℓ)).trans ?_))
    · rintro z ⟨j, n⟩
      refine mem_iUnion₂.2 ⟨_, (mem _).2 ⟨_, j, rfl⟩, by_contra fun h => ?_⟩
      have f := fl (Y.pos z)
      obtain ⟨k, a, b⟩ : z ∈ P.core ∧ ⌊Y.pos z / ℓ⌋ * ℓ < Y.pos z ∧ Y.pos z ≤ ⌊Y.pos z / ℓ⌋ * ℓ + ℓ - ℓ ^ 2 := by clear * - h f; grind
      obtain ⟨i, e, -⟩ := P.plateau k
      exact n (mem_iUnion.2 ⟨(⟨_, (mem _).2 ⟨_, j, rfl⟩⟩, i, σ z), k, cell_apply.trans ((ite_eq_left ⟨rfl, a, f.2⟩).trans e), b⟩)
    · rw [Finset.sum_const, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]; grw [← card]; exact le_of_eq (by ring_nf)

end GaussianFoundations.SlidingFunctions.Cells.Build
