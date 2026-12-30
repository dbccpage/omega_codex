import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.GradedGenerators
import Gln.GaussianModel.SteinbergForms.Leaf.Graded.OrthogonalSlopes

noncomputable section
namespace SteinbergForms.Leaf.Graded
open MeasureTheory Set
open scoped NNReal
variable {m : ℕ} {d t : ℝ} {e : Fin (m + 1) → ℝ} {a b : Fin m → ℝ}

def expo (d : ℝ) (a : Fin m → ℝ) : Fin (m + 1) → ℝ := Fin.cons (d - ∑ i, a i) a
def simplex (d : ℝ) (e : Fin (m + 1) → ℝ) : Set (Fin m → ℝ) := {a | ∀ i, e i ≤ expo d a i}

@[fun_prop] theorem continuous_expMap₂ (i) : Continuous fun a : Fin m → ℝ => expo d a i := by cases i using Fin.cases <;> simp [expo] <;> fun_prop
@[simp] theorem sum_monomialExponents : ∑ i, expo d a i = d := by simp [expo]
theorem exponent_tail_of_sum_eq (h : ∑ i, e i = d) : expo d (Fin.tail e) = e := by simp [expo, ← h, Fin.sum_univ_succ, Fin.tail]
theorem exponent_lineMap (i) : expo d (t • (b - a) + a) i = t * (expo d b i - expo d a i) + expo d a i := by
  cases i using Fin.cases <;> simp [expo, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

theorem simplex_subset : simplex d e ⊆ Icc (Fin.tail e) fun i => e i.succ + (d - ∑ i, e i) := fun a h => ⟨fun i => h i.succ, fun i => by
  have := Finset.single_le_sum (fun i _ => sub_nonneg.2 (h i)) (Finset.mem_univ i.succ)
  rw [Finset.sum_sub_distrib, sum_monomialExponents] at this; exact sub_le_iff_le_add'.1 this⟩

theorem isCompact_simplex : IsCompact (simplex d e) :=
  isCompact_Icc.of_isClosed_subset (isClosed_le (continuous_const (y := e)) (continuous_pi continuous_expMap₂)) simplex_subset

theorem volume_simplex [NeZero m] : volume.real (simplex d e) = max (d - ∑ i, e i) 0 ^ m * volume.real (simplex (m := m) 1 0) := by
  obtain l | l := le_or_gt (d - ∑ i, e i) 0
  · rw [max_eq_right l, zero_pow (NeZero.ne m), zero_mul, Measure.real, measure_mono_null simplex_subset, ENNReal.toReal_zero]
    simp [Real.volume_Icc_pi, Fin.tail, NeZero.ne m, sub_nonpos.1 l]
  have : simplex d e = (-Fin.tail e + ·) ⁻¹' (((d - ∑ i, e i)⁻¹ • ·) ⁻¹' simplex 1 0) := by
    ext a
    simp only [simplex, mem_preimage, mem_ofPred, Fin.forall_fin_succ, expo, Fin.cons_zero, Fin.cons_succ, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      Pi.zero_apply, sub_nonneg, inv_mul_le_iff₀ l, le_inv_mul_iff₀ l]
    simp [Fin.tail, Finset.sum_add_distrib, Fin.sum_univ_succ]; grind
  rw [this, Measure.real, measure_preimage_add, Measure.addHaar_preimage_smul _ (inv_ne_zero l.ne'), max_eq_left l.le]
  generalize d - ∑ i, e i = t at l
  simp [abs_of_pos l, l.le, Measure.real]

theorem volume_pos : 0 < volume.real (simplex (m := m) 1 0) := by
  refine lt_of_lt_of_le ?_ (measureReal_mono (s₁ := Icc 0 fun _ => (m + 1 : ℝ)⁻¹) (fun a h => Fin.cases ?_ h.1) isCompact_simplex.measure_ne_top)
  · rw [Measure.real, Real.volume_Icc_pi_toReal fun _ => by dsimp; positivity]; simp; positivity
  · refine sub_nonneg.2 ((Finset.sum_le_sum fun i _ => h.2 i).trans ?_)
    simpa using mul_inv_le_one_of_le₀ (by simp) (by positivity : (0 : ℝ) ≤ m + 1)

def tile (d : Fin 2 → ℝ) (e : Fin 2 → Fin (m + 1) → ℝ≥0) : Set (Fin 2 → Fin m → ℝ) := univ.pi fun k => simplex (d k) (e k ·)

theorem mem_tile {d e} {a : Fin 2 → Fin m → ℝ} : a ∈ tile d e ↔ ∀ k i, e k i ≤ expo (d k) (a k) i := mem_univ_pi

theorem tiles (d) : Tiles (tile (m := m) d) where
  compact _ := isCompact_univ_pi fun _ => isCompact_simplex
  convex e a h b j s t p q o := mem_tile.2 fun k i => by
    rw [show (s • a + t • b) k = t • (b k - a k) + a k by rw [eq_sub_of_add_eq o]; dsimp; module, exponent_lineMap]
    nlinarith [mem_tile.1 h k i, mem_tile.1 j k i]
  sup e f := by ext; simp only [mem_inter_iff, mem_tile, Pi.sup_apply, NNReal.coe_max, max_le_iff, forall_and]
  shrink f a h t := fun ⟨p, q⟩ => by
    have l (k i) : f k i ≤ t * (f k i - expo (d k) (a k) i) + expo (d k) (a k) i := by nlinarith [mem_tile.1 h k i]
    refine ⟨fun k i => .mk _ ((f k i).2.trans (l k i)), l, .symm ?_⟩
    rw [← (AffineEquiv.homothetyUnitsMulHom a (.mk0 t p.ne')).surjective.image_preimage (tile d fun _ _ => .mk _ _)]
    refine congr($(AffineEquiv.coe_homothetyUnitsMulHom_apply a (.mk0 t p.ne')) '' $(Set.ext fun b => ?_)).symm
    simp [mem_tile, AffineMap.homothety_apply, exponent_lineMap, p]

def pairing (d : Fin 2 → ℝ) (a : Fin 2 → Fin m → ℝ) : (Fin 2 → Fin (m + 1) → ℝ) →L[ℝ] ℝ :=
  ∑ k, ∑ i, expo (d k) (a k) i • ((.proj i : (Fin (m + 1) → ℝ) →L[ℝ] ℝ) ∘L (.proj k : (Fin 2 → Fin (m + 1) → ℝ) →L[ℝ] Fin (m + 1) → ℝ))

theorem pairing_apply (d) (a : Fin 2 → Fin m → ℝ) (u) : pairing d a u = ∑ k, ∑ i, expo (d k) (a k) i * u k i := by simp [pairing]

end SteinbergForms.Leaf.Graded

namespace SteinbergForms.Filling.Frames
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub MeasureTheory Leaf.Graded
open scoped NNReal
variable [SteinbergRankThree.Datum] {n m : ℕ} {K : Lin} [Tensor K] [ValuedField K]

structure Apartment {Y : Frames n K} (v : (Fin 2 → Fin n → ℝ) → Y.Vertex) (l : Fin 2 → Fin n → Wall n) : Prop where
  side (k i) : (l k i).side = k
  metric_eq (r k y) : (v r).metric k y = ⨆ i, r k i - Y.ord y (l k i)
  height_eq (r k i) : (v r).height (.single (l k i) 1) = r k i
  lattice_le {r r' D} {c : ℝ} : (∀ᶠ y in (v r').mean.full, (v r).weight y D ≤ (v r').height D + c) → (v r).lattice D ≤ twist (-c) ((v r').lattice D)

namespace Apartment

theorem sloped [NeZero m] {Y : Frames (m + 1) K} {v : _ → Y.Vertex} {l} (A : Apartment v l) (D) : ∃ μ : Measure _, μ.IsAddHaarMeasure ∧
    Sloped μ (tile (Divisor.deg D)) (pairing (Divisor.deg D)) (fun e => Y.part D (.mono l e)) fun r => (v r).lattice D := by
  have pos (e) : 0 ≤ Divisor.mono l e := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun i _ => Finsupp.single_nonneg.2 (e k i).2
  have deg (e k) : Divisor.deg (D - .mono l e) k = Divisor.deg D k - ∑ i, (e k i : ℝ) := by fin_cases k <;> simp [Divisor.mono, A.side]
  have height (r e) : (v r).height (.mono l e) = ∑ k, ∑ i, e k i * r k i := by
    simp only [Divisor.mono, map_sum]; congr! 2; rw [← Finsupp.smul_single_one, map_smul, A.height_eq, smul_eq_mul]
  have o := volume_pos (m := m)
  have : (volume : Measure (Fin 2 → Fin m → ℝ)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  have p := div_pos Y.unit_pos (pow_pos o 2)
  refine ⟨ENNReal.ofReal _ • volume, .smul _ (ENNReal.ofReal_pos.2 p).ne' ENNReal.ofReal_ne_top, tiles _, by unfold pairing; fun_prop, fun f => ?_,
    fun e f h => part_anti (pos e) ?_, fun e => ?_, fun r => ?_, fun r => (v r).bounded D, fun {e r r' c} h => ?_⟩
  · refine ⟨fun k => Fin.cons 0 fun i => f (Pi.single k (Pi.single i 1)), fun a => ?_⟩
    simp only [pairing_apply, Fin.sum_univ_succ (n := m), expo, Fin.cons_zero, Fin.cons_succ, mul_zero, zero_add]
    simp only [← smul_eq_mul, ← map_smul, ← map_sum]
    congr 1; ext k i; fin_cases k <;> simp [Pi.single_apply]
  · exact Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ => Finsupp.single_le_single.2 (h k i)
  · rw [part, ← (Acts.one (sub_le_self D (pos e))).image_frame, (v 0).rk_image_one (sub_le_self D (pos e)) le_rfl, Y.rk_frame, measureReal_ennreal_smul_apply,
      ENNReal.toReal_ofReal p.le, tile, measureReal_def _ (Set.univ.pi _), volume_pi_pi, ENNReal.toReal_prod]
    simp only [← measureReal_def, volume_simplex (d := Divisor.deg D _), Divisor.volume, deg, Fin.prod_univ_two, Nat.add_sub_cancel, mul_pow]
    field_simp
  · rw [Vertex.span_lattice, part_eq (D' := D) (by simp [Divisor.mono])]
  by_cases a : (D - .mono l e).Ample; swap
  · have : (m + 1).AtLeastTwo := ⟨by have := NeZero.pos m; omega⟩
    rw [part, ← (Acts.one (sub_le_self D (pos e))).image_frame, Y.frame_eq_bot a]; simp
  choose j b using fun k => exists_eq_ciSup_of_finite (f := fun i => r k i - r' k i)
  have x (k) := exponent_tail_of_sum_eq (d := Divisor.deg D k) (e := fun i => e k i + if i = j k then Divisor.deg (D - .mono l e) k else 0)
    (by simp [-map_sub, deg, Finset.sum_add_distrib])
  replace h := h (fun k => _) (mem_tile.2 fun k i => (congrFun (x k) i).ge.trans' (by have := a k; simp only [le_add_iff_nonneg_right]; positivity))
  simp only [pairing_apply, x, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  have le := A.lattice_le (r := r) (r' := r') (D := D - .mono l e) (c := ∑ k, Divisor.deg (D - .mono l e) k * (r k (j k) - r' k (j k))) <| by
    filter_upwards [(v r').height_eq (D - .mono l e), eventually_all.2 fun x : Fin 2 × Fin (m + 1) => (v r').height_eq (.single (l x.1 x.2) 1)] with y e c
    have (k : Fin 2) : ⨆ i, r k i - r' k i = (v r).metric k y - (v r').metric k y := by
      rw [A.metric_eq r, ciSup_sub (Finite.bddAbove_range _)]
      simp [← A.height_eq r', ← Prod.forall.1 c, Forms.weight, Pi.single_apply, sub_sub, A.side]
    simp only [b, this, ← e, Frames.List.weight, Fin.sum_univ_two]; linarith
  refine .trans ?_ (twist_le_twist le_rfl (inf_le_left (b := sub (Y.part D (.mono l e)))))
  rw [Vertex.lattice_inf_part _ (pos e) (sub_add_cancel ..), Vertex.lattice_inf_part _ (pos e) (sub_add_cancel ..)]
  grw [le]
  rw [act_twist, twist_twist, twist_twist]
  refine twist_le_twist ?_ le_rfl
  simp only [height, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib] at h ⊢; linarith

variable [two : n.AtLeastTwo] {Y : Frames n K} {v : (Fin 2 → Fin n → ℝ) → Y.Vertex} {l : Fin 2 → Fin n → Wall n}

theorem graded (A : Apartment v l) (r) : (v r).Graded l := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' two.1
  exact ⟨fun D => let ⟨_, _, S⟩ := A.sloped D; S.distrib, fun D => let ⟨_, _, S⟩ := A.sloped D; S.saturated r⟩

theorem concave (A : Apartment v l) (r r' D) (c c' : ℝ) {t : ℝ} (h : t ∈ Set.Icc 0 1) : twist c ((v r).lattice D) ⊓ twist c' ((v r').lattice D) ≤
    twist (t * c + (1 - t) * c') ((v (t • r + (1 - t) • r')).lattice D) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' two.1
  obtain ⟨_, _, S⟩ := A.sloped D
  exact S.concave r r' c c' h

end Apartment
end SteinbergForms.Filling.Frames
