import Gln.GaussianModel.QuaternionForms.Tree.Defs
import Gln.GaussianModel.QuaternionForms.Disc.GreenMeasure.Theorems

noncomputable section
namespace QuaternionForms
open Set Function MeasureTheory Topology Filter
open scoped ENNReal PowerSeries
set_option linter.unusedSectionVars false

variable {F E E' D D' : Type} [VField F] [VComplete F] [VField E] [VField E'] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D]
  [Group D'] [TopologicalSpace D'] [MeasurableSpace D'] [Scaled D'] [Scaled.Discrete D] {S : Scaling F D} {c : Const F →ᵣ 𝒪 E}
  {x y z : Point c} {s t a b : ℝ} {σ : D} {B P : Profile D}

theorem Scaled.Discrete.comap (π : ScaledHom D' D) : Discrete D' := ⟨by convert (isOpen (D := D)).preimage π.continuous; ext; simp⟩

theorem Scaled.Discrete.map (π : ScaledHom D D') (h : Surjective π) : Discrete D' := let ⟨_, k⟩ := cyclic D; ((π.cyclic_iff h).1 k).discrete

namespace Ram

@[simp] theorem haar_inertia : haar D (inertia D) = 1 := (Scaled.Discrete.cyclic D).choose_spec.haar_inertia
@[simp] theorem measurableSet_inertia : MeasurableSet (inertia D : Set D) := isCompact_inertia.measurableSet
@[simp] theorem pos_inertia (σ : inertia D) : pos σ.1 = 0 := σ.2
@[simp] theorem discExp_inertia_eq_one (σ : inertia D) : expo σ.1 = 1 := by simp

theorem prob_inertia : prob (inertia D) = (haar D).restrict (inertia D) := by
  have : IsProbabilityMeasure ((haar D).restrict (inertia D)) := ⟨by simp⟩
  refine (eq_prob isCompact_inertia (ae_restrict_mem measurableSet_inertia) fun σ m => ?_).symm
  conv_rhs => rw [← map_mul_left_eq_self (haar D) σ, Measure.restrict_map (by fun_prop) measurableSet_inertia]
  congr 2; ext; simp [mem_inertia.1 m]

variable (D) in
def unit : Profile D := .ind (inertia D)

theorem unit_apply : unit D σ = if pos σ = 0 then 1 else 0 := by
  classical simp [unit, Profile.ind_apply isCompact_inertia Scaled.Discrete.isOpen, indicator_apply]

@[simp] theorem mass_unit : (unit D).mass = 1 := by simp [unit, Profile.mass_ind isCompact_inertia Scaled.Discrete.isOpen, Measure.real]
@[simp] theorem adj_unit : (unit D).adj = unit D := Profile.adj_ind _ Scaled.Discrete.isOpen
@[simp] theorem tsupport_unit : tsupport (unit D) = inertia D := Profile.tsupport_ind isCompact_inertia Scaled.Discrete.isOpen
theorem measure_unit : (unit D).measure = prob (inertia D) := (Profile.measure_ind isCompact_inertia Scaled.Discrete.isOpen).trans prob_inertia.symm
@[simp] theorem conv_unit : (unit D).conv (unit D) = unit D := by simpa using! Profile.conv_ind (inertia D) Scaled.Discrete.isOpen tsupport_unit.le

variable (Δ : Disc S)

@[simp] theorem G_unit : Δ.G (unit D) x y = Δ.overlap x y := Profile.lintegral_ind isCompact_inertia Scaled.Discrete.isOpen _

theorem _root_.QuaternionForms.Disc.overlap_comm (x y : Point c) : Δ.overlap x y = Δ.overlap y x := by simpa using Δ.G_adj (P := unit D) (x := y) (y := x)

@[simp] theorem overlap_move_right (m : pos σ = 0) : Δ.overlap x (S.move σ y) = Δ.overlap x y := by
  rw [← G_unit, ← G_unit, Δ.G_move_right]; congr; ext; simp [unit_apply, m]

@[simp] theorem overlap_move_left (m : pos σ = 0) : Δ.overlap (S.move σ x) y = Δ.overlap x y := by simp [← Δ.overlap_comm y, m]

theorem overlap_move : Δ.overlap (S.move σ x) (S.move σ y) = .ofReal (expo σ) * Δ.overlap x y := by
  rw [← G_unit, ← G_unit, Δ.G_move_right, Δ.G_move_left, ← Δ.G_smul]; congr; ext; simp [unit_apply]

theorem overlap_map (φ : 𝒪 E →ᵣ 𝒪 E') (h : φ.depth ≠ 0) (k : φ.depth ≠ ∞) : Δ.overlap (x.map φ) (y.map φ) = φ.depth * Δ.overlap x y := by
  simp [PreDisc.overlap, Δ.green_map φ h k]

@[simp] theorem green_int (φ : E →ᵥ E') : Δ.green (x.map φ.int) (y.map φ.int) = Δ.green x y := by simp [Δ.green_map]
@[simp] theorem overlap_int (φ : E →ᵥ E') : Δ.overlap (x.map φ.int) (y.map φ.int) = Δ.overlap x y := by simp [PreDisc.overlap]
@[simp] theorem G_int (φ : E →ᵥ E') : Δ.G P (x.map φ.int) (y.map φ.int) = Δ.G P x y := by simp [PreDisc.G]
@[simp] theorem depth_int (φ : E →ᵥ E') : (x.map φ.int).depth = x.depth := (x.hom.depth_comp φ.int (by simp)).trans (by simp)

theorem overlap_origin (h : y.depth = ∞) : Δ.overlap x y = x.depth := by simpa using Δ.G_origin_right (P := unit D) (x := x) h
theorem overlap_of_depth (h : x.depth = 0 ∨ y.depth = 0) : Δ.overlap x y = 0 := by simp [PreDisc.overlap, Δ.green_of_depth h]
theorem overlap_self (h : y.depth ≠ 0) : Δ.overlap y y = ∞ := (G_unit Δ).symm.trans (Δ.G_pole (σ := 1) h (by simp) (by simp [unit_apply]))

theorem exists_pole (h : Δ.overlap x y = ∞) : ∃ σ : inertia D, x = S.move σ y := by
  by_contra! n; exact (Δ.green_lt_top isCompact_inertia fun σ m => n ⟨σ, m⟩).ne h

section
variable [VComplete E]

theorem covering_unit (p : 0 ≤ a) (q : 0 ≤ s) (h : .ofReal s ≤ Δ.overlap x y) : Δ.ker (b • unit D) y ≤ Δ.ker (a • unit D) x ⊔ deep ((b - a) * s) := by
  refine Δ.covering (C := (b - a) • unit D) (fun σ τ => ?_) (by rw [Δ.G_smul, G_unit, ENNReal.ofReal_mul' q]; gcongr)
  by_cases h : pos σ = 0 <;> by_cases k : pos τ = 0 <;> simp [unit_apply, h, k, expo]
  grind

theorem inf_deep_le (d : y.depth ≠ 0) (h : Δ.ker P y ≤ Δ.ker B x ⊔ deep t) (l : a < t + s) : Δ.ker P y ⊓ deep s ≤ Δ.ker B x ⊔ deep a := by
  obtain p | p := le_total a t
  · exact inf_le_left.trans (h.trans (sup_le_sup_left (deep_anti p) _))
  obtain ⟨τ, w⟩ := exists_within E (sub_lt_iff_lt_add'.2 l)
  lift τ to 𝒪 E using le_v_of_le w.le (sub_nonneg.2 p)
  rintro f ⟨m, k⟩
  obtain ⟨g, rfl⟩ : ∃ g, g * PowerSeries.C τ = f :=
    ⟨.mk fun n => .mk ((PowerSeries.coeff n f : 𝒪 E) * Ring.inverse (τ : E)) (le_v_mul_of_le (mem_deep.1 k _) w.inv (by simp)),
      by ext; rw [PowerSeries.coeff_mul_C, PowerSeries.coeff_mk]; exact Ring.inverse_mul_cancel_right _ _ w.unit⟩
  obtain ⟨f, n, p, b, -, e, -, q⟩ := (Δ.isKernel P).exists_division
  have q := (q E c y d).toIsBasisMod
  rw [← RIdeal.push_img, e] at q
  obtain ⟨u, i, u', j, rfl⟩ := Submodule.mem_sup.1 <| h (x := g) <| q.rem_eq_zero.1 <| funext fun i => 𝒪.ext <| w.unit.mul_left_eq_zero.1 <| by
    simpa using congrArg 𝒪.val (congrFun (q.rem_eq_zero.2 m) i)
  rw [add_mul]
  refine Submodule.add_mem_sup (RIdeal.mul_mem i _) (mem_deep.2 fun m => ?_)
  rw [show PowerSeries.C τ = MvPowerSeries.C τ from rfl, MvPowerSeries.coeff_mul_C]
  exact le_v_mul_of_le (mem_deep.1 j m) w.le (by simp)

theorem le_overlap (p : 0 < s) (h : .ofReal s ≤ Δ.overlap x y) (k : .ofReal s ≤ Δ.overlap y z) : .ofReal s ≤ Δ.overlap x z := by
  have d := not_or.1 (mt (overlap_of_depth Δ) ((ENNReal.ofReal_pos.2 p).trans_le h).ne')
  have d' := not_or.1 (mt (overlap_of_depth Δ) ((ENNReal.ofReal_pos.2 p).trans_le k).ne')
  have key (n : ℕ) : Δ.ker ((n : ℝ) • unit D) z ≤ Δ.ker ((1 : ℝ) • unit D) x ⊔ deep ((n - 3) * s) := fun f m => by
    suffices ∀ j : ℕ, ∀ g ∈ Δ.ker ((n - j : ℝ) • unit D) y, f - g ∈ deep (j * s) → g ∈ Δ.ker ((1 : ℝ) • unit D) x ⊔ deep ((n - 3) * s) from
      this n f (by simp) (by simp)
    intro j
    induction j with
    | zero => exact fun g m _ => sup_le_sup_left (deep_anti (by push_cast; linarith)) _ (covering_unit Δ zero_le_one p.le h m)
    | succ j ih =>
      intro g a b
      obtain l | l := le_total (n - j : ℝ) 0
      · exact ih g (by simp [Profile.smul_of_nonpos l]) (deep_anti (by push_cast; linarith) b)
      obtain ⟨u, i, u', o, rfl⟩ := Submodule.mem_sup.1 (covering_unit Δ l p.le k m)
      rw [sub_sub_cancel] at o
      rw [← sub_sub_cancel u g]
      refine sub_mem (ih u i (by simpa)) (inf_deep_le Δ (s := j * s) d.2 (covering_unit Δ zero_le_one p.le h) ?_
        ⟨Submodule.sub_mem _ (Δ.ker_anti y (by gcongr; simp) i) a, ?_⟩)
      · push_cast; linarith
      · simpa [add_sub_right_comm] using sub_mem (deep_anti (a := j * s) (by push_cast; linarith) b) o
  have key (n : ℕ) : .ofReal ((n - 3) * s) ≤ n * Δ.overlap x z := by
    have a := SLen.anti_right (X := ⊤) (sup_le le_sup_left (key n))
    rw [Δ.len_crossing d.1 d'.2, ← Δ.ker_zero x, Δ.len_ker d.1 (by simp)] at a
    simpa [Δ.G_smul] using a
  obtain e | e := eq_or_ne (Δ.overlap x z) ∞
  · simp [e]
  refine ENNReal.ofReal_le_of_le_toReal (le_of_not_gt fun l => ?_)
  obtain ⟨n, l⟩ := exists_lt_nsmul (sub_pos.2 l) (3 * s)
  have := (ENNReal.ofReal_le_iff_le_toReal (by finiteness)).1 (key n)
  simp at l this; linarith
end

theorem _root_.QuaternionForms.Disc.min_le_overlap (x y z : Point c) : min (Δ.overlap x y) (Δ.overlap y z) ≤ Δ.overlap x z :=
  ENNReal.le_of_forall_pos_nnreal_lt fun s p l => by
    have := le_overlap Δ (x := x.map (Completed.of E).int) (y := y.map _) (z := z.map _) (s := s) p
    simpa [(lt_min_iff.1 l).1.le, (lt_min_iff.1 l).2.le] using this

theorem overlap_trans {r : ℝ≥0∞} (h : r ≤ Δ.overlap x y) (k : r ≤ Δ.overlap y z) : r ≤ Δ.overlap x z := (le_min h k).trans (Δ.min_le_overlap ..)

theorem overlap_of_lt (h : Δ.overlap y z < Δ.overlap x y) : Δ.overlap x z = Δ.overlap y z := by
  have a := Δ.min_le_overlap x y z; have b := Δ.min_le_overlap y x z
  rw [Δ.overlap_comm y x] at b; grind

theorem min_overlap {r : ℝ≥0∞} (h : r ≤ Δ.overlap x y) (z) : min (Δ.overlap z x) r = min (Δ.overlap z y) r := by
  have a := Δ.min_le_overlap z x y; have b := Δ.min_le_overlap z y x
  rw [Δ.overlap_comm y x] at b; grind

theorem min_depth_le (x y : Point c) : min x.depth y.depth ≤ Δ.overlap x y := by
  simpa [Δ.overlap_comm (Δ.residue.origin c), overlap_origin] using Δ.min_le_overlap x (Δ.residue.origin c) y

theorem _root_.QuaternionForms.Disc.overlap_of_ne (h : x.depth ≠ y.depth) : Δ.overlap x y = min x.depth y.depth := by
  have a := Δ.min_le_overlap x y (Δ.residue.origin c); have b := Δ.min_le_overlap y x (Δ.residue.origin c); have := min_depth_le Δ x y
  simp only [overlap_origin Δ (Δ.residue.depth_origin (e := c)), Δ.overlap_comm y x] at a b; grind

theorem depth_eq (h : y.depth < Δ.overlap x y) : x.depth = y.depth := by_contra fun n => by simp [Δ.overlap_of_ne n] at h

end Ram
end QuaternionForms
