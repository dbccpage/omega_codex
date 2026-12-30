import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.AffinoidData
import Gln.GaussianModel.SteinbergForms.Leaf.Hartogs.ZoneEdges
import Gln.GaussianModel.SteinbergForms.Leaf.PotentialTheory.BerkovichTopology

noncomputable section
namespace SteinbergForms.Filling.Stokes
open Filter Topology Set SteinbergForms.Leaf
open SteinbergRankThree.Datum (ℓ)
open scoped NNReal Pointwise MatrixGroups
variable [SteinbergRankThree.Datum] {m : ℕ} {A : Leaf.Annulus} {W W' : Walls m} {Y Y' : Set (Pt (m + 1))} {D E : Divisor (m + 1)} {z : Pt (m + 1)} {μ ν : ℝ}

export SteinbergForms.Leaf (pw)

theorem set_anti (A : Leaf.Annulus) : Antitone A.set := fun _ _ l _ h =>
  ⟨h.1.trans (negPower_anti (by linarith)), fun c i => (h.2 c i).trans' (negPower_anti (by linarith))⟩

open Classical in
def shrink (A : Leaf.Annulus) (μ : ℚ≥0) : Leaf.Annulus :=
  ⟨A.centre, A.depth + μ, A.holes.image fun h : _ × ℚ => (h.1, h.2 - μ), add_pos_of_pos_of_nonneg A.pos μ.2, A.off.imp fun _ h => ⟨h.1, fun y a b =>
    h.2 y (a.trans (by simp [NNRat.cast_nonneg])) fun c i => (b _ (Finset.mem_image_of_mem _ i)).trans' (by simp [NNRat.cast_nonneg])⟩⟩

@[simp] theorem set_shrink (μ t) : (shrink A μ).set t = A.set (t + μ) := by
  classical ext; simp only [Leaf.Annulus.set, shrink, mem_ofPred, Finset.forall_mem_image]; push_cast; ring_nf

@[simp] theorem zone_shrink (μ t c) : (shrink A μ).zone t W c = A.zone (t + μ) W c := by simp [Leaf.Annulus.zone]
@[simp] theorem inner_shrink (μ t) : (shrink A μ).Inner t W Y ↔ A.Inner (t + μ) W Y := by simp [Leaf.Annulus.Inner]

theorem inner_mono (h : A.Inner μ W Y) (l : ν ≤ μ) : A.Inner ν W Y := h.imp_right (·.imp fun _ => .imp_right (·.trans (A.zone_mono l le_rfl)))

theorem exists_margin (p : 0 < μ) : ∃ ν : ℚ≥0, (0 : ℝ) < ν ∧ ν + ν ≤ μ := by
  obtain ⟨ν, a, b⟩ := exists_pos_rat_lt (half_pos p)
  lift ν to ℚ≥0 using a.le
  exact ⟨ν, by exact_mod_cast a, by push_cast at b; linarith⟩

theorem log_ne_of_mem {y} (h : y ∈ A.set μ) (p : 0 ≤ μ) : Roots.log y ≠ 0 :=
  let ⟨_, q, k⟩ := A.off
  have h := set_anti A p h
  norm_pos_iff.1 (q.trans_le (k y (by simpa using h.1) (by simpa using h.2)))

variable (A W) in
def Interior (Y : Set (Pt (m + 1))) : Prop := ∃ μ > 0, A.Inner μ W Y

variable (A W) in
def region (k : ℕ) : Set (Pt (m + 1)) := {z ∈ A.zone (1 / (k + 1)) W (1 / (k + 1)) | ‖z.entry‖ ≤ 1 - 1 / (k + 1)}

theorem interior_region (k) : Interior A W (region A W k) := ⟨1 / (k + 1), by positivity, ⟨1 - 1 / (k + 1), sub_lt_self _ (by positivity), A.off.imp fun _ h =>
  ⟨h.1, fun z i => have s := set_anti A (by positivity : (0 : ℝ) ≤ 1 / (k + 1)) i.1.1; ⟨i.2, h.2 _ (by simpa using s.1) (by simpa using s.2)⟩⟩⟩,
  _, by positivity, fun _ => And.left⟩

namespace Interior
variable (h : Interior A W Y)
include h

theorem subset (l : Y' ⊆ Y) : Interior A W Y' := let ⟨μ, p, b, c, q, i⟩ := h; ⟨μ, p, b.subset l, c, q, l.trans i⟩
theorem mono (l : W' ⊆ W) : Interior A W' Y := let ⟨μ, p, b, c, q, i⟩ := h; ⟨μ, p, b, c, q, fun _ k => ⟨(i k).1, fun _ j => (i k).2 _ (l j)⟩⟩
theorem bounded : Leaf.Bounded Y := h.choose_spec.2.1

theorem eventually : ∀ᶠ k in atTop, Y ⊆ region A W k := by
  obtain ⟨μ, p, ⟨r, o, _, _, b⟩, c, q, i⟩ := h
  have t := @tendsto_one_div_add_atTop_nhds_zero_nat ℝ _ _ _ _
  filter_upwards [t.eventually_le_const p, t.eventually_le_const (NNReal.coe_pos.2 q), t.eventually_le_const (sub_pos.2 o)] with k x y w z j
  exact ⟨A.zone_mono x (by simpa [← NNReal.coe_le_coe] using y) (i j), (b z j).1.trans (by linarith)⟩

theorem union (k : Interior A W Y') : Interior A W (Y ∪ Y') := let ⟨j, a, b⟩ := (h.eventually.and k.eventually).exists; (interior_region j).subset (union_subset a b)

theorem smul (γ : SL(m + 1, ℚ_[ℓ])) : Interior A W (γ • Y) := let ⟨μ, p, b, c, q, i⟩ := h
  ⟨μ, p, b.smul γ, c, q, smul_set_subset_iff.2 fun z j => by simpa [Leaf.Annulus.zone, Shtuka.wall_sl_smul (b.log_ne j)] using i j⟩

@[simps] def ask (θ : ℝ) (ε : ℝ := 1) (p : 0 < ε := by positivity) : Request A W := ⟨Y, h, θ, ε, p⟩

end Interior

namespace Request

theorem interior (q : Request A W) : Interior A W q.set := q.inner

instance : Preorder (Request A W) := .lift fun q => (q.set, q.depth, OrderDual.toDual q.err)

theorem le_def {q r : Request A W} : q ≤ r ↔ q.set ⊆ r.set ∧ q.depth ≤ r.depth ∧ r.err ≤ q.err := .rfl

def nth (k : ℕ) : Request A W := (interior_region k).ask k (1 / (k + 1))

theorem le_nth (q : Request A W) : ∀ᶠ k in atTop, q ≤ nth k := q.interior.eventually.and
  ((tendsto_natCast_atTop_atTop.eventually_ge_atTop q.depth).and (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const q.pos))

end Request

class Grows {I : Type} (l : Filter I) : Prop where
  out : ∃ N : I → ℕ, Tendsto N l atTop

variable {I : Type} {l : Filter I} [Grows l]

omit [SteinbergRankThree.Datum] in
theorem exists_slow {P : ℕ → I → Prop} (h : ∀ k, ∀ᶠ i in l, P k i) : ∃ N : I → ℕ, Tendsto N l atTop ∧ ∀ᶠ i in l, P (N i) i := by
  classical
  obtain ⟨N, t⟩ := Grows.out (l := l)
  exact ⟨fun i => Nat.findGreatest (P · i) (N i), tendsto_atTop.2 fun k => (h k).mp ((t.eventually_ge_atTop k).mono fun i => Nat.le_findGreatest (P := (P · i))),
    (h 0).mono fun i => Nat.findGreatest_spec (P := (P · i)) (Nat.zero_le _)⟩

theorem Request.diag {α : Type*} [Nonempty α] {P : Request A W → I → α → Prop} (h : ∀ q, ∀ᶠ i in l, ∃ y, P q i y) :
    ∃ y : I → α, ∀ q, ∀ᶠ i in l, ∃ r ≥ q, P r i (y i) := by
  obtain ⟨N, t, k⟩ := exists_slow fun k => h (.nth k)
  exact ⟨fun i => Classical.epsilon (P (.nth (N i)) i), fun q => (k.and (t.eventually q.le_nth)).mono fun _ h => ⟨_, h.2, Classical.epsilon_spec h.1⟩⟩

open Potential (lg powNeg_neg_log log_nonpos_of_le_one)

def low (z : Pt (m + 1)) : Divisor (m + 1) →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ fun l => lg (z.wall l.side l.form)

class Fence (W : Walls m) : Prop where
  subset : coords m ⊆ W
  norm_eq : ∀ l ∈ W, ‖l.2‖ = 1

theorem coord_mem (k j) : (k, Pi.single j 1) ∈ coords m := by simp [coords]

instance : Fence (coords m) := ⟨le_rfl, by classical exact Finset.forall_mem_image.2 (by simp [Pi.norm_single])⟩

def poles (W : Walls m) : Submodule ℝ (Divisor (m + 1)) := Finsupp.supported ℝ ℝ {l | (l.side, l.form) ∈ W}

theorem poles_mono (l : W ⊆ W') : poles W ≤ poles W' := Finsupp.supported_mono fun _ h => l h

theorem border_nonneg : 0 ≤ border m := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg (by simp)
@[simp] theorem deg_border (k) : Divisor.deg (border m) k = m + 1 := by fin_cases k <;> simp [border, Divisor.deg, Wall.coord]

theorem metric_gauss (o : Roots.log z.base ≠ 0) (k) : (gauss m).metric k z = 1 := by
  rw [← Shtuka.sup_wall o k]; simp [Vertex.metric, gauss]; congr! 3; ext; simp [Matrix.one_apply, Pi.single_apply, eq_comm]

theorem Interior.log_ne (h : Interior A W Y) (i : z ∈ Y) : Roots.log z.base ≠ 0 := h.bounded.log_ne i

theorem Interior.above {l} (h : Interior A W Y) (i : l ∈ W) : Above Y (·.wall l.1 l.2) := let ⟨_, _, _, c, p, k⟩ := h; ⟨c, p, fun _ j => (k j).2 _ i⟩

theorem power_sum₂ {α : Type*} (s : Finset α) (f : α → ℝ) : pw (∑ j ∈ s, f j) = ∏ j ∈ s, pw (f j) := by
  induction s using Finset.cons_induction <;> simp [pw_add, *]

theorem bound_eq (o : Roots.log z.base ≠ 0) (p : ∀ l ∈ W, 0 < z.wall l.1 l.2) (d : D ∈ poles W) (β) :
    (gauss m).bound D β z = pw (low z D) * β.prod fun c e => c.size z.base ^ e := by
  refine congrArg (· * _) ((Finset.prod_congr rfl fun l i => ?_).trans (power_sum₂ ..).symm)
  simp only [metric_gauss o]; conv_lhs => rw [← powNeg_neg_log (p _ (d i)).ne']
  simp [pw, ← NNReal.rpow_neg, ← NNReal.rpow_mul, mul_comm]

theorem Interior.divisorWeight_eq_powNeg_of_interior (h : Interior A W Y) (d : D ∈ poles W) (i : z ∈ Y) (B) : denominatorBound D B z = pw (low z D - B) := by
  simp [denominatorBound, bound_eq (h.log_ne i) (fun _ k => (h.above k).pos i) d, ← pw_add, neg_add_eq_sub]

theorem low_smul (o : Roots.log z.base ≠ 0) (γ : SL(m + 1, ℚ_[ℓ])) : low (γ • z) = low z := by simp only [low, Shtuka.wall_sl_smul o]

variable [f : Fence W]

theorem hasPoles (d : D ∈ poles W) : HasPoles W D := ⟨fun k => ⟨_, f.subset (coord_mem k 0)⟩, fun _ i => d i⟩
theorem single_mem (k j e) : .single (.coord k j) e ∈ poles W := Finsupp.single_mem_supported _ _ (f.subset (coord_mem k j))
theorem border_mem : border m ∈ poles W := sum_mem fun _ _ => sum_mem fun _ _ => single_mem ..
theorem widen_mem (d : D ∈ poles W) (ε : ℝ) : D + ε • border m ∈ poles W := add_mem d (Submodule.smul_mem _ _ border_mem)

theorem low_anti (o : Roots.log z.base ≠ 0) (d : D ∈ poles W) (e : E ∈ poles W) (l : D ≤ E) : low z E ≤ low z D := by
  rw [← sub_nonpos, ← map_sub]
  refine Finset.sum_nonpos fun w i => mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (l w)) (log_nonpos_of_le_one ?_)
  have : ‖w.form‖₊ = 1 := NNReal.eq (f.norm_eq _ (sub_mem e d i))
  unfold Shtuka.wall; split
  exacts [(z.first_le _).trans this.le, (Shtuka.second_le o _).trans (by simp [this])]

omit f in
theorem eventually_le_border (d : D ∈ poles (coords m)) : ∀ᶠ B : ℝ in atTop, D ≤ B • border m := by
  filter_upwards [eventually_ge_atTop 0, D.support.eventually_all.2 fun l _ => eventually_ge_atTop (D l)] with B p h l
  by_cases i : l ∈ D.support
  · obtain ⟨j, e⟩ : ∃ j, Pi.single j 1 = l.form := by simpa [coords] using d i
    have : Finsupp.single l (1 : ℝ) ≤ border m := (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg (by simp)) (Finset.mem_univ l.side)).trans'
      ((Finset.single_le_sum (by simp) (Finset.mem_univ j)).trans' (by simp [Wall.coord, e]))
    exact (h l i).trans (le_mul_of_one_le_right p (by simpa using this l))
  · exact (Finsupp.notMem_support_iff.1 i).trans_le (mul_nonneg p (border_nonneg l))

end SteinbergForms.Filling.Stokes
