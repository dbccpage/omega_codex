import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.SmallCircles
import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.ApproximateInjectivity

noncomputable section
namespace SteinbergForms.Filling.Stokes
open GaussianFoundations Maass RankTwoForms MeasureTheory MulOpposite Filter Topology Set SteinbergForms.Leaf SteinbergForms.Leaf.Setting
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep Small deep_zero_iff)
open SteinbergRankThree.Datum (ℓ)
open scoped NNReal Pointwise MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} {A : Leaf.Annulus} {W : Walls m} [F : Fence W] {D : Divisor (m + 1)}
  {V : Finset Rim} {β : Rim →₀ ℝ} {d : Leaf.Side → ℝ} {μ η t : ℝ} {Y : Set (Pt (m + 1))} {S : L.Fun} {x : Bop K}
open Potential (lg)

variable (W) in
theorem generic_walls (c : Rim) : ∀ᶠ z in ((gauss m).over c).generic, ∀ l ∈ W, z.wall l.1 l.2 = 1 := W.eventually_all.2 fun l i => by
  filter_upwards [Vertex.generic_wall ((gauss m).over c) l.1 l.2, Grids.generic_le (Grids.margin_log _)] with z h o
  have e : ‖l.2‖₊ = 1 := NNReal.eq (F.norm_eq l i)
  obtain ⟨j, -, k⟩ := Finset.exists_mem_eq_sup .univ Finset.univ_nonempty (‖l.2 ·‖₊)
  rw [show ((gauss m).over c).metric l.1 z = 1 from metric_gauss o _] at h
  replace h : z.wall l.1 l.2 = Finset.univ.sup (‖l.2 ·‖₊ ^ (z.side l.1).size) := by simpa [gauss] using h
  exact h.trans (le_antisymm (Finset.sup_le fun j _ => NNReal.rpow_le_one (e ▸ nnnorm_le_pi_nnnorm l.2 j) (Roots.size_pos (Shtuka.side_ne o _)).le)
    (Finset.le_sup_of_le (Finset.mem_univ j) (by simp [k.symm.trans e])))

omit F in
theorem low_eq_zero {z : Pt (m + 1)} (h : ∀ l ∈ W, z.wall l.1 l.2 = 1) (d : D ∈ poles W) : low z D = 0 := Finset.sum_eq_zero fun l i => by simp [h (l.side, l.form) (d i), lg]

omit F in
theorem bound_inner (h : A.Inner 0 W Y) (d : D ∈ poles W) {z} (i : z ∈ Y) : (gauss m).bound D β z = pw (low z D + level z.base β) := by
  obtain ⟨b, c, p, l⟩ := h; rw [bound_eq (b.log_ne i) (fun _ k => p.trans_le ((l i).2 _ k)) d, prod_size, pw_add]

theorem _root_.SteinbergForms.Leaf.Setting.Fun.IsBoundedByPow.shift {Z} {f g : Pt (m + 1) → ℝ} (h : S.IsBoundedByPow Z Y (pw <| f ·)) (d : Deep t x) (l : ∀ z ∈ Y, g z ≤ t + f z) :
    (op x • S).IsBoundedByPow Z Y (pw <| g ·) := (h.smul x).weaken fun z i => by grw [deep_iff_nnnorm_le_power.1 d, ← pw_add]; exact negPower_anti (l z i)

theorem exists_level_le (β : Rim →₀ ℝ) : ∃ C, ∀ y, |level y β| ≤ C := ⟨∑ c ∈ β.support, |β c| * c.depth, fun y => (Finset.abs_sum_le_sum_abs ..).trans <|
  Finset.sum_le_sum fun c _ => (abs_mul ..).trans_le (mul_le_mul_of_nonneg_left (by
    rw [abs_neg, Rim.size, abs_of_nonpos (Potential.log_nonpos_of_le_one (max_le (Roots.norm_lt_one _).le (by simp [c.pos.le])))]; exact neg_le.1 (Potential.neg_le_log₂ le_sup_right)) (abs_nonneg _))⟩

theorem level_eq_corner_add_of_mem_annulus {c : Rim} {r : ℚ} {y} (r0 : (0 : ℝ) < r) (p) (h : y ∈ circleNeighbourhood c r) (lo hi θ : ℝ) :
    θ - (hi + θ) / r * c.depth + level y (.single c ((hi - lo + 2 * θ) / r) + .single ⟨c.centre, c.depth + r, p⟩ ((lo - θ) / r)) =
      corner lo hi (inward c y / r) + θ * (1 - |inward c y| / r) := by
  simp only [map_add, level_single, Rim.size, nnnorm_sub_centre_of_mem_annulus h, ← pw_strictAnti.antitone.map_min, log_power]
  have := (abs_le.1 (abs_inward h)).2
  generalize inward c y = t at this
  rw [corner, ← zero_div (r : ℝ), min_div_div_right r0.le, show |t| = t - 2 * min t 0 by grind, show min (c.depth + t) c.depth = c.depth + min t 0 by grind]
  simp [this]; ring

variable [m.AtLeastTwo] (L)

def listUnit : ℝ := (L.exists_movable Nat.AtLeastTwo.prop).choose

theorem listUnit_pos : 0 < listUnit L := (L.exists_movable Nat.AtLeastTwo.prop).choose_spec.1

theorem exists_lists (A : Leaf.Annulus) {O} (s : O ⊆ L.window) (o : IsOpen O) (n : O.Nonempty) : ∃ R < 1, ∀ V : Finset Rim, (V : Set Rim).Pairwise Rim.Apart →
    (∀ c ∈ V, A.Holds 0 c ∧ c.centre ∈ A.set 0) → ∀ U ∈ 𝓝 (1 : G), ∀ r > 0,
      ∃ᶠ X in L.long (gauss m) V, X.unit = listUnit L ∧ Fine X O (U, r) ∧ ∀ j, ∀ z ∈ X.piece j, ‖z.entry‖ ≤ R := by
  obtain ⟨a, p, far⟩ : ∃ a > 0, ∀ y ∈ A.set 0, a ≤ ‖y‖₊ := by
    obtain ⟨a, p, x, y⟩ := ((eventually_lt_nhds (negPower_pos (A.depth + 0))).and (A.holes.eventually_all.2 fun h _ => eventually_lt_nhds (negPower_pos (h.2 - 0)))).exists_gt
    exact ⟨a, p, fun z i => le_of_not_gt fun l => log_ne_of_mem (A := A) (y := 0) ⟨by simpa using nn_sub_le i.1 (l.trans x).le,
      fun h k => (i.2 h k).trans (norm_far (by simpa using (l.trans (y h k)).trans_le (i.2 h k))).ge⟩ le_rfl (by simp)⟩
  obtain ⟨R, l, h⟩ := Vertex.exists_bounded (m := m) 1 0 p (d := max ‖A.centre‖₊ (pw (A.depth + 0))) (max_lt (Roots.norm_lt_one _) (by simp [A.pos]))
  obtain ⟨R, l, k⟩ := (L.exists_movable Nat.AtLeastTwo.prop).choose_spec.2 O s o n R l
  exact ⟨R, l, fun V a i U u r p => (k _ V a (fun c j => h _ rfl (by simp [gauss]) ⟨le_sup_of_le_left (far _ (i c j).2),
    max_le (by simpa only [sub_add_cancel] using! nn_add_le ((i c j).2.1.trans le_sup_right) (le_sup_left (a := ‖A.centre‖₊)))
      (le_sup_of_le_right (le_sup_right.trans (i c j).1.1))⟩) ∅ isCompact_empty U u r p).mono fun _ ⟨_, h⟩ =>
    ⟨h.1, fun j => ⟨(h.2 j).1, fun z i => ((h.2 j).2 z i).2⟩, fun j z i => ((h.2 j).2 z i).1⟩⟩

theorem frequently_unit (a : (V : Set Rim).Pairwise Rim.Apart) (h : ∀ c ∈ V, A.Holds 0 c ∧ c.centre ∈ A.set 0) : ∃ᶠ X in L.long (gauss m) V, X.unit = listUnit L :=
  ((exists_lists L A le_rfl L.isOpen_window L.nonempty_window).choose_spec.2 V a h _ univ_mem 1 one_pos).mono fun _ => And.left

theorem into (p : 0 < μ) (holds : ∀ c ∈ V, A.Holds μ c) (pole : D ∈ poles W) (nef : 0 ≤ D.deg) (flat : ∀ c, β c ≠ 0 → c ∈ V ∨ A.Misses c) (pos : ∀ k, 0 < d k)
    (deg : ∀ k, D.deg k < d (.inl k)) (thick : ∀ c ∈ V, β c < d (.inr c)) (e : 0 < η) (b C : ℝ) : ∀ᶠ X in L.long (gauss m) V, ∀ Y, A.Inner 0 W Y →
      ∃ Y' θ, A.Inner 0 W Y' ∧ ∀ {T e π} (R : X.Jets d T e π) (S : L.Fun), L.left e S = S → S.IsSection Y' θ → S.IsBoundedByPow univ Y' (fun z => pw (low z D + C)) →
        S.IsBoundedByPow univ {z ∈ Y' | z.base ∉ A.set μ} (fun z => pw (low z D + (b + level z.base β))) → (∀ j, Deep (b + level (X.point j).2.base β) ((R j).read S)) →
          S.IsBoundedByPow univ Y fun z => pw (low z D + (b + level z.base β) - η) := by
  obtain ⟨M, big⟩ := exists_level_le β
  filter_upwards [eventually_into (v := gauss m) (β := β) Nat.AtLeastTwo.prop p holds (hasPoles pole) nef (fun c i => (flat c (Finsupp.mem_support_iff.1 i)).imp_right .inl) pos (by simpa [sides, -Fin.forall_fin_two] using ⟨deg, thick⟩) e,
    eventually_generic fun c _ => generic_walls W c] with X h wall Y y
  obtain ⟨Y', θ, y', h⟩ := h Y y (pw (C - b - M))
  refine ⟨Y', θ + b, y', fun R S cut sec crude edge read => ?_⟩
  have k := Deep.power_inv (K := K) b
  have := h R (op (Bop.power K b)⁻¹.1 • S) (by simp [cut]) (sec.smul (by simpa using deep_iff_nnnorm_le_power.1 k))
    ((crude.shift k fun _ _ => le_rfl).weaken fun z i => by rw [bound_inner y' pole i, ← pw_add, negPower_le_negPower]; linarith [abs_le.1 (big z.base)])
    ((edge.shift k fun _ _ => le_rfl).weaken fun z i => by rw [bound_inner y' pole i.1, negPower_le_negPower]; linarith) fun j => by
      have w := wall j _ (X.point_mem j).2
      rw [bound_eq (X.mem_class (X.point_mem j).2).1 (by simp +contextual [w]) pole, low_eq_zero w pole, prod_size, ← pw_add, map_smul]
      exact deep_iff_nnnorm_le_power.1 ((read j).mul k)
  simpa [smul_smul, ← op_mul] using (this.weaken fun z i => by rw [bound_inner y pole i, ← pw_add]).shift (f := fun z => -η + (low z D + level z.base β))
    (g := fun z => low z D + (b + level z.base β) - η) (.power b) fun _ _ => by linarith

theorem maximum (p : 0 < μ) (pole : D ∈ poles W) (nef : 0 ≤ D.deg) (e : 0 < η) (b C : ℝ) (y : A.Inner 0 W Y) : ∃ Y' θ, A.Inner 0 W Y' ∧ ∀ S : L.Fun,
    S.IsSection Y' θ → S.IsBoundedByPow univ Y' (fun z => pw (low z D + C)) → S.IsBoundedByPow univ {z ∈ Y' | z.base ∉ A.set μ} (fun z => pw (low z D + b)) →
      S.IsBoundedByPow univ Y fun z => pw (low z D + b - η) := by
  obtain ⟨M, pos, big⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun k => eventually_gt_atTop (D.deg k))).exists
  obtain ⟨X, -, h⟩ := ((frequently_unit L (A := A) (V := ∅) (by simp) (by simp)).and_eventually
    (into L (A := A) (β := 0) p (by simp) pole nef (by simp) (fun _ => pos) big (by simp) e b C)).exists
  have : IsEmpty X.J := ⟨fun j => Finset.notMem_empty _ (X.node j).1.2⟩
  obtain ⟨Y', θ, y, h⟩ := h Y y
  exact ⟨Y', θ, y, by simpa using @h ∅ 1 0 isEmptyElim⟩

theorem exists_short {c : Rim} {r : ℚ} (r0 : (0 : ℝ) < r) (lt : r < c.depth) (holds : A.Holds 0 c ∧ c.centre ∈ A.set 0) (sub : circleNeighbourhood c r ⊆ A.set 0)
    (pole : D ∈ poles W) (nef : 0 ≤ D.deg) {w : Fin 2 → ℝ} (deg : ∀ k, D.deg k < w k) {lo hi θ v : ℝ} (le : lo ≤ hi) (pos : 0 < θ) (short : t < θ) (thick : hi - lo + 2 * θ < v * r)
    (b : Leaf.Bounded Y) (on : ∀ z ∈ Y, ‖z.base - c.centre‖₊ = pw c.depth ∧ ∀ l ∈ W, z.wall l.1 l.2 = 1) {e : Bop K} (proj : Bop.IsProj e) (off : e.On L.sitesᶜ) :
    ∃ Y' θ', A.Inner 0 W Y' ∧ (∀ z ∈ Y', z.base ∈ circleNeighbourhood c r) ∧ ∀ S : L.Fun, L.left e S = S → S.IsSection Y' θ' →
      S.IsBoundedByPow univ Y' (fun z => pw (low z D + corner lo hi (inward c z.base / r))) →
        ∃ x : Bop K, Shrinks x (θ * (listUnit L * e.rank * ((w 0 * w 1) ^ m * v))) ∧ (op x • S).IsBoundedByPow univ Y fun _ => pw t := by
  have eq (t y) : (‖y - c.centre‖₊ ≤ pw ((c.depth - r : ℚ) + t) ∧ ∀ h ∈ ({(c.centre, c.depth + r)} : Finset Disc), pw (h.2 - t) ≤ ‖y - h.1‖₊) ↔ y ∈ circleNeighbourhood c (r - t) := by
    simp [circleNeighbourhood, and_comm, add_sub_assoc, sub_add]
  let B : Leaf.Annulus := ⟨c.centre, c.depth - r, {(c.centre, c.depth + r)}, sub_pos.2 lt, off_graphs fun y a b =>
    log_ne_of_mem (sub (by simpa using (eq 0 y).1 (by simpa using And.intro a b))) le_rfl⟩
  have set (t) : B.set t = circleNeighbourhood c (r - t) := ext (eq t)
  obtain ⟨η, η0, room⟩ := exists_pos_mul_lt (sub_pos.2 short) 2
  obtain ⟨μ, μ0, μr, thin⟩ := ((eventually_le_nhds r0).and (eventually_le_nhds (show 0 < η * r / θ by positivity))).exists_gt
  let c' : Rim := ⟨c.centre, c.depth + r, add_pos c.pos (by exact_mod_cast r0)⟩
  let β : Rim →₀ ℝ := .single c ((hi - lo + 2 * θ) / r) + .single c' ((lo - θ) / r)
  let d : Leaf.Side → ℝ := Sum.elim w fun _ => v
  have d0 : ∀ k, 0 < d k := Sum.rec (fun k => (nef k).trans_lt (deg k)) fun _ => pos_of_mul_pos_left (a := v) (by linarith) r0.le
  have hB : B.Holds μ c := by simpa [Leaf.Annulus.Holds, B, Rim.size] using ⟨by linarith, by linarith⟩
  have value {y} (h : y ∈ circleNeighbourhood c r) : θ - η - (hi + θ) / r * c.depth + level y β = corner lo hi (inward c y / r) + θ * (1 - |inward c y| / r) - η := by
    linarith [level_eq_corner_add_of_mem_annulus r0 c'.pos h lo hi θ]
  obtain ⟨X, unit, h, jets, generic⟩ := ((frequently_unit L (V := {c}) (by simp) (by simpa using holds)).and_eventually ((into L (A := B) (β := β) μ0 (by simpa) pole nef
    (fun x n => (eq_or_ne x c').symm.imp (fun k => by_contra fun l => n (by simp [β, Finsupp.single_eq_of_ne k, Finsupp.single_eq_of_ne (mt Finset.mem_singleton.2 l)])) (by rintro rfl y i; simpa [c', B] using i.2)) d0 deg
    (by simpa [β, d, Finsupp.single_eq_of_ne (show c ≠ c' from ne_of_apply_ne Rim.depth (by simpa [c'] using r0.ne')), div_lt_iff₀ r0]) η0 (θ - η - (hi + θ) / r * c.depth) (-|hi| - |lo|)).and
    ((eventually_jets d0 (listUnit L)).and (eventually_generic fun x i => show ∀ᶠ z : Pt (m + 1) in _, ‖z.base - c.centre‖₊ = pw c.depth ∧ ∀ l ∈ W, z.wall l.1 l.2 = 1 from by
      obtain rfl := Finset.mem_singleton.1 i
      exact ((generic_dist _ x x.centre).mono (by simp [Rim.size])).and (generic_walls W x))))).exists
  have inner {Y} (b : Leaf.Bounded Y) (on : ∀ z ∈ Y, ‖z.base - c.centre‖₊ = pw c.depth ∧ ∀ l ∈ W, z.wall l.1 l.2 = 1) : B.Inner 0 W Y :=
    ⟨b, 1, one_pos, fun z i => ⟨by simp [set, circleNeighbourhood, on z i, r0.le], fun l k => ((on z i).2 l k).ge⟩⟩
  obtain ⟨Y', θ', y', h⟩ := h Y (inner b on)
  let P := Y ∪ ⋃ j, X.piece j
  have onP (z) (i : z ∈ P) := i.elim (on z) fun i => (mem_iUnion.1 i).elim (generic · z)
  obtain ⟨bd, a, a0, zone⟩ := Grids.inner_union y' (inner (b.union (by
    simpa using Finset.univ.sup_induction (b.subset (empty_subset _)) (fun _ h _ => h.union) fun j _ => (X.affinoid j).bounded)) onP)
  have mem {z} (i : z ∈ Y' ∪ P) : z.base ∈ circleNeighbourhood c r := by simpa [set] using (zone i).1
  refine ⟨Y' ∪ P, θ', ⟨bd, a, a0, fun _ i => ⟨sub (mem i), (zone i).2⟩⟩, fun _ => mem, fun S cut sec bound => ?_⟩
  have one : S.IsBoundedByPow univ P fun _ => pw 0 := (bound.onto subset_union_right).weaken fun z i => by simp [low_eq_zero (onP z i).2 pole, corner, inward, (onP z i).1]
  obtain big | small := le_or_gt 1 (listUnit L * e.rank * ((w 0 * w 1) ^ m * v))
  · exact ⟨_, (Shrinks.power pos.le).mono (le_mul_of_one_le_right pos.le big), (one.onto subset_union_left).shift (.power θ) (by simp [short.le])⟩
  obtain ⟨T, π, ⟨R⟩, -, rank⟩ := jets unit e proj off (by simpa using! small)
  obtain ⟨x, sx, deep⟩ := shrinks_sum .univ (P := fun j x => Deep θ ((R j).read S * x)) (fun _ _ _ d l => (d.mul (deep_zero_iff.2 l) (by simp)).of_eq (mul_assoc ..))
    fun j _ => (exists_shrinks_deep _ θ).imp fun _ => .imp_left (·.mono ((Bop.small_of_rank ((R j).mul_read S ▸ Bop.rank_mul_le_left ..)).len_le
      (deep_iff_nnnorm_le_power.2 ((R j).le (one.onto fun _ i => .inr (mem_iUnion.2 ⟨j, i.1⟩)))) pos.le))
  replace bound := ((Stable.le ..).smul bound sx.norm_le).onto subset_union_left le_rfl
  refine ⟨x, sx.mono (by simp only [rank, ← Finset.mul_sum, X.sum_share (·.volume m d)]; simp [Rim.volume, d]), (h R _ (by simp [cut]) ((Stable.isSection ..).smul (sec.mono subset_union_left le_rfl) sx.norm_le)
    (bound.weaken fun z i => negPower_anti (add_le_add_right ?_ _)) ((bound.onto (sep_subset ..)).weaken fun z i => negPower_anti ?_) fun j => ?_).weaken fun z i => negPower_anti ?_⟩
  · have : |inward c z.base / r| ≤ 1 := by rw [abs_div, abs_of_pos r0, div_le_one r0]; exact abs_inward (mem (.inl i))
    have k (a : ℝ) := abs_le.1 ((abs_mul a _).trans_le (mul_le_of_le_one_right (abs_nonneg a) this))
    rw [corner, min_def]; split <;> linarith [k lo, k hi, abs_nonneg lo, abs_nonneg hi]
  · have : r - μ ≤ |inward c z.base| := by
      have := i.2; simp only [set, circleNeighbourhood, mem_ofPred, nnnorm_sub_centre_of_mem_annulus (mem (.inl i.1)), mem_Icc, negPower_le_negPower] at this
      exact le_of_not_ge fun l => this (by constructor <;> linarith [abs_le.1 l])
    grw [value (mem (.inl i.1)), ← this, thin]; field_simp; simp
  · have i : (X.point j).2 ∈ P := .inr (mem_iUnion.2 ⟨j, (X.point_mem j).2⟩)
    rw [value (mem (.inr i)), map_smul]; exact (deep j (by simp)).mono (by simp [corner, inward, (onP _ i).1, η0.le])
  · rw [value (mem (.inr (.inl i)))]; simp [low_eq_zero (on z i).2 pole, corner, inward, on z i]; linarith

end SteinbergForms.Filling.Stokes
