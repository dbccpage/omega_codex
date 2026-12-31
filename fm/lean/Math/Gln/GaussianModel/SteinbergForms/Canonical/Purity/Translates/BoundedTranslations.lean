import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Translates.Walls
import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Translates.Koszul

noncomputable section
namespace SteinbergForms.Canonical.Folding.Based
open GaussianFoundations Maass RankTwoForms ValuedField Lin.Sub Filter Topology Finset Filling Filling.FilledFibreForms Cover.Flags Canonical.Map
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open Filling.Divisor (std deg)
open scoped MatrixGroups

variable [SteinbergRankThree.Datum] {n m : ℕ} [n.AtLeastTwo]
set_option linter.unusedSectionVars false

def bulk (n : ℕ) (v : Fin 2 → ℝ) : ℝ := (∏ k, max (v k) 0) ^ (n - 1)

omit [SteinbergRankThree.Datum] [n.AtLeastTwo] in
@[fun_prop] theorem continuous_bulk : Continuous (bulk n) := by unfold bulk; fun_prop

theorem volume_eq (D : Filling.Divisor n) : D.volume = bulk n (deg D) := rfl

section
variable {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {Γ : Type} [Group Γ] (T : Y.Toric Γ) {D E F : Filling.Divisor n} {v w : Fin 2 → ℝ} {a f μ : Y.Pt → Bop K}
  {t θ N ε : ℝ} {U : Set Site} {x : Γ × SL(n, ℚ_[ℓ])}

variable (Y) in
structure Level (D : Filling.Divisor n) (μ : Y.Pt → Bop K) : Prop where
  mem : μ ∈ Y.forms D
  inv : ∃ ν ∈ Y.forms (-D), μ * ν =ᶠ[Y.large] 1 ∧ ∀ᶠ y in Y.gauss.mean.ae, (ν y).lattice = ball 0
  lattice : ∀ᶠ y in Y.gauss.mean.ae, (μ y).lattice = ball 0

theorem power_mul_inv_cancel (t) (a b : Bop K) : (Bop.power K t).1 * a * ((Bop.power K t)⁻¹.1 * b) = a * b := by
  rw [show (Bop.power K t).1 * a = _ from congrFun (power_comm₂ t fun _ : Unit => a) ()]; simp [mul_assoc]

variable (Y) in
theorem exists_level (z : deg D = 0) (u : U.Infinite) : ∃ μ, Level Y D μ ∧ ∀ y, (μ y).On U := by
  obtain ⟨a, b, h, _⟩ := Y.exists_unit z Set.countable_empty
  obtain ⟨S, c, o⟩ := Y.exists_on h.left.mem
  obtain ⟨g, _, sub⟩ := exists_perm_into Set.countable_empty c U.empty_subset (by simpa)
  replace h := h.perm g
  refine ⟨pw (Y.gauss.height D) * g • a, ⟨Y.mul_mem' (Y.const_mem _) h.left.mem, ⟨_, Y.mul_mem' (Y.const_mem (Bop.power K (Y.gauss.height D))⁻¹.1) h.right.mem (zero_add _),
    h.mul.mono fun y => (power_mul_inv_cancel ..).trans, ?_⟩, ?_⟩, fun y => (Bop.on_power ..).mul ((on_perm o g y).mono sub)⟩
  · filter_upwards [Y.gauss.ae_le h.symm.lattice, Y.gauss.ae_weight D] with y e k
    rw [← twist_inj (t := Y.gauss.height D), ← lattice_power_mul, Pi.mul_apply, Units.mul_inv_cancel_left, e, ← k]; simp
  filter_upwards [Y.gauss.ae_le h.lattice, Y.gauss.ae_weight D] with y e k
  rw [Pi.mul_apply, lattice_power_mul, e, ← k]; simp

theorem Level.lattice_mul (h : Level Y D μ) (a : Y.Pt → Bop K) : ∀ᶠ y in Y.gauss.mean.ae, ((a * μ) y).lattice = (a y).lattice :=
  h.lattice.mono fun y e => by rw [Bop.lattice, Pi.mul_apply, map_mul, act_mul]; exact congrArg _ e

theorem Level.length_mul (h : Level Y D μ) (s t a) : Y.gauss.length s t (a * μ) = Y.gauss.length s t a :=
  le_antisymm (Y.gauss.mean.mono_ae ((h.lattice_mul a).mono fun _ e => by simp only [lenIn, e, le_rfl])) (Y.gauss.mean.mono_ae ((h.lattice_mul a).mono fun _ e => by simp only [lenIn, e, le_rfl]))

theorem Level.integral (h : Level Y (std n w - D) μ) (m : a ∈ Y.forms D) (l : ∀ᶠ y in Y.gauss.mean.ae, (a y).lattice ≤ ball 0) : Y.gauss.Integral (std n w) (a * μ) :=
  ((Y.gauss.vanishes_iff_ae (Y.mul_mem' m h.mem (add_sub_cancel ..))).2 ((l.and (h.lattice_mul a)).mono fun _ k => k.2.trans_le (by simpa using k.1))).integral

theorem length_le_self (p : 0 ≤ t) (a) : Y.gauss.length 0 t a ≤ t := (Y.gauss.length_le p a).trans (by simpa using mul_le_of_le_one_right p (Y.gauss.rank_le_one a))

variable (n) in
def coords : Submodule ℝ (Filling.Divisor n) := .span ℝ (Set.range fun p : _ × _ => .single (.coord p.1 p.2) 1)

theorem single_mem (k i t) : .single (.coord k i) t ∈ coords n := Finsupp.smul_single_one (Wall.coord k i) t ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨(k, i), rfl⟩)

theorem std_mem (w) : std n w ∈ coords n := Filling.Divisor.std_apply (n := n) w ▸ sum_mem fun _ _ => single_mem _ _ _

theorem height_moved (h : SL(n, ℚ_[ℓ])) (mem : D ∈ coords n) : (T.vertex h 0).height (D.mapDomain (h • ·)) = 0 :=
  LinearMap.eqOn_span (f := (T.vertex h 0).height ∘ₗ Finsupp.lmapDomain ℝ ℝ (h • ·)) (g := 0) (by rintro _ ⟨p, rfl⟩; simpa using T.height_eq h 0 p.1 p.2) mem

variable (Y) in
theorem height_coords (mem : D ∈ coords n) : Y.gauss.height D = 0 := LinearMap.eqOn_span (g := 0) (by rintro _ ⟨p, rfl⟩; exact Y.gauss_height ..) mem

theorem length_moved (h : a ∈ Y.forms D) (x : Γ × _) (s t) : (T.vertex x.2 0).length s t (a ∘ T.move x) = Y.gauss.length s t a := by
  simpa [T.vertex_zero] using T.length_move x 1 0 s t h

theorem integral_moved (mem : D ∈ coords n) (h : Y.gauss.Integral D a) (x : Γ × _) : (T.vertex x.2 0).Integral (D.mapDomain (x.2 • ·)) (a ∘ T.move x) :=
  (((T.vertex x.2 0).vanishes_iff_length (T.move_mem x h.mem)).2 fun s => by
    simpa [length_moved T h.mem, height_moved T _ mem, height_coords Y mem] using (Y.gauss.vanishes_iff_length h.mem).1 h.vanishes s).integral

theorem Bound.abs_height {h : SL(n, ℚ_[ℓ])} (b : Bound m h) (mem : D ∈ coords n) (p : 0 ≤ D) : |Y.gauss.height (D.mapDomain (h • ·))| ≤ cost T.size m (deg D) := by
  have key {β β' h} (b : Bound m h) (e : β * h = β') {D : Filling.Divisor n} (q : 0 ≤ D) : (T.vertex β' 0).height D ≤ cost T.size m (deg D) + (T.vertex β 0).height D := by
    obtain ⟨y, l⟩ := (vanishes_at T ((T.vertex β' 0).vanishes_one q) (Filling.Divisor.deg_nonneg q) (b.le T e)).ae.exists
    by_contra! lt
    have := len_of_le l
    rw [Bop.lattice, Pi.one_apply, _root_.map_one, act_one, ← cost, len_ball_ball (by linarith)] at this
    simp at this; linarith
  have x := key (β := 1) b (one_mul _) (Finsupp.mapDomain_nonneg (f := (h • ·)) p)
  have y := key b.inv (mul_inv_cancel _) (Finsupp.mapDomain_nonneg (f := (h • ·)) p)
  simp only [T.vertex_zero, height_moved T _ mem, deg_moved, Filling.Divisor.deg_std] at x y
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem Bound.integral (b : Bound m x.2) (mem : D ∈ coords n) (p : 0 ≤ D) (h : Y.gauss.Integral D a) :
    Y.gauss.Integral (D.mapDomain (x.2 • ·)) (pw (cost T.size m (deg D)) * a ∘ T.move x) :=
  T.vertex_zero ▸ (((vanishes_at T (integral_moved T mem h x).vanishes (by simpa using Filling.Divisor.deg_nonneg p) (b.le T (one_mul _))).vanishes_power_mul (cost T.size m (deg D))).mono (s := 0) (by simp [cost])).integral

theorem Bound.deep (b : Bound m x.2) (mem : D ∈ coords n) (p : 0 ≤ D) (h : Y.gauss.Integral D a) : ∀ᶠ y in Y.gauss.mean.ae, (a (T.move x y)).lattice ≤ ball (-(2 * cost T.size m (deg D))) :=
  (b.integral T mem p h).vanishes.ae.mono fun y l => by
    rw [Pi.mul_apply, lattice_power_mul, twist_le_iff, twist_ball] at l
    exact l.trans (ball_le_ball (by linarith [abs_le.1 (b.abs_height T mem p)]))

theorem Bound.abs_length (b : Bound m x.2) (mem : D ∈ coords n) (p : 0 ≤ D) (pos : D.Ample) (h : Y.gauss.Integral D a) (pt : 0 ≤ t) (pN : 0 < N) :
    |Y.gauss.length 0 t (a ∘ T.move x) - Y.gauss.length 0 t a| ≤ (1 - keep n N) * t + (2 * N + 10) * cost T.size m (deg D) := by
  have ample : Filling.Divisor.Ample (D.mapDomain (x.2 • ·)) := fun k => by simpa using pos k
  have le : t + (N + 1) * ∑ k, deg (D.mapDomain (x.2 • ·)) k * (m * T.size k + m * T.size k) ≤ t + (2 * N + 2) * cost T.size m (deg D) := by simp [cost]; linarith
  have forth := keep_le T (integral_moved T mem h x) pN ample (b.le T (one_mul _)) (b.inv.le T (mul_inv_cancel _)) le
  have back := keep_le T (b := 1) (r := 0) (T.vertex_zero.symm ▸ b.integral T mem p h) pN ample (b.inv.le T (mul_inv_cancel _)) (b.le T (one_mul _)) le
  simp only [Frames.List.depth, Frames.List.length_power_mul, length_moved T h.mem, height_moved T _ mem, T.vertex_zero, deg_moved, Filling.Divisor.deg_std, neg_zero, sub_zero,
    ← cost.eq_1] at forth back
  have bound := abs_le.1 (b.abs_height T mem p)
  have pc := cost_wallBound_nonneg T (m := m) (Filling.Divisor.deg_nonneg p)
  generalize Y.gauss.height _ = H, cost T.size m (deg D) = c at *
  have lip (a s u x y) (l : |s| ≤ x) (k : |u - t| ≤ y) : |Y.gauss.length s u a - Y.gauss.length 0 t a| ≤ x + y := by
    have p := Y.gauss.length_le_add s u 0 t a; have q := Y.gauss.length_le_add 0 t s u a
    simp only [sub_zero, zero_sub, abs_neg, abs_sub_comm t] at p q
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have q := mul_nonneg pN.le pc
  have pk : 0 ≤ keep n N := by unfold keep; positivity
  have one : 0 ≤ 1 - keep n N := sub_nonneg.2 (pow_le_one₀ (by positivity) (div_le_one_of_le₀ (by simp) (by positivity)))
  have x₁ := abs_le.1 (lip (a ∘ T.move x) (-H - c) (t + (2 * N + 2) * c - H - c) (2 * c) ((2 * N + 2) * c) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩))
  have x₂ := abs_le.1 (lip (a ∘ T.move x) (-H - c) (t - H - c) (2 * c) (2 * c) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩))
  have x₃ := abs_le.1 (lip a (0 - c - c) (t + (2 * N + 2) * c - c - c) (2 * c) (2 * N * c) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩))
  exact abs_le.2 ⟨by linarith [mul_le_mul_of_nonneg_left (length_le_self pt a) one],
    by linarith [mul_le_mul_of_nonneg_left (length_le_self pt (a ∘ T.move x)) one, mul_le_mul_of_nonneg_left x₂.1 pk, mul_nonneg one pc]⟩

end
end SteinbergForms.Canonical.Folding.Based
