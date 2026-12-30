import Gln.GaussianModel.Foundations.SlidingFunctions.Values.Models.Defs
import Gln.GaussianModel.Foundations.Motives.PolynomialValues.CodesAsValues
import Gln.GaussianModel.Foundations.Motives.GaloisMarks.MidpointPairing
import Gln.GaussianModel.Foundations.Motives.ClassicalTheorems.Main
import Gln.GaussianModel.Foundations.Motives.Averages.Main

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Cells
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Motives.Values (surplus)
open Integers (PrimePlace)
open Rules (IsOpenProfile mass comass)
open scoped Pointwise
variable {L : Lin} [World L]

theorem sub_mul_exc_le_dist (y z : L.SubspaceFlag) {s t : ℝ} (l : s ≤ t) : (t - s) * exc (y t) (z s) ≤ dist y z := by
  refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => abs_nonneg _) ((memLp_sub y z).integrable one_le_two).abs (t - s))
  rw [← joint_real_eq_excess]
  exact mul_le_mul_of_nonneg_left (measureReal_mono fun p h => (sub_le_sub h.1 h.2.le).trans (le_abs_self _)) (sub_nonneg.2 l)

theorem surplus_le_dist (y z : L.SubspaceFlag) (τ) : surplus y τ ≤ surplus z τ + dist y z := by
  have i := ((memLp_sub y z).integrable one_le_two).abs
  have j : Integrable (fun p => max (p.2 - τ) 0) (joint y z) := ((integrable_snd y z).sub (integrable_const τ)).pos_part
  rw [surplus, surplus, ← integral_fst y z _, ← integral_snd y z _, Flag.dist_def, ← integral_add j i]
  exact integral_mono_of_nonneg (.of_forall fun _ => le_max_right ..) (j.add i) (.of_forall fun _ => by grind)

namespace Probed
variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {A : Stage D Z} {κ : ℝ → ℝ} (P : Probed A κ) {Q : Z → Prop}
  {ξ u F F' τ a a' : ℝ} {X X' : L.Sub Unit} {U U' : Set ℝ}

def x (_ : Probed A κ) : ℝ := A.ε / A.w

theorem x_pos : 0 < P.x := div_pos A.ε_pos A.w_pos
theorem x_mul : P.x * A.w = A.ε := div_mul_cancel₀ _ A.w_pos.ne'
theorem x_le : P.x ≤ A.ε := div_le_self A.ε_pos.le (by linarith [A.four_le_w])
theorem x_small : P.x ≤ 1 / 10000 := P.x_le.trans A.small
theorem pos (n : ℕ) : 0 < P.x ^ n := pow_pos P.x_pos n
theorem gap (m n : ℕ) (l : m < n := by norm_num) : 10000 * P.x ^ n ≤ P.x ^ m := by
  grw [pow_le_pow_of_le_one P.x_pos.le (by linarith [P.x_small]) (Nat.succ_le_of_lt l), pow_succ]; nlinarith [P.pos m, P.x_small]
theorem le_pow (m n : ℕ) (l : m < n := by norm_num) : P.x ^ n ≤ P.x ^ m := by linarith [P.gap m n l, P.pos n]
theorem mul_w (n : ℕ) : P.x ^ (n + 1) * A.w ≤ P.x ^ n := by rw [pow_succ, mul_assoc, P.x_mul]; nlinarith [P.pos n, A.small]
theorem δ_le' : P.δ ≤ P.x ^ 20 := P.δ_le
theorem δ_mul : P.δ * A.w ≤ P.x ^ 19 := by grw [P.δ_le', P.mul_w]
theorem δ_small : P.δ ≤ 1 / 10000 := by linarith [P.δ_le', P.gap 0 20]
theorem big : 10000 ≤ P.M := le_trans (by have := P.δ_pos; grw [P.δ_small]; norm_num) P.inv_le
theorem M_pos : 0 < P.M := by linarith [P.big]
theorem inv_le' : P.M⁻¹ ≤ P.δ := inv_le_of_inv_le₀ P.δ_pos P.inv_le

theorem le_mul_R : P.M ^ 2 ≤ P.δ ^ 2 * A.R := by
  have := P.M_pos; have := A.R_pos; grw [← P.inv_le', ← P.le_R]; field_simp; exact one_le_pow₀ (by linarith [P.big])

theorem nearly_of_strips {m : ℝ} (p : 0 < m) (h : ∀ ξ' ≥ ξ, ∀ s : Finset Z, s.Nonempty → A.Apart s → (∀ z ∈ s, ¬Q z ∧ Z.pos z ∈ Icc ξ' (ξ' + P.M⁻¹)) →
    s.card * mass A.inner ∉ Icc m (m + mass A.inner)) : Nearly (onBand Z ξ) (2 * P.M ^ 2 * m) Q := by
  classical
  have pM := P.M_pos; have μ := A.mass_pos
  obtain ⟨z₀, hz⟩ : ∃ z, 0 < A.outer z := by by_contra! n; exact μ.not_ge (integral_nonpos fun z => (A.inner_le z).trans (n z))
  have one (i : ℕ) : Nearly (onBand Z ξ) (P.M * m) fun z => Z.pos z ∈ Icc (ξ + i / P.M) (ξ + i / P.M + P.M⁻¹) → Q z := by
    rw [Nearly.iff_le (by positivity)]; by_contra bad
    have all (n : ℕ) (l : n ≤ ⌈m / mass A.inner⌉₊) : ∃ s : Finset Z, s.card = n ∧ A.Apart s ∧
        ∀ z ∈ s, ¬Q z ∧ Z.pos z ∈ Icc (ξ + i / P.M) (ξ + i / P.M + P.M⁻¹) := by
      induction n with
      | zero => exact ⟨∅, by simp [Stage.Apart]⟩
      | succ n ih =>
        obtain ⟨s, rfl, a, b⟩ := ih (by omega)
        have : volume (⋃ z ∈ s, (· * z⁻¹) ⁻¹' ({z | 0 < A.outer z}⁻¹ * {z | 0 < A.outer z})) ≤ .ofReal (P.M * m) := by
          grw [measure_biUnion_finset_le]; simp only [measure_preimage_mul_right, Finset.sum_const]
          grw [P.doubling, ← ENNReal.ofReal_nsmul, nsmul_eq_mul, Nat.lt_ceil.1 l]; field_simp; rw [mul_comm]
        obtain ⟨z, c, d⟩ := not_subset.1 fun k => bad ((Measure.restrict_apply_le ..).trans ((measure_mono k).trans this))
        replace d (z') (m : z' ∈ s) (x) (u : 0 < A.outer (x * z⁻¹)) (v : 0 < A.outer (x * z'⁻¹)) : False :=
          d (mem_biUnion m ⟨(x * z⁻¹)⁻¹, by simpa, _, v, by group⟩)
        refine ⟨insert z s, Finset.card_insert_of_notMem fun m => d z m (z₀ * z) (by simpa) (by simpa), ?_,
          Finset.forall_mem_insert _ _ _ |>.2 ⟨(Classical.not_imp.1 c).symm, b⟩⟩
        unfold Stage.Apart at *; clear * - a d; grind
    obtain ⟨s, e, a, b⟩ := all _ le_rfl
    refine h _ (le_add_of_nonneg_right (by positivity)) s (Finset.card_pos.1 (by rw [e]; positivity)) a b ⟨?_, ?_⟩
    · rw [e, ← div_le_iff₀ μ]; exact Nat.le_ceil _
    · grw [e, Nat.ceil_lt_add_one (by positivity)]; field_simp; rfl
  refine (Nearly.all (.range ⌈P.M⌉₊) fun i _ => one i).mono_ae ?_ ((ae_restrict_mem (band_measurableSet Z ξ)).mono fun z m k => ?_)
  · grw [Finset.card_range, Nat.ceil_le_two_mul (by linarith [P.big])]; linarith
  have n : 0 ≤ (Z.pos z - ξ) * P.M := mul_nonneg (sub_nonneg.2 m.1) pM.le
  refine k ⌊(Z.pos z - ξ) * P.M⌋₊ (Finset.mem_range.2 (Nat.lt_ceil.2 ((Nat.floor_le n).trans_lt (by nlinarith [m.2])))) ⟨?_, ?_⟩ <;> field_simp <;>
    linarith [Nat.floor_le n, Nat.lt_floor_add_one ((Z.pos z - ξ) * P.M), congrArg (fun x : ℝ => (⌊x⌋₊ : ℝ)) (mul_comm (Z.pos z - ξ) P.M)]

theorem strips_le {m : ℝ} (l : m ≤ A.R⁻¹) : 2 * P.M ^ 2 * m ≤ P.δ := by
  have := A.R_pos; have := P.δ_pos; grw [l, P.le_mul_R]; field_simp; linarith [P.δ_small]

structure Strip (u ξ : ℝ) (s : Finset Z) (l : Nat.Primes →₀ ℝ) (m : s → PrimePlace L → L.SubspaceFlag) : Prop where
  nonempty : s.Nonempty
  nonneg : 0 ≤ ξ
  thin : u ∈ Ioc 0 A.R⁻¹
  sees : P.B.Sees (ξ - A.t) P.δ (fun g : s => Z.shift g.1 (u • A.inner)) l m
  support : ∀ p ∈ l.support, |log p - ξ| ≤ P.M
  near (g) : dist (average D l (exp (ξ - A.t)) (m g)) (A.Y g.1) ≤ P.δ
  far : A.R ^ 4 * exp (-A.t) ≤ (3 * P.δ) ^ 2 * (∑ g : s, mass (Z.shift g.1 (u • A.inner))) * exp (ξ - A.t)

theorem nearly_of_sees (thin : u ≤ A.R⁻¹) (far : A.R ^ 6 ≤ u * exp ξ) (h : ∀ ξ' ≥ ξ, ∀ s l m, P.Strip u ξ' s l m → ∃ g : s, Q g) :
    Nearly (onBand Z ξ) (P.x ^ 18) Q := by
  have pR := A.R_pos; have := P.δ_pos
  have pu : 0 < u := pos_of_mul_pos_left (far.trans_lt' (by positivity)) (exp_pos _).le
  have f : A.R ≤ exp ξ := by grw [A.le_pow 6, far, thin, inv_le_one_of_one_le₀ A.one_le_R, one_mul]
  refine ((P.nearly f).and ((P.nearly_of_strips (Q := fun z => P.Good z → Q z) (inv_pos.2 pR) fun ξ' le s n a b c => ?_).le (P.strips_le le_rfl))).mono
    (by linarith [P.δ_le', P.gap 18 20]) fun _ k => k.2 k.1
  replace f := f.trans (exp_le_exp.2 le)
  obtain ⟨l, m, x, y, z⟩ := P.sees f ⟨pu, thin⟩ n a fun z m => (b z m).imp_left fun k => (Classical.not_imp.1 k).1
  refine (h ξ' le s l m ⟨n, one_le_exp_iff.1 (A.one_le_R.trans f), ⟨pu, thin⟩, x, y, z, ?_⟩).elim fun g q => (b g g.2).1 fun _ => q
  calc _ ≤ 9 * (P.δ ^ 2 * A.R) * (A.R ^ 4 * exp (-A.t)) := le_mul_of_one_le_left (by positivity) (by nlinarith [P.le_mul_R, P.big])
    _ = (3 * P.δ) ^ 2 * A.R⁻¹ * A.R ^ 6 * exp (-A.t) := by field_simp; ring
    _ ≤ _ := by grw [far, le.le, c.1]; simp [sub_eq_add_neg, exp_add]; linarith

def Zeros (F : ℝ) (U : Set ℝ) (a : ℝ) (X : L.Sub Unit) : Prop := ∀ ξ ≥ F, 0 ≤ ξ → ∀ (ι : Type) [Fintype ι] (α : ι → Z → ℝ) (g),
  A.C.IsLocalizedTestProfile (ξ - A.t) (P.δ ^ 2) α → (∀ z, α g z ≤ A.R⁻¹) → Vanishes D {p | log p - ξ ∈ U} (a * exp (ξ - A.t)) X (A.C.K A.w (α g))

abbrev Deep (F τ : ℝ) (X : L.Sub Unit) : Prop := P.Zeros F (Icc (-P.M) P.M)ᶜ (A.w - P.B.top + τ - (3 * P.δ) ^ 2 * A.w) X

variable {P}

theorem Zeros.mono (h : P.Zeros F U a X) (f : F ≤ F') (s : U ⊆ U') (l : a' ≤ a) : P.Zeros F' U' a' X :=
  fun ξ x y ι _ α g p t => (h ξ (f.trans x) y ι α g p t).mono (fun _ k => s k) (by gcongr)
theorem Zeros.of_le (h : P.Zeros F U a X) (b : Bdl X') (l : X' ≤ X) : P.Zeros F U a X' := fun ξ x y ι _ α g p t => (h ξ x y ι α g p t).of_le b l
theorem Zeros.inf (h : P.Zeros F U a X) (k : P.Zeros 0 U' a' X') (d : Disjoint U U') : P.Zeros F (U ∪ U') (a + a') (X ⊓ X') :=
  fun ξ x y ι _ α g p t => add_mul a a' _ ▸ (h ξ x y ι α g p t).inf (k ξ y y ι α g p t) (d.preimage _)

namespace Strip
variable {s : Finset Z} {l m} (h : P.Strip u ξ s l m)
include h

theorem sees' : P.B.Sees (ξ - A.t) (3 * P.δ) (fun g : s => Z.shift g.1 (u • A.inner)) l m := h.sees.mono (by linarith [P.δ_pos]) (by linarith [P.δ_small])

theorem deep (d : P.Deep F τ X) (f : F ≤ ξ) : P.B.Deep (ξ - A.t) (3 * P.δ) (fun g : s => Z.shift g.1 (u • A.inner)) l τ X := fun g =>
  (d ξ f h.nonneg _ _ g h.sees.probe fun _ => (mul_le_of_le_one_right h.thin.1.le ((A.inner_le _).trans (A.outer_le _))).trans h.thin.2).mono
    (fun p k => by_contra fun n => k (abs_le.1 (h.support p (Finsupp.mem_support_iff.2 n)))) le_rfl

theorem exists_le {f g : s → ℝ} (k : ∑ i, f i ≤ ∑ i, g i) : ∃ i, f i ≤ g i := by
  have := h.nonempty.to_subtype; simpa only [Finset.mem_univ, true_and] using Finset.exists_le_of_sum_le Finset.univ_nonempty k

theorem sum_mean (Y : s → L.SubspaceFlag) (τ) : ∑ _ : s, meanAbove (fun g : s => Z.shift g.1 (u • A.inner)) Y τ = ∑ g, surplus (Y g) τ := by
  have := h.nonempty.card_pos; have := h.thin.1; have := A.mass_pos
  simp [meanAbove, ← Finset.mul_sum, surplus]; field_simp

end Strip

theorem Zeros.under (d : P.Deep F τ X) (le : X ≤ P.B.sections) (t : Trimmed (A.R ^ 4 * exp (-A.t)) X) (thin : u ≤ A.R⁻¹) (far : A.R ^ 6 ≤ u * exp ξ)
    (f : F ≤ ξ) : Nearly (onBand Z ξ) (P.x ^ 18) fun z => exc X (A.K' u z ⊔ A.Y z (τ - P.x ^ 4)) ≤ P.x ^ 14 * (u * A.μ') := by
  refine P.nearly_of_sees thin far fun ξ' k s l m h => ?_
  have := A.w_pos; have pu := h.thin.1; have := A.μ'_pos
  refine (h.exists_le (g := fun _ => 54 * P.δ * (u * A.μ')) (le_of_mul_le_mul_left ((h.sees'.below le (h.deep d (f.trans k)) (t.mono h.far)).trans_eq
    (by simp [Stage.μ']; field_simp; ring)) A.w_pos)).imp fun g e => ?_
  have a : exc (average D l (exp (ξ' - A.t)) (m g) (τ - 3 * P.δ * A.w)) (A.Y g (τ - P.x ^ 4)) ≤ P.x ^ 15 := by
    have : P.x ^ 5 ≤ τ - 3 * P.δ * A.w - (τ - P.x ^ 4) := by linarith [P.δ_mul, P.gap 4 19, P.gap 4 5, P.pos 4]
    refine le_of_mul_le_mul_left ?_ (P.pos 5)
    grw [← pow_add, ← P.δ_le', ← h.near g, this, sub_mul_exc_le_dist _ _ (by linarith [P.pos 5])]; simp
  have b := Marks.dist_sup_indep (N := A.K' u g) (On.indep_compl (A.C.on_K ..) ((On _).sup (h.sees.on g (τ - 3 * P.δ * A.w))
    (On.mono (A.on_Y g (τ - P.x ^ 4)) A.disjoint.subset_compl_right))).symm (On.indep_compl (A.on_Y g (τ - P.x ^ 4)) (A.on_K' ..))
  rw [dist_comm, GaussianFoundations.dist_of_le (sup_le_sup_right le_sup_right _), dist_comm, GaussianFoundations.dist_of_le le_sup_right, ← exc,
    A.rk_K' pu.le (thin.trans ((inv_le_one_of_one_le₀ A.one_le_R).trans A.one_le_R)), sub_sub_cancel, sup_sup_distrib_right, ← exc] at b
  simp only [sup_comm _ (A.K' u g)] at b
  refine (excess_triangle₄ ..).trans ((add_le_add e b.le).trans ?_)
  grw [a, ← add_mul]; gcongr; linarith [P.δ_le', P.gap 14 15, P.gap 14 20, P.pos 14]

private theorem far_thin (far : A.R ^ 7 ≤ exp ξ) : A.R ^ 6 ≤ A.R⁻¹ * exp ξ := by rwa [le_inv_mul_iff₀ A.R_pos, ← pow_succ']

theorem Zeros.rk_le (d : P.Deep F τ X) (le : X ≤ P.B.sections) (t : ht X ≤ 2 * (A.R ^ 4 * exp (-A.t))) (far : A.R ^ 7 ≤ exp ξ) (f : F ≤ ξ) :
    Nearly (onBand Z ξ) (P.x ^ 18) fun z => A.w * rk X ≤ surplus (A.Y z) τ + P.x ^ 18 := by
  refine P.nearly_of_sees le_rfl (far_thin far) fun ξ' k s l m h => (h.exists_le (h.sum_mean (fun g => average D l (exp (ξ' - A.t)) (m g)) τ).le).imp fun g e => ?_
  have := h.sees.probe.mass_pos
  linarith [h.sees'.rk_le le (h.deep d (f.trans k)) (by grw [t, h.far, ← mul_assoc, ← mul_assoc]; gcongr ?_ * _ * _; nlinarith [P.δ_pos, P.δ_small]),
    surplus_le_dist (average D l (exp (ξ' - A.t)) (m g)) (A.Y g) τ, h.near g, P.δ_mul, P.δ_le', P.gap 18 19, P.gap 18 20, P.pos 18]

theorem le_rk {Q : ℝ → L.Sub Unit} (c : P.B.IsChain (A.R ^ 4 * exp (-A.t)) (3 * P.δ) Q) (d : ∀ τ ∈ Icc (-P.B.top) P.B.top, P.Deep F τ (Q τ))
    (t : τ ∈ Icc (-P.B.top) P.B.top) (far : A.R ^ 7 ≤ exp ξ) (f : F ≤ ξ) : Nearly (onBand Z ξ) (P.x ^ 18) fun z =>
      surplus (A.Y z) τ ≤ A.w * rk (trim (A.R ^ 4 * exp (-A.t)) (P.B.sections ⊓ Q τ)) + P.x ^ 18 := by
  refine P.nearly_of_sees le_rfl (far_thin far) fun ξ' k s l m h => (h.exists_le (h.sum_mean (fun g => average D l (exp (ξ' - A.t)) (m g)) τ).ge).imp fun g e => ?_
  linarith [h.sees'.le_rk c (fun τ t => h.deep (d τ t) (f.trans k)) h.far t, surplus_le_dist (A.Y g) (average D l (exp (ξ' - A.t)) (m g)) τ,
    (dist_comm ..).trans_le (h.near g), P.δ_mul, P.δ_le', P.gap 18 19, P.gap 18 20, P.pos 18]

variable (P) in
theorem ends (far : A.R ^ 7 ≤ exp ξ) : Nearly (onBand Z ξ) (P.x ^ 18) fun z => ∀ τ ∉ Ioo (-P.B.top) P.B.top, |surplus (A.Y z) τ - κ τ| ≤ P.x ^ 18 := by
  refine P.nearly_of_sees le_rfl (far_thin far) fun ξ' k s l m h => ?_
  obtain ⟨g⟩ := h.nonempty.to_subtype
  refine ⟨g, fun τ n => ?_⟩
  have := mul_pos (pow_pos P.δ_pos 2) A.w_pos
  have : P.δ ^ 2 * A.w ≤ P.x ^ 19 := le_trans (by gcongr; nlinarith [P.δ_pos, P.δ_small]) P.δ_mul
  have : P.δ + P.δ ^ 2 * A.w ≤ P.x ^ 18 := by linarith [P.δ_le', P.gap 18 19, P.gap 18 20, P.pos 18]
  have near := h.near g
  set y := average D l (exp (ξ' - A.t)) (m g)
  have a := surplus_le_dist y (A.Y g) τ; have b := surplus_le_dist (A.Y g) y τ
  rw [dist_comm] at b; rw [mem_Ioo, not_and_or, not_lt, not_lt] at n
  obtain n | n := n
  · have c : surplus y (τ - P.δ ^ 2 * A.w) = _ := h.sees.surplus_low g (by linarith)
    have d : -τ ≤ surplus y τ := by linarith [Motives.Values.surplus_le_add y (a := τ - P.δ ^ 2 * A.w) (b := τ) (by linarith)]
    rw [P.counts.low n, abs_le]; constructor <;> linarith [Motives.Values.surplus_anti y (a := τ - P.δ ^ 2 * A.w) (b := τ) (by linarith)]
  · have c : surplus y (τ + P.δ ^ 2 * A.w) = _ := h.sees.surplus_high g (by linarith)
    rw [P.counts.high n, abs_le]; constructor <;>
      linarith [Motives.Values.surplus_le_add y (b := τ + P.δ ^ 2 * A.w) (a := τ) (by linarith), Motives.Values.surplus_nonneg y τ]

end GaussianFoundations.SlidingFunctions.Cells.Probed
