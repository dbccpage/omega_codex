import Gln.GaussianModel.SteinbergForms.Canonical.GaussPointTypes.MaximumPrinciple
import Gln.GaussianModel.SteinbergForms.Sheets.ZeroEstimates.HarnackHolomorphic
import Gln.GaussianModel.SteinbergForms.Sheets.ZeroEstimates.ThickSets

noncomputable section
namespace SteinbergForms.Canonical.Types
open GaussianFoundations Maass RankTwoForms SteinbergRankThree Filter Topology Polynomial SteinbergForms.Filling.Chow SteinbergForms.Sheets
open SteinbergRankThree.Half (Cl)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Roots ell_gt ell_gt_zero ell_inv_lt)
open SteinbergForms.Leaf.Roots (unity)
open SteinbergForms.Sheets.Zeros (half)

variable [SteinbergRankThree.Datum] {k m j : ℕ} {x y : Roots Cl} {u : ℚ_[ℓ]} {M M' ρ : ℝ}

theorem radius_pos (M) : 0 < radius M := by have := ell_gt_zero; unfold radius; positivity
theorem strictAnti_radius : StrictAnti radius := fun _ _ l => by simpa [radius, Real.rpow_lt_rpow_left_iff ell_gt]
theorem radius_nat (j : ℕ) : radius j = (ℓ : ℝ)⁻¹ ^ ℓ ^ j := by
  rw [radius, Real.rpow_neg (by simp), Real.rpow_natCast, ← Nat.cast_pow, Real.rpow_natCast, inv_pow]
theorem radius_lt (h : 0 ≤ M) : radius M < half := (strictAnti_radius.antitone h).trans_lt (Real.rpow_lt_rpow_of_exponent_lt ell_gt (by norm_num))
theorem half_lt_one : half < 1 := Real.rpow_lt_one_of_one_lt_of_neg ell_gt (by norm_num)

theorem norm_le_radius (h : ‖x 1 - 1‖ ≤ (ℓ : ℝ)⁻¹) (l : ‖u‖ ≤ 1) (j : ℕ) : ‖(ℓ : ℚ_[ℓ]) ^ j • u • x‖ ≤ radius j := by
  rw [norm_graph_le (j := j) (by simp), radius_nat]; gcongr
  exact (le_max_left ..).trans ((Roots.max_norm _).ge.trans (max_le ((x.norm_mono (by simpa)).trans h) le_rfl))

theorem unity_one : ‖(unity : Roots Cl) 1 - 1‖ ≤ (ℓ : ℝ)⁻¹ := by simp [Roots.unity_eq_one.2]
theorem norm_graph (l : ‖u‖ ≤ 1) : ‖u • (unity : Roots Cl)‖ ≤ radius 0 := by simpa using norm_le_radius unity_one l 0

theorem norm_near (l : ‖u‖ ≤ 1) (p : 0 ≤ M) (h : ‖y - u • unity‖ ≤ radius M) : ‖y‖ ≤ radius 0 := by
  simpa using Leaf.norm_add_le' (h.trans (strictAnti_radius.antitone p)) (norm_graph l)

def gap (m : ℕ) (y : Roots Cl) : ℝ := ‖level m y - level m unity‖

theorem level_sub (k) (x y : Roots Cl) : ‖level k x - level k y‖ = ‖level k (x - y) - 1‖ := (Roots.norm_sub_apply ..).symm

theorem gap_le (h : ‖y - unity‖ ≤ radius M) (l : j + m ≤ M) : gap m y ≤ (ℓ : ℝ)⁻¹ ^ (j + 1) := by
  replace h := h.trans (strictAnti_radius.antitone ((Nat.cast_add j m).trans_le l))
  rw [radius_nat] at h
  have a := le_of_pow_le_pow_left₀ (by simp) (by positivity) ((le_max_left ..).trans ((max_norm_level (j + m) (y - unity)).le.trans (max_le h le_rfl)))
  have b := (y - unity).norm_apply_mul_le a j
  rw [pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by simp), one_pow, one_mul, ← pow_add] at b
  exact (level_sub ..).trans_le (b.trans (mul_le_mul_of_nonneg_left a (by positivity)))

def graph (m a : ℕ) : ℚ_[ℓ] := 1 + ℓ ^ m * a

theorem graph_near (m a) : ‖graph m a - 1‖ ≤ (ℓ : ℝ)⁻¹ ^ m := by
  simpa [graph] using mul_le_of_le_one_right (a := (ℓ : ℝ)⁻¹ ^ m) (by positivity) (IsUltrametricDist.norm_natCast_le_one ℚ_[ℓ] a)

theorem norm_unit [NeZero m] (h : ‖u - 1‖ ≤ (ℓ : ℝ)⁻¹ ^ m) : ‖u‖ = 1 :=
  (Leaf.norm_eq_of_lt (h.trans_lt (norm_one (α := ℚ_[ℓ]) ▸ pow_lt_one₀ (by positivity) ell_inv_lt (NeZero.ne m)))).trans norm_one

theorem exists_graph (h : gap m y < (ℓ : ℝ)⁻¹ ^ (j + 1)) : ∃ a : Fin (ℓ ^ j), ‖y - graph m a • unity‖ ≤ radius (j + m) := by
  have p := ell_gt_zero
  obtain ⟨x, e, l⟩ : ∃ x : Roots Cl, y = unity + (ℓ : ℚ_[ℓ]) ^ m • x ∧ ‖x 1 - 1‖ < (ℓ : ℝ)⁻¹ ^ (j + 1) :=
    ⟨(ℓ : ℚ_[ℓ])⁻¹ ^ m • (y - unity), by simp, by rwa [Roots.smul_apply, mul_one, Roots.norm_sub_apply]⟩
  have l1 := l.trans_le (pow_le_of_le_one (by positivity) ell_inv_lt.le j.succ_ne_zero)
  have c : ‖Roots.log ((ℓ : ℚ_[ℓ])⁻¹ ^ j • x)‖ < (ℓ : ℝ)⁻¹ := by
    rw [map_smul, norm_smul, Roots.norm_log l1]
    exact (mul_lt_mul_of_pos_left l (by simp [p])).trans_eq (by simp [pow_succ])
  obtain ⟨w, lw, nw⟩ := Roots.exists_log c
  replace nw := nw.trans_lt c
  have z : Roots.log (x - (ℓ : ℚ_[ℓ]) ^ j • w) = 0 := by simp [lw]
  have one := Roots.norm_log (x := x - (ℓ : ℚ_[ℓ]) ^ j • w) (by
    rw [Roots.norm_sub_apply]
    exact (ultra _ 1 _).trans_lt (max_lt l1 ((norm_sub_rev ..).trans_lt ((w.norm_mono (by simpa using pow_le_one₀ (n := j) (by positivity) ell_inv_lt.le)).trans_lt nw))))
  obtain ⟨v, ev⟩ := Roots.log_eq_zero.1 z
  rw [z, norm_zero, eq_comm, norm_sub_eq_zero_iff, ev, Roots.smul_apply, mul_one, Roots.unity_eq_one] at one
  obtain ⟨v, rfl⟩ : ∃ w : ℤ_[ℓ], ↑w = v := ⟨⟨v, one⟩, rfl⟩
  obtain ⟨t, et⟩ := Ideal.mem_span_singleton.1 (v.appr_spec j)
  refine ⟨⟨_, v.appr_lt j⟩, ?_⟩
  have k := Leaf.norm_add_le' (norm_le_radius nw.le (norm_one (α := ℚ_[ℓ])).le (j + m)) (norm_le_radius unity_one (u := t) t.2 (j + m))
  replace et : (v : ℚ_[ℓ]) - v.appr j = ℓ ^ j * t := by simpa using congrArg ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) et
  rw [Nat.cast_add] at k
  refine le_of_eq_of_le (congrArg _ ?_) k
  unfold graph
  linear_combination (norm := module) e + (ℓ : ℚ_[ℓ]) ^ m • ev + ((ℓ : ℚ_[ℓ]) ^ m * et) • (unity : Roots Cl)

theorem gap_smul [NeZero m] (h : ‖u - 1‖ ≤ (ℓ : ℝ)⁻¹ ^ m) (y) : gap m (u • y) = gap m y := by
  have e : level m (u • unity) = level m unity := norm_sub_eq_zero_iff.1 <| by
    rw [level_sub, show u • unity - unity = (u - 1) • (unity : Roots Cl) by module, norm_sub_eq_zero_iff]
    grw [level, Roots.smul_apply, Roots.unity_eq_one, norm_mul, h]; simp
  rw [gap, gap, level_sub m y, ← e, level_sub, ← smul_sub]
  exact le_antisymm ((y - unity).norm_mono (by simp [norm_unit h])) ((y - unity).norm_mono (by simp [norm_unit h]))

theorem eventually_level (p : 0 < ρ) : ∀ᶠ k in atTop, ∃ R > 0, R ^ ℓ ^ k = ρ ∧
    ∀ x y, (‖x - y‖ ≤ ρ → ‖level k x - level k y‖ ≤ R) ∧ (ρ ≤ ‖x - y‖ → R ≤ ‖level k x - level k y‖) := by
  filter_upwards [eventually_tiny p] with k l
  have e := Real.rpow_inv_natCast_pow p.le (n := ℓ ^ k) (by simp)
  refine ⟨_, by positivity, e, fun x y => ?_⟩
  have := max_norm_level k (x - y)
  rw [← level_sub] at this
  constructor <;> refine fun h => le_of_pow_le_pow_left₀ (n := ℓ ^ k) (by simp) (by positivity) ?_ <;> rw [e]
  · exact (le_max_left ..).trans (this.trans_le (max_le h l.le))
  · exact (le_max_iff.1 ((le_max_of_le_left h).trans this.ge)).resolve_right l.not_ge

abbrev Disc := {y : Roots Cl // ‖y‖ ≤ half}

abbrev polys (k : ℕ) : Subalgebra Cl (Disc → Cl) := Algebra.adjoin Cl {fun y => level k y.1}

open Classical in
def toDisc (y : Roots Cl) : Disc := if h : ‖y‖ ≤ half then ⟨y, h⟩ else ⟨0, by simp [Zeros.pos_half.le]⟩

theorem coe_toDisc (h : ‖y‖ ≤ half) : (toDisc y).1 = y := by simp [toDisc, h]

variable {K : Lin} [Tensor K] [ValuedField K] {𝒦 : Ultrafilter ℕ} {P P' : Power K 𝒦} {F : Sheets.Fibre P} {F' : Sheets.Fibre P'}

theorem coe_toDisc_pt (h : ‖u‖ = 1) (i) : (toDisc (u • F.pt i)).1 = u • F.pt i :=
  coe_toDisc ((norm_unit_smul h _).trans_le ((Zeros.le_half (norm_nonneg _)).2 (F.small i)))

set_option maxHeartbeats 400000 in
theorem circles [NeZero m] (c : F'.OnCircle M') (p : 0 ≤ M') (l : M' ≤ j + m) : ∀ᶠ k in atTop, ∀ φ A, HasFlatMinorants (polys k) (weak (polys k)) φ → φ ≤ 0 →
    (∀ a : Fin (ℓ ^ j), ∀ᶠ i in P'.inner k, φ (toDisc (graph m a • F'.pt (k, i))) ≤ A) →
      ∀ y, ∀ b ≤ j, gap m y.1 ≤ (ℓ : ℝ)⁻¹ ^ (b + 2) → j * φ y ≤ b * A := by
  filter_upwards [eventually_level (radius_pos M'), eventually_level (radius_pos 0), eventually_level_onto Zeros.pos_half half_lt_one, eventually_ge_atTop m]
    with k ⟨R', p', e', h'⟩ ⟨R, p0, e0, h0⟩ onto mk φ A sub neg le y b bj near
  obtain ⟨π, -, -, e, -⟩ := Zeros.exists_param k
  replace e : ‖π * π‖ ^ ℓ ^ k = half := by rw [norm_mul, mul_pow, e, Zeros.half_eq]
  generalize π * π = π at e
  have eR : ‖π * π‖ = R := (pow_left_inj₀ (norm_nonneg _) p0.le (n := ℓ ^ k) (by simp)).1 <| by
    rw [e0, norm_mul, mul_pow, e, half, radius, ← Real.rpow_add ell_gt_zero]; norm_num
  have lt {R M} (p : 0 ≤ M) (h : R ^ ℓ ^ k = radius M) : R < ‖π‖ := lt_of_pow_lt_pow_left₀ (ℓ ^ k) (norm_nonneg _) (h ▸ e ▸ radius_lt p)
  replace onto (x) (h : ‖x - 1‖ ≤ ‖π‖) : ∃ y : Disc, level k y.1 = x := by
    obtain ⟨y, a, b⟩ := onto x (show ‖x - 1‖ ^ ℓ ^ k ≤ half by grw [h, e])
    exact ⟨⟨y, a⟩, b⟩
  replace h0 (y) (h : ‖y‖ ≤ radius 0) : ‖level k y - 1‖ ≤ R := by simpa [level] using (h0 y 0).1 (by simpa)
  have unit (a) := norm_unit (graph_near m a)
  have outer : Often (fun y : Disc => level k y.1) φ 1 R 0 := fun n => by
    obtain ⟨ω, a, d⟩ := Circles.exists_residues
    have s (i : Fin n) : ‖1 + π * π * ω i - 1‖ ≤ R := by grw [add_sub_cancel_left, norm_mul, a, eR, mul_one]
    choose y e using fun i => onto _ ((s i).trans (lt le_rfl e0).le)
    refine ⟨y, fun i => ⟨by simpa only [e] using s i, neg _⟩, fun i i' n => ?_⟩
    simp only [e]
    grw [add_sub_add_left_eq_sub, ← mul_sub, norm_mul, ← show 1 ≤ ‖ω i - ω i'‖ from d (Fin.val_injective.ne n), eR, mul_one]
  have inner (a : Fin (ℓ ^ j)) : Often (fun y : Disc => level k y.1) φ (level k (graph m a • unity)) R' A := by
    refine often_of_filter (l := (P'.inner k : Filter P'.J)) (fun i => toDisc (graph m a • F'.pt (k, i))) ((le a).mono fun i l => ⟨(h' ..).1 ?_, l⟩)
      fun b => (c.spread k (F'.pt (k, b))).mono fun i l => (h' ..).2 ?_ <;> simp only [coe_toDisc_pt (unit a), ← smul_sub, norm_unit_smul (unit a)]
    exacts [c.near _, l]
  have pow (y) : level k y ^ ℓ ^ (k - m) = level m y := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' mk
    simp [level, ← Roots.apply_nat_mul, pow_add]
  have back (j : ℕ) (z : Cl) (h : ‖z ^ ℓ ^ (k - m) - level m unity‖ ≤ ‖(ℓ : Cl) ^ (j + 2)‖) :
      ∃ y, level k y = z ∧ ∃ a : Fin (ℓ ^ j), ‖y - graph m a • unity‖ ≤ radius (j + m) := by
    rw [norm_pow, Roots.norm_ell] at h
    have root (n : ℕ) (h : ‖z ^ ℓ ^ n - 1‖ < 1) : ‖z - 1‖ < 1 := by
      induction n with
      | zero => simpa using h
      | succ n i => exact i (Roots.norm_root_lt (by rwa [← pow_mul]))
    obtain ⟨y, rfl⟩ := exists_level k (root _ ((ultra _ (level m unity) 1).trans_lt
      (max_lt (h.trans_lt (pow_lt_one₀ (by positivity) ell_inv_lt (by simp))) (Roots.norm_apply_sub_one_lt ..))))
    rw [pow] at h
    exact ⟨y, rfl, exists_graph (h.trans_lt (pow_lt_pow_right_of_lt_one₀ (inv_pos.2 ell_gt_zero) ell_inv_lt (by simp)))⟩
  have p1 := ell_gt_zero
  suffices ∀ ε > 0, j * φ y ≤ b * A + 2 * j * ε from
    ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) 0 _ (by simp))) (eventually_nhdsWithin_of_forall this)
  intro ε ε0
  obtain ⟨f, κ, κ0, up, low⟩ := exists_poly (ι := Option (Fin (ℓ ^ j))) sub (by simp [level]) onto (o := (·.elim 1 fun a => level k (graph m a • unity)))
    (R := (·.elim R fun _ => R')) (s := (·.elim 0 fun _ => A)) (Option.forall.2 ⟨by simp, fun a => (h0 _ (norm_graph (unit a).le)).trans (lt le_rfl e0).le⟩)
    (Option.forall.2 ⟨⟨p0, lt le_rfl e0⟩, fun _ => ⟨p', lt p e'⟩⟩) (Option.forall.2 ⟨outer, inner⟩) y ε0
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' bj
  simp only [Option.forall, Option.elim] at up
  have small (n) : ‖(ℓ : Cl) ^ n‖ ≤ 1 := by rw [norm_pow, Roots.norm_ell]; exact pow_le_one₀ (by positivity) ell_inv_lt.le
  have key : ‖f.eval (level k y.1)‖ ^ (a + b) ≤ ((ℓ : ℝ) ^ ((0 + ε) * κ)) ^ a * ((ℓ : ℝ) ^ ((A + ε) * κ)) ^ b := by
    refine le_on_tree (o := level m unity) (q := ℓ ^ (k - m)) (Nat.pos_of_ne_zero (by simp)) ⟨by simp [level], small (0 + 2), small (a + b + 2)⟩
      (by positivity) (by positivity) (fun z h => ?_) (fun z h => ?_) (by simp [level]) ?_
    · obtain ⟨y, rfl, a, h⟩ := back 0 z h
      exact up.1 (level k y) (h0 y (norm_near (unit a).le (by positivity) h))
    · obtain ⟨y, rfl, a, h⟩ := back (a + b) z h
      exact up.2 a (level k y) ((h' y (graph m a • unity)).1 (h.trans (strictAnti_radius.antitone l)))
    · unfold gap at near; grw [pow, near]; simp only [norm_pow, Roots.norm_ell]; apply le_of_eq; ring
  replace key := (pow_le_pow_left₀ (by positivity) low _).trans key
  simp only [← Real.rpow_mul_natCast p1.le, ← Real.rpow_add p1, Real.rpow_le_rpow_left_iff ell_gt] at key
  push_cast at key ⊢
  exact le_of_mul_le_mul_right (by linarith) κ0

end SteinbergForms.Canonical.Types
