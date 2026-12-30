import Gln.GaussianModel.RankTwo.Arithmetic.Sampling.ClassConvolution
import Gln.GaussianModel.RankTwo.Arithmetic.Sampling.TwistedCorrelation

noncomputable section
namespace RankTwoForms.Arithmetic
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Zeros Filter Topology MeasureTheory Set

variable {L : Lin} [World L] {Θ : Integers.Theta L} {Z : Flow} (N : Cover Θ Z) {b : RayPrime → ℝ} {Λ η ε : ℝ} {Fr : RayPrime → Z} {d : ℕ}

namespace Sampling

def still (z : Z) : Z := z * (N.leg (N.posn z).lift)⁻¹

@[simp] theorem position_still_eq_zero_zero (z) : N.posn (still N z) = (0, 0, (N.posn z).2.2) := by
  rw [still, N.toLogPosition_mul, N.toLogPosition_inv, position_leg_lift]; ext <;> simp

theorem still_mem (z) : still N z ∈ Z.ker := Z.mem_ker.2 (by rw [← N.toLogPosition_fst, position_still_eq_zero_zero])

theorem still_conj (g z : Z) : still N (g * z * g⁻¹) = g * still N z * g⁻¹ := by simp [still, ← leg_neg, mul_assoc, N.leg_comm]

theorem still_mul (main : ∀ x, N.leg x = N.leg (x.1, x.2.1, 0)) {g c} (e : N.posn g = (0, 0, c)) (z) : still N (g * z) = g * still N z := by
  rw [still, still, main, main (Posn.lift (N.posn z))]; simp [e, mul_assoc]

theorem continuousAt_still {z} (l : ‖(N.posn z).2.1‖ < 2⁻¹) : ContinuousAt (still N) z := by
  have : ContinuousAt Posn.lift (N.posn z) := continuousAt_fst.prodMk <| .prodMk (continuousAt_pi.2 fun i => continuousAt_subtype_val.comp <|
    (AddCircle.continuousAt_equivIco 1 _ fun e => ((norm_le_pi_norm _ i).trans_lt l).ne (by
      rw [e, AddCircle.coe_neg, norm_neg]; simpa using AddCircle.norm_half_period_eq 1)).comp (f := fun x : Posn => x.2.1 i) (by fun_prop))
    ((continuous_of_discreteTopology (f := RayClass.lift)).comp continuous_snd.snd).continuousAt
  exact continuousAt_id.mul (N.continuous_leg.continuousAt.comp (this.comp N.continuous_toLogPosition.continuousAt)).inv

theorem exists_mean_lt (main : ∀ x, N.leg x = N.leg (x.1, x.2.1, 0)) {I α : Type} {l : Filter I} {s : I → RayClass → Finset α} {β : α → ℝ} {θ : α → Z}
    {q : I → RayClass → ℝ} {r : I → ℝ} {C R δ} (cls : ∀ n c, ∀ p ∈ s n c, (N.posn (θ p)).2.2 = c) (pos : 0 < δ) (le : ∀ n c, δ ≤ q n c)
    (small : ∀ σ : URep Z, σ.Irreducible → ∀ᶠ n in l, ∑ c, ‖∑ p ∈ s n c, β p * σ.char (still N (θ p))‖ ^ 2 / q n c ≤ r n * σ.dim ^ 2)
    (bdd : ∀ n c, ∑ p ∈ s n c, |β p| ≤ C) {f : Z → EuclideanSpace ℝ (Fin d)} (c : Continuous f) (one : ∀ g, ‖f g‖ ≤ 1) (e : 0 < ε) :
    ∀ᶠ n in l, r n ∈ Icc 0 R → ∀ D : RayClass → ℝ, (∑ c, q n c) / 4 + r n + ε < ∑ c, D c →
      ∃ c y, N.posn y = (0, 0, -c) ∧ ‖∑ p ∈ s n c, β p • ∫ k, f (k * still N (θ p) * k.1⁻¹ * y) ∂haar Z‖ < D c := by
  let χ (z : Z.ker) := max 0 (4⁻¹ - ‖(N.posn z).2‖)
  have c' : Continuous χ := by fun_prop
  have p n c := pos.trans_le (le n c)
  have supp : tsupport χ ⊆ {z | ‖(N.posn z).2‖ ≤ 4⁻¹} :=
    closure_minimal (fun z n => le_of_lt (a := ‖(N.posn z).2‖) (by simpa [χ] using n)) (isClosed_le (by fun_prop) continuous_const)
  have cont : Continuous fun z => χ z • f (still N z) := continuous_of_tsupport fun z m => c'.continuousAt.smul <| c.continuousAt.comp <|
    (continuousAt_still N ((le_of_max_le_left (supp (tsupport_smul_subset_left _ _ m))).trans_lt (by norm_num))).comp continuousAt_subtype_val
  refine (sum_sq_le (s := s) (β := fun n c p => (√(q n c))⁻¹ * β p) (θ := fun p => ⟨_, still_mem N (θ p)⟩) (r := r) (R := R) (C := (√δ)⁻¹ * C)
    (fun σ i => (small σ i).mono fun n h => ?_) (fun n c => ?_) cont c' (by simp [χ]) (fun z => ?_) e).mono fun n h m D lt => ?_
  · have := i.dim_pos
    refine le_of_eq_of_le ?_ ((Finset.sum_div ..).ge.trans ((div_le_iff₀ (by positivity)).2 h))
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [scalar, mul_assoc, ← Finset.mul_sum, div_pow, mul_pow, (p n c).le]; ring
  · simp only [abs_mul, ← Finset.mul_sum]; grw [abs_of_nonneg (by positivity), ← le, bdd]
  · grw [norm_smul_of_nonneg (le_max_left ..), one, mul_one]
  by_contra! no
  refine lt.not_ge ?_
  grw [add_assoc, ← h m (fun c => (√(q n c))⁻¹ * max (D c) 0) (fun _ => by dsimp; positivity) fun c => ?_, Finset.sum_div, ← Finset.sum_add_distrib]
  · refine Finset.sum_le_sum fun c _ => (le_max_left _ 0).trans ?_
    have := p n c
    rw [mul_pow, inv_pow, Real.sq_sqrt this.le]; field_simp; linarith [sq_nonneg (q n c - 2 * max (D c) 0)]
  obtain ⟨τ, e⟩ := N.position_surjective (0, 0, c)
  have m : τ ∈ Z.ker := Z.mem_ker.2 (by rw [← N.toLogPosition_fst, e])
  refine ⟨⟨τ, m⟩, fun g => ?_⟩
  obtain z | z := (le_max_left .. : 0 ≤ χ (⟨τ, m⟩ * g)).eq_or_lt'
  · exact (mul_eq_zero_of_right _ z).trans_le (norm_nonneg _)
  have cl : (N.posn g).2.2 = -c := eq_neg_of_add_eq_zero_right <| by_contra fun n => by simp [χ, e, Prod.norm_def, RayClass.norm_eq, n] at z
  grw [max_le (no c (still N g) (by simp [cl])) (norm_nonneg _), mul_right_comm, ← norm_smul_of_nonneg (by positivity), Finset.smul_sum]
  refine (congrArg _ (Finset.sum_congr rfl fun p i => ?_)).le
  rw [smul_smul, mul_right_comm, mul_smul, ← integral_smul]
  congr 2 with k : 1
  have : N.posn (k * still N (θ p) * k.1⁻¹) = (0, 0, c) := by simp [cls n c p i]
  simp only [χ, Subgroup.coe_mul, Subgroup.coe_inv, still_mul N main this, N.toLogPosition_mul _ g, this, e]

def size (b : RayPrime → ℝ) (Λ : ℝ) (p : RayPrime) : ℝ := Real.log p / p * if |b p| ≤ Λ then b p ^ 2 else |b p|
def tail (b : RayPrime → ℝ) (Λ : ℝ) (p : RayPrime) : ℝ := Real.log p / p * if |b p| ≤ Λ then 0 else |b p|

theorem tail_nonneg (p) : 0 ≤ tail b Λ p := by unfold tail; positivity
theorem tail_le_size (p) : tail b Λ p ≤ size b Λ p := by unfold tail size; gcongr; split <;> simp [sq_nonneg]

theorem norm_sum_le_size (a : RayPrime → ℂ) (s : Finset _) :
    ‖∑ p ∈ s with |b p| ≤ Λ, (Real.log p / p * b p : ℝ) * a p‖ ^ 2 ≤ (∑ p ∈ s, Real.log p / p * ‖a p‖ ^ 2) * ∑ p ∈ s, size b Λ p := by
  grw [Finset.sum_filter, norm_sum_le]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => by positivity) (fun p _ => (tail_nonneg p).trans (tail_le_size p)) fun p _ => ?_
  unfold size; split_ifs
  · rw [norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]; linarith
  · rw [norm_zero, zero_pow two_ne_zero]; positivity

theorem norm_sum_le_add {a : RayPrime → ℂ} {d} (h : ∀ p, ‖a p‖ ≤ d) (s : Finset _) : ‖∑ p ∈ s with |b p| ≤ Λ, (Real.log p / p * b p : ℝ) * a p‖ ≤
    ‖∑ p ∈ s, (Real.log p / p * b p : ℝ) * a p‖ + (∑ p ∈ s, tail b Λ p) * d := by
  refine (norm_le_insert' ..).trans (add_le_add le_rfl ?_)
  rw [Finset.sum_filter, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun p _ => ?_
  unfold tail; split_ifs; simp
  grw [zero_sub, norm_neg, norm_mul, h, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (weight_pos p)]

end Sampling
open Sampling

variable [Sheaves L] [Places L] {N} (F : AreClasses N Fr) {θ : AddChar LogLeg Circle} (phase : Continuous θ) (sq : BoundedSquares b)
  (no : ¬CorrelatesWithTrace Θ fun p => b p * θ p.leg.log) (h : η ∈ Ioc 0 1) (e : 0 < ε) (u : Fin datum.d → ℝ)
include F phase sq no h e

theorem AreClasses.scalar_le {σ : URep Z} (irr : σ.Irreducible) : ∀ᶠ P in atTop,
    ∑ c : RayClass, ‖∑ p ∈ primesAt η (P, u, c.lift) with |b p| ≤ Λ, (Real.log p / p * b p : ℝ) * σ.char (still N (Fr p))‖ ^ 2 /
      (∑ p ∈ primesAt η (P, u, c.lift), size b Λ p + ε) ≤
        (∑ c : RayClass, (∑ p ∈ primesAt η (P, u, c.lift), tail b Λ p + ε) + (η ^ (datum.d + 1) + ε) / 9) * σ.dim ^ 2 := by
  have d : (1 : ℝ) ≤ σ.dim := mod_cast irr.dim_pos
  have := h.1
  have pos (s : Finset _) : 0 < ∑ p ∈ s, tail b Λ p + ε := by unfold tail; positivity
  have le (s : Finset _) : ∑ p ∈ s, tail b Λ p + ε ≤ ∑ p ∈ s, size b Λ p + ε := by grw [Finset.sum_le_sum fun p _ => tail_le_size p]
  obtain ⟨ψ, c, eq⟩ := exists_scalar N irr
  obtain two | three := le_or_gt σ.dim 2
  · have t (j : RayClass) : Tendsto (fun P => ∑ p ∈ primesAt η (P, u, j.lift), (Real.log p / p * b p : ℝ) * σ.char (still N (Fr p))) atTop (𝓝 0) :=
      (F.cancels irr (by simpa [BoundedSquares] using sq) no two (ψ := (θ * ψ)⁻¹) ((phase.mul c).comp continuous_neg) h u j).congr fun P =>
        Finset.sum_congr rfl fun p _ => by simp [still, ← leg_neg, F.posn, URep.char, eq, AddChar.map_neg_eq_inv]; field_simp
    filter_upwards [eventually_all.2 fun j => NormedAddGroup.tendsto_nhds_zero.1 (t j) ε e] with P l
    grw [← le_add_of_nonneg_right (b := _ / 9) (by positivity), Finset.sum_mul]
    refine Finset.sum_le_sum fun c _ => (div_le_iff₀ ((pos _).trans_le (le _))).2 ?_
    have := pos (primesAt η (P, u, c.lift))
    grw [← le, (norm_sum_le_add (fun p => σ.norm_char_le (still N (Fr p))) _).trans (add_le_add ((l c).le.trans (le_mul_of_one_le_right e.le d)) le_rfl)]
    linarith
  · filter_upwards [F.sum_cube irr h.1 e u] with P l
    grw [← Finset.sum_nonneg (s := .univ) fun (c : RayClass) _ => (pos (primesAt η (P, u, c.lift))).le, ← show (3 : ℝ) ≤ σ.dim from mod_cast three]
    refine (Finset.sum_le_sum fun c _ => (div_le_iff₀ ((pos _).trans_le (le _))).2 ?_).trans (l.trans (by linarith))
    grw [norm_sum_le_size fun p => σ.char (still N (Fr p)), ← e.le]
    simp [still, ← leg_neg, URep.char, eq]

theorem AreClasses.mean_lt {f : Z → EuclideanSpace ℝ (Fin d)} (c : Continuous f) (one : ∀ g, ‖f g‖ ≤ 1) : ∀ᶠ P in atTop, ∀ D : RayClass → ℝ,
    ∑ c : RayClass, ∑ p ∈ primesAt η (P, u, c.lift), (size b Λ p / 4 + tail b Λ p) + η ^ (datum.d + 1) / 9 + ε ≤ ∑ c, D c → ∃ c y, N.posn y = (0, 0, -c) ∧
      ‖∑ p ∈ primesAt η (P, u, c.lift) with |b p| ≤ Λ, (Real.log p / p * b p) • ∫ k, f (k * still N (Fr p) * k.1⁻¹ * y) ∂haar Z‖ < D c := by
  have ⟨C, bdd⟩ := sq
  obtain ⟨δ, p, lt⟩ := exists_pos_mul_lt e (5 / 4 * Fintype.card RayClass + 10 / 9)
  filter_upwards [bdd, exists_mean_lt N F.main (fun _ _ p m => F.posn p ▸ cls_eq_iff.1 (mem_primesAt.1 (Finset.mem_filter.1 m).1).2.2) p
    (fun _ _ => le_add_of_nonneg_left (Finset.sum_nonneg fun p _ => (tail_nonneg p).trans (tail_le_size p)))
    (fun _ => F.scalar_le (Λ := Λ) phase sq no h p u) (C := fldDeg * Real.log 4 * Real.exp η * |Λ|)
    (R := ∑ _ : RayClass, (C + fldDeg * Real.log 4 * Real.exp 1 + δ) + (η ^ (datum.d + 1) + δ) / 9) (fun P c => by
      grw [← sum_primesIn_le η P, Finset.sum_mul, ← Finset.sum_le_sum_of_subset_of_nonneg (primesAt_subset (P := (P, u, c.lift))) fun _ _ _ => by positivity,
        Finset.sum_filter]
      gcongr with p
      split_ifs with l
      exacts [by grw [abs_mul, l, abs_of_pos (weight_pos p), ← le_abs_self], by positivity]) c one p] with P l k D le
  refine k ⟨by have := h.1; unfold tail; positivity, ?_⟩ D ?_; swap
  · simp only [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at le ⊢; linarith
  gcongr ∑ _, (?_ + _) + _
  grw [← l, ← sum_primesIn_le 1 P, ← Finset.sum_add_distrib,
    Finset.sum_le_sum_of_subset_of_nonneg (primesAt_subset.trans (primesIn_le_one h.2 _)) fun p _ _ => tail_nonneg p]
  refine Finset.sum_le_sum fun p _ => (mul_le_mul_of_nonneg_left ?_ (weight_pos p).le).trans_eq (mul_add_one ..)
  split_ifs <;> nlinarith [sq_abs (b p), sq_nonneg (|b p| - 1)]

end RankTwoForms.Arithmetic
