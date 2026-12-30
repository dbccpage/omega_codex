import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.FormalMaps
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.CoefficientFields

noncomputable section

namespace SteinbergForms.Deform

open MvPowerSeries Abelian SteinbergRankThree.Half Filter Topology IsUltrametricDist
open SteinbergRankThree.Datum (ℓ)
open scoped NNReal

variable [SteinbergRankThree.Datum] {ι κ : Type} {f g : MvPowerSeries ι Cl} {r s B B' : ℝ≥0} {𝕜 : Coef}

def GaussLe (r B : ℝ≥0) (f : MvPowerSeries ι Cl) : Prop := ∀ d, ‖coeff d f‖₊ * r ^ d.degree ≤ B

theorem nnnorm_sum_mul_le {α : Type*} {t : Finset α} {a : α → Cl} (h : ∀ i ∈ t, ‖a i‖₊ * r ≤ B) : ‖∑ i ∈ t, a i‖₊ * r ≤ B := by
  obtain rfl | p := eq_zero_or_pos r
  · simp
  simp only [← le_div_iff₀ p] at h ⊢; exact nnnorm_sum_le_of_forall_le h

namespace GaussLe

theorem mono (h : GaussLe r B f) (a : s ≤ r) (b : B ≤ B') : GaussLe s B' f := fun d => le_trans (by gcongr) ((h d).trans b)

theorem sum {α : Type*} {t : Finset α} {f : α → MvPowerSeries ι Cl} (h : ∀ i ∈ t, GaussLe r B (f i)) : GaussLe r B (∑ i ∈ t, f i) := fun d => by
  rw [map_sum]; exact nnnorm_sum_mul_le fun i m => h i m d

theorem add (a : GaussLe r B f) (b : GaussLe r B g) : GaussLe r B (f + g) := by
  simpa using sum (t := .univ) (f := ![f, g]) (r := r) (B := B) (by simp [a, b])

theorem neg (a : GaussLe r B f) : GaussLe r B (-f) := fun d => by simpa using a d

theorem sub (a : GaussLe r B f) (b : GaussLe r B g) : GaussLe r B (f - g) := sub_eq_add_neg f g ▸ a.add b.neg

theorem smul (a : GaussLe r B f) (c : Cl) : GaussLe r (‖c‖₊ * B) (c • f) := fun d => by
  rw [coeff_smul, nnnorm_mul, mul_assoc]; gcongr; exact a d

theorem mul (a : GaussLe r B f) (b : GaussLe r B' g) : GaussLe r (B * B') (f * g) := fun d => by
  classical
  rw [coeff_mul]; refine nnnorm_sum_mul_le fun p m => le_trans (le_of_eq ?_) (mul_le_mul' (a p.1) (b p.2))
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 m, map_add, nnnorm_mul]; ring

theorem const (c : Cl) : GaussLe r ‖c‖₊ (C c : MvPowerSeries ι Cl) := fun d => by
  classical
  rw [coeff_C]; split_ifs with h <;> simp [h]

theorem zero : GaussLe r B (0 : MvPowerSeries ι Cl) := fun d => by simp

end GaussLe

variable (ι) in
def Over (𝕜 : Coef) : Subring (MvPowerSeries ι Cl) where
  carrier := {f | ∀ d, coeff d f ∈ 𝕜}
  mul_mem' a b d := by classical rw [coeff_mul]; exact sum_mem fun p _ => mul_mem (a _) (b _)
  one_mem' d := by classical rw [coeff_one]; split_ifs <;> simp
  add_mem' a b d := add_mem (a d) (b d)
  zero_mem' _ := zero_mem _
  neg_mem' a d := neg_mem (a d)

theorem mem_over : f ∈ Over ι 𝕜 ↔ ∀ d, coeff d f ∈ 𝕜 := .rfl

theorem over_mono : Monotone (Over ι) := fun _ _ h _ a d => h (a d)

theorem eventually_over (h : ∃ 𝕜, f ∈ Over ι 𝕜) : ∀ᶠ 𝕜 in atTop, f ∈ Over ι 𝕜 := h.elim fun 𝕜 a => eventually_atTop.2 ⟨𝕜, fun _ l => over_mono l a⟩

variable (ι) in
def analytic : Subalgebra Cl (MvPowerSeries ι Cl) where
  carrier := {f | (∃ 𝕜, f ∈ Over ι 𝕜) ∧ ∀ r < 1, ∃ B, GaussLe r B f}
  mul_mem' a b := ⟨((eventually_over a.1).and (eventually_over b.1)).exists.imp fun _ h => mul_mem h.1 h.2, fun r l =>
    (a.2 r l).elim fun _ a => (b.2 r l).elim fun _ b => ⟨_, a.mul b⟩⟩
  add_mem' a b := ⟨((eventually_over a.1).and (eventually_over b.1)).exists.imp fun _ h => add_mem h.1 h.2, fun r l =>
    (a.2 r l).elim fun _ a => (b.2 r l).elim fun _ b => ⟨_, (a.mono le_rfl le_sup_left).add (b.mono le_rfl le_sup_right)⟩⟩
  algebraMap_mem' c := ⟨(Coef.eventually_mem c).exists.imp fun 𝕜 h d => by
    classical
    change coeff d (C c) ∈ 𝕜; rw [coeff_C]; split_ifs <;> simp [h], fun _ _ => ⟨_, .const c⟩⟩

theorem GaussLe.analytic (h : GaussLe 1 B f) (a : f ∈ Over ι 𝕜) : f ∈ analytic ι := ⟨⟨𝕜, a⟩, fun _ l => ⟨B, h.mono l.le le_rfl⟩⟩

theorem mem_analytic (a : f ∈ Over ι 𝕜) (h : ∀ d, ‖coeff d f‖₊ ≤ B * (1 + d.degree)) : f ∈ analytic ι := by
  refine ⟨⟨𝕜, a⟩, fun r l => ?_⟩
  obtain ⟨K, k⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one r.2 l).add (tendsto_self_mul_const_pow_of_lt_one r.2 l)).bddAbove_range
  refine ⟨B * K.toNNReal, fun d => (mul_le_mul_left (h d) _).trans ?_⟩
  rw [mul_assoc, add_mul, one_mul]; gcongr
  exact NNReal.coe_le_coe.1 (le_trans (by simpa using k ⟨d.degree, rfl⟩) (Real.le_coe_toNNReal K))

def _root_.SteinbergForms.Abelian.Germ.IsInt (ψ : Germ ι κ Cl) : Prop := ∃ 𝕜 : Coef, ∀ i d, coeff d (ψ i) ∈ 𝕜.int

variable [Fintype ι] [Fintype κ] {x : ι → Cl} {ψ : Germ ι κ Cl}

def ev (f : MvPowerSeries ι Cl) (x : ι → Cl) : Cl := ∑' d : ι →₀ ℕ, coeff d f * ∏ i, x i ^ d i

def _root_.SteinbergForms.Abelian.Germ.ev (ψ : Germ ι κ Cl) (x : ι → Cl) (i : κ) : Cl := Deform.ev (ψ i) x

def _root_.SteinbergForms.Abelian.Germ.iterate {R : Type*} [CommRing R] (φ : Germ ι ι R) (k : ℕ) : Germ ι ι R := φ.comp^[k] .id

theorem nnnorm_term_le (h : ‖x‖₊ ≤ r) (c : Cl) (d : ι →₀ ℕ) : ‖c * ∏ i, x i ^ d i‖₊ ≤ ‖c‖₊ * r ^ d.degree := by
  rw [nnnorm_mul, nnnorm_prod, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  gcongr with i; rw [nnnorm_pow]; gcongr; exact (nnnorm_le_pi_nnnorm x i).trans h

theorem eventually_coeff_le (a : f ∈ analytic ι) (l : r < 1) (p : 0 < B) : ∀ᶠ d : ι →₀ ℕ in cofinite, ‖coeff d f‖₊ * r ^ d.degree ≤ B := by
  obtain ⟨s, u, v⟩ := exists_between l
  obtain ⟨K, k⟩ := a.2 s v
  obtain ⟨N, h⟩ := eventually_atTop.1 (((NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ((div_lt_one u.bot_lt).2 u)).const_mul K).eventually_le_const
    (u := B) (by simpa))
  refine (Finsupp.finite_of_degree_le N).eventually_cofinite_notMem.mono fun d m => le_trans ?_ (h _ (le_of_not_ge m))
  refine le_trans (le_of_eq ?_) (mul_le_mul_left (k d) _)
  rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ u.ne_bot]

theorem hasSum_ev (a : f ∈ analytic ι) (l : ‖x‖₊ < 1) : HasSum (fun d : ι →₀ ℕ => coeff d f * ∏ i, x i ^ d i) (ev f x) := by
  obtain ⟨𝕜, b, c⟩ := ((eventually_over a.1).and (eventually_all.2 fun i => Coef.eventually_mem (x i))).exists
  have t : Tendsto (fun d : ι →₀ ℕ => coeff d f * ∏ i, x i ^ d i) cofinite (𝓝 0) :=
    Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => (eventually_coeff_le (B := ⟨ε, p.le⟩) a l p).mono fun d h =>
      mem_closedBall_zero_iff.2 ((nnnorm_term_le le_rfl _ d).trans h)
  obtain ⟨y, -, h⟩ := cauchySeq_tendsto_of_isComplete (K := (𝕜 : Set Cl))
    (completeSpace_coe_iff_isComplete.1 (FiniteDimensional.complete ℚ_[ℓ] 𝕜.field))
    (fun s => sum_mem fun d _ => mul_mem (b d) (prod_mem fun i _ => pow_mem (c i) _)) (NonarchimedeanAddGroup.cauchySeq_sum_of_tendsto_cofinite_zero t)
  exact Summable.hasSum ⟨y, h⟩

theorem GaussLe.ev_le (h : GaussLe r B f) (l : ‖x‖₊ ≤ r) : ‖ev f x‖₊ ≤ B := nnnorm_tsum_le_of_forall_le fun d => (nnnorm_term_le l _ d).trans (h d)

@[simp] theorem ev_coe (p : MvPolynomial ι Cl) (x) : ev p x = p.eval x := by
  rw [ev, tsum_eq_sum (s := p.support) (by simp +contextual), MvPolynomial.eval_eq']; rfl

@[simp] theorem ev_C (c) (x : ι → Cl) : ev (C c) x = c := by simpa using ev_coe (.C c) x

@[simp] theorem ev_X (i) (x : ι → Cl) : ev (X i) x = x i := by simpa using ev_coe (.X i) x

@[simp] theorem ev_zero : ev 0 x = 0 := by simp [ev]

@[simp] theorem ev_one : ev 1 x = 1 := by simpa using ev_C 1 x

@[simp] theorem ev_smul (c : Cl) (f) (x : ι → Cl) : ev (c • f) x = c * ev f x := by simp [ev, mul_assoc, tsum_mul_left]

theorem ev_add (a : f ∈ analytic ι) (b : g ∈ analytic ι) (l : ‖x‖₊ < 1) : ev (f + g) x = ev f x + ev g x :=
  HasSum.tsum_eq (by simpa [add_mul] using (hasSum_ev a l).add (hasSum_ev b l))

theorem ev_sub (a : f ∈ analytic ι) (b : g ∈ analytic ι) (l : ‖x‖₊ < 1) : ev (f - g) x = ev f x - ev g x :=
  HasSum.tsum_eq (by simpa [sub_mul] using (hasSum_ev a l).sub (hasSum_ev b l))

theorem ev_sum {α : Type*} {t : Finset α} {f : α → MvPowerSeries ι Cl} (a : ∀ i ∈ t, f i ∈ analytic ι) (l : ‖x‖₊ < 1) :
    ev (∑ i ∈ t, f i) x = ∑ i ∈ t, ev (f i) x := HasSum.tsum_eq (by simpa [Finset.sum_mul] using hasSum_sum fun i m => hasSum_ev (a i m) l)

theorem ev_mul (a : f ∈ analytic ι) (b : g ∈ analytic ι) (l : ‖x‖₊ < 1) : ev (f * g) x = ev f x * ev g x := by
  classical
  have : NonarchimedeanRing Cl := ⟨NonarchimedeanAddGroup.is_nonarchimedean⟩
  have a := hasSum_ev a l; have b := hasSum_ev b l
  refine .trans (tsum_congr fun d => ?_) (a.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal b.summable (a.mul_of_nonarchimedean b).summable).symm
  rw [coeff_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun p m => ?_
  simp only [← Finset.HasAntidiagonal.mem_antidiagonal.1 m, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]; ring

theorem ev_pow (a : f ∈ analytic ι) (l : ‖x‖₊ < 1) (k : ℕ) : ev (f ^ k) x = ev f x ^ k := by
  induction k with
  | zero => simp
  | succ k h => rw [pow_succ, ev_mul (pow_mem a k) a l, h, pow_succ]

theorem X_mem_analytic (i : ι) : X i ∈ analytic ι := by
  classical
  refine GaussLe.analytic (B := 1) (𝕜 := ⊥) (fun d => ?_) fun d => ?_ <;> rw [coeff_X] <;> split_ifs <;> simp

theorem coe_mem_analytic (p : MvPolynomial ι Cl) : (p : MvPowerSeries ι Cl) ∈ analytic ι := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.coe_C]; exact (analytic ι).algebraMap_mem c
  | add p q a b => simpa using add_mem a b
  | mul_X p i a => simpa using mul_mem a (X_mem_analytic i)

theorem exists_trunc (t : Finset (ι →₀ ℕ)) (h : ∀ d ∉ t, ‖coeff d f‖₊ * r ^ d.degree ≤ B) : ∃ p : MvPolynomial ι Cl, p.support ⊆ t ∧ GaussLe r B (f - p.toMvPowerSeries) := by
  classical
  refine ⟨∑ d ∈ t, MvPolynomial.monomial d (coeff d f), fun d => by simp +contextual [MvPolynomial.coeff_sum], fun d => ?_⟩
  rw [map_sub, MvPolynomial.coeff_coe]; by_cases m : d ∈ t <;> simp [MvPolynomial.coeff_sum, m, h]

theorem exists_polynomial (a : f ∈ analytic ι) (l : r < 1) (h : 0 < B) : ∃ p : MvPolynomial ι Cl, GaussLe r B (f - p.toMvPowerSeries) :=
  (exists_trunc (eventually_cofinite.1 (eventually_coeff_le a l h)).toFinset (by simp)).imp fun _ => And.right

end SteinbergForms.Deform

namespace SteinbergForms.Abelian.Germ.IsInt

open MvPowerSeries Deform SteinbergRankThree.Half Filter IsUltrametricDist
open scoped NNReal

variable [SteinbergRankThree.Datum] {ι κ μ : Type} [Fintype ι] [Fintype κ] {x : ι → Cl} {ψ : Germ ι κ Cl} {f : MvPowerSeries κ Cl} {r B : ℝ≥0} (h : ψ.IsInt)

protected theorem id : (.id : Germ ι ι Cl).IsInt := ⟨⊥, fun i d => by classical rw [proj_apply, coeff_X]; split_ifs <;> simp⟩

include h

theorem gaussLe (l : r ≤ 1) (i) : GaussLe r r (ψ i) := fun d => by
  obtain rfl | n := eq_or_ne d 0
  · simp
  exact mul_le_of_le_one_of_le (h.choose_spec i d).2 (pow_le_of_le_one r.2 l (mt (Finsupp.degree_eq_zero_iff d).1 n))

theorem analytic (i) : ψ i ∈ analytic ι := (h.gaussLe le_rfl i).analytic fun d => (h.choose_spec i d).1

theorem ev_le (l : ‖x‖₊ ≤ 1) : ‖ψ.ev x‖₊ ≤ ‖x‖₊ := pi_nnnorm_le_iff.2 fun i => (h.gaussLe l i).ev_le le_rfl

theorem ev_lt (l : ‖x‖₊ < 1) : ‖ψ.ev x‖₊ < 1 := (h.ev_le l.le).trans_lt l

theorem gaussLe_pull (l : r ≤ 1) (a : GaussLe r B f) : GaussLe r B (ψ.pull f) := fun e => by
  have k (d) : GaussLe r (r ^ d.degree) (ψ.mono d) := by
    induction d using exponent_induction with
    | zero => simpa using GaussLe.const (ι := ι) (r := r) 1
    | step d i a => simpa [pow_succ] using a.mul (h.gaussLe l i)
  rw [coeff_pull]; refine nnnorm_sum_mul_le fun d _ => le_trans ?_ (a d)
  rw [nnnorm_mul, mul_assoc]; gcongr; exact k d e

theorem eventually_pull : ∀ᶠ 𝕜 in atTop, ∀ f ∈ Over κ 𝕜, ψ.pull f ∈ Over ι 𝕜 :=
  (eventually_all.2 fun i => eventually_over (h.analytic i).1).mono fun 𝕜 m f a e => by
    rw [coeff_pull]; exact sum_mem fun d _ => mul_mem (a d) ((prod_mem fun i _ => pow_mem (m i) _ : ψ.mono d ∈ Over ι 𝕜) e)

theorem pull_mem (a : f ∈ Deform.analytic κ) : ψ.pull f ∈ Deform.analytic ι :=
  ⟨((eventually_over a.1).and h.eventually_pull).exists.imp fun _ k => k.2 _ k.1, fun r l => (a.2 r l).imp fun _ => h.gaussLe_pull l.le⟩

theorem ev_pull (a : f ∈ Deform.analytic κ) (l : ‖x‖₊ < 1) : Deform.ev (ψ.pull f) x = Deform.ev f (ψ.ev x) := by
  have k (p : MvPolynomial κ Cl) : Deform.ev (ψ.pull p) x = p.eval (ψ.ev x) := by
    induction p using MvPolynomial.induction_on with
    | C c => simp
    | add p q a b => simp [ev_add (h.pull_mem (coe_mem_analytic p)) (h.pull_mem (coe_mem_analytic q)) l, a, b]
    | mul_X p i a => simp [ev_mul (h.pull_mem (coe_mem_analytic p)) (h.analytic i) l, a, Germ.ev]
  rw [← sub_eq_zero, ← nnnorm_eq_zero, ← nonpos_iff_eq_zero]
  refine le_of_forall_gt_imp_ge_of_dense fun ε e => ?_
  obtain ⟨p, b⟩ := exists_polynomial a l e
  have c := (h.gaussLe_pull l.le b).ev_le le_rfl
  have d := b.ev_le (h.ev_le l.le)
  rw [map_sub, ev_sub (h.pull_mem a) (h.pull_mem (coe_mem_analytic p)) l, k] at c
  rw [ev_sub a (coe_mem_analytic p) (h.ev_lt l), ev_coe, ← nnnorm_neg] at d
  simpa using (nnnorm_add_le_max _ _).trans (max_le c d)

theorem comp {χ : Germ κ μ Cl} (k : χ.IsInt) : (χ.comp ψ).IsInt := by
  obtain ⟨𝕜, k⟩ := k
  obtain ⟨𝕜', a, b⟩ := (h.eventually_pull.and (eventually_ge_atTop 𝕜)).exists
  exact ⟨𝕜', fun i d => ⟨a _ (fun e => b (k i e).1) d, by simpa using h.gaussLe_pull (f := χ i) (B := 1) le_rfl (fun e => by simpa using (k i e).2) d⟩⟩

theorem ev_comp [Fintype μ] {χ : Germ κ μ Cl} (k : χ.IsInt) (l : ‖x‖₊ < 1) : (χ.comp ψ).ev x = χ.ev (ψ.ev x) := funext fun i => h.ev_pull (k.analytic i) l

omit h

theorem iterate {φ : Germ ι ι Cl} (h : φ.IsInt) (k) : (φ.iterate k).IsInt := Function.Iterate.rec IsInt .id (fun _ a => a.comp h) k

theorem ev_iterate {φ : Germ ι ι Cl} (h : φ.IsInt) (l : ‖x‖₊ < 1) (k) : (φ.iterate k).ev x = φ.ev^[k] x := by
  induction k with
  | zero => ext i; simp [Germ.iterate, Germ.ev]
  | succ k e => rw [Function.iterate_succ_apply', ← e, ← (h.iterate k).ev_comp h l, Germ.iterate, Function.iterate_succ_apply']; rfl

end SteinbergForms.Abelian.Germ.IsInt
