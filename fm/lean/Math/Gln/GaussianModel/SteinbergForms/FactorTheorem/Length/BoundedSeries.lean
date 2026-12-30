import Gln.GaussianModel.SteinbergForms.FactorTheorem.Length.GaussResidues
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Trunc

noncomputable section
namespace SteinbergForms.Length
open Filter Topology SteinbergRankThree.Half Finset
open Polynomial (C X)
open scoped Polynomial PowerSeries

variable [SteinbergRankThree.Datum] {𝕜 𝕜' : Coef} {r s : ℝ} {x y l β : Cl} {ι α : Type} {p q : Cl[X]}

def Below (𝕜 : Coef) (r : ℝ) (x : Cl) : Prop := x ∈ 𝕜 ∧ ‖x‖ ≤ r

namespace Below
theorem nonneg (h : Below 𝕜 r x) : 0 ≤ r := (norm_nonneg _).trans h.2
theorem self (h : x ∈ 𝕜) : Below 𝕜 ‖x‖ x := ⟨h, le_rfl⟩
theorem zero (p : 0 ≤ r) : Below 𝕜 r 0 := ⟨zero_mem _, by simpa⟩
theorem one : Below 𝕜 1 1 := ⟨one_mem _, by simp⟩
theorem mono (h : Below 𝕜 r x) (l : r ≤ s) : Below 𝕜 s x := ⟨h.1, h.2.trans l⟩
theorem field (h : Below 𝕜 r x) (l : 𝕜 ≤ 𝕜') : Below 𝕜' r x := ⟨l h.1, h.2⟩
theorem neg (h : Below 𝕜 r x) : Below 𝕜 r (-x) := ⟨neg_mem h.1, by simpa using h.2⟩
theorem add (h : Below 𝕜 r x) (k : Below 𝕜 r y) : Below 𝕜 r (x + y) := ⟨add_mem h.1 k.1, ultrametric_norm_add_le₇ h.2 k.2⟩
theorem mul (h : Below 𝕜 r x) (k : Below 𝕜 s y) : Below 𝕜 (r * s) (x * y) := ⟨mul_mem h.1 k.1, norm_mul_le_of_le h.2 k.2⟩
theorem sum {S : Finset α} {f : α → Cl} (p : 0 ≤ r) (h : ∀ a, Below 𝕜 r (f a)) : Below 𝕜 r (∑ a ∈ S, f a) :=
  ⟨sum_mem fun a _ => (h a).1, ultrametric_norm_sum_le₈ (fun a _ => (h a).2) p⟩
end Below

def SeriesBound₂ (𝕜 : Coef) (r : ℝ) (F : MvPowerSeries ι Cl) : Prop := ∀ d, Below 𝕜 r (F.coeff d)

def MatrixBound (𝕜 : Coef) (r : ℝ) (M : Matrix α α Cl) : Prop := ∀ u v, Below 𝕜 r (M u v)

theorem MatrixBound.mul [Fintype α] {M N : Matrix α α Cl} (h : MatrixBound 𝕜 r M) (k : MatrixBound 𝕜 s N) : MatrixBound 𝕜 (r * s) (M * N) := fun u v =>
  .sum ((h u u).mul (k u u)).nonneg fun w => (h u w).mul (k w v)

namespace SeriesBound₂
variable {F G : MvPowerSeries ι Cl}
theorem mono (h : SeriesBound₂ 𝕜 r F) (l : r ≤ s) : SeriesBound₂ 𝕜 s F := fun d => (h d).mono l
theorem add (h : SeriesBound₂ 𝕜 r F) (k : SeriesBound₂ 𝕜 r G) : SeriesBound₂ 𝕜 r (F + G) := fun d => (h d).add (k d)
theorem sub (h : SeriesBound₂ 𝕜 r F) (k : SeriesBound₂ 𝕜 r G) : SeriesBound₂ 𝕜 r (F - G) := sub_eq_add_neg F G ▸ h.add fun d => (k d).neg
theorem monomial (h : Below 𝕜 r x) (e : ι →₀ ℕ) : SeriesBound₂ 𝕜 r (.monomial e x) := fun d => by
  classical rw [MvPowerSeries.coeff_monomial]; split; exacts [h, .zero h.nonneg]
theorem mul (h : SeriesBound₂ 𝕜 r F) (k : SeriesBound₂ 𝕜 s G) : SeriesBound₂ 𝕜 (r * s) (F * G) := fun d => by
  classical rw [MvPowerSeries.coeff_mul]; exact .sum ((h 0).mul (k 0)).nonneg fun _ => (h _).mul (k _)
theorem pow (h : SeriesBound₂ 𝕜 r F) : ∀ n : ℕ, SeriesBound₂ 𝕜 (r ^ n) (F ^ n)
  | 0 => by simpa using monomial (ι := ι) (.one (𝕜 := 𝕜)) 0
  | n + 1 => by simpa only [pow_succ] using (h.pow n).mul h
theorem smul (h : SeriesBound₂ 𝕜 r F) (k : Below 𝕜 s x) : SeriesBound₂ 𝕜 (s * r) (x • F) := fun d => k.mul (h d)

theorem inv (h : SeriesBound₂ 𝕜 ‖F.constantCoeff‖ F) : SeriesBound₂ 𝕜 ‖F.constantCoeff‖⁻¹ F⁻¹ := fun d => by
  classical
  have c : Below 𝕜 ‖F.constantCoeff‖⁻¹ F.constantCoeff⁻¹ := ⟨inv_mem (h 0).1, (norm_inv _).le⟩
  induction d using WellFoundedLT.induction with | _ d i => ?_
  rw [MvPowerSeries.coeff_inv]; split; exact c
  refine (c.neg.mul (.sum zero_le_one fun e => ?_)).mono (mul_one _).le
  split; exacts [((h _).mul (i _ ‹_›)).mono mul_inv_le_one, .zero zero_le_one]
end SeriesBound₂

open Classical in
def mulAlg [Fintype α] [DecidableEq α] (d : α → ι →₀ ℕ) (j : d.Injective) (l : ∀ u, ∀ x ≤ d u, x ∈ Set.range d) : MvPowerSeries ι Cl →ₐ[Cl] Matrix α α Cl :=
  .ofLinearMap ⟨⟨fun F => .of fun u v => (F * .monomial (d v) 1).coeff (d u), fun _ _ => by ext; simp [add_mul]⟩, fun _ _ => by ext; simp⟩
    (by ext; simp [MvPowerSeries.coeff_monomial, j.eq_iff, Matrix.one_apply]) fun F G => by
      ext u v
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply, Matrix.of_apply, mul_assoc]
      generalize G * _ = H
      simp only [MvPowerSeries.coeff_mul_monomial, mul_one, ite_mul, zero_mul, ← sum_filter]
      rw [MvPowerSeries.coeff_mul]
      refine (sum_bij (fun w _ => (d u - d w, d w)) (fun w m => mem_antidiagonal.2 (tsub_add_cancel_of_le (mem_filter.1 m).2))
        (fun _ _ _ _ e => j congr($(e).2)) (fun ⟨a, b⟩ m => ?_) fun _ _ => rfl).symm
      have e : a + b = d u := mem_antidiagonal.1 m
      obtain ⟨w, rfl⟩ := l u b (by simp [← e])
      exact ⟨w, by simp [← e]⟩

theorem mulAlg_apply [Fintype α] [DecidableEq α] (d : α → ι →₀ ℕ) (j l F u v) : mulAlg d j l F u v = (F * .monomial (d v) 1).coeff (d u) := rfl

def toeplitzMatrix (n : ℕ) : Cl⟦X⟧ →ₐ[Cl] Matrix (Fin n) (Fin n) Cl := mulAlg (fun u : Fin n => .single () u) ((Finsupp.single_injective _).comp Fin.val_injective)
  fun u x l => ⟨⟨x (), (l ()).trans_lt (by simp)⟩, by ext; simp⟩

theorem toeplitzMatrix_apply {n} (F : Cl⟦X⟧) (u v : Fin n) : toeplitzMatrix n F u v = (F * .X ^ v.1).coeff u := by rw [PowerSeries.X_pow_eq]; rfl

theorem SeriesBound₂.toeplitzMatrix_bounded {F : Cl⟦X⟧} (h : SeriesBound₂ 𝕜 r F) (n) : MatrixBound 𝕜 r (toeplitzMatrix n F) := fun _ _ => (h.mul (.monomial .one _) _).mono (mul_one r).le

def ex (l β : Cl) : Cl[X] →ₐ[Cl] Cl⟦X⟧ := Polynomial.aeval (.C β + .C l * .X)

def ix (l β : Cl) : Cl[X] →* Cl⟦X⟧ := ⟨⟨fun p => (ex l β p)⁻¹, by simp⟩, fun _ _ => by simp [mul_comm]⟩

@[simp] theorem ex_C : ex l β (C x) = .C x := Polynomial.aeval_C ..
@[simp] theorem ex_X : ex l β X = .C β + .C l * .X := Polynomial.aeval_X _

@[simp] theorem constantCoeff_ex : (ex l β p).constantCoeff = p.eval β := by
  induction p using Polynomial.induction_on <;> simp [*]

theorem expansion_mul_inverse (n : p.eval β ≠ 0) : ex l β p * ix l β p = 1 := PowerSeries.mul_inv_cancel _ (by simpa)

def Far (l β : Cl) (p : Cl[X]) : Prop := ∀ γ, ‖β - γ‖ < ‖l‖ → p.eval γ ≠ 0

theorem Far.ne (h : Far l β p) (n : l ≠ 0) : p.eval β ≠ 0 := h β (by simpa)
theorem Far.mul (h : Far l β p) (k : Far l β q) : Far l β (p * q) := fun γ d => by simp [h γ d, k γ d]
theorem Far.pow (h : Far l β p) (n : ℕ) : Far l β (p ^ n) := fun γ d => by simp [h γ d]
theorem Far.const (n : x ≠ 0) : Far l β (C x) := fun _ _ => by simpa
theorem Far.sub (h : ‖l‖ ≤ ‖β - x‖) : Far l β (X - C x) := fun γ d => by simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]; grind
theorem Far.prod {S : Finset α} {p : α → Cl[X]} (h : ∀ a ∈ S, Far l β (p a)) : Far l β (∏ a ∈ S, p a) := prod_induction _ _ (fun _ _ => .mul) (.const one_ne_zero) h

theorem exists_gaussNorm (l β : Cl) (p : Cl[X]) : ∃ r, (∀ᶠ t in gaussPoint, ‖p.eval (β + l * t)‖ = r) ∧ (∀ᶠ 𝕜 in atTop, SeriesBound₂ 𝕜 r (ex l β p)) ∧
    (Far l β p → ‖p.eval β‖ = r) := by
  induction p using roots_induction with
  | const c => exact ⟨‖c‖, by simp, (Coef.eventually_mem c).mono fun _ m => by rw [ex_C]; exact .monomial (.self m) 0, by simp⟩
  | step p γ _ i =>
    obtain ⟨r, e, b, f⟩ := i
    refine ⟨max ‖β - γ‖ ‖l‖ * r, ?_, ?_, fun h => ?_⟩
    · filter_upwards [e, gauss_affine (β - γ) l] with t e g; simp [e, add_sub_right_comm, g]
    · filter_upwards [b, Coef.eventually_mem (β - γ), Coef.eventually_mem l] with 𝕜 b m m'
      rw [map_mul, show ex l β (X - C γ) = .C (β - γ) + .monomial 1 l by simp [PowerSeries.monomial_eq_C_mul_X_pow]; ring]
      exact (SeriesBound₂.add (.monomial ⟨m, le_sup_left⟩ 0) (.monomial ⟨m', le_sup_right⟩ _)).mul b
    · rw [max_eq_left (not_lt.1 fun d => h γ d (by simp)), ← f fun x d z => h x d (by simp [z])]; simp

theorem Far.bound (h : Far l β p) : ∀ᶠ 𝕜 in atTop, SeriesBound₂ 𝕜 ‖p.eval β‖ (ex l β p) ∧ SeriesBound₂ 𝕜 ‖p.eval β‖⁻¹ (ix l β p) := by
  obtain ⟨r, -, b, f⟩ := exists_gaussNorm l β p
  rw [← f h] at b; rw [← constantCoeff_ex (l := l)] at b ⊢
  exact b.mono fun _ b => ⟨b, b.inv⟩

theorem ex_comp (n : l ≠ 0) (p : Cl[X]) : ex l β (p.comp (C l⁻¹ * (X - C β))) = p := by
  have : ex l β (C l⁻¹ * (X - C β)) = .X := by rw [map_mul, map_sub, ex_X, ex_C, ex_C, add_sub_cancel_left, ← mul_assoc, ← map_mul]; simp [n]
  rw [Polynomial.comp_eq_aeval, ← Polynomial.aeval_algHom_apply, this]; exact Polynomial.eval₂_C_X_eq_coe

theorem dvd_ex (n : l ≠ 0) {e : ℕ} : .X ^ e ∣ ex l β p ↔ (X - C β) ^ e ∣ p := by
  refine ⟨fun h => ?_, fun h => .trans (by simp [mul_pow]) (map_dvd (ex l β) h)⟩
  obtain ⟨p, rfl⟩ : ∃ q : Cl[X], q.comp (C l⁻¹ * (X - C β)) = p := ⟨p.comp (C β + C l * X), Polynomial.funext fun _ => by simp [n]⟩
  rw [ex_comp n, PowerSeries.X_pow_dvd_iff] at h
  obtain ⟨p, rfl⟩ : X ^ e ∣ p := Polynomial.X_pow_dvd_iff.2 (by simpa using h)
  rw [Polynomial.mul_comp, Polynomial.X_pow_comp, mul_pow]; exact (dvd_mul_left ..).mul_right _

open Polynomial in
theorem sum_residues [Fintype α] [DecidableEq α] (n : l ≠ 0) {γ : α → Cl} (inj : γ.Injective) (e : α → ℕ) (d : p.natDegree + 2 ≤ ∑ a, (e a + 1)) :
    ∑ a, l⁻¹ ^ e a * (ex l (γ a) p * ix l (γ a) (∏ b ∈ univ.erase a, (X - C (γ b)) ^ (e b + 1))).coeff (e a) = 0 := by
  let W (a) := ∏ b ∈ univ.erase a, (X - C (γ b)) ^ (e b + 1)
  let S (a) := ex l (γ a) p * ix l (γ a) (W a)
  let R (a) := ((S a).trunc (e a + 1)).comp (C l⁻¹ * (X - C (γ a)))
  have mon (s : Finset α) : (∏ b ∈ s, (X - C (γ b)) ^ (e b + 1)).Monic := monic_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).pow _
  have deg (s : Finset α) : (∏ b ∈ s, (X - C (γ b)) ^ (e b + 1)).natDegree = ∑ b ∈ s, (e b + 1) := by
    rw [natDegree_prod_of_monic _ _ fun b _ => (monic_X_sub_C (γ b)).pow (e b + 1)]; simp
  obtain ⟨D, eD⟩ : ∃ D, ∑ a, (e a + 1) = D + 1 := Nat.exists_eq_add_one.2 (by omega)
  have dW (a) : e a + (W a).natDegree = D := by rw [← add_sum_erase _ _ (mem_univ a)] at eD; rw [deg]; omega
  have dR (a) : (R a).natDegree ≤ e a := natDegree_comp_le.trans <| by
    simpa [natDegree_C_mul (inv_ne_zero n), Nat.lt_succ_iff] using PowerSeries.natDegree_trunc_lt (S a) (e a)
  have eq : p - ∑ a, R a * W a = 0 := by
    refine eq_zero_of_dvd_of_natDegree_lt (p := ∏ b, (X - C (γ b)) ^ (e b + 1))
      (Fintype.prod_dvd_of_coprime (fun _ _ h => (pairwise_coprime_X_sub_C inj h).pow) fun a => ?_) ?_
    · rw [← add_sum_erase _ _ (mem_univ a), ← sub_sub]
      refine dvd_sub ((dvd_ex n).1 ?_) (dvd_sum fun b m => (dvd_prod_of_mem (fun b => (X - C (γ b)) ^ (e b + 1)) (by grind)).mul_left _)
      have := expansion_mul_inverse (l := l) (β := γ a) (p := W a) (by simp +contextual [W, eval_prod, prod_eq_zero_iff, sub_eq_zero, inj.eq_iff])
      rw [map_sub, map_mul, ex_comp n, show ex l (γ a) p = S a * ex l (γ a) (W a) by simp only [S]; linear_combination -ex l (γ a) p * this, ← sub_mul]
      exact (PowerSeries.X_pow_dvd_iff.2 fun k h => by simp only [map_sub, coeff_coe, PowerSeries.coeff_trunc, h, ite_true, sub_self]).mul_right _
    · rw [deg, eD, Nat.lt_succ_iff]
      exact (natDegree_sub_le ..).trans (max_le (by omega) (natDegree_sum_le_of_forall_le _ _ fun a _ => dW a ▸ natDegree_mul_le_of_le (dR a) le_rfl))
  rw [← p.coeff_eq_zero_of_natDegree_lt (n := D) (by omega)]
  conv_rhs => rw [sub_eq_zero.1 eq, finsetSum_coeff]
  congr! 1 with a
  rw [← dW a, coeff_mul_add_eq_of_natDegree_le (dR a) le_rfl, (mon _).coeff_natDegree, mul_one]
  simp only [R, comp, PowerSeries.eval₂_trunc_eq_sum_range, finsetSum_coeff, mul_pow, ← C_pow, coeff_C_mul]
  rw [sum_range_succ, sum_eq_zero fun k m => by rw [coeff_eq_zero_of_natDegree_lt (by simpa using m)]; simp,
    show ((X - C (γ a)) ^ e a : Cl[X]).coeff (e a) = 1 by simpa using ((monic_X_sub_C (γ a)).pow (e a)).coeff_natDegree, zero_add, mul_one, mul_comm]

end SteinbergForms.Length
