import Gln.GaussianModel.SteinbergRankThree.Coordinates.Interpolation.HasseDerivative

noncomputable section

namespace SteinbergRankThree.Coordinates
open Finset Polynomial

variable {F : Type} [NormedField F]

section
variable {ι : Type} [DecidableEq ι] {v : ι → F} {S : Finset ι} {ρ r : ℝ}

def divDiff (v : ι → F) (S : Finset ι) (g : ι → F) : F := ∑ i ∈ S, g i / ∏ t ∈ S.erase i, (v i - v t)

theorem divDiff_mul (h : v.Injective) {s} (m : s ∈ S) (y : F) (g : ι → F) :
    divDiff v S (fun i => (v i - y) * g i) = (v s - y) * divDiff v S g + divDiff v (S.erase s) g := by
  rw [← sub_eq_iff_eq_add', divDiff, divDiff, mul_sum, ← sum_sub_distrib, ← sum_erase (a := s) _ (by ring)]
  refine sum_congr rfl fun i a => ?_
  have n := (mem_erase.1 a).1
  rw [← mul_div_mul_left (g i) (∏ t ∈ (S.erase s).erase i, (v i - v t)) (sub_ne_zero.2 (h.ne n)), erase_right_comm,
    mul_prod_erase _ (v i - v ·) (mem_erase.2 ⟨n.symm, m⟩)]
  ring

variable [IsUltrametricDist F]

theorem norm_divDiff_pow_le (h : v.Injective) (p : 0 ≤ ρ) {y} (l : ∀ i ∈ S, ‖v i - y‖ ≤ ρ) (n : ℕ) :
    ‖divDiff v S fun i => (v i - y) ^ n‖ * ρ ^ (#S - 1) ≤ ρ ^ n := by
  induction n generalizing S with
  | zero =>
    obtain rfl | n := S.eq_empty_or_nonempty
    · simp [divDiff]
    have := Lagrange.coeff_eq_sum (s := S) h.injOn (P := 1) (by simpa)
    simp only [eval_one, coeff_one] at this
    simp only [divDiff, pow_zero, ← this]
    split_ifs with e <;> simp [e]
  | succ n ih =>
    obtain rfl | ⟨s, m⟩ := S.eq_empty_or_nonempty
    · simp [divDiff, p]
    simp only [pow_succ']
    grw [divDiff_mul h m, IsUltrametricDist.norm_add_le_max, max_mul_of_nonneg _ _ (by positivity)]
    refine max_le (by grw [norm_mul, l s m, mul_assoc, ih l]) ?_
    obtain e | e := (S.erase s).eq_empty_or_nonempty
    · rw [e, divDiff, sum_empty, norm_zero, zero_mul]; positivity
    grw [← card_erase_of_mem m, ← mul_pow_sub_one e.card_ne_zero, mul_left_comm, ih fun i a => l i (mem_of_mem_erase a)]

theorem norm_divDiff_le (h : v.Injective) (p : 0 ≤ ρ) {q : F[X]} (b : ∀ i n, ‖(q.taylor (v i)).coeff n‖ * ρ ^ n ≤ r) (n : S.Nonempty) :
    ∃ i ∈ S, ‖divDiff v S fun i => q.eval (v i)‖ * ∏ t ∈ S.erase i, max ρ ‖v i - v t‖ ≤ r := by
  induction S using Finset.strongInduction with | H S ih => ?_
  obtain ⟨⟨s, t⟩, m, M⟩ := (S ×ˢ S).exists_max_image (fun a => ‖v a.1 - v a.2‖) (n.product n)
  obtain ⟨ms, mt⟩ : s ∈ S ∧ t ∈ S := mem_product.1 m
  replace M : ∀ i ∈ S, ∀ j ∈ S, ‖v i - v j‖ ≤ ‖v s - v t‖ := fun i a j b => M (i, j) (mk_mem_product a b)
  clear m
  obtain l | l := le_or_gt ‖v s - v t‖ ρ
  · refine ⟨s, ms, ?_⟩
    have e : (divDiff v S fun i => q.eval (v i)) = ∑ n ∈ (q.taylor (v s)).support, (q.taylor (v s)).coeff n * divDiff v S fun i => (v i - v s) ^ n := by
      simp only [divDiff, mul_sum, ← q.taylor_eval_sub (v s)]
      rw [sum_comm]; simp only [eval_eq_sum, sum_def, sum_div, mul_div_assoc]
    rw [prod_eq_pow_card fun j a => max_eq_left ((M s ms j (mem_of_mem_erase a)).trans l), card_erase_of_mem ms, e]
    refine sum_induction _ (‖·‖ * ρ ^ (#S - 1) ≤ r) (fun x y a b => ?_) (by rw [norm_zero, zero_mul]; exact le_trans (by positivity) (b s 0)) fun k _ => ?_
    · grw [IsUltrametricDist.norm_add_le_max, max_mul_of_nonneg _ _ (by positivity)]; exact max_le a b
    · grw [norm_mul, mul_assoc, norm_divDiff_pow_le h p fun i a => (M i a s ms).trans l, b]
  generalize (fun i => q.eval (v i)) = g at ih ⊢
  wlog k : ‖divDiff v (S.erase t) g‖ ≤ ‖divDiff v (S.erase s) g‖ generalizing s t
  · rw [norm_sub_rev (v s)] at M l; exact this t s mt ms M l (le_of_not_ge k)
  obtain ⟨i, a, c⟩ := ih _ (erase_ssubset ms) ⟨t, mem_erase.2 ⟨by rintro rfl; simp [p.not_gt] at l, mt⟩⟩
  obtain ⟨ne, a⟩ := mem_erase.1 a
  refine ⟨i, a, le_trans ?_ c⟩
  rw [← mul_prod_erase _ _ (mem_erase.2 ⟨ne.symm, ms⟩), erase_right_comm, ← mul_assoc]; gcongr
  have e : divDiff v S g * (v s - v t) = divDiff v (S.erase t) g + -divDiff v (S.erase s) g := by
    linear_combination divDiff_mul h mt 0 g - divDiff_mul h ms 0 g
  grw [max_le l.le (M i a s ms), ← norm_mul, e, IsUltrametricDist.norm_add_le_max]; simpa

end

theorem norm_le_of_each {ι : Type} [Nonempty ι] {μ : ι → F[X] →ₗ[F] F} {w : Fin 3 → ι → ℝ} {ν : Fin 3 → F[X] →ₗ[F] F} {c : Fin 3 → ℝ}
    (p : ∀ j a, 0 ≤ w j a) (p' : ∀ j, 0 ≤ c j) (h : ∀ j q r, (∀ a, ‖μ a q‖ * w j a ≤ r) → ‖ν j q‖ * c j ≤ r) {f : Pol F} {r : ℝ}
    (b : ∀ a : Fin 3 → ι, ∃ M : Pol F →ₗ[F] F, (∀ q, M (pure₃ q) = ∏ j, μ (a j) (q j)) ∧ ‖M f‖ * ∏ j, w j (a j) ≤ r)
    {N : Pol F →ₗ[F] F} (e : ∀ q, N (pure₃ q) = ∏ j, ν j (q j)) : ‖N f‖ * ∏ j, c j ≤ r := by
  let T (x y z : F[X] →ₗ[F] F) := ∑ n ∈ f.support, f.coeff n * (x (X ^ n 0) * y (X ^ n 1) * z (X ^ n 2))
  have E {ν : Fin 3 → F[X] →ₗ[F] F} {N : Pol F →ₗ[F] F} (e : ∀ q, N (pure₃ q) = ∏ j, ν j (q j)) : N f = T (ν 0) (ν 1) (ν 2) := by
    conv_lhs => rw [f.as_sum]
    simp only [map_sum, monomial_eq_pure₃, map_smul, e, Fin.prod_univ_three]; rfl
  have H (j) (u : (Fin 3 →₀ ℕ) → F) {t} (l : 0 ≤ t) (b : ∀ a, ‖∑ n ∈ f.support, u n * μ a (X ^ n j)‖ * w j a * t ≤ r) :
      ‖∑ n ∈ f.support, u n * ν j (X ^ n j)‖ * c j * t ≤ r := by
    obtain rfl | l := l.eq_or_lt
    · simpa using b
    simp only [← le_div_iff₀ l] at b ⊢
    have k (φ : F[X] →ₗ[F] F) : ∑ n ∈ f.support, u n * φ (X ^ n j) = φ (∑ n ∈ f.support, u n • X ^ n j) := by simp
    simp only [k] at b ⊢; exact h j _ _ b
  rw [E e, Fin.prod_univ_three]
  refine le_of_eq_of_le ?_ (H 0 (fun n => f.coeff n * ν 1 (X ^ n 1) * ν 2 (X ^ n 2)) (mul_nonneg (p' 1) (p' 2)) fun x =>
    le_of_eq_of_le ?_ (H 1 (fun n => f.coeff n * μ x (X ^ n 0) * ν 2 (X ^ n 2)) (mul_nonneg (p 0 x) (p' 2)) fun y =>
    le_of_eq_of_le ?_ (H 2 (fun n => f.coeff n * μ x (X ^ n 0) * μ y (X ^ n 1)) (mul_nonneg (p 0 x) (p 1 y)) fun z =>
    let ⟨M, e, l⟩ := b ![x, y, z]; le_of_eq_of_le (by rw [E e]; simp [T, Fin.prod_univ_three, mul_assoc, mul_comm, mul_left_comm]) l)))
  all_goals simp only [T, mul_assoc, mul_comm, mul_left_comm]

end SteinbergRankThree.Coordinates
