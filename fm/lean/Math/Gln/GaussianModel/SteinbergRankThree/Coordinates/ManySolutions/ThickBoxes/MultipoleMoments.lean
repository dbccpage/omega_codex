import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.ThickBoxes.Defs
import Mathlib.RingTheory.ReesAlgebra

namespace SteinbergRankThree.Coordinates.Many.Thick
open Finset
open Fintype (card)

variable {R S P : Type} [CommRing R]

open Polynomial in
theorem exists_moments {A : Type} [CommRing A] [Algebra R A] {I : Ideal R} {Θ : ℕ} (nil : ∀ x ∈ I ^ Θ, algebraMap R A x = 0) {ρ δ} (hρ : ρ ∈ I) (hδ : δ ∈ I)
    (k : ℕ) : ∃ e : Fin Θ → R, ∀ y z φ : A, y * z = 1 → (y - algebraMap R A δ) * φ = algebraMap R A ρ → φ ^ k = ∑ i, e i • z ^ i.1 := by
  have m {x} (h : x ∈ I) : monomial 1 x ∈ reesAlgebra I := reesAlgebra.monomial_mem.2 (by simpa)
  let G := monomial 1 ρ * ∑ i ∈ range Θ, monomial 1 δ ^ i
  have h : G ^ k ∈ reesAlgebra I := pow_mem (mul_mem (m hρ) (sum_mem fun _ _ => pow_mem (m hδ) _)) _
  refine ⟨fun i => (G ^ k).coeff i, fun y z φ a b => ?_⟩
  have : φ = aeval z G := by
    have n := nil _ (Ideal.pow_mem_pow hδ Θ)
    have s := mul_neg_geom_sum (algebraMap R A δ * z) Θ
    rw [mul_pow, ← map_pow, n] at s
    simp only [G, map_mul, map_sum, map_pow, aeval_monomial, pow_one]
    linear_combination -φ * s + (∑ i ∈ range Θ, (algebraMap R A δ * z) ^ i) * (z * b - φ * a)
  rw [this, ← map_pow, aeval_eq_sum_range' (n := Θ + ((G ^ k).natDegree + 1)) (by omega), sum_range_add, sum_range, add_eq_left]
  exact sum_eq_zero fun i _ => by rw [Algebra.smul_def, nil _ (Ideal.pow_le_pow_right (by omega) (h (Θ + i))), zero_mul]

open MvPowerSeries

theorem Splits.mono {γ κ ι : Type} {A : S → Matrix κ ι R} {cl : S → γ} {I M M'} (h : Splits A cl I M) (l : M ≤ M') : Splits A cl I M' :=
  let ⟨a, b, c, d, e, f, g⟩ := h; ⟨a, b, c, d, e, f.trans l, g⟩

theorem splits_cube {ι γ : Type} [Fintype ι] [Fintype γ] {Θ : ℕ} {f : S → Fin 3 → ι → Series R} {cl : S → Fin 3 → γ} (cl' : ι → γ) {J : Ideal R}
    (ψ : S → Fin 3 → γ → Fin Θ → Series (R ⧸ J)) (e : ι → Fin Θ → R)
    (h : ∀ s j p, cl s j ≠ cl' p → (f s j p).map (Ideal.Quotient.mk J) = ∑ i, e p i • ψ s j (cl' p) i) (H T : ℕ) :
    Splits (fun s => cube H T (f s)) cl J (3 * Θ * (card γ * (card ι ^ 2 * T ^ 3))) := by
  classical
  choose! first ne using fun a b : Fin 3 → γ => (Function.ne_iff (f₁ := a) (f₂ := b)).1
  let π := Ideal.Quotient.mk J
  refine ⟨fun u => cl' ∘ u.1, (Fin 3 × Fin Θ) × γ × (Fin 2 → ι) × Box T, inferInstance,
    fun s => .of fun r m => Function.surjInv (Ideal.Quotient.mk_surjective (I := J))
      (if first (cl s) (m.1.1.insertNth m.2.1 (cl' ∘ m.2.2.1)) = m.1.1 then coeff (exps r)
      (ψ s m.1.1 m.2.1 m.1.2 * ((∏ k, X (.inr k) ^ (m.2.2.2 k).1) * ∏ l, f s (m.1.1.succAbove l) (m.2.2.1 l) : Series R).map π) else 0),
    .of fun m u => if m.2 = (cl' (u.1 m.1.1), m.1.1.removeNth u.1, u.2) then e (u.1 m.1.1) m.1.2 else 0, by simp, fun s r u n => ?_⟩
  have k (j : Fin 3) : j.insertNth (cl' (u.1 j)) (cl' ∘ j.removeNth u.1) = cl' ∘ u.1 := j.insertNth_self_removeNth (cl' ∘ u.1)
  rw [← Ideal.Quotient.eq, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.of_apply, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true, k, map_sum, (Ideal.Quotient.mk J).map_mul, Function.surjInv_eq, cube]
  simp only [Fintype.sum_prod_type_right, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  rw [← coeff_map, Fin.prod_univ_succAbove (fun j => f s j (u.1 j)) (first (cl s) (cl' ∘ u.1)), mul_left_comm, map_mul, h _ _ _ (ne _ _ n), sum_mul, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc, LinearMap.map_smul_of_tower, Algebra.smul_def, mul_comm]; rfl

theorem Grid.IsFrac.splits {𝒢 : Grid R S} [Fintype P] {pole : P → R} {φ} (h : 𝒢.IsFrac pole φ) {I : Ideal R} [I.IsMaximal] [Finite (R ⧸ I)] (hρ : 𝒢.ρ ∈ I)
    (Θ n H T : ℕ) : Splits (fractions φ n H T) (fun s j => Ideal.Quotient.mk I (𝒢.pos s j)) (I ^ Θ) (3 * Θ * (Nat.card (R ⧸ I) * ((card P * n) ^ 2 * T ^ 3))) := by
  have := Fintype.ofFinite (R ⧸ I)
  let π := Ideal.Quotient.mk (I ^ Θ)
  have alg (x) : algebraMap R (Series (R ⧸ I ^ Θ)) x = (C x).map π := by simp [MvPowerSeries.algebraMap_apply, π]
  choose e he using fun p : P × Fin n => exists_moments (A := Series (R ⧸ I ^ Θ)) (Θ := Θ) (δ := pole p.1 - (Ideal.Quotient.mk I (pole p.1)).out)
    (fun x m => by simp [alg, π, Ideal.Quotient.eq_zero_iff_mem.2 m]) hρ (Ideal.Quotient.eq.1 (by simp)) (p.2 + 1)
  refine (splits_cube (fun p : P × Fin n => Ideal.Quotient.mk I (pole p.1)) (fun s j a i => Ring.inverse ((𝒢.coord s j - C a.out).map π) ^ i.1) e
    (fun s j p n => (map_pow ..).trans (he p _ _ _ (Ring.mul_inverse_cancel _ ?_) ?_)) H T).mono (by simp)
  · rw [isUnit_iff_constantCoeff, constantCoeff_map]
    refine Ideal.Quotient.isUnit_mk_pow_of_notMem I ?_
    simpa [coord, slide, ← Ideal.Quotient.eq] using n
  · rw [alg, alg, ← map_sub, ← map_mul, ← h s j p.1, map_sub C, sub_sub_sub_cancel_right]

end SteinbergRankThree.Coordinates.Many.Thick
