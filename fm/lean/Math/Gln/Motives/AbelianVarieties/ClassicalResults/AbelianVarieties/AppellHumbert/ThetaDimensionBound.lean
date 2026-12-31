import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.AnalyticStatements

noncomputable section
namespace AbelianMotives.ClassicalResults₂.AppellHumbert₂
open ShtukaTheory.Abelian Matrix Complex
open scoped Real ComplexConjugate

namespace CountAux
variable {g : ℕ}

def comb (u : Fin g → E g) : (Fin g → ℂ) →ₗ[ℂ] E g := Fintype.linearCombination ℂ u

theorem comb_apply (u : Fin g → E g) (z : Fin g → ℂ) : comb u z = ∑ i, z i • u i :=
  Fintype.linearCombination_apply ℂ u z

theorem comb_single (u : Fin g → E g) (k : Fin g) : comb u (Pi.single k 1) = u k := by
  rw [comb_apply, Finset.sum_eq_single k] <;> simp +contextual [Pi.single_apply]

theorem inner_comb (u : Fin g → E g) (x : E g) (z : Fin g → ℂ) :
    inner ℂ x (comb u z) = ∑ i, z i * inner ℂ x (u i) := by
  rw [comb_apply, inner_sum]
  simp only [inner_smul_right]

theorem comb_inner (u : Fin g → E g) (x : E g) (z : Fin g → ℂ) :
    inner ℂ (comb u z) x = ∑ i, conj (z i) * inner ℂ (u i) x := by
  rw [comb_apply, sum_inner]
  simp only [inner_smul_left]

def bil (u : Fin g → E g) (z w : Fin g → ℂ) : ℂ := ∑ i, z i * inner ℂ (u i) (comb u w)

theorem bil_eq (u : Fin g → E g) (z w : Fin g → ℂ) :
    bil u z w = ∑ i, ∑ j, z i * (w j * inner ℂ (u i) (u j)) := by
  simp only [bil, inner_comb, Finset.mul_sum]

theorem bil_symm {u : Fin g → E g} (huu : ∀ i j, (inner ℂ (u i) (u j)).im = 0) (z w : Fin g → ℂ) :
    bil u z w = bil u w z := by
  rw [bil_eq, bil_eq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h : inner ℂ (u j) (u i) = inner ℂ (u i) (u j) := by
    rw [← inner_conj_symm (u j) (u i)]
    exact Complex.conj_eq_iff_im.mpr (huu i j)
  rw [h]; ring

theorem bil_add {u : Fin g → E g} (huu : ∀ i j, (inner ℂ (u i) (u j)).im = 0) (z w : Fin g → ℂ) :
    bil u (z + w) (z + w) = bil u z z + 2 * bil u z w + bil u w w := by
  have h : bil u (z + w) (z + w) = bil u z z + bil u z w + bil u w z + bil u w w := by
    simp only [bil_eq, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h, bil_symm huu w z]; ring

theorem key (u : Fin g → E g) (x : E g) (z : Fin g → ℂ) :
    inner ℂ x (comb u z) - ∑ i, z i * inner ℂ (u i) x = 2 * I * ∑ i, z i * ((inner ℂ x (u i)).im : ℂ) := by
  rw [inner_comb, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← inner_conj_symm (u i) x, ← mul_sub, Complex.sub_conj]
  push_cast; ring

theorem key_v {u v : Fin g → E g} (hvu : ∀ k i, (inner ℂ (v k) (u i)).im = if k = i then -1 else 0)
    (k : Fin g) (z : Fin g → ℂ) :
    inner ℂ (v k) (comb u z) - ∑ i, z i * inner ℂ (u i) (v k) = -(2 * I * z k) := by
  rw [key, Finset.sum_eq_single k]
  · rw [hvu]; simp
  · intro i _ hi
    rw [hvu, if_neg (Ne.symm hi)]; simp
  · simp

theorem comb_surjective {u v : Fin g → E g} (huu : ∀ i j, (inner ℂ (u i) (u j)).im = 0)
    (hvu : ∀ k i, (inner ℂ (v k) (u i)).im = if k = i then -1 else 0) : Function.Surjective (comb u) := by
  have hinj : Function.Injective (comb u) := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    have h1 : inner ℂ (comb u fun i => conj (z i)) (comb u fun i => conj (z i)) = 0 := by
      have h2 := bil_symm huu z fun i => conj (z i)
      rw [comb_inner]
      simp only [bil, hz, inner_zero_right, mul_zero, Finset.sum_const_zero] at h2
      simpa only [Complex.conj_conj] using h2
    have h3 := inner_self_eq_zero.mp h1
    funext k
    have h4 := key_v hvu k z
    have h5 := comb_inner u (v k) fun i => conj (z i)
    simp only [h3, inner_zero_left, Complex.conj_conj] at h5
    rw [hz, inner_zero_right, ← h5] at h4
    simpa using h4
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).mp hinj

def mult (u : Fin g → E g) (d : ℕ) (l z : Fin g → ℂ) : ℂ := exp (-(π * d / 2 * bil u z z + ∑ i, l i * z i))

theorem mult_diff (u : Fin g → E g) (d : ℕ) (l : Fin g → ℂ) : Differentiable ℂ (mult u d l) := by
  have h : mult u d l = fun z => exp (-(π * d / 2 * (∑ i, ∑ j, z i * (z j * inner ℂ (u i) (u j))) + ∑ i, l i * z i)) := by
    funext z; rw [mult, bil_eq]
  rw [h]
  fun_prop

theorem fac_eq (d : ℕ) (w z : E g) :
    fac ((d : ℂ) • 1) w z = exp (π * d * inner ℂ w z + π * d / 2 * inner ℂ w w) := by
  have h : ∀ x : E g, ((d : ℂ) • (1 : E g →L[ℂ] E g)) x = (d : ℂ) • x := fun x => rfl
  rw [fac, h, h, inner_smul_right, inner_smul_right]
  congr 1; ring

theorem fac_mult {u : Fin g → E g} (huu : ∀ i j, (inner ℂ (u i) (u j)).im = 0) (d : ℕ) (l z t : Fin g → ℂ) :
    fac ((d : ℂ) • 1) (comb u t) (comb u z) * mult u d l (z + t) =
      exp (π * d / 2 * (inner ℂ (comb u t) (comb u t) - bil u t t) - ∑ i, l i * t i) *
        exp (π * d * (inner ℂ (comb u t) (comb u z) - bil u z t)) * mult u d l z := by
  rw [fac_eq, mult, mult, bil_add huu]
  simp only [← Complex.exp_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  congr 1; ring

theorem core (h11 : StFourier) {d m : ℕ} (hd : 0 < d) {u v : Fin g → E g} (huu : ∀ i j, (inner ℂ (u i) (u j)).im = 0)
    (hvu : ∀ k i, (inner ℂ (v k) (u i)).im = if k = i then -1 else 0) (a b : Fin g → ℂ) (ha : ∀ k, a k ≠ 0)
    (hb : ∀ k, b k ≠ 0) (θ : Fin m → E g → ℂ) (hθ : ∀ i, Differentiable ℂ (θ i))
    (hu : ∀ i k x, θ i (x + u k) = a k * fac ((d : ℂ) • 1) (u k) x * θ i x)
    (hv : ∀ i k x, θ i (x + v k) = b k * fac ((d : ℂ) • 1) (v k) x * θ i x) (hli : LinearIndependent ℂ θ) :
    m ≤ d ^ g := by
  have hs := comb_surjective huu hvu
  choose τ hτ using fun k => hs (v k)
  set l : Fin g → ℂ := fun k => Complex.log (a k) with hl
  have hB : ∀ k z, inner ℂ (u k) (comb u z) - bil u z (Pi.single k 1) = 0 := by
    intro k z
    rw [bil, comb_single, key]
    simp [huu]
  refine h11 g d m τ
    (fun k => b k * exp (π * d / 2 * (inner ℂ (v k) (v k) - bil u (τ k) (τ k)) - ∑ i, l i * τ k i))
    (fun i z => θ i (comb u z) * mult u d l z) hd (fun k => mul_ne_zero (hb k) (Complex.exp_ne_zero _)) ?_ ?_ ?_ ?_
  · intro i
    exact ((hθ i).comp (LinearMap.toContinuousLinearMap (comb u)).differentiable).mul (mult_diff u d l)
  · intro i k z
    have h := fac_mult huu d l z (Pi.single k 1)
    have h1 := hB k (Pi.single k 1)
    have h2 : ∑ i, l i * (Pi.single k 1 : Fin g → ℂ) i = Complex.log (a k) := by
      simp [Pi.single_apply, hl]
    rw [comb_single] at h h1
    rw [h1, hB, h2, mul_zero, mul_zero, zero_sub, Complex.exp_zero, Complex.exp_neg, Complex.exp_log (ha k)] at h
    simp only [map_add, comb_single, hu]
    have h3 := mul_inv_cancel₀ (ha k)
    linear_combination (a k * θ i (comb u z)) * h + (θ i (comb u z) * mult u d l z) * h3
  · intro i k z
    have h := fac_mult huu d l z (τ k)
    have h1 : π * d * (inner ℂ (v k) (comb u z) - bil u z (τ k)) = -(2 * π * I * d * z k) := by
      rw [bil, hτ, key_v hvu]; ring
    rw [hτ, h1] at h
    simp only [map_add, hτ, hv]
    linear_combination (b k * θ i (comb u z)) * h
  · rw [Fintype.linearIndependent_iff] at hli ⊢
    intro c hc
    refine hli c ?_
    funext x
    obtain ⟨z, rfl⟩ := hs x
    have h := congrFun hc z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ← mul_assoc, ← Finset.sum_mul] at h ⊢
    exact (mul_eq_zero.mp h).resolve_right (Complex.exp_ne_zero _)

end CountAux

theorem count (h10 : StSymplectic) (h11 : StFourier) : StCount := by
  intro g Ω d m χ θ ⟨ψ, hdet, hψ⟩ hd hχ hθ hli
  have hlat : ∀ a b : HomologyBasisIndex g → ℤ, (inner ℂ (lat Ω a) (lat Ω b)).im = ((a ⬝ᵥ ψ *ᵥ b : ℤ) : ℝ) := by
    intro a b
    rw [lat, lat, hψ]
    simp only [dotProduct, mulVec, Matrix.map_apply]
    push_cast
    rfl
  have hskew : ψᵀ = -ψ := by
    ext s t
    have h1 := hlat (Pi.single s 1) (Pi.single t 1)
    have h2 := hlat (Pi.single t 1) (Pi.single s 1)
    rw [← inner_conj_symm, Complex.conj_im, h1] at h2
    simp only [single_dotProduct, mulVec_single_one, one_mul, Matrix.col_apply] at h2
    simp only [Matrix.transpose_apply, Matrix.neg_apply]
    exact_mod_cast h2.symm
  obtain ⟨Q, -, hQ⟩ := h10 g ψ hskew (by rw [hdet]; exact isUnit_one)
  have hJ : ∀ s t, (inner ℂ (lat Ω fun r => Q r s) (lat Ω fun r => Q r t)).im = ((J (Fin g) ℤ s t : ℤ) : ℝ) := by
    intro s t
    rw [hlat, ← hQ, Matrix.mul_assoc]
    rfl
  refine CountAux.core h11 hd (u := fun k => lat Ω fun r => Q r (Sum.inr k)) (v := fun k => lat Ω fun r => Q r (Sum.inl k))
    ?_ ?_ (fun k => χ fun r => Q r (Sum.inr k)) (fun k => χ fun r => Q r (Sum.inl k)) (fun k => hχ _) (fun k => hχ _) θ
    (fun i => (hθ i).diff) (fun i k x => (hθ i).shift _ x) (fun i k x => (hθ i).shift _ x) hli
  · intro i j
    rw [hJ]; simp [J]
  · intro i j
    rw [hJ]
    by_cases h : i = j <;> simp [J, h]

end AbelianMotives.ClassicalResults₂.AppellHumbert₂
