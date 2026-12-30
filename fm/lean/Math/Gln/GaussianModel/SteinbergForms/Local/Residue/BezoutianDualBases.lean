import Gln.GaussianModel.SteinbergForms.Local.Residue.WiebeLemma

noncomputable section
namespace SteinbergForms.Local.Residue
open MvPolynomial Matrix Finset

variable {R B μ ν : Type} [CommRing R] [CommRing B] [Fintype μ] [Fintype ν] (ℓ D : ℕ)

def cof (x g : B) : ℕ → B
  | 0 => 1
  | M + 1 => x ^ (D + 1) * cof x g M + (ℓ * g) ^ (M + 1)

theorem mul_cof (x g : B) (M) : (x ^ (D + 1) - ℓ * g) * cof ℓ D x g M = x ^ ((D + 1) * M + D + 1) - ℓ ^ M * (ℓ * g ^ (M + 1)) := by
  induction M with
  | zero => simp [cof]
  | succ M h => rw [cof]; linear_combination x ^ (D + 1) * h

theorem map_cof (ψ : R →+* B) (x g M) : ψ (cof ℓ D x g M) = cof ℓ D (ψ x) (ψ g) M := by induction M <;> simp [cof, *]

def monic (g : μ → MvPolynomial μ R) (j : μ) : MvPolynomial μ R := X j ^ (D + 1) - (ℓ : MvPolynomial μ R) * g j

omit [Fintype μ] in
theorem map_monic (ψ : R →+* B) (g) (j : μ) : map ψ (monic ℓ D g j) = monic ℓ D (fun j => map ψ (g j)) j := by simp [monic]

def res (g : μ → MvPolynomial μ R) (M : ℕ) : MvPolynomial μ R →ₗ[R] R :=
  lcoeff R (top ((D + 1) * M + D)) ∘ₗ LinearMap.mulRight R (∏ j, cof ℓ D (X j) (g j) M)

variable {ℓ D} {g eq : μ → MvPolynomial μ R} {f : MvPolynomial μ R} {c M : ℕ}

theorem res_apply : res ℓ D g M f = (f * ∏ j, cof ℓ D (X j) (g j) M).coeff (top ((D + 1) * M + D)) := rfl

theorem map_res (ψ : R →+* B) : ψ (res ℓ D g M f) = res ℓ D (fun j => map ψ (g j)) M (map ψ f) := by
  rw [res_apply, res_apply, ← coeff_map]; simp only [map_mul, map_prod, map_cof, map_X]

omit [Fintype μ] in
theorem pow_dvd_coeff (h : (ℓ : MvPolynomial μ R) ^ M ∣ f) (d) : (ℓ : R) ^ M ∣ f.coeff d := (C_dvd_iff_dvd_coeff _ _).1 (by simpa using h) d

theorem dvd_res (m : f ∈ Ideal.span (.range (monic ℓ D g))) : (ℓ : R) ^ M ∣ res ℓ D g M f := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 m
  rw [map_sum]; refine dvd_sum fun j m => ?_
  obtain ⟨q, e⟩ := dvd_prod_of_mem (fun j => cof ℓ D (X j) (g j) M) m
  rw [res_apply, e, ← mul_assoc, mul_assoc (c j), monic, mul_cof, mul_right_comm, mul_sub, coeff_sub, coeff_mul_X_pow (by simp)]
  exact dvd_sub (dvd_zero _) (pow_dvd_coeff ((dvd_mul_right _ _).mul_left _) _)

theorem dvd_res_sub {M'} (l : M ≤ M') : (ℓ : R) ^ M ∣ res ℓ D g M' f - res ℓ D g M f := by
  induction M', l using Nat.le_induction with
  | base => simp
  | succ N l h =>
    rw [← sub_add_sub_cancel _ (res ℓ D g N f)]
    refine dvd_add ((pow_dvd_pow _ (l.trans N.le_succ)).trans ?_) h
    have : (ℓ : MvPolynomial μ R) ^ (N + 1) ∣ ∏ j, cof ℓ D (X j) (g j) (N + 1) - ∏ j, X j ^ (D + 1) * cof ℓ D (X j) (g j) N := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, map_prod, map_prod]
      exact prod_congr rfl fun j _ => Ideal.Quotient.eq.2 (by simp [cof, mul_pow, Ideal.mem_span_singleton])
    convert pow_dvd_coeff (this.mul_left f) (top ((D + 1) * (N + 1) + D)) using 1
    rw [mul_sub, coeff_sub, res_apply, res_apply, prod_mul_distrib, prod_X_pow, mul_left_comm f, sub_right_inj,
      show (top ((D + 1) * (N + 1) + D) : μ →₀ ℕ) = top (D + 1) + top ((D + 1) * N + D) by ext; simp; ring]
    exact ((coeff_monomial_mul ..).trans (one_mul _)).symm

variable (ℓ D c ν eq) in
structure Dual where
  g : μ → MvPolynomial μ R
  p : ν → MvPolynomial μ R
  β : ν → MvPolynomial μ R
  mul_mem (i j) : eq j * p i ∈ Ideal.span (.range (monic ℓ D g))
  sub_mem (M : ℕ) (f : MvPolynomial μ R) : (ℓ : MvPolynomial μ R) ^ c * f - ∑ i, C (res ℓ D g M (f * p i)) * β i ∈ Ideal.span (insert ((ℓ : MvPolynomial μ R) ^ M) (.range eq))

theorem exists_dual (h : ∀ j, (ℓ : MvPolynomial μ R) ^ c * monic ℓ D g j ∈ Ideal.span (.range eq)) :
    ∃ s : Finset (μ →₀ ℕ), Nonempty (Dual s ℓ D eq (c * Fintype.card μ)) := by
  classical
  choose a ha using fun j => Ideal.mem_span_range_iff_exists_fun.1 (h j)
  choose z hz using fun j => exists_taylor (X : μ → MvPolynomial μ R) (map C (eq j))
  replace ha (j) : (of a *ᵥ eq) j = _ := ha j
  refine ⟨(of z).det.support, ⟨g, fun d => monomial d.1 1 * (of a).det, fun d => (of z).det.coeff d.1, fun d j => ?_, fun M f => ?_⟩⟩
  · rw [mul_comm, mul_assoc, det_mul_eq]
    exact Ideal.mul_mem_left _ _ (sum_mem fun k _ => Ideal.mul_mem_left _ _ (ha k ▸ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)))
  set I := Ideal.span (insert ((ℓ : MvPolynomial μ R) ^ M) (.range eq))
  obtain ⟨B, _, π, ker⟩ : ∃ (B : Type) (_ : CommRing B) (π : MvPolynomial μ R →+* B), ∀ x, π x = 0 ↔ x ∈ I :=
    ⟨_, inferInstance, Ideal.Quotient.mk I, fun _ => Ideal.Quotient.eq_zero_iff_mem⟩
  let ψ := π.comp C
  have e (j) : π (eq j) = 0 := (ker _).2 (Ideal.subset_span (.inr ⟨j, rfl⟩))
  have l : (ℓ : MvPolynomial μ B) ^ M = 0 := by simpa using congrArg (C (σ := μ)) ((ker _).2 (Ideal.subset_span (.inl rfl)))
  have Z : (map π).mapMatrix (of z) *ᵥ off (fun j => π (X j)) = map ψ ∘ eq := funext fun j => by
    have := congr(map π $(hz j))
    simp only [map_sum, map_mul, off, map_sub, map_X, map_C, e, C_0, MvPolynomial.map_map] at this
    rw [eval_map, eval₂_eta, e, C_0] at this
    exact this.trans (sub_zero _)
  have := coeff_mul_det (x := fun j => π (X j)) (c := ℓ ^ c) (L := (D + 1) * M + D)
    (A := (map ψ).mapMatrix (diagonal (fun j => cof ℓ D (X j) (g j) M) * of a) * (map π).mapMatrix (of z)) (funext fun j => by
      rw [← mulVec_mulVec, Z, RingHom.mapMatrix_apply, ← RingHom.map_mulVec, ← mulVec_mulVec, mulVec_diagonal, ha, mul_comm, mul_assoc, monic, mul_cof]
      simp [l]) (map ψ f)
  rw [← ker, map_sub, sub_eq_zero]
  refine Eq.trans ?_ (this.symm.trans ?_)
  · rw [map_mul, map_pow, map_natCast, eval_map, pow_mul]; congr 1
    exact (congrArg π (eval₂_eta f)).symm.trans (eval₂_comp_left π C X f)
  rw [det_mul, ← RingHom.map_det, ← RingHom.map_det, ← mul_assoc, ← map_mul, det_mul, det_diagonal]
  conv_lhs => rw [(of z).det.as_sum, ← sum_coe_sort, map_sum, mul_sum, coeff_sum]
  rw [map_sum]; refine sum_congr rfl fun d _ => ?_
  change _ = π _
  rw [map_mul π, res_apply, mul_comm (π _), ← π.comp_apply C, ← coeff_map ψ, ← coeff_C_mul, map_monomial, ← mul_one (π _), ← C_mul_monomial]
  congr 2
  simp only [map_mul, map_monomial, map_one]; ring

namespace Dual
variable (d : Dual ν ℓ D eq c)

def coord (M : ℕ) (i : ν) : MvPolynomial μ R →ₗ[R] R := res ℓ D d.g M ∘ₗ LinearMap.mulRight R (d.p i)

theorem coord_apply (i) : d.coord M i f = res ℓ D d.g M (f * d.p i) := rfl

theorem coord_mem {I : Ideal R} (l : (ℓ : R) ^ M ∈ I) (m : f ∈ Ideal.span (.range eq ∪ .range (monic ℓ D d.g) ∪ C '' I)) (i) : d.coord M i f ∈ I := by
  suffices ∀ q, d.coord M i (q * f) ∈ I by simpa using this 1
  induction m using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ a b => intro q; simpa [mul_add] using add_mem (a q) (b q)
  | smul r _ _ a => intro q; simpa [mul_assoc] using a (q * r)
  | mem f m =>
    intro q
    obtain (⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨r, m, rfl⟩ := m
    · rw [coord_apply, mul_assoc]; exact I.mem_of_dvd (dvd_res (Ideal.mul_mem_left _ _ (d.mul_mem i j))) l
    · rw [coord_apply]; exact I.mem_of_dvd (dvd_res (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)))) l
    · rw [mul_comm, ← smul_eq_C_mul, map_smul]; exact I.mul_mem_right _ m

protected def map (ψ : R →+* B) {eq' : μ → MvPolynomial μ B} (e : ∀ j, map ψ (eq j) = eq' j) : Dual ν ℓ D eq' c where
  g j := map ψ (d.g j)
  p i := map ψ (d.p i)
  β i := map ψ (d.β i)
  mul_mem i j := by
    rw [← e, ← map_mul]
    exact map_mem_of_span _ (d.mul_mem i j) (Set.forall_mem_range.2 fun j => Ideal.subset_span ⟨j, (map_monic ..).symm⟩)
  sub_mem M f := by
    induction f using MvPolynomial.induction_on' with
    | add f g a b => convert add_mem a b using 1; simp only [add_mul, map_add, sum_add_distrib]; ring
    | monomial n b =>
      have := map_mem_of_span (map ψ) (I := Ideal.span (insert ((ℓ : MvPolynomial μ B) ^ M) (.range eq'))) (d.sub_mem M (monomial n 1)) (by
        rintro _ (rfl | ⟨j, rfl⟩) <;> apply Ideal.subset_span <;> simp [e])
      convert Ideal.mul_mem_left _ (C b) this using 1
      rw [show monomial n b = b • monomial n (1 : B) by simp [smul_monomial]]
      simp only [smul_mul_assoc, map_smul]
      simp [map_res ψ, smul_eq_C_mul, mul_sub, mul_sum, mul_assoc, mul_left_comm]

theorem coord_map (ψ : R →+* B) {eq' : μ → MvPolynomial μ B} (e : ∀ j, map ψ (eq j) = eq' j) (i) : (d.map ψ e).coord M i (map ψ f) = ψ (d.coord M i f) := by
  rw [coord_apply, coord_apply, map_res, map_mul (map ψ)]; rfl

end Dual
end SteinbergForms.Local.Residue
