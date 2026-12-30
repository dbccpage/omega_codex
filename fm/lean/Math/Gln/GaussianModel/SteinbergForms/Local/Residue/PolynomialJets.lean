import Gln.GaussianModel.SteinbergForms.Local.Residue.BezoutianDualBases

noncomputable section
namespace SteinbergForms.Local.Residue
open MvPolynomial
open Finset (sum_congr univ sum_product)

variable {Λ B ι φ ν : Type} [CommRing Λ] [CommRing B] {ℓ D c n M : ℕ}

variable (Λ ι φ) in
abbrev Tot := MvPolynomial (ι ⊕ φ) (MvPolynomial ι Λ)

def lift : MvPolynomial ι Λ →ₐ[Λ] Tot Λ ι φ := aeval fun j => X (.inl j)

@[simp] theorem lift_X (j) : (lift (X j) : Tot Λ ι φ) = X (.inl j) := aeval_X ..
@[simp] theorem lift_C (r) : (lift (C r) : Tot Λ ι φ) = C (C r) := aeval_C ..

theorem hom_lift (ψ : Tot Λ ι φ →+* B) (f) : ψ (lift f) = eval₂ (ψ.comp (C.comp C)) (fun j => ψ (X (.inl j))) f := by
  induction f using MvPolynomial.induction_on <;> simp [*]

theorem map_lift (ψ : Λ →+* B) (f) : map (map ψ) (lift f : Tot Λ ι φ) = lift (map ψ f) := by induction f using MvPolynomial.induction_on <;> simp [*]

def gen : ι ⊕ φ → Tot Λ ι φ := Sum.elim (fun j => C (X j)) fun j => X (.inr j)

def value [Algebra Λ B] (x : ι → B) (z : ι ⊕ φ → B) : Tot Λ ι φ →ₐ[Λ] B := aevalTower (aeval fun j => z (.inl j)) (Sum.elim x fun j => z (.inr j))

section
variable [Algebra Λ B] (x : ι → B) (z : ι ⊕ φ → B)
@[simp] theorem value_C (f : MvPolynomial ι Λ) : value x z (C f) = aeval (fun j => z (.inl j)) f := aevalTower_C ..
@[simp] theorem value_gen (j) : value x z (gen j : Tot Λ ι φ) = z j := by cases j <;> simp [value, gen]
@[simp] theorem value_lift (f : MvPolynomial ι Λ) : value x z (lift f) = aeval x f := by rw [lift, comp_aeval_apply]; simp [value]
end

def eqs (n : ℕ) (Φ : ι ⊕ φ → MvPolynomial ι Λ) (j : ι ⊕ φ) : Tot Λ ι φ := (n : Tot Λ ι φ) * gen j - lift (Φ j)

variable [Fintype ι] [Fintype φ] [Fintype ν] {Φ Φ' : ι ⊕ φ → MvPolynomial ι Λ}

namespace Dual
variable (d : Dual ν ℓ D (eqs n Φ) c)

def row (M : ℕ) (r : ν × (ι →₀ ℕ)) : Tot Λ ι φ →ₗ[Λ] Λ := lcoeff Λ r.2 ∘ₗ (d.coord M r.1).restrictScalars Λ

def jet (M : ℕ) (r : ν × (ι →₀ ℕ)) : MvPolynomial ι Λ →ₗ[Λ] Λ := d.row M r ∘ₗ lift.toLinearMap

theorem jet_apply (r f) : d.jet M r f = (d.coord M r.1 (lift f)).coeff r.2 := rfl

def base (ψ : Λ →+* B) : Dual ν ℓ D (eqs n fun j => map ψ (Φ j)) c := d.map (map ψ) fun j => by cases j <;> simp [eqs, gen, map_lift]

theorem jet_base (ψ : Λ →+* B) (r f) : (d.base ψ).jet M r (map ψ f) = ψ (d.jet M r f) := by
  rw [jet_apply, ← map_lift, base, coord_map, coeff_map, jet_apply]

theorem dvd_jet_sub {M'} (l : M ≤ M') (r f) : (ℓ : Λ) ^ M ∣ d.jet M' r f - d.jet M r f := by
  rw [jet_apply, jet_apply, ← coeff_sub]; rw [coord_apply, coord_apply]; exact pow_dvd_coeff (dvd_res_sub l) _

theorem expand (M) (S : Finset (ι →₀ ℕ)) (f) : ∃ h ∈ Ideal.span ((fun J => (C (monomial J 1) : Tot Λ ι φ)) '' (↑S)ᶜ),
    (ℓ : Λ) ^ c • lift f - ∑ r ∈ univ ×ˢ S, d.jet M r f • (C (monomial r.2 1) * d.β r.1) - h ∈
      Ideal.span (insert ((ℓ : Tot Λ ι φ) ^ M) (.range (eqs n Φ))) := by
  classical
  have tail (g : MvPolynomial ι Λ) : C (g - ∑ J ∈ S, monomial J (g.coeff J)) ∈ Ideal.span ((fun J => (C (monomial J 1) : Tot Λ ι φ)) '' (↑S)ᶜ) := by
    refine map_mem_of_span C (s := (monomial · 1) '' (↑S)ᶜ) (mem_ideal_span_monomial_image.2 fun J m => ⟨J, fun s => ?_, le_rfl⟩)
      (Set.forall_mem_image.2 fun J m => Ideal.subset_span ⟨J, m, rfl⟩)
    simp [coeff_sum, coeff_monomial, Finset.mem_coe.1 s] at m
  refine ⟨_, Ideal.sum_mem _ (t := univ) fun i _ => Ideal.mul_mem_right (d.β i) _ (tail (d.coord M i (lift f))), ?_⟩
  convert d.sub_mem M (lift f) using 1
  rw [sub_sub, sum_product, ← Finset.sum_add_distrib, Algebra.smul_def, map_pow, map_natCast]
  congr 2 with i : 1
  rw [map_sub, sub_mul, map_sum, Finset.sum_mul, add_sub_left_comm, ← coord_apply, add_eq_left, sub_eq_zero]
  refine sum_congr rfl fun J _ => ?_
  rw [Algebra.smul_def, ← mul_assoc]; congr 1
  exact (map_mul C (C _) _).symm.trans (by rw [C_mul_monomial, mul_one]; rfl)

theorem slow (d' : Dual ν ℓ D (eqs n Φ') c) {η : Λ} (h : ∀ j, C (n * η) ∣ Φ' j - Φ j) (M) (r : ν × (ι →₀ ℕ)) :
    ∃ b : ν × (ι →₀ ℕ) → Λ, ∀ (S : Finset (ι →₀ ℕ)) m, (ℓ : Λ) ^ M ∣ η ^ m → (∀ J ∉ S, ∃ j, r.2 j + m < J j) →
      ∀ f, (ℓ : Λ) ^ M ∣ ℓ ^ c * d.jet M r f - ∑ s ∈ univ ×ˢ S, b s * d'.jet M s f := by
  choose q hq using h
  let σ : Tot Λ ι φ →ₐ[Λ] Tot Λ ι φ := value (fun j => X (.inl j)) fun j => gen j + C (C η) * lift (q j)
  refine ⟨fun s => d.row M r (σ (C (monomial s.2 1) * d'.β s.1)), fun S m e far f => ?_⟩
  let I : Ideal (MvPolynomial ι Λ) := .span (insert ((ℓ : MvPolynomial ι Λ) ^ M) (.range fun j => X j ^ (r.2 j + 1)))
  have l : (ℓ : MvPolynomial ι Λ) ^ M ∈ I := Ideal.subset_span (.inl rfl)
  let K : Ideal (Tot Λ ι φ) := .span (.range (eqs n Φ) ∪ .range (monic ℓ D d.g) ∪ C '' I)
  have up {x} (m : x ∈ I) : C x ∈ K := Ideal.subset_span (.inr ⟨x, m, rfl⟩)
  obtain ⟨h, a, b⟩ := d'.expand M S f
  replace a : σ h ∈ K := map_mem_of_span σ.toRingHom a <| Set.forall_mem_image.2 fun J o => by
    obtain ⟨j, lt⟩ := far J o
    change value _ _ _ ∈ K
    rw [value_C, aeval_monomial, Finsupp.prod_pow]
    refine K.mul_mem_left _ (K.prod_mem (Finset.mem_univ j) (K.add_pow_mem_of_pow_mem_of_le (m := r.2 j + 1) (n := m) ?_ ?_ (by omega)))
    · simpa [gen] using up (Ideal.subset_span (.inr ⟨j, rfl⟩))
    · rw [mul_pow, ← C_pow]; exact K.mul_mem_right _ (up (I.mem_of_dvd (by simpa using map_dvd (C (σ := ι)) e) l))
  replace b : σ _ ∈ K := map_mem_of_span σ.toRingHom b <| by
    rintro _ (rfl | ⟨j, rfl⟩)
    · simpa using up l
    refine Ideal.subset_span (.inl (.inl ⟨j, ?_⟩))
    have e : (lift _ : Tot Λ ι φ) = _ := congr(lift $(hq j))
    have s : σ (lift (Φ' j)) = lift (Φ' j) := value_lift ..
    simp only [map_sub, map_mul, map_natCast, lift_C] at e
    change _ = σ _
    rw [eqs, eqs, map_sub, map_mul, map_natCast, s, value_gen]; linear_combination e
  obtain ⟨x, y, m, e⟩ := Ideal.mem_span_insert.1 (d.coord_mem l (add_mem b a) r.1)
  obtain ⟨y, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 m
  have z : d.row M r (σ _ + σ h) = lcoeff Λ r.2 _ := congrArg (lcoeff Λ r.2) e
  rw [← map_add σ, sub_add_cancel, map_add, map_sum (lcoeff Λ r.2)] at z
  simp only [lcoeff_apply, coeff_mul_X_pow (Nat.lt_add_one _), Finset.sum_const_zero, add_zero] at z
  convert pow_dvd_coeff (ℓ := ℓ) (M := M) (dvd_mul_left _ x) r.2
  rw [← z]; simp only [map_sub, map_sum, map_smul, smul_eq_mul, show σ (lift f) = lift f from value_lift .., mul_comm (d'.jet _ _ _)]; rfl

end Dual
end SteinbergForms.Local.Residue
