import Gln.GaussianModel.QuaternionForms.ModularCurves.QSeries.LeadingTerms

noncomputable section
namespace QuaternionForms.Modular
open HahnSeries Finset Real

abbrev Ser := HahnSeries ℚ ℂ

instance : CharZero Ser := (RingHom.charZero_iff (C_injective (Γ := ℚ) (R := ℂ))).1 inferInstance

variable {F G : Ser} {α : ℚ} {h : ℕ} {c : ℂ}

def cis (z : ℂ) : ℂ := Complex.exp (2 * π * Complex.I * z)

theorem cis_add (z w : ℂ) : cis (z + w) = cis z * cis w := by simp [cis, mul_add, Complex.exp_add]

@[simp] theorem cis_zero : cis 0 = 1 := by simp [cis]

@[simp] theorem cis_ne_zero (z : ℂ) : cis z ≠ 0 := Complex.exp_ne_zero _

theorem cis_pow (z : ℂ) (n : ℕ) : cis z ^ n = cis (n * z) := by simp only [cis, ← Complex.exp_nat_mul]; ring_nf

theorem norm_cis (z : ℂ) : ‖cis z‖ = exp (-(2 * π * z.im)) := by simp [cis, Complex.norm_exp]

theorem cis_eq_one {z : ℂ} : cis z = 1 ↔ ∃ n : ℤ, z = n := by
  simp only [cis, Complex.exp_eq_one_iff, mul_comm _ z, mul_left_inj' Complex.two_pi_I_ne_zero]

def tw (φ : ℚ → ℂ) : Ser →+ Ser where
  toFun F := ⟨fun α => φ α * F.coeff α, F.isPWO_support.mono fun _ => right_ne_zero_of_mul⟩
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp [mul_add]

@[simp] theorem coeff_tw (φ : ℚ → ℂ) : (tw φ F).coeff α = φ α * F.coeff α := rfl

theorem coeff_C_mul : (C c * F).coeff α = c * F.coeff α := coeff_single_zero_mul

theorem tw_C (φ : ℚ → ℂ) : tw φ (C c) = C (φ 0 * c) := by ext α; by_cases e : α = 0 <;> simp [e, -map_mul]

theorem Lead.tw (l : Lead F α c) (φ : ℚ → ℂ) : Lead (tw φ F) α (φ α * c) := ⟨fun β e => by simp [l.lt β e], by simp [l.eq]⟩

theorem coeff_tw_mul (φ ψ : ℚ → ℂ) : (tw φ F * tw ψ G).coeff α =
    ∑ x ∈ Finset.antidiagonal F.isPWO_support G.isPWO_support α, φ x.1 * ψ x.2 * (F.coeff x.1 * G.coeff x.2) := by
  rw [coeff_mul]
  refine sum_subset_zero_on_sdiff (fun x hx => ?_) (fun x hx => ?_) fun x _ => by simp only [coeff_tw]; ring
  · simp_all
  · simp only [mem_sdiff, Finset.mem_antidiagonal, mem_support, coeff_tw, ne_eq, mul_eq_zero] at hx ⊢; tauto

theorem tw_mul {ι : Type*} (s : Finset ι) {χ : ℚ → ℂ} (φ ψ : ι → ℚ → ℂ) (e : ∀ α β, χ (α + β) = ∑ i ∈ s, φ i α * ψ i β) (F G : Ser) :
    tw χ (F * G) = ∑ i ∈ s, tw (φ i) F * tw (ψ i) G := by
  ext α
  simp only [coeff_sum, coeff_tw_mul]
  rw [sum_comm, coeff_tw, coeff_mul, mul_sum]
  exact sum_congr rfl fun x hx => by rw [← sum_mul, ← e, (Finset.mem_antidiagonal.1 hx).2.2]

def der : Ser →+ Ser := tw (↑)

@[simp] theorem coeff_der : (der F).coeff α = α * F.coeff α := rfl

theorem der_mul (F G : Ser) : der (F * G) = der F * G + F * der G := by
  have e (F) : tw 1 F = F := by ext; simp
  simpa [e, der] using tw_mul univ (χ := (↑)) ![(↑), 1] ![1, (↑)] (by simp) F G

theorem der_C : der (C c) = 0 := by rw [der, tw_C]; simp

theorem der_one : der 1 = 0 := by simpa using der_C (c := 1)

theorem der_eval (P : Polynomial ℂ) (F : Ser) : der (P.eval₂ C F) = P.derivative.eval₂ C F * der F := by
  induction P using Polynomial.induction_on with
  | C a => rw [Polynomial.eval₂_C, der_C]; simp
  | add P Q p q => simp only [Polynomial.eval₂_add, map_add, p, q, add_mul]
  | monomial n a p =>
    rw [pow_succ, ← mul_assoc, Polynomial.eval₂_mul_X, der_mul, p, Polynomial.derivative_mul (g := .X)]
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul_X, Polynomial.derivative_X, mul_one]; ring

def rot (b : ℂ) : Ser →+* Ser where
  __ := tw fun α => cis (α * b)
  map_one' := by simpa using tw_C (c := 1) fun α => cis (α * b)
  map_mul' F G := by
    simpa using tw_mul {()} (χ := fun α => cis (α * b)) (fun _ α => cis (α * b)) (fun _ α => cis (α * b)) (by simp [add_mul, cis_add]) F G

@[simp] theorem coeff_rot (b : ℂ) : (rot b F).coeff α = cis (α * b) * F.coeff α := rfl

theorem rot_C (b : ℂ) : rot b (C c) = C c := (tw_C _).trans (by simp)

def scale {R : Type*} [CommRing R] (a : ℚ) (ha : 0 < a) : HahnSeries ℚ R →+* HahnSeries ℚ R :=
  embDomainRingHom (.mulRight a) (mul_left_injective₀ ha.ne') fun _ _ => mul_le_mul_iff_left₀ ha

@[simp] theorem coeff_scale {R : Type*} [CommRing R] {a : ℚ} (ha : 0 < a) (F : HahnSeries ℚ R) : (scale a ha F).coeff α = F.coeff (α / a) := by
  conv_lhs => rw [← div_mul_cancel₀ α ha.ne']
  exact embDomain_coeff (f := ⟨⟨_, _⟩, _⟩) (a := α / a)

def grid (h : ℕ) : Subfield Ser := (rot h).eqLocusField (.id _)

theorem mem_grid' : F ∈ grid h ↔ rot h F = F := Iff.rfl

theorem mem_grid : F ∈ grid h ↔ ∀ α, F.coeff α ≠ 0 → ∃ n : ℤ, α * h = n := by
  rw [mem_grid', HahnSeries.ext_iff, funext_iff]
  refine forall_congr' fun α => ?_
  by_cases e : F.coeff α = 0 <;> simp [e, cis_eq_one]
  norm_cast

theorem C_mem_grid : C c ∈ grid h := rot_C _

theorem grid_of_support (k : F ∈ grid h) (e : ∀ α, F.coeff α = 0 → G.coeff α = 0) : G ∈ grid h :=
  mem_grid.2 fun α n => mem_grid.1 k α (mt (e α) n)

theorem tw_mem_grid (k : F ∈ grid h) (φ) : tw φ F ∈ grid h := grid_of_support k fun α e => by simp [e]

theorem grid_mono {h' : ℕ} (k : F ∈ grid h) (d : h ∣ h') : F ∈ grid h' := mem_grid.2 fun α n => by
  obtain ⟨m, rfl⟩ := d
  obtain ⟨n, e⟩ := mem_grid.1 k α n
  exact ⟨n * m, by push_cast; rw [← e, mul_assoc]⟩

theorem grid_of_pow {m : ℕ} (hm : m ≠ 0) (k : F ^ m ∈ grid h) : F ∈ grid (m * h) := by
  obtain ⟨ζ, z, e⟩ := exists_of_pow_eq C hm ((map_pow _ _ _).symm.trans (mem_grid'.1 k))
  refine mem_grid'.2 (HahnSeries.ext (funext fun α => ?_))
  have := congrArg (·.coeff α) e
  simp only [coeff_C_mul, coeff_rot, mul_eq_mul_right_iff] at this
  obtain rfl | e := this
  · rw [coeff_rot, Nat.cast_mul, mul_left_comm, ← cis_pow, z, one_mul]
  · simp [e]

theorem grid_finite (hh : h ≠ 0) (k : F ∈ grid h) (M : ℚ) : {α | F.coeff α ≠ 0 ∧ α ≤ M}.Finite := by
  refine ((Set.finite_Icc ⌈F.order * h⌉ ⌊M * h⌋).image fun n : ℤ => (n / h : ℚ)).subset fun α ⟨a, b⟩ => ?_
  obtain ⟨n, e⟩ := mem_grid.1 k α a
  have := order_le_of_coeff_ne_zero a
  exact ⟨n, ⟨Int.ceil_le.2 (by rw [← e]; gcongr), Int.le_floor.2 (by rw [← e]; gcongr)⟩, by simp [← e, hh]⟩

end QuaternionForms.Modular
