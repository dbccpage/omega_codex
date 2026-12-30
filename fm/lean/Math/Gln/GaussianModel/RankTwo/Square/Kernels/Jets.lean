import Gln.GaussianModel.RankTwo.Square.Kernels.Factor

noncomputable section
namespace RankTwoForms.Square.Factor
open GaussianFoundations GaussianFoundations.Integers Lin.Sub Filter Topology MeasureTheory Set Real
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ : Type} [Finite ι] [Finite κ] {Θ : Integers.Theta L} {Q : Square Θ}
  (F : Q.Factor) {φ : Posn → ℝ} {A B U V : L.Sub ι}

theorem mass_mul_jets (p : mass φ ≠ 0) (U A : L.Sub ι) : mass φ * F.jets φ U A = F.width * exc U (A ⊔ (F.K φ).pow ι) := mul_div_cancel₀ _ p

theorem rk_inf_K (p : mass φ ≠ 0) (U A : L.Sub ι) : F.width * rk (U ⊓ (A ⊔ (F.K φ).pow ι)) = F.width * rk U - mass φ * F.jets φ U A := by
  rw [F.mass_mul_jets p, excess_eq_rank_sub_rank_inf₂]; ring

theorem jets_of_le (l : U ≤ A ⊔ (F.K φ).pow ι) : F.jets φ U A = 0 := by simp [jets, l]
theorem jets_eq_zero (p : mass φ ≠ 0) : F.jets φ U A = 0 ↔ U ≤ A ⊔ (F.K φ).pow ι := by simp [jets, p]
@[simp] theorem jets_self : F.jets φ U U = 0 := F.jets_of_le le_sup_left
@[simp] theorem bot_jets : F.jets φ ⊥ A = 0 := F.jets_of_le bot_le
@[simp] theorem jets_top : F.jets φ U ⊤ = 0 := F.jets_of_le (by simp)
@[simp] theorem jets_sup_K : F.jets φ U (A ⊔ (F.K φ).pow ι) = F.jets φ U A := by simp [jets]
@[simp] theorem sup_K_jets : F.jets φ (U ⊔ (F.K φ).pow ι) A = F.jets φ U A := by rw [jets, jets, exc, exc, ← sup_sup_distrib_right, sup_assoc]

theorem jets_sup (U V A : L.Sub ι) : F.jets φ (U ⊔ V) A = F.jets φ U (V ⊔ A) + F.jets φ V A := by simp only [jets, exc, sup_assoc]; ring
theorem jets_eq_sub (U A : L.Sub ι) : F.jets φ U A = F.jets φ (U ⊔ A) ⊥ - F.jets φ A ⊥ := by simp [jets_sup]
theorem jets_swap (U A : L.Sub ι) : F.jets φ A U = F.jets φ U A + F.jets φ A ⊥ - F.jets φ U ⊥ := by
  rw [F.jets_eq_sub A U, F.jets_eq_sub U A, sup_comm]; ring
theorem jets_prod (U A : L.Sub ι) (V B : L.Sub κ) : F.jets φ (U.prod V) (A.prod B) = F.jets φ U A + F.jets φ V B := by
  simp only [jets, pow_sum, ← Lin.Sub.prod_sup, excess_prod₂]; ring

@[fun_prop] theorem continuous_jets {T : Type*} [TopologicalSpace T] {U A : T → L.Sub ι} (u : Continuous U) (a : Continuous A) :
    Continuous fun t => F.jets φ (U t) (A t) := by unfold jets; fun_prop

theorem continuous_jets_shift (p : Profile φ) {U A : Posn → L.Sub ι} (u : Continuous U) (a : Continuous A) :
    Continuous fun t => F.jets (shift t φ) (U t) (A t) := by have := F.continuous_K_shift p; simp only [jets, mass_shift]; fun_prop

theorem jets_copy (g) (U A : L.Sub ι) : (F.copy g).jets φ (perm g U) (perm g A) = F.jets φ U A := by
  rw [jets, jets, ← (perm g).excess_hom_eq U]; simp only [copy_width, copy_K, Hom.map_sup, Lax.map_pow]

theorem jets_perm {g : Equiv.Perm Site} (h : ∀ s ∈ F.sites, g s = s) (U A : L.Sub ι) : F.jets φ (perm g U) (perm g A) = F.jets φ U A := by
  rw [← F.jets_copy g U]; simp only [jets, copy_width, copy_K, On.fixed (F.on_K φ) h]

theorem jets_tr (p : Profile φ) (t) (u : Θ.field U) (a : Θ.field A) : F.jets (shift t φ) (Θ.tr t U) (Θ.tr t A) = F.jets φ U A := by
  have k : Θ.field ((F.K φ).pow ι) := Θ.field.pow (F.K_mem φ)
  rw [jets, jets, ← (Θ.tr t).exc_apply_apply u (Θ.field.sup a k), PHom.map_sup _ a k, PHom.map_pow _ (F.K_mem φ), F.tr_K p, mass_shift]

theorem jets_inf_pow {R : L.Sub Unit} (o : On F.sitesᶜ R) (u : Indep U R) (a : Indep A R) : F.jets φ (U ⊓ R.pow ι) A = rk R * F.jets φ U A := by
  have := (F.indep_K o φ).symm
  rw [jets, jets, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_right_comm, rk_inf_pow u, rk_inf_pow (by indep)]; ring

variable (p : Profile φ)
include p

theorem jets_nonneg (U A : L.Sub ι) : 0 ≤ F.jets φ U A := div_nonneg (mul_nonneg F.width_pos.le (exc_nonneg ..)) p.mass_nonneg

theorem jets_le_of_excess {V B : L.Sub κ} (l : exc U (A ⊔ (F.K φ).pow ι) ≤ exc V (B ⊔ (F.K φ).pow κ)) : F.jets φ U A ≤ F.jets φ V B :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left l F.width_pos.le) p.mass_nonneg

theorem jets_le_add_of_excess {U' A' : L.Sub ι} (l : exc U (A ⊔ (F.K φ).pow ι) ≤ exc V (B ⊔ (F.K φ).pow ι) + exc U' (A' ⊔ (F.K φ).pow ι)) :
    F.jets φ U A ≤ F.jets φ V B + F.jets φ U' A' := by
  simp only [jets, ← add_div, ← mul_add]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left l F.width_pos.le) p.mass_nonneg

theorem jets_mono (u : U ≤ V) (a : B ≤ A) : F.jets φ U A ≤ F.jets φ V B := F.jets_le_of_excess p (by gcongr)
theorem jets_sup_le (U V A : L.Sub ι) : F.jets φ (U ⊔ V) A ≤ F.jets φ U A + F.jets φ V A := F.jets_le_add_of_excess p (excess_sup_le₂ ..)
theorem jets_triangle (U A B : L.Sub ι) : F.jets φ U B ≤ F.jets φ U A + F.jets φ A B :=
  (F.jets_mono p (le_sup_left (b := A)) le_rfl).trans ((F.jets_sup ..).trans_le (add_le_add_left (F.jets_mono p le_rfl le_sup_left) _))

theorem jets_map_le (f : Mat ι κ) (U A : L.Sub ι) : F.jets φ (U.map f) (A.map f) ≤ F.jets φ U A :=
  F.jets_le_of_excess p ((excess_mono₃ le_rfl (by rw [Lin.Sub.map_sup]; exact sup_le_sup_left (map_le_iff.2 (pow_le_comap _ f)) _)).trans (excess_map_le₃ f ..))

theorem jets_le_excess (U A : L.Sub ι) : F.jets φ U A ≤ F.width * exc U A / mass φ :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (excess_mono₃ le_rfl le_sup_left) F.width_pos.le) p.mass_nonneg

theorem jets_off_le (a : On F.sitesᶜ A) (b : On F.sitesᶜ B) : F.jets φ A B ≤ exc A B := by
  rw [← sup_K_jets, jets, excess_sup_pow₂ (F.indep_K a φ) (F.indep_K b φ), mul_left_comm]
  exact div_le_of_le_mul₀ p.mass_nonneg (exc_nonneg ..) (mul_le_mul_of_nonneg_left (F.width_mul_corank_kernel_le p) (exc_nonneg ..))

theorem jets_off (n : 0 < mass φ) (m : mass φ ≤ F.width) (a : On F.sitesᶜ A) (b : On F.sitesᶜ B) : F.jets φ A B = exc A B := by
  rw [← sup_K_jets, jets, excess_sup_pow₂ (F.indep_K a φ) (F.indep_K b φ), F.corank_kernel_eq_mass_div_width p m]; field_simp [F.width_ne_zero]

theorem jets_off_bot (n : 0 < mass φ) (m : mass φ ≤ F.width) (a : On F.sitesᶜ A) : F.jets φ A ⊥ = rk A := by
  simpa using F.jets_off p n m a (Class.bot _)

theorem jets_le_card (U A : L.Sub ι) : F.jets φ U A ≤ Nat.card ι :=
  (F.jets_mono p le_top bot_le).trans ((F.jets_off_le p (Class.top _) (Class.bot _)).trans_eq (by simp))

theorem jets_le_add_excess (U : L.Sub ι) (a : On F.sitesᶜ A) (b : On F.sitesᶜ B) : F.jets φ U B ≤ F.jets φ U A + exc A B :=
  (F.jets_triangle p U A B).trans (add_le_add_right (F.jets_off_le p a b) _)

theorem jets_inf_le (U : L.Sub ι) (a : On F.sitesᶜ A) (b : On F.sitesᶜ B) : F.jets φ U (A ⊓ B) ≤ F.jets φ U A + F.jets φ U B :=
  F.jets_le_add_of_excess p (inf_sup_pow (F.indep_K a φ) (F.indep_K b φ) ▸ excess_inf_le₂ ..)

omit p in
theorem jets_comap (f : Mat κ ι) (U : L.Sub κ) (a : On F.sitesᶜ A) : F.jets φ U (A.comap f) = F.jets φ (U.map f) A := by
  rw [jets, jets, ← comap_sup_pow (F.indep_K a φ), Orbits.excess_comap₂]

end RankTwoForms.Square.Factor
