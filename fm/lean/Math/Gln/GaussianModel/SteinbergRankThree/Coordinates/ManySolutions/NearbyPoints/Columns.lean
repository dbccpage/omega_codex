import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.ThinJets.Main
import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.ThinJets.BoxPolynomials

noncomputable section

namespace SteinbergRankThree.Coordinates.Many.Near
open Filter Topology GaussianFoundations Maass RankTwoForms Half Real

theorem coeff_rescale {R ν : Type} [CommRing R] (ρ : R) (f : MvPolynomial ν R) (d) :
    (f.aeval fun k => (.C ρ * .X k : MvPolynomial ν R)).coeff d = ρ ^ d.degree * f.coeff d := by
  classical
  induction f using MvPolynomial.induction_on' with
  | add f g a b => simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, a, b, mul_add]
  | monomial e c =>
    have : (MvPolynomial.monomial e c).aeval (fun k => (.C ρ * .X k : MvPolynomial ν R)) = .C (ρ ^ e.degree) * MvPolynomial.monomial e c := by
      rw [MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq]
      simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply, map_pow, MvPolynomial.algebraMap_eq]
      ring
    rw [this, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
    split_ifs with h <;> simp [h]

variable [Datum] {σ : Scale} {α : Type} {𝕜 : Coef} {z₀ z : Fin 3 → Cl} {v : Fin 3 → Fin 3 → Cl} {B w : ℝ} {m : ℕ} {A : α → Addr → ℝ}

theorem norm_dot_eq (h : HasBoundedDistortion z₀ B) (l : B * ‖z - z₀‖ < 1) (x) : ‖dot z x‖ = ‖dot z₀ x‖ := by
  obtain rfl | n := eq_or_ne x 0
  · simp
  have p : 0 < ‖dot z₀ x‖ := norm_pos_iff.2 ((map_ne_zero_iff _ h.injective).2 n)
  have a : ‖dot (z - z₀) x‖ ≤ ‖x‖ * ‖z - z₀‖ := by
    rw [dot_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => ?_
    rw [norm_smul]
    gcongr <;> exact norm_le_pi_norm _ j
  have b : ‖dot (z - z₀) x‖ < ‖dot z₀ x‖ := by nlinarith [(h x).2, norm_nonneg (z - z₀)]
  rw [show dot z x = dot (z - z₀) x + dot z₀ x by simp [dot_apply, smul_sub], IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm b.ne, max_eq_right b.le]

theorem hasBoundedDistortion_near (h : HasBoundedDistortion z₀ B) (l : B * ‖z - z₀‖ < 1) : HasBoundedDistortion z B := fun x => norm_dot_eq h l x ▸ h x

theorem norm_denominatorInv_eq (h : HasBoundedDistortion z₀ B) (l : B * ‖z - z₀‖ < 1) (m k) : ‖denominatorInv z m k‖ = ‖denominatorInv z₀ m k‖ := by
  simp only [denominatorInv, norm_prod, norm_inv, norm_dot_eq h l]

theorem map_jetTestMatrix {R S : Type} [CommRing R] [Algebra ℚ_[ℓ] R] [CommRing S] [Algebra ℚ_[ℓ] S] (φ : R →ₐ[ℚ_[ℓ]] S) (z) (m : σ → ℕ) (u a i r k) :
    φ (jetTestFamily z m w u A a i r k) = jetTestFamily (fun l => φ (z l)) m w (fun i k => φ (u i k)) A a i r k := by
  have (n : ℕ) (a) (k) : monic (fun l => φ (z l)) n a k = (monic z n a k).map (φ : R →+* S) := by
    simp only [monic, map_prod, map_add, MvPolynomial.map_X, MvPolynomial.map_C, RingHom.coe_coe, map_sum φ, map_smul φ]
  simp only [jetTestFamily, Matrix.of_apply, this, MvPolynomial.coeff_map]
  split_ifs <;> simp

variable (σ) in
def movingColumnTests (z₀ z : Fin 3 → Cl) (v : Fin 3 → Fin 3 → Cl) (m : ℕ) (w : ℝ) (A : α → Addr → ℝ) : Tests α (Rows σ) (Idx (fun _ : σ => m) w) (Pol Cl) :=
  jetTestFamily (moving z v) _ w (fun _ k => .C (denominatorInv z₀ m fun j => k j)) A

theorem aeval_testMatrix {R : Type} [CommRing R] [Algebra Cl R] [Algebra ℚ_[ℓ] R] [IsScalarTower ℚ_[ℓ] Cl R] (ε : Fin 3 → R) (a i r k) :
    (movingColumnTests σ z₀ z v m w A a i r k).aeval ε =
      jetTestFamily (fun l => algebraMap _ _ (z l) + ∑ k, algebraMap _ _ (v k l) * ε k) _ w (fun _ k => algebraMap _ R (denominatorInv z₀ m fun j => k j)) A a i r k :=
  (map_jetTestMatrix ((MvPolynomial.aeval (R := Cl) ε).restrictScalars ℚ_[ℓ]) ..).trans (by simp [moving])

theorem testMatrix_translate_eq_shifted (s : Fin 3 → Cl) (a i r k) : movingColumnTests σ z₀ (z + ∑ k, s k • v k) v m w A a i r k = shifted s (movingColumnTests σ z₀ z v m w A a i r k) := by
  rw [shifted, aeval_testMatrix, movingColumnTests]
  refine congrArg (fun z => jetTestFamily (R := Pol Cl) z _ w _ A a i r k) (funext fun l => ?_)
  simp [moving, Fin.sum_univ_three]
  ring

theorem coeff_testMatrix_smul (ρ : Cl) (a i r k d) : (movingColumnTests σ z₀ z (ρ • v) m w A a i r k).coeff d = ρ ^ d.degree * (movingColumnTests σ z₀ z v m w A a i r k).coeff d := by
  rw [← coeff_rescale, aeval_testMatrix, movingColumnTests]
  refine congrArg (fun z => (jetTestFamily (R := Pol Cl) z _ w _ A a i r k).coeff d) (funext fun l => ?_)
  simp [moving, Fin.sum_univ_three]
  ring

theorem isFrame (h : HasBoundedDistortion z₀ B) (l : B * ‖z - z₀‖ < 1) (k₀ : ∀ l, z₀ l ∈ 𝕜) (k : ∀ l, z l ∈ 𝕜) (k' : ∀ j l, v j l ∈ 𝕜) :
    IsFrame (σ := σ) (m := m) (w := w) 𝕜 B (‖v‖ + 1)⁻¹ z v fun _ k => .C (denominatorInv z₀ m fun j => k j) where
  distorts := hasBoundedDistortion_near h l
  mem := k
  mem_dir := k'
  norm_dir j l := mul_inv_le_one_of_le₀ (by linarith [norm_le_pi_norm v j, norm_le_pi_norm (v j) l]) (by positivity)
  mem_coeff i k e := by
    rw [MvPolynomial.coeff_C]
    split_ifs
    · exact prod_mem fun _ _ => prod_mem fun _ _ => inv_mem (by rw [dot_apply]; exact sum_mem fun l _ => 𝕜.field.smul_mem (k₀ l))
    · exact zero_mem _
  norm_eval i k ε _ := by rw [MvPolynomial.eval_C, norm_denominatorInv_eq h l]

variable (σ) in
theorem exists_coeff_le (h : HasBoundedDistortion z₀ B) (w : ℝ) : ∃ C ≥ 0, ∀ m, ∀ᶠ i in σ.𝒰, ∀ {v}, B * ‖v‖ < 1 → ∀ {α} (A : α → Addr → ℝ) a r k d,
    ‖(movingColumnTests σ z₀ z₀ v m w A a i r k).coeff d‖ ≤ exp (C * σ.N i) := by
  obtain ⟨C, c, b⟩ := exists_bound (σ := σ) B w
  refine ⟨C, c, fun m => (b (m := fun _ => m) (.const _)).mono fun i b v l α A a r k d => ?_⟩
  refine le_trans (by simp) (Thin.cauchy (f := movingColumnTests σ z₀ z₀ v m w A a i r k) (c := 1) (fun ε s => ?_) d)
  rw [norm_one] at s
  have n : B * ‖(fun l => z₀ l + ∑ k, v k l * ε k) - z₀‖ < 1 := by
    refine (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun l => ?_) h.pos.le).trans_lt l
    rw [Pi.sub_apply, add_sub_cancel_left]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun j _ => ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (s j)).trans ((norm_le_pi_norm _ l).trans (norm_le_pi_norm v j))
  change ‖(movingColumnTests σ z₀ z₀ v m w A a i r k).aeval ε‖ ≤ exp _
  rw [aeval_testMatrix, jetTestFamily, Matrix.of_apply]
  split_ifs with j
  · simpa [norm_denominatorInv_eq h n] using b _ (hasBoundedDistortion_near h n) _ j.1 k r.2
  · simpa using exp_nonneg _

theorem exists_coordinates (b : LinearIndependent Cl v) : ∃ c > 0, ∀ {ρ : Cl}, ρ ≠ 0 → ∀ {x}, c * ‖x‖ ≤ ‖ρ‖ →
    ∃ s : Fin 3 → Cl, (∀ k, ‖s k‖ ≤ 1) ∧ ∑ k, s k • (ρ • v) k = x := by
  let e := basisOfLinearIndependentOfCardEqFinrank b (by simp)
  obtain ⟨c, p, l⟩ := SemilinearMapClass.bound_of_continuous e.equivFun.toLinearMap (LinearMap.continuous_on_pi _)
  refine ⟨c, p, fun {ρ} n x h => ⟨fun k => e.equivFun x k / ρ, fun k => ?_, ?_⟩⟩
  · rw [norm_div]
    exact div_le_one_of_le₀ ((norm_le_pi_norm _ k).trans ((l x).trans h)) (norm_nonneg _)
  · refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (e.sum_equivFun x)
    rw [Pi.smul_apply, smul_smul, div_mul_cancel₀ _ n, coe_basisOfLinearIndependentOfCardEqFinrank]

end SteinbergRankThree.Coordinates.Many.Near
