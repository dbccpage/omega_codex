import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.CrystallineLogarithm
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
section

open PadicHodge PadicHodge.W TotallyRealModularity.H.k
open scoped TensorProduct Matrix

namespace EichlerShimuraIwahori
namespace CyclotomicPeriodFrobenius
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem eps_one : ep p ^ p ≠ 1 := fun h => eps_ne (by rw [h, sub_self])

theorem lam_phi : extA good_φ (lam (ep p ^ p)) = p * lam (ep p ^ p) := by
  have s := levelCoprimality_of_untilt_eq_one (p := p) untilt_epsilonRoot_pow_eq_one_and_ne_one.1
  have h := s.ex.map (extA good_φ)
  rw [map_pow, ainfExtension_algebraMap_of_good, frobenius_teichmuller_ainf₂] at h
  rw [← lam_pow s p]
  exact ((s.pow p).eq h).symm

theorem lam_sig (g : Γ p) : extA (good_σ g) (lam (ep p ^ p)) =
    iC p (algebraMap ℤ_[p] _ (chi g)) * lam (ep p ^ p) := by
  rw [lam_σ (levelCoprimality_of_untilt_eq_one untilt_epsilonRoot_pow_eq_one_and_ne_one.1), lam_eq untilt_epsilonRoot_pow_eq_one_and_ne_one.1 (chi g)]
  intro k
  rw [untilt_rt_galois_ep_pow_eq_cyclotomicCharacter g k, map_pow, map_pow]
  rfl

theorem lam_unit' : IsUnit (algebraMap _ (Bcris p) (lam (ep p ^ p))) := lam_unit untilt_epsilonRoot_pow_eq_one_and_ne_one.1 eps_one

abbrev cyclotomicPeriodBcris : BQ p := (1 : Qp p) ⊗ₜ[ℤ_[p]] cB (lam (ep p ^ p))

theorem lt_sig (g : Γ p) : algClosureTensorMap (σB g) (cyclotomicPeriodBcris (p := p)) = algebraMap (Qp p) _ (epsL g) * cyclotomicPeriodBcris := by
  rw [cyclotomicPeriodBcris, tmap_tmul_acris, lam_sig, tmul_acris_padicInt_mul, one_mul]
  rfl

theorem lt_phi : coeffTensorMap (Qp p) (φB (p := p)) (cyclotomicPeriodBcris (p := p)) = algebraMap (Qp p) _ (p : Qp p) * cyclotomicPeriodBcris := by
  have e : coeffTensorMap (Qp p) (φB (p := p)) (cyclotomicPeriodBcris (p := p)) = (1 : Qp p) ⊗ₜ[ℤ_[p]] cB (extA good_φ (lam (ep p ^ p))) := by
    simp only [cyclotomicPeriodBcris, coeffTensorMap, Algebra.TensorProduct.map_tmul, φB, extendBcris_acrisToBcris]; rfl
  rw [e, lam_phi, show (p : Acris p) * lam (ep p ^ p) = iC p (algebraMap ℤ_[p] _ (p : ℤ_[p])) * lam (ep p ^ p) by
    simp, tmul_acris_padicInt_mul, one_mul, map_natCast]

theorem lt_unit : IsUnit (cyclotomicPeriodBcris (p := p)) :=
  lam_unit'.map (Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := Qp p))

def HasUnitPeriodEigenvalue (H : Subgroup (Γ p)) (χ : LRep p 1) (f : ℕ) (c : Qp p) : Prop :=
  ∃ w : (BQ p)ˣ, (∀ g ∈ H, algebraMap (Qp p) (BQ p) ((χ g).val 0 0) * algClosureTensorMap (σB g) w.val = w.val) ∧
    (coeffTensorMap (Qp p) (φB (p := p)))^[f] w.val = w.val * algebraMap (Qp p) (BQ p) c

theorem hasFrobeniusMatrix_scalar_iff {H : Subgroup (Γ p)} {χ : LRep p 1} {f : ℕ} {c : Qp p} :
    HasFrobeniusMatrix H χ f (Matrix.scalar _ c) ↔ HasUnitPeriodEigenvalue H χ f c := by
  constructor
  · rintro ⟨W, h1, h2⟩
    have e1 : W.val 0 0 * W⁻¹.val 0 0 = 1 := by
      simpa [Matrix.mul_apply] using congrFun (congrFun W.mul_inv 0) 0
    have e2 : W⁻¹.val 0 0 * W.val 0 0 = 1 := by
      simpa [Matrix.mul_apply] using congrFun (congrFun W.inv_mul 0) 0
    refine ⟨⟨W.val 0 0, W⁻¹.val 0 0, e1, e2⟩, fun g hg => ?_, ?_⟩
    · simpa [act, Matrix.mul_apply] using congrFun (congrFun (h1 g hg) 0) 0
    · simpa [Matrix.mul_apply] using congrFun (congrFun h2 0) 0
  · rintro ⟨w, h1, h2⟩
    refine ⟨Units.map (Matrix.scalar (Fin 1) : BQ p →+* _).toMonoidHom w, fun g hg => ?_, ?_⟩
    · ext i j
      fin_cases i; fin_cases j
      simpa [act, Matrix.mul_apply] using h1 g hg
    · ext i j
      fin_cases i; fin_cases j
      simpa [Matrix.mul_apply] using h2

theorem iter_alg (f : ℕ) (a : Qp p) :
    (coeffTensorMap (Qp p) (φB (p := p)))^[f] (algebraMap (Qp p) (BQ p) a) = algebraMap (Qp p) (BQ p) a := by
  induction f with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, AlgHom.commutes, ih]

theorem iter_mul (f : ℕ) (x y : BQ p) : (coeffTensorMap (Qp p) (φB (p := p)))^[f] (x * y) =
    (coeffTensorMap (Qp p) (φB (p := p)))^[f] x * (coeffTensorMap (Qp p) (φB (p := p)))^[f] y := by
  induction f generalizing x y with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, map_mul, ih, Function.iterate_succ_apply,
      Function.iterate_succ_apply]

theorem hasUnitPeriodEigenvalue_mul {H : Subgroup (Γ p)} {χ₁ χ₂ χ₃ : LRep p 1} {f : ℕ} {c₁ c₂ : Qp p} (h₁ : HasUnitPeriodEigenvalue H χ₁ f c₁)
    (h₂ : HasUnitPeriodEigenvalue H χ₂ f c₂) (e : ∀ g ∈ H, (χ₃ g).val 0 0 = (χ₁ g).val 0 0 * (χ₂ g).val 0 0) :
    HasUnitPeriodEigenvalue H χ₃ f (c₁ * c₂) := by
  obtain ⟨w₁, a₁, b₁⟩ := h₁
  obtain ⟨w₂, a₂, b₂⟩ := h₂
  refine ⟨w₁ * w₂, fun g hg => ?_, ?_⟩
  · rw [Units.val_mul, map_mul, e g hg, map_mul]
    calc _ = (algebraMap (Qp p) (BQ p) ((χ₁ g).val 0 0) * algClosureTensorMap (σB g) w₁.val) *
        (algebraMap (Qp p) (BQ p) ((χ₂ g).val 0 0) * algClosureTensorMap (σB g) w₂.val) := by ring
      _ = _ := by rw [a₁ g hg, a₂ g hg]
  · rw [Units.val_mul, iter_mul, b₁, b₂, map_mul]; ring

theorem iter_units (f : ℕ) (u : (BQ p)ˣ) (k : ℤ) : (coeffTensorMap (Qp p) (φB (p := p)))^[f] ((u ^ k : (BQ p)ˣ) : BQ p) =
    ((Units.map ((coeffTensorMap (Qp p) (φB (p := p))) ^ f).toMonoidHom u ^ k : (BQ p)ˣ) : BQ p) := by
  rw [← map_zpow]
  change _ = ((coeffTensorMap (Qp p) (φB (p := p))) ^ f) _
  rw [AlgHom.coe_pow]

theorem hasUnitPeriodEigenvalue_of_le {H H' : Subgroup (Γ p)} {χ : LRep p 1} {f : ℕ} {c : Qp p} (le : H' ≤ H) (h : HasUnitPeriodEigenvalue H χ f c) :
    HasUnitPeriodEigenvalue H' χ f c := let ⟨w, a, b⟩ := h; ⟨w, fun g hg => a g (le hg), b⟩

theorem hasUnitPeriodEigenvalue_pow {H : Subgroup (Γ p)} {χ : LRep p 1} {f : ℕ} {c : Qp p} (h : HasUnitPeriodEigenvalue H χ f c) (m : ℕ) :
    HasUnitPeriodEigenvalue H χ (f * m) (c ^ m) := by
  obtain ⟨w, a, b⟩ := h
  refine ⟨w, a, ?_⟩
  induction m with
  | zero => rw [Nat.mul_zero, pow_zero, map_one, mul_one]; rfl
  | succ m ih => rw [Nat.mul_succ, Function.iterate_add_apply, b, iter_mul, ih, iter_alg, pow_succ, map_mul, mul_assoc]

theorem hasUnitPeriodEigenvalue_unique {H : Subgroup (Γ p)} {χ : LRep p 1} {f : ℕ} {c c' : Qp p} (h : HasUnitPeriodEigenvalue H χ f c) (h' : HasUnitPeriodEigenvalue H χ f c') (hH : IsOpen (H : Set (Γ p))) (hf : ResidueFieldDegreeDivides H f) (L : Laws p) : c = c' := by
  obtain ⟨X, hX⟩ := L.uniq 1 H χ f _ _ hH hf (hasFrobeniusMatrix_scalar_iff.2 h) (hasFrobeniusMatrix_scalar_iff.2 h')
  have e := congrFun (congrFun hX 0) 0
  simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Matrix.scalar_apply, Matrix.diagonal_apply_eq] at e
  have hx : X.val 0 0 ≠ 0 := by
    intro h0
    have := congrFun (congrFun X.mul_inv 0) 0
    simp [Matrix.mul_apply, h0] at this
  exact (mul_left_cancel₀ hx (by rw [mul_comm] at e; exact e)).symm

end
end CyclotomicPeriodFrobenius
end EichlerShimuraIwahori
end
section

open PadicHodge PadicHodge.W
open scoped TensorProduct Matrix

namespace EichlerShimuraIwahori
namespace RankOneUnitPeriod
open CyclotomicPeriodFrobenius
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem lt_iter (f : ℕ) : (coeffTensorMap (Qp p) (φB (p := p)))^[f] (cyclotomicPeriodBcris (p := p)) = algebraMap (Qp p) (BQ p) ((p : Qp p) ^ f) * cyclotomicPeriodBcris := by
  induction f with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_mul, AlgHom.commutes, lt_phi, pow_succ, map_mul]; ring

theorem p_ne : (p : Qp p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero

def pUnit : (Qp p)ˣ := Units.mk0 (p : Qp p) p_ne

theorem hasUnitPeriodEigenvalue_cyclotomic_twist {H : Subgroup (Γ p)} {χ χ' : LRep p 1} {f : ℕ} {c : Qp p} (k : ℤ) (h : HasUnitPeriodEigenvalue H χ f c)
    (e : ∀ g ∈ H, (χ' g).val 0 0 = ((epsL g ^ k : (Qp p)ˣ) : Qp p) * (χ g).val 0 0) :
    HasUnitPeriodEigenvalue H χ' f (c * (((pUnit (p := p)) ^ f) ^ (-k) : (Qp p)ˣ)) := by
  obtain ⟨w, a, b⟩ := h
  set u := (lt_unit (p := p)).unit with hu
  have hσ : ∀ g, Units.map (algClosureTensorMap (σB g)).toMonoidHom u =
      Units.map (algebraMap (Qp p) (BQ p)).toMonoidHom (epsL g) * u :=
    fun g => Units.ext (by simp [u, lt_sig])
  have hφ : Units.map ((coeffTensorMap (Qp p) (φB (p := p))) ^ f).toMonoidHom u =
      Units.map (algebraMap (Qp p) (BQ p)).toMonoidHom (pUnit ^ f) * u :=
    Units.ext (by
      change ((coeffTensorMap (Qp p) (φB (p := p))) ^ f) cyclotomicPeriodBcris = algebraMap (Qp p) (BQ p) (((pUnit ^ f : (Qp p)ˣ)) : Qp p) * cyclotomicPeriodBcris
      rw [AlgHom.coe_pow, lt_iter]; simp [pUnit])
  refine ⟨w * u ^ (-k), fun g hg => ?_, ?_⟩
  · set E := Units.map (algebraMap (Qp p) (BQ p)).toMonoidHom (epsL g)
    have t1 : algClosureTensorMap (σB g) ((u ^ (-k) : (BQ p)ˣ) : BQ p) =
        ((Units.map (algClosureTensorMap (σB g)).toMonoidHom (u ^ (-k)) : (BQ p)ˣ) : BQ p) := rfl
    have t2 : algebraMap (Qp p) (BQ p) ((epsL g ^ k : (Qp p)ˣ) : Qp p) = ((E ^ k : (BQ p)ˣ) : BQ p) := by
      rw [← map_zpow]; rfl
    have t3 : ((E ^ k : (BQ p)ˣ) : BQ p) * ((E ^ (-k) : (BQ p)ˣ) : BQ p) = 1 := by
      rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
    rw [Units.val_mul, map_mul, t1, map_zpow, hσ, mul_zpow, e g hg, map_mul, t2, Units.val_mul]
    conv_rhs => rw [← a g hg]
    linear_combination (algebraMap (Qp p) (BQ p) ((χ g).val 0 0) * algClosureTensorMap (σB g) w.val *
      ((u ^ (-k) : (BQ p)ˣ) : BQ p)) * t3
  · have t1 : (coeffTensorMap (Qp p) (φB (p := p)))^[f] ((u ^ (-k) : (BQ p)ˣ) : BQ p) =
        ((Units.map ((coeffTensorMap (Qp p) (φB (p := p))) ^ f).toMonoidHom (u ^ (-k)) : (BQ p)ˣ) : BQ p) := by
      exact (congrFun (AlgHom.coe_pow _ f) _).symm
    rw [Units.val_mul, iter_mul, t1, b, map_zpow, hφ, mul_zpow, Units.val_mul, map_mul]
    have t2 : (((Units.map (algebraMap (Qp p) (BQ p)).toMonoidHom (pUnit ^ f)) ^ (-k) : (BQ p)ˣ) : BQ p) =
        algebraMap (Qp p) (BQ p) (((pUnit ^ f) ^ (-k) : (Qp p)ˣ) : Qp p) := by
      rw [← map_zpow]; rfl
    rw [t2]; ring

end

open CyclotomicPeriodFrobenius
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def coefficientGaloisMap (δ : Γ p) : BQ p →ₐ[ℤ_[p]] BQ p :=
  Algebra.TensorProduct.map (δ.toAlgHom.restrictScalars ℤ_[p]) (AlgHom.id ℤ_[p] (Bcris p))

theorem coefficientGaloisMap_algebraMap (δ : Γ p) (a : Qp p) : coefficientGaloisMap δ (algebraMap (Qp p) (BQ p) a) = algebraMap (Qp p) (BQ p) (δ a) := by
  simp [coefficientGaloisMap, Algebra.TensorProduct.algebraMap_apply]

theorem cfMap_tmap_comm (δ g : Γ p) (x : BQ p) : coefficientGaloisMap δ (algClosureTensorMap (σB g) x) = algClosureTensorMap (σB g) (coefficientGaloisMap δ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [coefficientGaloisMap, algClosureTensorMap]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem coefficientGaloisMap_frobenius (δ : Γ p) (x : BQ p) : coefficientGaloisMap δ (coeffTensorMap (Qp p) (φB (p := p)) x) = coeffTensorMap (Qp p) (φB (p := p)) (coefficientGaloisMap δ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [coefficientGaloisMap, coeffTensorMap]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem coefficientGaloisMap_frobenius_iterate (δ : Γ p) (f : ℕ) (x : BQ p) :
    coefficientGaloisMap δ ((coeffTensorMap (Qp p) (φB (p := p)))^[f] x) = (coeffTensorMap (Qp p) (φB (p := p)))^[f] (coefficientGaloisMap δ x) := by
  induction f generalizing x with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, coefficientGaloisMap_frobenius]

theorem iter_prod {ι : Type} (s : Finset ι) (x : ι → BQ p) (f : ℕ) :
    (coeffTensorMap (Qp p) (φB (p := p)))^[f] (∏ i ∈ s, x i) = ∏ i ∈ s, (coeffTensorMap (Qp p) (φB (p := p)))^[f] (x i) := by
  rw [← AlgHom.coe_pow, map_prod]

theorem hasUnitPeriodEigenvalue_prod_conj {ι : Type} [Fintype ι] (δ : ι → Γ p) {H : Subgroup (Γ p)} {χ ψ : LRep p 1} {f : ℕ} {c : Qp p}
    (h : HasUnitPeriodEigenvalue H χ f c) (e : ∀ g ∈ H, (ψ g).val 0 0 = ∏ i, δ i ((χ g).val 0 0)) :
    HasUnitPeriodEigenvalue H ψ f (∏ i, δ i c) := by
  obtain ⟨w, a, b⟩ := h
  refine ⟨∏ i, Units.map (coefficientGaloisMap (δ i)).toMonoidHom w, fun g hg => ?_, ?_⟩
  · rw [Units.coe_prod, map_prod, e g hg, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    change _ * algClosureTensorMap (σB g) (coefficientGaloisMap (δ i) w.val) = coefficientGaloisMap (δ i) w.val
    rw [← cfMap_tmap_comm, ← coefficientGaloisMap_algebraMap, ← map_mul, a g hg]
  · rw [Units.coe_prod, iter_prod, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    change (coeffTensorMap (Qp p) (φB (p := p)))^[f] (coefficientGaloisMap (δ i) w.val) = coefficientGaloisMap (δ i) w.val * _
    rw [← coefficientGaloisMap_frobenius_iterate, b, map_mul, coefficientGaloisMap_algebraMap]

end
end RankOneUnitPeriod
end EichlerShimuraIwahori
end
