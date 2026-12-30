import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.LocalCommutators
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.Places.Basic
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.HasseNorm.CyclicAlgebras

namespace SteinbergForms
open NumberField Function Hasse Module Polynomial
open GaussianFoundations.Ideles (Place)
variable [Base] {B : Type} [DivisionRing B] [Algebra F B] [Cyclic B] {R : Type} [CommRing R] [Algebra F R] [Nontrivial R]

theorem Hasse.exists_ord_mul_reducedNorm_eq_one (a : F) (z : a ≠ 0) : ∃ d : B, ∀ v : Place F, (ℓ : 𝓞 F) ∈ v.asIdeal → ord v (a * baseReducedNorm d) = 1 := by
  have l := (Fact.out : ℓ.Prime).ne_zero
  choose x e using fun v => reducedNorm_surjective_place₂ (B := B) v (algebraMap F _ (ℓ / a))
  let f (v : Place F) (y : Fin (n ^ 2) → ∀ v : Place F, v.adicCompletion F) := ‖algebraMap F _ a * reducedNorm₂ ((Alg.coords (B := B)).symm (y · v)) - algebraMap F _ ℓ‖
  obtain ⟨c, h⟩ := (DenseRange.piMap fun _ : Fin (n ^ 2) => SteinbergRankThree.Hasse.denseRange_places (K := F)).exists_mem_open
    ((finite_over F l).isOpen_biInter fun v _ => isOpen_lt (f := f v) (by fun_prop) (continuous_const (y := ‖algebraMap F (v.adicCompletion F) ℓ‖)))
    ⟨fun i v => Alg.coords (x v) i, Set.mem_iInter₂.2 fun v _ => by
      simp only [Set.mem_ofPred, f, ContinuousLinearEquiv.symm_apply_apply, e, ← map_mul, mul_div_cancel₀ _ z, map_natCast]; simpa⟩
  refine ⟨(basisD B).equivFun.symm c, fun v m => (ord_eq_of_lt ?_).trans (isFrobenius.ord_eq m)⟩
  have : Alg.of (v.adicCompletion F) ((basisD B).equivFun.symm c) = Alg.coords.symm fun i => algebraMap F _ (c i) :=
    (ContinuousLinearEquiv.eq_symm_apply _).2 (funext fun i => by rw [Alg.coord_of, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply])
  rw [map_mul, ← reducedNorm_of₂, this]
  exact Set.mem_iInter₂.1 h v m

theorem Hasse.exists_pow_eq_and_reducedNorm_eq {a : F} (h : ∀ v : Place F, (ℓ : 𝓞 F) ∈ v.asIdeal → ord v a = 1) :
    ∃ d : B, d ^ n = algebraMap F B a ∧ baseReducedNorm d = (-1) ^ n * -a := by
  have monic := monic_X_pow_sub_C a n_ne_zero
  obtain ⟨f, mo, i, d⟩ := exists_monic_irreducible_factor (X ^ n - C a) (not_isUnit_of_natDegree_pos _ (by simp))
  have := Fact.mk i
  let b := AdjoinRoot.powerBasis i.ne_zero
  have := b.finite
  have := NumberField.of_module_finite F (AdjoinRoot f)
  have root : aeval (AdjoinRoot.root f) f = 0 := by simp
  have e : AdjoinRoot.root f ^ n = algebraMap F _ a := by
    simpa only [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] using aeval_eq_zero_of_dvd_aeval_eq_zero d root
  have ram (v : Place F) (w : Place (AdjoinRoot f)) (o : w.asIdeal.LiesOver v.asIdeal) (m : (ℓ : 𝓞 F) ∈ v.asIdeal) : n ∣ w.asIdeal.ramificationIdx (𝓞 F) :=
    Int.natCast_dvd_natCast.1 ⟨_, by simpa only [ord_over v, h v m, ord_pow, mul_one] using congrArg (ord w) e.symm⟩
  obtain rfl : X ^ n - C a = f := eq_of_monic_of_dvd_of_natDegree_le mo monic d <| by
    have := congr(ord (lam 0) (Algebra.norm F $e))
    rw [map_pow, Algebra.norm_algebraMap, ord_pow, ord_pow, h _ (Hasse.ell_mem_lam 0), mul_one, b.finrank] at this
    exact natDegree_X_pow_sub_C.trans_le (Nat.le_of_dvd i.natDegree_pos (Int.natCast_dvd_natCast.1 ⟨_, this.symm⟩))
  obtain ⟨φ⟩ := Cyclic.nonempty_algHom B (b.finrank.trans natDegree_X_pow_sub_C) fun v w o m _ => (ram v w o m).mul_right _
  obtain ⟨x, r⟩ : ∃ x : B, aeval (Alg.of F x) (X ^ n - C a) = 0 := ⟨φ (AdjoinRoot.root _), by
    rw [map_sub, aeval_X_pow, aeval_C, ← map_pow, ← map_pow, e, φ.commutes, Alg.of_algebraMap]; exact sub_self _⟩
  have : reducedCharpoly (Alg.of F x) = X ^ n - C a := eq_of_monic_of_dvd_of_natDegree_le monic (monic_reducedCharpoly _)
    (minpoly.eq_of_irreducible_of_monic i r monic ▸ minpoly.dvd _ _ (aeval_self_reducedCharpoly _)) (by simp [-reducedCharpoly_of])
  exact ⟨x, (Alg.of F).injective (by simpa [sub_eq_zero] using r), (reducedNorm_apply₂ (Alg.of F x)).trans (by rw [this]; simp)⟩

theorem Hasse.exists_baseReducedNorm_eq {a : F} (h : ∀ v : Place F, (ℓ : 𝓞 F) ∈ v.asIdeal → ord v a = 1) : ∃ d : B, baseReducedNorm d = (-1) ^ n * -a :=
  (exists_pow_eq_and_reducedNorm_eq h).imp fun _ => And.right

theorem baseReducedNorm_surjective : Surjective (baseReducedNorm (B := B)) := fun a => by
  obtain rfl | z := eq_or_ne a 0
  · exact ⟨0, baseReducedNorm_zero⟩
  obtain ⟨d, h⟩ := exists_ord_mul_reducedNorm_eq_one (B := B) (-a / (-1) ^ n) (by simpa)
  have d0 : d ≠ 0 := by rintro rfl; simpa using h _ (Hasse.ell_mem_lam 0)
  obtain ⟨x, e⟩ := exists_baseReducedNorm_eq (B := B) h
  exact ⟨x / d, mul_right_cancel₀ (mt baseReducedNorm_eq_zero.1 d0) (by rw [← map_mul, div_mul_cancel₀ _ d0, e]; field_simp)⟩

theorem mem_tilde_iff_nrd {h : (Alg B R)ˣ} : h ∈ Tilde B R ↔ ∃ a : F, reducedNorm₂ h.1 = algebraMap F R a := by
  refine ⟨fun ⟨δ, e⟩ => ⟨baseReducedNorm δ.1, by simpa using congr($e.symm.1)⟩, fun ⟨a, e⟩ => ?_⟩
  obtain ⟨δ, rfl⟩ := baseReducedNorm_surjective (B := B) a
  exact ⟨.mk0 δ fun z => (unitReducedNorm h).ne_zero (by simp [e, z]), Units.ext (by simp [e])⟩

end SteinbergForms
