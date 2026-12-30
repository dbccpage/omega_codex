import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.Defs
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.InfinitePlaces
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.HasseNorm.CyclicAlgebras
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.HasseNorm.HilbertNinety
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.FullAdeles

namespace SteinbergForms
open Hasse NumberField TensorProduct
open GaussianFoundations.Ideles (Place)
open Cyclic (param param_ne_zero)

namespace Hasse
section
variable [Base] {B R : Type} [DivisionRing B] [Algebra F B] [Cyclic B] [CommRing R] [Algebra F R] {σ : Gal(M/F)} {a : F}

theorem generates_inv : Generates frob⁻¹ n := ⟨finrank_M, (orderOf_inv _).trans orderOf_frob⟩

theorem semi_inv {A : Type} [Mul A] (f : M → A) {u : A} : (∀ x, u * f x = f (frob⁻¹ x) * u) ↔ ∀ x, f x * u = u * f (frob x) :=
  frob.surjective.forall.trans (by simp [eq_comm])

variable (B) in
noncomputable def presInv : Pres frob⁻¹ n (param B)⁻¹ B := ⟨ofM, Cyclic.gen⁻¹,
  (semi_inv ofM).2 fun x => Eq.symm (SemiconjBy.inv_symm_left₀ (Cyclic.gen_mul x)), by rw [inv_pow, Cyclic.gen_pow, map_inv₀]⟩

theorem Pres.exists_twist (P : Pres σ n a (Alg B R)) (ι : P.ι = (presOver B R).ι) (g : Generates σ n) (z : a ≠ 0) {u : Alg B R} {c : R}
    (semi : ∀ x, u * P.ι x = P.ι (σ x) * u) (pow : u ^ n = algebraMap R _ c) : ∃ t, P.torus R t * P.j = u ∧ Algebra.norm R t * algebraMap F R a = c := by
  obtain ⟨t, rfl⟩ : ∃ t, P.torus R t * P.j = u := by
    have j := P.isUnit g z
    obtain ⟨y, rfl⟩ := (IsUnit.isUnit_iff_mulRight_bijective.1 j).2 u
    have c : ∀ x, Commute y (P.ι x) := σ.surjective.forall.2 fun x => j.mul_right_cancel (by rw [mul_assoc, mul_assoc, ← semi, mul_assoc, P.j_mul])
    cases P; subst ι
    exact (exists_torus c).imp fun _ => congrArg (· * _)
  rw [P.twist_pow g] at pow
  exact ⟨t, rfl, (Nat.cast_ne_zero (R := F).2 n_ne_zero |>.isUnit.map (algebraMap F R)).mul_left_cancel
    (by simpa only [reducedTrace_algebraMap₃, map_natCast] using congrArg trd pow)⟩

theorem Pres.exists_conj {S : Finset (Place F)} (P : Pres σ n a (Alg B (Away S))) (ι : P.ι = (presOver B _).ι) (g : Generates σ n) (z : a ≠ 0) {u}
    (semi : ∀ x, u * P.ι x = P.ι (σ x) * u) (pow : u ^ n = algebraMap F _ a) : ∃ s : (Alg B (Away S))ˣ, (∀ x, Commute s.1 (P.ι x)) ∧ s⁻¹.1 * P.j * s = u := by
  obtain ⟨t, rfl, e⟩ := P.exists_twist ι g z semi (pow.trans (IsScalarTower.algebraMap_apply F (Away S) _ a))
  obtain ⟨_, ⟨s, rfl⟩, k⟩ := exists_ninety g ((z.isUnit.map _).mul_eq_right.1 e)
  refine ⟨(Units.map (P.torus (Away S)).toMonoidHom s)⁻¹, P.commute_torus s⁻¹.1, (Units.mul_inv_eq_iff_eq_mul _).2 ?_⟩
  show P.torus _ s.1 * _ = _ * P.torus _ s.1
  rw [mul_assoc, P.j_torus, ← mul_assoc, ← map_mul, k]

end

variable [Datum] {π : F}

theorem isNormAt_lam (i) : IsNormAt M (lam i) (param D') :=
  let := (embL i).toAlgebra
  (splits_iff.1 ⟨matL i, matL_algebraMap i⟩).map
    (AlgEquiv.ofRingEquiv (R := F) (SteinbergRankThree.completionEquiv_algebraMap (embL i) (norm_embL i))).symm.toAlgHom

noncomputable def second : D' →ₐ[F] Alg D Scal := (agree.symm.toAlgHom.restrictScalars F).comp (Algebra.TensorProduct.includeRight : D' →ₐ[F] Scal ⊗[F] D')

theorem second_ofM : second.comp ofM = (presOver D Scal).ι := AlgHom.ext fun x => agree.symm_apply_eq.2 (agree_ofM x).symm

theorem isNorm_ratio : IsNorm M Scal (param D / param D') := by
  let P := (pres D').map second
  obtain ⟨t, -, e⟩ := P.exists_twist second_ofM generates param_ne_zero (by rw [show P.ι = _ from second_ofM]; exact (presOver D Scal).j_mul)
    ((presOver D Scal).j_pow.trans (IsScalarTower.algebraMap_apply F Scal ..))
  exact ⟨t, ((param_ne_zero (B := D')).isUnit.map (algebraMap F _)).mul_right_cancel (by rw [e, ← map_mul, div_mul_cancel₀ _ param_ne_zero])⟩

theorem exists_second (norm : ∀ v : Place F, (ℓ : 𝓞 F) ∉ v.asIdeal → IsNormAt M v π) (zero : ‖embL 0 π‖ = (ℓ : ℝ) ^ (1 - n : ℤ)) (one : ‖embL 1 π‖ = (ℓ : ℝ)⁻¹)
    (rest : ∀ j : F →+* ℚ_[ℓ], j ≠ embL 0 → j ≠ embL 1 → ‖j π‖ = 1 ∨ ‖j π‖ = (ℓ : ℝ) ^ (-n : ℤ)) : π ≠ 0 ∧ ∃ P : Pres frob⁻¹ n (π / param D) D', P.ι = ofM := by
  have val {v : Place F} (m : (ℓ : 𝓞 F) ∈ v.asIdeal) {k : ℤ} (e : ‖algebraMap F (v.adicCompletion F) π‖ = (ℓ : ℝ) ^ k) (z : π ≠ 0) : ord v π = -k :=
    (norm_eq_iff z k).1 (by rwa [isFrobenius.pnorm_eq m])
  have at1 {a} (e : ‖embL 1 a‖ = (ℓ : ℝ)⁻¹) := (isFrobenius.norm_eq_iff (ell_mem_lam 1)).2.1 ((norm_embL ..).symm.trans e)
  have z : π ≠ 0 := fun z => by simpa [z] using at1 one
  have := generates.isCyclic
  have two : ∀ i, (n : ℤ) ∣ ord (lam i) (π / param D) := by
    simp only [Fin.forall_fin_two, ord_div z param_ne_zero, at1 one, at1 norm_param_one, val (ell_mem_lam 0) ((norm_embL ..).symm.trans zero) z,
      (isFrobenius.norm_eq_iff (ell_mem_lam 0)).1.1 ((norm_embL ..).symm.trans norm_param_zero)]
    exact ⟨dvd_of_eq (by ring), by simp⟩
  obtain ⟨x, e⟩ := exists_norm (K := M) (b := π / param D * param D') fun v => by
    by_cases h : v ∈ lams
    · obtain ⟨i, rfl⟩ := mem_places_iff_exists_index.1 h
      exact ((isFrobenius.isNormAt_iff (ell_mem_lam i) generates).2 (two i)).mul (isNormAt_lam i)
    rw [div_mul]
    refine .div ((em' _).elim (norm v) fun m => (isFrobenius.isNormAt_iff m generates).2 ?_) (isNorm_away.1 isNorm_ratio v h)
    obtain ⟨j, e⟩ : ∃ j : F →+* ℚ_[ℓ], ∀ a, ‖j a‖ = ‖algebraMap F (v.adicCompletion F) a‖ :=
      have ⟨ψ, k⟩ := isFrobenius.exists_equiv m
      ⟨ψ.symm.toRingHom.comp (algebraMap F _), fun _ => (k _).symm.trans (congrArg _ (ψ.apply_symm_apply _))⟩
    have ne (i) : j ≠ embL i := fun k => h <| mem_places_iff_exists_index.2 ⟨i, by ext a; rw [← GaussianFoundations.Ideles.norm_int_lt_iff, ← GaussianFoundations.Ideles.norm_int_lt_iff, ← e, k, norm_embL]⟩
    obtain k | k := rest j (ne 0) (ne 1) <;> rw [e] at k
    · simp [val m (k.trans (zpow_zero _).symm) z]
    · rw [val m k z, neg_neg]
  exact ⟨z, (presInv D').twist generates_inv ((1 : F) ⊗ₜ x) (by simp [norm_tmul, e, param_ne_zero]), rfl⟩

end Hasse

variable [Datum]

open Classical in
theorem exists_conj_addr {e : Scal} (inf : Away.inf e = 0) (fin : ∀ v h, Away.fin v h e = if (ℓ : 𝓞 F) ∈ v.asIdeal then 0 else 1) {u : Alg D Scal} {π : F}
    (semi : ∀ x, e • (Alg.of Scal (ofM x) * u) = e • (u * Alg.of Scal (ofM (frob x)))) (pow : e • u ^ n = e • Alg.of Scal (algebraMap F D (π / param D)))
    (zero : ‖embL 0 π‖ = (ℓ : ℝ) ^ (1 - n : ℤ)) (one : ‖embL 1 π‖ = (ℓ : ℝ)⁻¹)
    (rest : ∀ j : F →+* ℚ_[ℓ], j ≠ embL 0 → j ≠ embL 1 → ‖j π‖ = 1 ∨ ‖j π‖ = (ℓ : ℝ) ^ (-n : ℤ)) {r : InfinitePlace F → Mat ℂ}
    (semi' : ∀ x, realMat (Alg.of Scal (ofM x : D)) * r = r * realMat (Alg.of Scal (ofM (frob x) : D)))
    (pow' : r ^ n = realMat (Alg.of Scal (algebraMap F D (π / param D)))) :
    ∃ (δ : D') (s : (Alg D Scal)ˣ), (∀ x, Commute s.1 (Alg.of Scal (ofM x))) ∧ (∀ x, ofM x * δ = δ * ofM (frob x)) ∧ δ ^ n = algebraMap F D' (π / param D) ∧
      e • (s⁻¹.1 * agree.symm (addr δ) * s.1) = e • u ∧ realMat (s⁻¹.1 * agree.symm (addr δ) * s.1) = r := by
  obtain ⟨z, Q, ι⟩ := exists_second (fun v m => by
    have h : v ∉ lams := fun h => have ⟨i, e⟩ := mem_places_iff_exists_index.1 h; m (e ▸ Hasse.ell_mem_lam i)
    obtain ⟨t, -, k⟩ := Pres.exists_twist (B := D) (R := Scal) ((presInv D).map (Algebra.TensorProduct.includeRight : D →ₐ[F] Scal ⊗[F] D)) rfl generates_inv
      (inv_ne_zero param_ne_zero) (u := e • u) (c := e ^ n * algebraMap F _ (π / param D))
      ((semi_inv fun x => Alg.of Scal (ofM x)).2 (by simpa only [mul_smul_comm, smul_mul_assoc]))
      (by rw [smul_pow, pow_succ e, mul_smul, pow, smul_smul, Alg.of_algebraMap, Algebra.smul_def, ← map_mul])
    replace k := congrArg (Away.fin v h) k
    simp only [map_mul, map_pow, fin, m, ite_false, one_pow, one_mul, div_eq_mul_inv, Away.fin_algebraMap] at k
    exact ⟨_, (Hasse.norm_map ⟨Away.fin v h, Away.fin_algebraMap h⟩ t).trans (mul_right_cancel₀ ((map_ne_zero _).2 (inv_ne_zero param_ne_zero)) k)⟩) zero one rest
  rw [Alg.of_algebraMap, ← IsScalarTower.algebraMap_apply] at pow pow'
  let P := Q.map second
  have ιP : P.ι = (presOver D Scal).ι := (congrArg second.comp ι).trans second_ofM
  have mul := P.j_mul
  simp only [ιP, presOver_ι] at mul
  have none {c : Scal} (h : Away.inf c = 0) (x : Alg D Scal) : realMat (c • x) = 0 := by
    rw [realMat_eq_zero, Addr.mem_finite, smul_smul, show Adelic.realUnit lams * c = 0 from Away.ext_fin (by simp [h]) (by simp), zero_smul]
  have iff {x y : Alg D Scal} : e • x = e • y ↔ ∀ v h, (ℓ : 𝓞 F) ∉ v.asIdeal → Addr.fin v h x = Addr.fin v h y :=
    ⟨fun k v h m => by simpa [fin, m] using congrArg (Addr.fin v h) k, fun k => Addr.ext_real (by rw [none inf, none inf]) fun v h => by
      by_cases m : (ℓ : 𝓞 F) ∈ v.asIdeal <;> simp [fin, m, k]⟩
  obtain ⟨U, a, b⟩ : ∃ U : Alg D Scal, realMat U = r ∧ ∀ v h, Addr.fin v h U = Addr.fin v h (if (ℓ : 𝓞 F) ∈ v.asIdeal then P.j else u) :=
    ⟨e • u + (1 - Addr.realUnit - e) • P.j + Adelic.real D lams r, by rw [map_add, map_add, none inf, none (by simp [inf])]; simp,
      fun v h => by split_ifs with m <;> simp [fin, m]⟩
  obtain ⟨s, c, k⟩ := P.exists_conj ιP generates_inv (div_ne_zero z param_ne_zero) (u := U)
    (ιP ▸ (semi_inv fun x => Alg.of Scal (ofM x)).2 fun x => Addr.ext_real (by simp only [map_mul, a, semi']) fun v h => by
      rw [map_mul, map_mul, b, ← map_mul, ← map_mul]
      split_ifs with m
      exacts [congrArg _ ((semi_inv fun x => Alg.of Scal (ofM x)).1 mul x), iff.1 (semi x) v h m])
    (Addr.ext_real (by rw [map_pow, a]; exact pow') fun v h => by
      rw [map_pow, b, ← map_pow]
      split_ifs with m
      exacts [congrArg _ P.j_pow, iff.1 pow v h m])
  exact ⟨Q.j, s, by rwa [ιP] at c, (semi_inv ofM).1 (ι ▸ Q.j_mul), Q.j_pow,
    (congrArg (e • ·) k).trans (iff.2 fun v h m => by simp only [b, m, ite_false]), (congrArg realMat k).trans a⟩

end SteinbergForms
