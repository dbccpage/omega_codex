import Gln.Reciprocity.AllWeights.PadicHodgeTheory.TateSenTheory.IsogenySumTwist
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.HodgeTateWeights.LinearFormsSeparate
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.TateSenTheory.TwistedModule

noncomputable section

open TensorProduct

universe u v w

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime] {Γ A : Type} [CommRing A] [Algebra ℤ_[p] A] {S : Setting p Γ A}

set_option maxHeartbeats 400000

namespace Eigen

variable {E : Type} [AddCommGroup E] [Module ℤ_[p] E]

theorem c_neg (g : Γ) (j : ℤ) : S.c g (-j) * S.c g j = 1 := by
  rw [Setting.c, Setting.c, ← map_mul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, map_one]

theorem map_mv {ι : Type} [Fintype ι] {M M' : Type} [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M'] (f : M →ₗ[A] M')
    (ψ : Matrix ι ι ℤ_[p]) (x : ι → M) (a : ι) : f (mv A ψ x a) = mv A ψ (fun b => f (x b)) a := by
  simp [mv]

theorem mv_smul {ι : Type} [Fintype ι] (c : ℤ_[p]) (ψ : Matrix ι ι ℤ_[p]) (x : ι → A) (a : ι) :
    mv A (c • ψ) x a = algebraMap ℤ_[p] A c * mv A ψ x a := by
  simp [mv, Finset.mul_sum, mul_assoc]

theorem small_zpow {γ : Γ} (h : S.Small γ) (j : ℤ) : (p : ℤ_[p]) ^ 2 ∣ ((S.χ γ ^ j : ℤ_[p]ˣ) : ℤ_[p]) - 1 := by
  have key (v : ℤ_[p]ˣ) : (p : ℤ_[p]) ^ 2 ∣ (v : ℤ_[p]) - 1 ↔
      Units.map (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 2})).toMonoidHom v = 1 := by
    rw [Units.ext_iff, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
    rfl
  rw [key, map_zpow, (key _).1 h, one_zpow]

theorem hasWeights (T : S.AxTate) (j : ℤ) (E : ℕ → ModuleCat.{0} ℤ_[p]) (kill : ∀ n, ∃ m : ℕ, ∀ x : E n, (p : ℤ_[p]) ^ m • x = 0) :
    HasWeights {j} fun n => model S (E n) j := by
  obtain ⟨e, he⟩ := T.tate
  refine ⟨e, fun n ι _ _ γ ψ x hγ hψ hx a => ?_⟩
  obtain ⟨m, hm⟩ := kill n
  refine eq_zero_of_forms (tf T) hm _ fun l => ?_
  choose z hz using fun b => π_surj m (form S l (x b))
  have hmv (φ : Matrix ι ι ℤ_[p]) (b : ι) : form S l (mv A φ x b) = π S m (mv A φ z b) := by
    rw [map_mv, map_mv]
    simp only [hz]
  have H := he m ι γ (((S.χ γ ^ (-j) : ℤ_[p]ˣ) : ℤ_[p]) • ψ) z hγ (fun b b' => ?_) (fun h hh b => ?_) (fun b => ?_) a
  · rw [← form_apply, map_smul, hmv, ← map_smul, π_eq_zero]
    have : Polynomial.aeval ψ (S.poly γ {j}) =
        ((S.χ γ ^ j : ℤ_[p]ˣ) : ℤ_[p]) • (((S.χ γ ^ (-j) : ℤ_[p]ˣ) : ℤ_[p]) • ψ - 1) := by
      rw [smul_sub, smul_smul, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, one_smul, Setting.poly,
        Finset.prod_singleton, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    rw [this, mv_smul, smul_eq_mul, mul_left_comm]
    exact Ideal.mul_mem_left _ _ H
  · have h1 := ((small_zpow hγ (-j)).mul_right (ψ b b')).add (hψ b b')
    convert h1 using 1
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · have h1 := form_act l (hz b) j h
    rw [hx.1 h hh b, ← hz, Setting.c, hh, one_zpow, Units.val_one, map_one, one_mul] at h1
    rw [← π_eq_zero, map_sub, ← h1, sub_self]
  · have h1 := form_act l (hz b) j γ
    rw [hx.2 b, hmv, eq_comm, ← sub_eq_zero, ← map_sub, π_eq_zero] at h1
    have h2 := Ideal.mul_mem_left _ (S.c γ (-j)) h1
    rwa [mul_sub, ← mul_assoc, c_neg, one_mul, Setting.c, ← mv_smul] at h2

theorem inj (T : S.AxTate) {m : ℕ} (kill : ∀ x : E, (p : ℤ_[p]) ^ m • x = 0) (x : E) (h : (1 : A ⧸ S.I) ⊗ₜ[ℤ_[p]] x = 0) : x = 0 := by
  have : (1 : ℤ_[p]) ⊗ₜ[ℤ_[p]] x = 0 := by
    refine eq_zero_of_forms (fun c hc => ?_) kill _ fun l => ?_
    · exact (mul_eq_zero.1 hc).resolve_left (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    · obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (l x)
      have h1 := congrArg (l.lTensor _) h
      rw [LinearMap.lTensor_tmul, map_zero, ← hc, one_tmul, π_eq_zero] at h1
      rw [LinearMap.lTensor_tmul, ← hc, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 (pow_dvd T m c h1)), tmul_zero]
  simpa using congrArg (TensorProduct.lid ℤ_[p] E) this

theorem ax (T : S.AxTate) : ∃ e : ℕ, ∀ (j : ℤ) (E : ModuleCat.{0} ℤ_[p]) (m : ℕ), (∀ x : E, (p : ℤ_[p]) ^ m • x = 0) →
    ∀ z : (A ⧸ S.I) ⊗[ℤ_[p]] E, (∀ g, (model S E j).act g z = S.c g j • z) → ∃ x : E, (1 : A ⧸ S.I) ⊗ₜ[ℤ_[p]] x = (p : A) ^ e • z := by
  obtain ⟨e, he⟩ := T.ax
  refine ⟨e, fun j E m hm z hz => ?_⟩
  have h0 : (LinearMap.range (Algebra.linearMap ℤ_[p] (A ⧸ S.I))).mkQ.rTensor E ((p : A) ^ e • z) = 0 := by
    refine eq_zero_of_forms (quotient_torsionFree_of_axTate T) hm _ fun l => ?_
    obtain ⟨a, ha⟩ := π_surj m (form S l z)
    obtain ⟨c, hc⟩ := he m a fun g => by
      have h1 := form_act l ha j g
      rw [hz, map_smul, ← ha, ← map_smul, eq_comm, ← sub_eq_zero, ← map_sub, π_eq_zero, smul_eq_mul, ← mul_sub] at h1
      have h2 := Ideal.mul_mem_left _ (S.c g (-j)) h1
      rwa [← mul_assoc, c_neg, one_mul] at h2
    rw [← π_eq_zero, map_sub, sub_eq_zero] at hc
    rw [swap, ← form_apply, map_smul, ← ha, ← map_smul, smul_eq_mul, hc, π_apply, LinearMap.rTensor_tmul, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero _).2, zero_tmul]
    exact ⟨c, rfl⟩
  obtain ⟨w, hw⟩ := (rTensor_exact E (LinearMap.exact_map_mkQ_range (Algebra.linearMap ℤ_[p] (A ⧸ S.I)))
    (Submodule.mkQ_surjective _) _).1 h0
  obtain ⟨x, rfl⟩ := (TensorProduct.lid ℤ_[p] E).symm.surjective w
  exact ⟨x, by simpa using hw⟩

end Eigen

theorem HasTwist.hasWeights (T : S.AxTate) {j : ℤ} {N : ℕ → SemilinearOperatorModule.{u} S} (h : HasTwist j N) : HasWeights {j} N := by
  obtain ⟨e, he⟩ := h
  choose E f kill iso eig using he
  choose r _ hr using fun n => (Eigen.hom (f n) (eig n)).exists_inv (iso n)
  refine (Eigen.hasWeights T j E kill).comap r ⟨2 * e, fun n y hy => ?_⟩
  rw [← hr, hy, map_zero]

theorem exists_of_eigen (T : S.AxTate) (e : ℕ) : ∃ e' : ℕ, ∀ (j : ℤ) (N : SemilinearOperatorModule.{u} S) (E : ModuleCat.{0} ℤ_[p])
    (f : (A ⧸ S.I) ⊗[ℤ_[p]] E →ₗ[A] N.X), (∃ m : ℕ, ∀ x : E, (p : ℤ_[p]) ^ m • x = 0) → IsoUp p e f →
    (∀ g x, N.act g (f (1 ⊗ₜ x)) = S.c g j • f (1 ⊗ₜ x)) →
    (∀ x : E, f (1 ⊗ₜ x) = 0 → (p : ℤ_[p]) ^ e' • x = 0) ∧
    ∀ y, (∀ g, N.act g y = S.c g j • y) → ∃ x : E, f (1 ⊗ₜ x) = (p : A) ^ e' • y := by
  obtain ⟨e₁, h₁⟩ := Eigen.ax T
  refine ⟨e₁ + 2 * e, fun j N E f ⟨m, hm⟩ iso eig => ?_⟩
  obtain ⟨r, hl, hr⟩ := (Eigen.hom f eig).exists_inv iso
  refine ⟨fun x hx => Eigen.inj T hm _ ?_, fun y hy => ?_⟩
  · have h0 : (p : A) ^ e • ((1 : A ⧸ S.I) ⊗ₜ[ℤ_[p]] x) = 0 := iso.1 _ hx
    rw [tmul_smul, ← algebraMap_smul A, map_pow, map_natCast, two_mul, ← add_assoc, pow_add, mul_smul, h0, smul_zero]
  · obtain ⟨x, hx⟩ := h₁ j E m hm (r.f y) fun g => by rw [← r.comm, hy, map_smul]
    exact ⟨x, by rw [hx, map_smul, pow_add, mul_smul]; exact congrArg _ (hr y)⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
