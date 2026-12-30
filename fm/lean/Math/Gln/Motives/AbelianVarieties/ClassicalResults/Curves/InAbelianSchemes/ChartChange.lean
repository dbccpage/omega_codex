import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.InAbelianSchemes.Basic
import Mathlib.RingTheory.MvPowerSeries.Equiv

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open MvPolynomial
open scoped LaurentSeries PowerSeries

variable {K A A' κ L ι : Type} [Field K] [CommRing A] [CommRing A'] [Algebra K A] [Algebra K A']

theorem exists_chart_change (k₀ : κ) (P : MvPolynomial κ K) : ∃ (m : ℕ) (Q : MvPolynomial κ K),
    ∀ (C : Type) [CommRing C] [Algebra K C] (x x' : κ → C), x k₀ * x' k₀ = 1 → (∀ k ≠ k₀, x k * x' k₀ = x' k) →
      aeval x Q = x k₀ ^ m * aeval x' P := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, fun _ _ _ x x' _ _ => by simp⟩
  | add P P' h h' =>
    obtain ⟨m, Q, h⟩ := h
    obtain ⟨m', Q', h'⟩ := h'
    refine ⟨m + m', X k₀ ^ m' * Q + X k₀ ^ m * Q', fun C _ _ x x' h1 h2 => ?_⟩
    simp only [map_add, map_mul, map_pow, aeval_X, h C x x' h1 h2, h' C x x' h1 h2]
    ring
  | mul_X P k h =>
    obtain ⟨m, Q, h⟩ := h
    by_cases hk : k = k₀
    · refine ⟨m + 1, Q, fun C _ _ x x' h1 h2 => ?_⟩
      rw [h C x x' h1 h2, map_mul, aeval_X, hk]
      linear_combination (-(x k₀ ^ m * aeval x' P)) * h1
    · refine ⟨m + 1, Q * X k, fun C _ _ x x' h1 h2 => ?_⟩
      rw [map_mul, h C x x' h1 h2, map_mul, aeval_X, aeval_X, ← h2 k hk]
      linear_combination (-(x k₀ ^ m * aeval x' P * x k)) * h1

theorem chart_change_ne_zero {k₀ : κ} {P Q : MvPolynomial κ K} {m : ℕ}
    (h : ∀ (C : Type) [CommRing C] [Algebra K C] (x x' : κ → C), x k₀ * x' k₀ = 1 → (∀ k ≠ k₀, x k * x' k₀ = x' k) →
      aeval x Q = x k₀ ^ m * aeval x' P) (hP : P ≠ 0) : Q ≠ 0 := by
  classical
  rintro rfl
  let F := Localization.Away (X k₀ : MvPolynomial κ K)
  let a : MvPolynomial κ K →ₐ[K] F := IsScalarTower.toAlgHom K _ _
  have ha : Function.Injective a :=
    IsLocalization.injective F (powers_le_nonZeroDivisors_of_noZeroDivisors (X_ne_zero (R := K) k₀))
  obtain ⟨t, ht⟩ : ∃ t, t * a (X k₀) = 1 := (IsLocalization.Away.algebraMap_isUnit (S := F) (X k₀)).exists_left_inv
  have h1 := h F (fun k => if k = k₀ then t else a (X k) * t) (fun k => a (X k))
    (by simp [ht]) (fun k hk => by simp [hk, mul_assoc, ht])
  have h2 : aeval (fun k => a (X k)) = a := algHom_ext fun k => aeval_X _ _
  rw [map_zero, h2, ite_eq_left rfl] at h1
  exact hP ((map_eq_zero_iff a ha).1 (((IsUnit.of_mul_eq_one _ ht).pow m).mul_right_eq_zero.1 h1.symm))

theorem rank_chart_change [Fintype ι] (k₀ : κ) (x : κ → A) (x' : κ → A')
    (e : Localization.Away (x k₀) ≃ₐ[K] Localization.Away (x' k₀))
    (h1 : e (algebraMap _ _ (x k₀)) * algebraMap _ _ (x' k₀) = 1)
    (h2 : ∀ k ≠ k₀, e (algebraMap _ _ (x k)) * algebraMap _ _ (x' k₀) = algebraMap _ _ (x' k))
    (H : ∀ u : ι → A', ∃ P : ι → MvPolynomial κ K, P ≠ 0 ∧ ∑ i, aeval x' (P i) * u i = 0) (u : ι → A) :
    ∃ P : ι → MvPolynomial κ K, P ≠ 0 ∧ ∑ i, aeval x (P i) * u i = 0 := by
  choose r b hb using fun i => IsLocalization.Away.surj (x' k₀) (e (algebraMap _ _ (u i)))
  obtain ⟨P, hP, hs⟩ := H b
  choose m Q hQ using fun i => exists_chart_change k₀ (P i * X k₀ ^ r i)
  let a : A →ₐ[K] Localization.Away (x' k₀) := e.toAlgHom.comp (IsScalarTower.toAlgHom K A _)
  let a' : A' →ₐ[K] Localization.Away (x' k₀) := IsScalarTower.toAlgHom K A' _
  have hm : ∀ i, m i ≤ ∑ j, m j := fun i => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have key : a (∑ i, aeval x (X k₀ ^ (∑ j, m j - m i) * Q i) * u i) =
      a (x k₀) ^ (∑ j, m j) * a' (∑ i, aeval x' (P i) * b i) := by
    rw [map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 := hQ i _ (fun k => a (x k)) (fun k => a' (x' k)) h1 h2
    have e2 : a (u i) * a' (x' k₀) ^ r i = a' (b i) := hb i
    have e3 : a (x k₀) ^ (∑ j, m j) = a (x k₀) ^ (∑ j, m j - m i) * a (x k₀) ^ m i := by
      rw [← pow_add, Nat.sub_add_cancel (hm i)]
    rw [← comp_aeval_apply, ← comp_aeval_apply] at e1
    simp only [map_mul, map_pow, aeval_X] at e1 ⊢
    rw [e1, e3, ← e2]
    ring
  rw [hs, map_zero, mul_zero] at key
  have key' : algebraMap A (Localization.Away (x k₀)) (∑ i, aeval x (X k₀ ^ (∑ j, m j - m i) * Q i) * u i) =
      algebraMap A _ 0 := by
    rw [map_zero]
    exact (map_eq_zero_iff e e.injective).1 key
  obtain ⟨t, ht⟩ := IsLocalization.Away.exists_of_eq (x k₀) key'
  refine ⟨fun i => X k₀ ^ t * (X k₀ ^ (∑ j, m j - m i) * Q i), ?_, ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hP
    have hX : ∀ n : ℕ, (X k₀ : MvPolynomial κ K) ^ n ≠ 0 := fun n => pow_ne_zero _ (X_ne_zero _)
    exact Function.ne_iff.2 ⟨i, mul_ne_zero (hX _) (mul_ne_zero (hX _)
      (chart_change_ne_zero (hQ i) (mul_ne_zero hi (hX _))))⟩
  · rw [mul_zero, Finset.mul_sum] at ht
    rw [← ht]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, aeval_X, mul_assoc]

def swapFun (f : (MvPowerSeries L K)⟦X⟧) : MvPowerSeries L K⟦X⟧ :=
  fun m => PowerSeries.mk fun n => MvPowerSeries.coeff m (PowerSeries.coeff n f)

theorem coeff_swapFun (f : (MvPowerSeries L K)⟦X⟧) (m : L →₀ ℕ) (n : ℕ) :
    PowerSeries.coeff n (MvPowerSeries.coeff m (swapFun f)) = MvPowerSeries.coeff m (PowerSeries.coeff n f) :=
  PowerSeries.coeff_mk n fun n => MvPowerSeries.coeff m (PowerSeries.coeff n f)

theorem swapFun_C (f : MvPowerSeries L K) : swapFun (PowerSeries.C f) = MvPowerSeries.map PowerSeries.C f := by
  refine MvPowerSeries.ext fun m => PowerSeries.ext fun n => ?_
  rw [coeff_swapFun, MvPowerSeries.coeff_map, PowerSeries.coeff_C, PowerSeries.coeff_C]
  split_ifs <;> simp

theorem swapFun_X : swapFun (PowerSeries.X : (MvPowerSeries L K)⟦X⟧) = MvPowerSeries.C PowerSeries.X := by
  classical
  refine MvPowerSeries.ext fun m => PowerSeries.ext fun n => ?_
  rw [coeff_swapFun, MvPowerSeries.coeff_C, PowerSeries.coeff_X]
  split_ifs <;> simp [MvPowerSeries.coeff_one, PowerSeries.coeff_X, *]

def swapHom : (MvPowerSeries L K)⟦X⟧ →+* MvPowerSeries L K⟦X⟧ where
  toFun := swapFun
  map_one' := by rw [← map_one PowerSeries.C, swapFun_C, map_one]
  map_zero' := by rw [← map_zero PowerSeries.C, swapFun_C, map_zero]
  map_add' f f' := MvPowerSeries.ext fun m => PowerSeries.ext fun n => by simp only [map_add, coeff_swapFun]
  map_mul' f f' := MvPowerSeries.ext fun m => PowerSeries.ext fun n => by
    classical
    simp only [coeff_swapFun, MvPowerSeries.coeff_mul, PowerSeries.coeff_mul, map_sum]
    exact Finset.sum_comm

theorem exists_toLaurent : ∃ J : MvPowerSeries (Option L) K →+* MvPowerSeries L K⸨X⸩,
    (∀ c, J (.C c) = .C (HahnSeries.C c)) ∧ J (.X none) = .C (HahnSeries.single 1 1) ∧ (∀ l, J (.X (some l)) = .X l) ∧
    (∀ f m, ∀ j < (0 : ℤ), (MvPowerSeries.coeff m (J f)).coeff j = 0) ∧
    ∀ f, (MvPowerSeries.coeff 0 (J f)).coeff 0 = MvPowerSeries.constantCoeff f := by
  let J : MvPowerSeries (Option L) K →+* MvPowerSeries L K⸨X⸩ := (MvPowerSeries.map (HahnSeries.ofPowerSeries ℤ K)).comp
    (swapHom.comp (MvPowerSeries.optionEquivLeft L K).toRingEquiv.toRingHom)
  have hJ : ∀ f, J f = MvPowerSeries.map (HahnSeries.ofPowerSeries ℤ K) (swapFun (MvPowerSeries.optionEquivLeft L K f)) :=
    fun _ => rfl
  refine ⟨J, fun c => ?_, ?_, fun l => ?_, fun f m j hj => ?_, fun f => ?_⟩
  · rw [hJ, MvPowerSeries.optionEquivLeft_C, swapFun_C, MvPowerSeries.map_C, MvPowerSeries.map_C, HahnSeries.ofPowerSeries_C]
  · rw [hJ, MvPowerSeries.optionEquivLeft_X_none, swapFun_X, MvPowerSeries.map_C, HahnSeries.ofPowerSeries_X]
  · rw [hJ, MvPowerSeries.optionEquivLeft_X_some, swapFun_C, MvPowerSeries.map_X, MvPowerSeries.map_X]
  · rw [hJ, MvPowerSeries.coeff_map, PowerSeries.coeff_coe, ite_eq_left hj]
  · rw [hJ, MvPowerSeries.coeff_map, PowerSeries.coeff_coe, ite_eq_right (lt_irrefl _), coeff_swapFun,
      MvPowerSeries.coeff_coeff_optionEquivLeft]
    simp

theorem expansions_chart_change {D : ℕ} (x : Option L → A) (x' : Option L → A')
    (e : Localization.Away (x none) ≃ₐ[K] Localization.Away (x' none))
    (h1 : e (algebraMap _ _ (x none)) * algebraMap _ _ (x' none) = 1)
    (h2 : ∀ k ≠ none, e (algebraMap _ _ (x k)) * algebraMap _ _ (x' none) = algebraMap _ _ (x' k))
    (H : ∀ u : Fin (D + 1) → A', ∃ P : _ → MvPolynomial (Option L) K, P ≠ 0 ∧ ∑ i, aeval x' (P i) * u i = 0)
    (b : Fin D → A' →+* MvPowerSeries (Option L) K)
    (hi : Function.Injective fun i => MvPowerSeries.constantCoeff.comp (b i))
    (hx : ∀ i k, b i (x' k) = .X k) (hc : ∀ i c, b i (algebraMap K _ c) = .C c) :
    ∃ b', Expansions (K := K) x D b' := by
  obtain ⟨J, JC, J0, JX, Jb, Jc⟩ := exists_toLaurent (L := L) (K := K)
  have hs : (MvPowerSeries.C (HahnSeries.single 1 1) : MvPowerSeries L K⸨X⸩) * .C (HahnSeries.single (-1) 1) = 1 := by
    rw [← map_mul, HahnSeries.single_mul_single, add_neg_cancel, mul_one]
    exact map_one _
  have hu : ∀ i, IsUnit ((J.comp (b i)) (x' none)) := fun i => by
    rw [RingHom.comp_apply, hx, J0]
    exact IsUnit.of_mul_eq_one _ hs
  let c : Fin D → Localization.Away (x' none) →+* MvPowerSeries L K⸨X⸩ := fun i => IsLocalization.Away.lift (x' none) (hu i)
  have hc' : ∀ i a, c i (algebraMap _ _ a) = J (b i a) := fun i a => IsLocalization.Away.lift_eq _ _ _
  let b' : Fin D → A →+* MvPowerSeries L K⸨X⸩ := fun i => ((c i).comp e.toRingEquiv.toRingHom).comp (algebraMap A _)
  have hb' : ∀ i a, b' i a = c i (e (algebraMap _ _ a)) := fun _ _ => rfl
  refine ⟨b', fun i j hij => hi ?_, fun i r => ?_, fun i => ?_, fun i l => ?_, fun i f => ?_,
    rank_chart_change none x x' e h1 h2 H⟩
  · have h3 := IsLocalization.ringHom_ext (Submonoid.powers (x none)) (S := Localization.Away (x none)) hij
    refine RingHom.ext fun a => ?_
    have h4 : c i (e (e.symm (algebraMap _ _ a))) = c j (e (e.symm (algebraMap _ _ a))) := RingHom.congr_fun h3 _
    rw [e.apply_symm_apply, hc', hc'] at h4
    simp only [RingHom.comp_apply, ← Jc, h4]
  · rw [hb', ← IsScalarTower.algebraMap_apply, e.commutes, IsScalarTower.algebraMap_apply K A', hc', hc, JC]
  · have h3 := congrArg (c i) h1
    rw [map_mul, map_one, hc', hx, J0, ← hb'] at h3
    linear_combination MvPowerSeries.C (HahnSeries.single (-1) 1) * h3 - b' i (x none) * hs
  · have h3 := congrArg (c i) (h2 (some l) (by simp))
    rw [map_mul, hc', hc', hx, hx, J0, JX, ← hb'] at h3
    linear_combination MvPowerSeries.C (HahnSeries.single (-1) 1) * h3 - b' i (x (some l)) * hs
  · obtain ⟨r, a, ha⟩ := IsLocalization.Away.surj (x' none) (e (algebraMap _ _ f))
    have h3 := congrArg (c i) ha
    rw [map_mul, map_pow, hc', hc', hx, J0, ← hb', mul_comm, ← map_pow, HahnSeries.single_pow, one_pow] at h3
    refine ⟨-r, fun m j hj => ?_⟩
    have h4 := Jb (b i a) m (j + r • (1 : ℤ)) (by simp; omega)
    rwa [← h3, MvPowerSeries.coeff_C_mul, HahnSeries.coeff_single_mul_add, one_mul] at h4

variable {R S : Type} [CommRing R] [CommRing S] {g n : ℕ} {M : Pre R n}

theorem Pre.Rep.fn_self {φ : R →+* S} {l : V n R} {μ : L → V n R} {N : ℕ} (B : M.Rep φ l μ N) : B.fn l = 1 := B.fits.2.1

theorem Pre.IsModel.exists_origin (hM : M.IsModel g) (s : M.Setup g) {φ : R →+* S} {N : ℕ} (f : L → Fin (g - 1))
    {μ : L → V n R} (hμ : ∀ k, μ k = s.υ (f k)) (B : M.Rep φ s.σ μ N) : ∃ χ : B.B →+* S,
      χ.comp (algebraMap S _) = RingHom.id S ∧ χ (B.fn s.τ) = 0 ∧ ∀ k, χ (B.fn (s.υ k)) = 0 := by
  obtain ⟨h1, h2⟩ := hM.origin_fits s φ
  have h3 : M.Fits s.σ μ (N • (0 : M.Pt φ)) (φ ∘ s.o) := by
    rw [nsmul_zero]
    exact ⟨h1.1, h1.2.1, fun k => by rw [hμ]; exact h1.2.2 _⟩
  obtain ⟨χ, ⟨h4, h5⟩, -⟩ := B.univ S (RingHom.id S) φ 0 _ rfl h3
  exact ⟨χ, h4, (hM.rep_fn B h5 h3.1 h3.2.1 _).trans h2, fun k => (hM.rep_fn B h5 h3.1 h3.2.1 _).trans (h1.2.2 k)⟩

end AbelianMotives.ClassicalResults₂.Cv
