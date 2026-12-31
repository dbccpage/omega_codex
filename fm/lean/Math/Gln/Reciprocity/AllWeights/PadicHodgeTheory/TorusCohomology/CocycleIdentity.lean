import Mathlib

set_option maxHeartbeats 200000

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Kappa

section Ring

variable {R ι : Type} [CommRing R]

def dprod {q : ℕ} (J : Fin q → ι) (γ : Fin (q + 1) → ι → R) : R := ∏ m, (γ m.succ (J m) - γ m.castSucc (J m))

theorem dprod_zero (J : Fin 0 → ι) (γ : Fin 1 → ι → R) : dprod J γ = 1 := by
  simp [dprod]

theorem dprod_succ {q : ℕ} (J : Fin (q + 1) → ι) (γ : Fin (q + 2) → ι → R) :
    dprod J γ = (γ (Fin.succ 0) (J 0) - γ 0 (J 0)) * dprod (fun m => J m.succ) (fun m => γ m.succ) := by
  unfold dprod
  rw [Fin.prod_univ_succ]
  rfl

theorem dprod_add {q : ℕ} (J : Fin q → ι) (g : ι → R) (γ : Fin (q + 1) → ι → R) :
    dprod J (fun i => g + γ i) = dprod J γ := by
  unfold dprod
  exact Finset.prod_congr rfl fun m _ => by simp

theorem dprod_smul {q : ℕ} (J : Fin q → ι) (t : R) (γ : Fin (q + 1) → ι → R) :
    dprod J (t • γ) = t ^ q * dprod J γ := by
  unfold dprod
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

theorem dprod_cons {q : ℕ} (J : Fin (q + 1) → ι) (g : ι → R) (y : Fin (q + 1) → ι → R) (h : y 0 = 0) :
    dprod J (Fin.cons 0 fun i => g + y i) = g (J 0) * dprod (fun m => J m.succ) y := by
  rw [dprod_succ]
  simp only [Fin.cons_succ, Fin.cons_zero, h, add_zero, Pi.zero_apply, sub_zero]
  rw [dprod_add]

theorem alt_dprod : ∀ (q : ℕ) (J : Fin q → ι) (γ : Fin (q + 2) → ι → R),
    ∑ i : Fin (q + 2), (-1 : R) ^ (i : ℕ) * dprod J (fun m => γ (i.succAbove m)) = 0
  | 0, J, γ => by simp [dprod_zero]
  | q + 1, J, γ => by
    have ih := alt_dprod q (fun m => J m.succ) fun m => γ m.succ
    rw [Fin.sum_univ_succ] at ih
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [dprod_succ J, Fin.succ_succAbove_succ, Fin.succ_succAbove_zero, Fin.succAbove_zero,
      Fin.val_succ, Fin.val_zero, pow_succ, pow_zero] at ih ⊢
    have e : ∀ (c : R) (f : Fin (q + 1) → R), ∑ i : Fin (q + 1), (-1 : R) ^ (i : ℕ) * -1 * -1 * (c * f i) =
        -c * ∑ i : Fin (q + 1), (-1 : R) ^ (i : ℕ) * -1 * f i := fun c f => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    linear_combination (γ 0 (J 0) - γ (Fin.succ 0) (J 0)) * ih

theorem continuous_dprod [TopologicalSpace R] [IsTopologicalRing R] {q : ℕ} (J : Fin q → ι) :
    Continuous fun γ : Fin (q + 1) → ι → R => dprod J γ := by
  unfold dprod
  fun_prop

end Ring

theorem isLocallyConstant_smul {p : ℕ} [Fact p.Prime] {S N : Type} [CommRing S] [AddCommGroup N] [Module S N]
    (z : ℤ_[p] →+* S) (x : N) {n : ℕ} (kill : (p : S) ^ n • x = 0) :
    IsLocallyConstant fun t : ℤ_[p] => z t • x := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro a
  have hp : (0 : ℝ) < (p : ℝ) ^ (-n : ℤ) :=
    zpow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
  filter_upwards [Metric.closedBall_mem_nhds a hp] with t ht
  rw [Metric.mem_closedBall, dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow,
    Ideal.mem_span_singleton'] at ht
  obtain ⟨c, hc⟩ := ht
  rw [← sub_eq_zero, ← sub_smul, ← map_sub, ← hc, map_mul, map_pow, map_natCast, mul_smul, kill, smul_zero]

theorem erase_eq_image_iff {ι : Type} [DecidableEq ι] {q : ℕ} {J : Fin (q + 1) → ι} (hJ : Function.Injective J)
    {I : Finset ι} (h : J 0 ∈ I) :
    I.erase (J 0) = Finset.univ.image (fun m : Fin q => J m.succ) ↔ I = Finset.univ.image J := by
  have e : Finset.univ.image (fun m : Fin q => J m.succ) = (Finset.univ.image J).erase (J 0) := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨fun e => Fin.succ_ne_zero m (hJ e), _, rfl⟩
    · rintro ⟨ne, m, rfl⟩
      rcases Fin.eq_zero_or_eq_succ m with rfl | ⟨k, rfl⟩
      · exact absurd rfl ne
      · exact ⟨k, rfl⟩
  rw [e]
  refine ⟨fun e' => ?_, fun e' => by rw [e']⟩
  rw [← Finset.insert_erase h, e', Finset.insert_erase (Finset.mem_image_of_mem _ (Finset.mem_univ _))]

def sprod {d : ℕ} (σ : Fin d → Finset (Fin d) → ℤ) : ∀ q : ℕ, (Fin q → Fin d) → ℤ
  | 0, _ => 1
  | q + 1, J => σ (J 0) (Finset.univ.image J) * sprod σ q fun m => J m.succ

theorem isUnit_sprod {d : ℕ} {σ : Fin d → Finset (Fin d) → ℤ} (h : ∀ j I, IsUnit (σ j I)) :
    ∀ (q : ℕ) (J : Fin q → Fin d), IsUnit (sprod σ q J)
  | 0, _ => isUnit_one
  | q + 1, _ => (h _ _).mul (isUnit_sprod h q _)

theorem image_orderEmbOfFin {d q : ℕ} (J : Finset (Fin d)) (h : J.card = q) :
    Finset.univ.image (J.orderEmbOfFin h) = J := by
  rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  exact J.range_orderEmbOfFin h

theorem alt_smul {R S N ι : Type} [CommRing R] [CommRing S] [AddCommGroup N] [Module S N] (z : R →+* S) (x : N) {q : ℕ}
    (J : Fin q → ι) (γ : Fin (q + 2) → ι → R) :
    ∑ i : Fin (q + 2), (-1 : ℤ) ^ (i : ℕ) • z (dprod J fun m => γ (i.succAbove m)) • x = 0 := by
  have e : ∀ i : Fin (q + 2), (-1 : ℤ) ^ (i : ℕ) • z (dprod J fun m => γ (i.succAbove m)) • x =
      z ((-1 : R) ^ (i : ℕ) * dprod J fun m => γ (i.succAbove m)) • x := fun i => by
    rw [map_mul, map_pow, map_neg, map_one, mul_smul, ← Int.cast_smul_eq_zsmul S,
      Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [Finset.sum_congr rfl fun i _ => e i, ← Finset.sum_smul, ← map_sum, alt_dprod, map_zero, zero_smul]

theorem isLocallyConstant_dprod {p d q : ℕ} [Fact p.Prime] {S N : Type} [CommRing S] [AddCommGroup N] [Module S N]
    (z : ℤ_[p] →+* S) (J : Fin q → Fin d) (x : N) {n : ℕ} (kill : (p : S) ^ n • x = 0) :
    IsLocallyConstant fun γ : Fin (q + 1) → Fin d → ℤ_[p] => z (dprod J γ) • x :=
  (isLocallyConstant_smul z x kill).comp_continuous (continuous_dprod J)

theorem sum_zsmul_eq_zero {S N X ι : Type} [CommRing S] [AddCommGroup N] [Module S N] [TopologicalSpace X] [Fintype ι]
    (P : Submodule S (LocallyConstant X N)) (c : ι → ℤ) (f : ι → P) (h : ∀ y, ∑ i, c i • (f i).1 y = 0) :
    ∑ i, c i • f i = 0 := by
  refine Subtype.ext (LocallyConstant.ext fun y => ?_)
  let ev : P →+ N := ⟨⟨fun ψ => ψ.1 y, rfl⟩, fun _ _ => rfl⟩
  change ev (∑ i, c i • f i) = 0
  rw [map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (h y)
  exact map_zsmul ev (c i) (f i)

section Cube

variable {R : Type} [CommRing R] {d : ℕ} {N : Type} [AddCommGroup N] {σ : Fin d → Finset (Fin d) → ℤ}
  {K : ∀ q : ℕ, Finset (Fin d) → ((Fin (q + 1) → Fin d → R) → N) → N}
  (h0 : ∀ I φ, K 0 I φ = if I = ∅ then φ 0 else 0)
  (h1 : ∀ q I φ, K (q + 1) I φ =
    ∑ j ∈ I, σ j I • K q (I.erase j) fun y => φ (Fin.cons 0 fun i => Pi.single j 1 + y i))

include h0 h1

theorem cube_congr {q : ℕ} (I : Finset (Fin d)) {φ ψ : (Fin (q + 1) → Fin d → R) → N}
    (h : ∀ y, y 0 = 0 → φ y = ψ y) : K q I φ = K q I ψ := by
  cases q with
  | zero => rw [h0, h0, h 0 rfl]
  | succ q =>
    rw [h1, h1]
    exact Finset.sum_congr rfl fun j _ => congrArg (fun f => σ j I • K q (I.erase j) f) (funext fun y => h _ rfl)

theorem cube_dprod : ∀ (q : ℕ) (J : Fin q → Fin d), Function.Injective J → ∀ (v : R →+ N) (I : Finset (Fin d)),
    K q I (fun γ => v (dprod J γ)) = if I = Finset.univ.image J then sprod σ q J • v 1 else 0
  | 0, J, _, v, I => by
    rw [h0, dprod_zero, Finset.univ_eq_empty, Finset.image_empty, sprod, one_smul]
  | q + 1, J, hJ, v, I => by
    have hs := cube_dprod q (fun m => J m.succ) (hJ.comp (Fin.succ_injective q))
    have e : ∀ j : Fin d, K q (I.erase j) (fun y : Fin (q + 1) → Fin d → R =>
        v (dprod J (Fin.cons 0 fun i => Pi.single j 1 + y i))) =
        if I.erase j = Finset.univ.image (fun m : Fin q => J m.succ) then
          sprod σ q (fun m => J m.succ) • v ((Pi.single j 1 : Fin d → R) (J 0) * 1) else 0 := fun j =>
      (cube_congr h0 h1 _ fun y hy => congrArg v (dprod_cons J _ y hy)).trans
        (hs (v.comp (AddMonoidHom.mulLeft ((Pi.single j 1 : Fin d → R) (J 0)))) (I.erase j))
    rw [h1, Finset.sum_congr rfl fun j _ => congrArg (fun a => σ j I • a) (e j)]
    have o : ∀ j ∈ I, j ≠ J 0 → σ j I • (if I.erase j = Finset.univ.image (fun m : Fin q => J m.succ) then
          sprod σ q (fun m => J m.succ) • v ((Pi.single j 1 : Fin d → R) (J 0) * 1) else 0) = 0 := fun j _ hj => by
      rw [Pi.single_eq_of_ne hj.symm, zero_mul, map_zero, smul_zero, ite_self, smul_zero]
    by_cases h : J 0 ∈ I
    · rw [Finset.sum_eq_single_of_mem (J 0) h o, Pi.single_eq_same, mul_one]
      by_cases hI : I = Finset.univ.image J
      · rw [if_pos hI, if_pos ((erase_eq_image_iff hJ h).2 hI), smul_smul, hI, sprod]
      · rw [if_neg hI, if_neg fun e' => hI ((erase_eq_image_iff hJ h).1 e'), smul_zero]
    · rw [if_neg fun e' => h (by rw [e']; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))]
      exact Finset.sum_eq_zero fun j hj => o j hj fun e' => h (e' ▸ hj)

end Cube

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Kappa
