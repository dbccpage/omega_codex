import Mathlib
import Gln.ZilberPink.ModularEffective.Defs
import Gln.ZilberPink.ModularCurvesEffective.TowerArithmetic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularEffective

namespace NumP

open ModularCurvesEffective

theorem lift {y k k' a : ℕ} (ha : a ≤ exponentialTower k y) (h : k ≤ k') : a ≤ exponentialTower k' y :=
  ha.trans (tw_mono_left h y)

theorem mul_le {y k a b : ℕ} (hy : Big y) (ha : a ≤ exponentialTower k y) (hb : b ≤ exponentialTower k y) : a * b ≤ exponentialTower (k + 1) y :=
  up hy (c := 2) (by norm_num) (by rw [sq]; exact Nat.mul_le_mul ha hb)

theorem add_le {y k a b : ℕ} (hy : Big y) (ha : a ≤ exponentialTower k y) (hb : b ≤ exponentialTower k y) : a + b ≤ exponentialTower (k + 1) y := by
  have ht : 65536 ≤ exponentialTower k y := hy.tw k
  refine up hy (c := 2) (by norm_num) ?_
  nlinarith

theorem pow_le {y k a b : ℕ} (hy : Big y) (ha : a ≤ exponentialTower k y) (hb : b ≤ exponentialTower k y) : a ^ b ≤ exponentialTower (k + 2) y :=
  up_pow hy (c := 1) (by norm_num) (ha.trans (tw_le_succ k y)) (by rw [pow_one]; exact hb)

theorem small {y c : ℕ} (hy : Big y) (hc : c ≤ 65536) (k : ℕ) : c ≤ exponentialTower k y :=
  le_trans (le_trans hc hy) (le_tw k y)

theorem kap_le {y B : ℕ} (hy : Big y) (hB : B ≤ y) : kap B ≤ exponentialTower 2 y := by
  have h1 : 10 ^ 58 ≤ exponentialTower 1 y := by
    rw [tw_succ, tw_zero]
    calc (10 : ℕ) ^ 58 ≤ 2 ^ 200 := by norm_num
      _ ≤ 2 ^ y := Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hy)
  have h2 : B + 4 ≤ exponentialTower 1 y := add_le hy hB (small hy (by norm_num) 0)
  unfold kap
  exact mul_le hy h1 h2

theorem nu_mono (n h : ℕ) : Monotone (nu n h) := fun a b hab => by
  unfold nu; exact tw_mono _ (by omega)

theorem nu_le (n h : ℕ) (x : ℕ) : x ≤ nu n h x := by
  unfold nu; exact le_trans (by omega) (le_tw _ _)

theorem monotone_nextBound {ν : ℕ → ℕ} (hν : Monotone ν) (A B D n : ℕ) : Monotone (nxt ν A B D n) := fun a b hab => by
  unfold nxt
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (hν (Nat.pow_le_pow_left hab _))) _

theorem iteration_step_le_tower {n A B D y : ℕ} (hy : Big y) (hn : n + 10 ≤ y) (hA : A ≤ y) (hB : B ≤ y) (hD : D ≤ y) :
    nxt (nu n (4 * kap B)) A B D n y ≤ exponentialTower (4 * n + 33) y := by
  have h0 : ∀ c, c ≤ 65536 → ∀ k, c ≤ exponentialTower k y := fun c hc k => small hy hc k
  have hy0 : ∀ k, y ≤ exponentialTower k y := fun k => le_tw k y
  have hk := kap_le hy hB
  have h1 : ex n ≤ exponentialTower 3 y := by unfold ex; exact tw_mono 3 (by omega)
  have h2 : n + 1 ≤ exponentialTower 3 y := le_trans (by omega) (hy0 3)
  have hE : ex n ^ (n + 1) ≤ exponentialTower 5 y := pow_le hy h1 h2
  have hz : y ^ ex n ^ (n + 1) ≤ exponentialTower 7 y := pow_le hy (hy0 5) hE
  have ha1 : 8 * y ^ ex n ^ (n + 1) ≤ exponentialTower 8 y := mul_le hy (h0 8 (by norm_num) 7) hz
  have ha2 : 4 * kap B ≤ exponentialTower 8 y := lift (mul_le hy (h0 4 (by norm_num) 2) hk) (by norm_num)
  have ha3 : 6 * n ≤ exponentialTower 9 y := lift (mul_le hy (h0 6 (by norm_num) 0) (by rw [tw_zero]; omega)) (by norm_num)
  have harg : 8 * y ^ ex n ^ (n + 1) + 4 * kap B + 6 * n + 16 ≤ exponentialTower 11 y :=
    add_le hy (add_le hy (add_le hy ha1 ha2) ha3) (h0 16 (by norm_num) 10)
  have hnu : nu n (4 * kap B) (y ^ ex n ^ (n + 1)) ≤ exponentialTower (4 * n + 30) y := by
    unfold nu
    calc exponentialTower (4 * n + 19) (8 * y ^ ex n ^ (n + 1) + 4 * kap B + 6 * n + 16)
        ≤ exponentialTower (4 * n + 19) (exponentialTower 11 y) := tw_mono _ harg
      _ = exponentialTower (4 * n + 30) y := by rw [tw_tw]
  have hAD : 4 * A * D ≤ exponentialTower (4 * n + 30) y :=
    lift (mul_le hy (mul_le hy (h0 4 (by norm_num) 0) hA) (le_trans hD (hy0 1))) (by omega)
  have hV : 4 * A * D * nu n (4 * kap B) (y ^ ex n ^ (n + 1)) ≤ exponentialTower (4 * n + 31) y := mul_le hy hAD hnu
  have h2p : 2 ^ (n + 10) ≤ exponentialTower 2 y := by
    refine le_trans ?_ (tw_le_succ 1 y)
    rw [tw_succ, tw_zero]; exact Nat.pow_le_pow_right (by norm_num) hn
  have hex : kap B * 2 ^ (n + 10) ≤ exponentialTower (4 * n + 31) y := lift (mul_le hy hk h2p) (by omega)
  have := pow_le hy hV hex
  unfold nxt
  simpa [show 4 * n + 31 + 2 = 4 * n + 33 by omega] using this

theorem iter_le {f : ℕ → ℕ} (hf : Monotone f) {M c : ℕ} (hM : ∀ y, M ≤ y → f y ≤ exponentialTower c y) :
    ∀ j, f^[j] M ≤ exponentialTower (j * c) M
  | 0 => by rw [Function.iterate_zero_apply, Nat.zero_mul, tw_zero]
  | j + 1 => by
    rw [Function.iterate_succ_apply']
    calc f (f^[j] M) ≤ f (exponentialTower (j * c) M) := hf (iter_le hf hM j)
      _ ≤ exponentialTower c (exponentialTower (j * c) M) := hM _ (le_tw _ _)
      _ = exponentialTower ((j + 1) * c) M := by rw [tw_tw]; congr 1; ring

theorem cutBy_mono {n : ℕ} {K : Set ℂ} {δ δ' : ℕ} {p : Ideal (MvPolynomial (Fin n) ℂ)} (h : CutBy K δ p)
    (hδ : δ ≤ δ') : CutBy K δ' p := by
  unfold CutBy at h ⊢
  have hp : p.radical = p := by
    conv_lhs => rw [h]
    rw [Ideal.radical_idem]; exact h.symm
  apply le_antisymm
  · calc p = _ := h
      _ ≤ (Ideal.span {F | F ∈ p ∧ F.totalDegree ≤ δ' ∧ ∀ m, F.coeff m ∈ K}).radical :=
        Ideal.radical_mono (Ideal.span_mono fun F (hF : F ∈ p ∧ F.totalDegree ≤ δ ∧ ∀ m, F.coeff m ∈ K) =>
          (⟨hF.1, hF.2.1.trans hδ, hF.2.2⟩ : F ∈ p ∧ F.totalDegree ≤ δ' ∧ ∀ m, F.coeff m ∈ K))
  · calc (Ideal.span {F | F ∈ p ∧ F.totalDegree ≤ δ' ∧ ∀ m, F.coeff m ∈ K}).radical ≤ p.radical :=
        Ideal.radical_mono (Ideal.span_le.2 fun F (hF : F ∈ p ∧ F.totalDegree ≤ δ' ∧ ∀ m, F.coeff m ∈ K) => hF.1)
      _ = p := hp

theorem few_of_few_of_le {n : ℕ} {K : Set ℂ} {ω ω' : ℕ} {p : Ideal (MvPolynomial (Fin n) ℂ)} (h : OptimalModularSubvarietiesBounded K ω p)
    (hω : ω ≤ ω') : OptimalModularSubvarietiesBounded K ω' p := by
  unfold OptimalModularSubvarietiesBounded at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2.trans hω, fun q hq => ?_⟩
  obtain ⟨a, b, c⟩ := h3 q hq
  refine ⟨fun S hS => ?_, fun i x hx hv => ?_, fun i k N h1 h2 => (c i k N h1 h2).trans hω⟩
  · unfold DegSt at a
    obtain ⟨G, hG, h0, hd, hv, hc⟩ := a S hS
    exact ⟨G, hG, h0, hd.trans hω, hv, hc⟩
  · have hb := b i x hx hv
    unfold IsCMValueDiscriminantLe at hb ⊢
    obtain ⟨τ, a', b', c', e1, e2, e3, e4⟩ := hb
    exact ⟨τ, a', b', c', e1, e2, e3, e4.trans (by exact_mod_cast hω)⟩

end NumP

open ModularCurvesEffective NumP

theorem num_of : PW → EffectiveOptimalityProperty → OptimalSubvarietyBoundOfAbc := by
  intro hpw hopt A B hA habc n δ D r t K₀ p ht hfd hfr hcut
  have hFG : IsFiniteOverRationalFunctions D (K₀.restrictScalars ℚ) := ⟨r, t, K₀, ht, hfd, hfr, rfl⟩
  have hk : 1 ≤ kap B := Nat.succ_le_of_lt (by unfold kap; positivity)
  have hyp : Hyp A B (nu n (4 * kap B)) n :=
    ⟨hA, habc, nu_mono n _, nu_le n _, hpw n _ (by omega)⟩
  have hcut' : CutBy ((K₀.restrictScalars ℚ : IntermediateField ℚ ℂ) : Set ℂ)
      (n + δ + A + B + D + 65536) p := cutBy_mono hcut (by omega)
  have hf := hopt A B (nu n (4 * kap B)) n (n + δ + A + B + D + 65536) D (K₀.restrictScalars ℚ) p hyp hFG
    (by omega) (by omega) hcut'
  refine few_of_few_of_le hf ?_
  have h16 : (2 : ℕ) ^ 16 = 65536 := by norm_num
  unfold ExponentialTowerBound
  rw [h16]
  calc (nxt (nu n (4 * kap B)) A B D n)^[n + 2] (n + δ + A + B + D + 65536)
      ≤ exponentialTower ((n + 2) * (4 * n + 33)) (n + δ + A + B + D + 65536) :=
        iter_le (monotone_nextBound (nu_mono n _) A B D n)
          (fun y hy => iteration_step_le_tower (show Big y from le_trans (by omega) hy) (by omega) (by omega) (by omega)
            (by omega)) (n + 2)
    _ ≤ exponentialTower ((n + 3) * (4 * n + 40)) (n + δ + A + B + D + 65536) := tw_mono_left (by nlinarith) _

end ModularEffective
