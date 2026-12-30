import Gln.PadicHodgeTheory.DeRham.Invariants.IntegralRing
import Gln.PadicHodgeTheory.DeRham.TateSen.IntervalLevels
import Gln.PadicHodgeTheory.DeRham.Invariants.UnitsAndDeterminants
import Gln.PadicHodgeTheory.DeRham.Cyclotomic.LaurentPolynomials

noncomputable section

namespace DeRhamLocal.DaggerAux

open TraceIAux

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

theorem isClosed_integralIntervalSubring : IsClosed (IntegralIntervalSubring p : Set (ExtendedRobbaInterval p)) := Subring.isClosed_topologicalClosure _

theorem EI_mem_closure_AI (n : ℕ) : CyclotomicTeichmullerInterval p n ∈ IntegralIntervalSubring p := toInterval_mem_integralIntervalSubring _

theorem exists_inv_toInterval_mem_integralIntervalSubring {a : Ainf p} (h₁ : 𝐪 < ‖res p (ainfToRobbaInterval p a)‖) (h₂ : 𝐪 < ‖frob p (ainfToRobbaInterval p a)‖) :
    ∃ c ∈ IntegralIntervalSubring p, ainfToRobbaInterval p a * c = 1 := by
  set u := ainfToRobbaInterval p (WittVector.teichmuller p (WittVector.constantCoeff a)) with hu
  have near : ‖u - ainfToRobbaInterval p a‖ ≤ 𝐪 := by
    rw [hu, ← map_sub]
    exact HilbertAux.norm_toInterval_le_of_constantCoeff_eq_zero (by rw [map_sub, HilbertAux.constantCoeff_teichmuller, sub_self])
  rw [norm_robbaInterval_eq_max, max_le_iff, map_sub, map_sub] at near
  have e₁ := CycloAux.norm_eq_of_sub_lt (near.1.trans_lt h₁)
  have e₂ := CycloAux.norm_eq_of_sub_lt (near.2.trans_lt h₂)
  have ne : WittVector.constantCoeff a ≠ 0 := fun z => by
    rw [← e₁, hu, z, WittVector.teichmuller_zero, map_zero, map_zero, norm_zero] at h₁
    exact h₁.not_gt CycloAux.q_pos
  refine exists_inv_mem isClosed_integralIntervalSubring (Ring.mul_inverse_cancel u (isUnit_toInterval_teichmuller ne))
    (inverse_teichmuller_mem_integralIntervalSubring _) (toInterval_mem_integralIntervalSubring a) ?_ ?_
  · rw [map_sub, norm_sub_rev, e₁]; exact near.1.trans_lt h₁
  · rw [map_sub, norm_sub_rev, e₂]; exact near.2.trans_lt h₂

theorem den_ge (n : ℕ) : (1 : ℝ) ≤ ((p : ℝ) - 1) * (p : ℝ) ^ n := by
  have : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith))

theorem q_lt_norm (n : ℕ) : 𝐪 < ‖CyclotomicTeichmullerRobba p (n + 1) - 1‖ := by
  have h := den_ge (p := p) n
  have := Real.rpow_lt_rpow_of_exponent_gt (CycloAux.q_pos (p := p)) CycloAux.q_lt_one
    ((div_lt_one (lt_of_lt_of_le one_pos h)).2 ((rad_lt_one (p := p)).trans_le h))
  rwa [Real.rpow_one, ← norm_cyclotomicTeichmullerRobba_sub_one] at this

theorem norm_cyclotomicTeichmullerRobba (n : ℕ) : ‖CyclotomicTeichmullerRobba p (n + 1)‖ = 1 := by
  rw [← norm_one (α := ExtendedRobbaField p)]
  refine CycloAux.norm_eq_of_sub_lt ?_
  rw [norm_one, norm_cyclotomicTeichmullerRobba_sub_one]
  exact Real.rpow_lt_one CycloAux.q_pos.le CycloAux.q_lt_one
    (div_pos (CycloAux.q_pos.trans inv_lt_rad) (lt_of_lt_of_le one_pos (den_ge n)))

theorem inverse_sub_one_mem_integralIntervalSubring : Ring.inverse (CyclotomicTeichmullerInterval p 2 - 1) ∈ IntegralIntervalSubring p := by
  have e : ainfToRobbaInterval p (WittVector.teichmuller p (rt 2 (epsF p)) - 1) = CyclotomicTeichmullerInterval p 2 - 1 := by rw [map_sub, map_one, CyclotomicTeichmullerInterval]
  obtain ⟨c, mc, hc⟩ := exists_inv_toInterval_mem_integralIntervalSubring (a := WittVector.teichmuller p (rt 2 (epsF p)) - 1)
    (by rw [e, map_sub, map_one]; exact q_lt_norm 1)
    (by rw [e, map_sub, map_one, frob_cyclotomicTeichmullerInterval]; exact q_lt_norm 0)
  rw [e] at hc
  have : Ring.inverse (CyclotomicTeichmullerInterval p 2 - 1) = c := by
    have inv : Ring.inverse (CyclotomicTeichmullerInterval p 2 - 1) * (CyclotomicTeichmullerInterval p 2 - 1) = 1 := Ring.inverse_mul_cancel _ (isUnit_cyclotomicTeichmullerInterval_sub_one 0)
    linear_combination c * inv - Ring.inverse (CyclotomicTeichmullerInterval p 2 - 1) * hc
  rwa [this]

variable (p) in
def IntegralLevelSubring (n : ℕ) : Subring (ExtendedRobbaInterval p) := IntegralIntervalSubring p ⊓ (Lam p n).toSubring

variable (p) in
def LamInfA : Subring (ExtendedRobbaInterval p) := IntegralIntervalSubring p ⊓ (LamInf p).toSubring

theorem EI_succ_mem_integralLevel (n : ℕ) : CyclotomicTeichmullerInterval p (n + 1) ∈ IntegralLevelSubring p n := ⟨EI_mem_closure_AI _, cyclotomicTeichmullerInterval_mem_level n⟩
theorem integralLevelSubring_mono {m n : ℕ} (h : m ≤ n) : IntegralLevelSubring p (m + 1) ≤ IntegralLevelSubring p (n + 1) := fun _ x => ⟨x.1, Lam_mono h x.2⟩
theorem integralLevelSubring_le (n : ℕ) : IntegralLevelSubring p (n + 1) ≤ LamInfA p := fun _ x => ⟨x.1, Lam_le_LamInf n x.2⟩
theorem isClosed_integralLevelSubring (n : ℕ) : IsClosed (IntegralLevelSubring p n : Set (ExtendedRobbaInterval p)) := isClosed_integralIntervalSubring.inter (isClosed_Lam n)
theorem isClosed_LamInfA : IsClosed (LamInfA p : Set (ExtendedRobbaInterval p)) :=
  isClosed_integralIntervalSubring.inter (Subalgebra.isClosed_topologicalClosure _)
theorem smul_mem_integralLevelSubring (g : PadicAbsoluteGaloisGroup₃ p) {n : ℕ} {b : ExtendedRobbaInterval p} (h : b ∈ IntegralLevelSubring p (n + 1)) : g • b ∈ IntegralLevelSubring p (n + 1) :=
  ⟨smul_mem_integralIntervalSubring g h.1, smul_mem_Lam g h.2⟩

theorem LamInfA_induction (n : ℕ) (S : AddSubmonoid (ExtendedRobbaInterval p)) (closed : IsClosed (S : Set (ExtendedRobbaInterval p)))
    (base : ∀ a ∈ IntegralLevelSubring p (n + 1), a ∈ S)
    (piece : ∀ N i, n ≤ N → ¬ p ∣ i → ∀ a ∈ IntegralLevelSubring p (N + 1), CyclotomicTeichmullerInterval p (N + 3) ^ i * a ∈ S) :
    ∀ b ∈ LamInfA p, b ∈ S := by
  have mono : ∀ m j, ∀ a ∈ IntegralLevelSubring p (n + 1), CyclotomicTeichmullerInterval p (n + 2 + m) ^ j * a ∈ S := by
    intro m
    induction m with
    | zero => exact fun j a ha => base _ (mul_mem (pow_mem (EI_succ_mem_integralLevel _) _) ha)
    | succ m ih =>
      intro j a ha
      by_cases hj : p ∣ j
      · obtain ⟨j, rfl⟩ := hj
        rw [pow_mul, ← add_assoc, EI_succ_pow_p_eq]
        exact ih j a ha
      · have := piece (n + m) j (by omega) hj a (integralLevelSubring_mono (by omega) ha)
        rwa [show n + m + 3 = n + 2 + (m + 1) by omega] at this
  have key : ∀ b ∈ Subring.closure (insert (Ring.inverse (CyclotomicTeichmullerInterval p 2 - 1)) (Set.range (CyclotomicTeichmullerInterval p))),
      ∀ m j, ∀ a ∈ IntegralLevelSubring p (n + 1), b * (CyclotomicTeichmullerInterval p (n + 2 + m) ^ j * a) ∈ S := by
    intro b hb
    rw [Subring.mem_closure_iff] at hb
    induction hb using AddSubgroup.closure_induction with
    | zero => intro m j a _; rw [zero_mul]; exact S.zero_mem
    | add x y _ _ hx hy => intro m j a ha; rw [add_mul]; exact S.add_mem (hx m j a ha) (hy m j a ha)
    | neg x _ hx =>
      intro m j a ha
      rw [neg_mul, ← mul_neg, ← mul_neg]
      exact hx m j _ (neg_mem ha)
    | mem x hx =>
      induction hx using Submonoid.closure_induction_left with
      | one => intro m j a ha; rw [one_mul]; exact mono m j a ha
      | mul_left x hx y _ ih =>
        intro m j a ha
        rcases hx with rfl | ⟨l, rfl⟩
        · have : Ring.inverse (CyclotomicTeichmullerInterval p 2 - 1) ∈ IntegralLevelSubring p (n + 1) := ⟨inverse_sub_one_mem_integralIntervalSubring, Lam_mono (Nat.zero_le n)
            (inv_mem_Lam (sub_mem (cyclotomicTeichmullerInterval_mem_level 1) (one_mem _)) (Ring.mul_inverse_cancel _ (isUnit_cyclotomicTeichmullerInterval_sub_one 0)))⟩
          have := ih m j _ (mul_mem this ha)
          convert this using 1
          ring
        · have := ih (m + l) (p ^ (n + 2 + m) + p ^ l * j) a ha
          rw [pow_add, pow_mul, ← add_assoc, cyclotomicTeichmullerInterval_add_pow₂, add_comm (n + 2 + m) l, cyclotomicTeichmullerInterval_add_pow₂] at this
          convert this using 1
          ring
  intro b hb
  refine closure_minimal (fun x hx => ?_) closed (mem_closure_of_mem_integralIntervalSubring hb.1 hb.2)
  simpa using key x hx 0 0 1 (one_mem _)

theorem exists_solveA {γ : PadicAbsoluteGaloisGroup₃ p} {k N i : ℕ} (hγ : ‖cyclotomicCharSubOne γ‖ = 𝐪 ^ k) (two : 2 ≤ k) (le : k + 1 ≤ N)
    (cop : ¬ p ∣ i) {a : ExtendedRobbaInterval p} (ha : a ∈ IntegralLevelSubring p (N + 1)) :
    ∃ b ∈ IntegralLevelSubring p (N + 1), γ • (CyclotomicTeichmullerInterval p (N + 3) ^ i * b) - CyclotomicTeichmullerInterval p (N + 3) ^ i * b = CyclotomicTeichmullerInterval p (N + 3) ^ i * a := by
  obtain ⟨j, rfl⟩ : ∃ j, N = j + 1 + k := ⟨N - (k + 1), by omega⟩
  obtain ⟨v, mv, uv, v₁, v₂, ev⟩ := exists_smul_cyclotomicTeichmullerInterval_pow_eq hγ (j + 2) cop
  rw [show j + 2 + 2 + k = j + 1 + k + 3 by omega] at ev
  obtain ⟨w, hw⟩ := ((isUnit_cyclotomicTeichmullerInterval_sub_one (j + 2)).mul uv).exists_right_inv
  set u := (CyclotomicTeichmullerInterval p (j + 2 + 2) - 1) * v with hu
  have mu : u ∈ Lam p (j + 1 + k + 1) :=
    Lam_mono (by omega) (mul_mem (sub_mem (cyclotomicTeichmullerInterval_mem_level _) (one_mem _)) mv)
  have mw : w ∈ IntegralLevelSubring p (j + 1 + k + 1) := by
    refine ⟨?_, inv_mem_Lam mu hw⟩
    obtain ⟨z, hz⟩ : ∃ z, ainfToRobbaInterval p z = u * CyclotomicTeichmullerInterval p (j + 1 + k + 3) ^ i := by
      refine ⟨WittVector.map (Isom.gal γ).hom (WittVector.teichmuller p (rt (j + 1 + k + 3) (epsF p)) ^ i) -
        WittVector.teichmuller p (rt (j + 1 + k + 3) (epsF p)) ^ i, ?_⟩
      rw [map_sub, ← robbaIntervalMap_toInterval, ← smul_eq_robbaIntervalMap, map_pow, ← CyclotomicTeichmullerInterval, ev]
      ring
    obtain ⟨c, mc, hc⟩ := exists_inv_toInterval_mem_integralIntervalSubring (a := z)
      (by
        rw [hz, hu, map_mul, map_mul, norm_mul, norm_mul, v₁, map_pow, norm_pow, map_sub, map_one, ← CyclotomicTeichmullerRobba, ← CyclotomicTeichmullerRobba,
          norm_cyclotomicTeichmullerRobba, one_pow, mul_one, mul_one]
        exact q_lt_norm _)
      (by
        rw [hz, hu, map_mul, map_mul, norm_mul, norm_mul, v₂, map_pow, norm_pow, map_sub, map_one, frob_cyclotomicTeichmullerInterval, frob_cyclotomicTeichmullerInterval,
          norm_cyclotomicTeichmullerRobba, one_pow, mul_one, mul_one]
        exact q_lt_norm _)
    have : w = CyclotomicTeichmullerInterval p (j + 1 + k + 3) ^ i * c := by
      rw [hz] at hc
      linear_combination (CyclotomicTeichmullerInterval p (j + 1 + k + 3) ^ i * c) * hw - w * hc
    rw [this]
    exact mul_mem (pow_mem (EI_mem_closure_AI _) _) mc
  have mwu : w * (1 + u) ∈ IntegralLevelSubring p (j + 1 + k + 1) := by
    rw [mul_add, mul_one, mul_comm, hw]
    exact add_mem mw (one_mem _)
  obtain ⟨κ₁, a₁, b₁, c₁⟩ := exists_contraction hγ two (j + 1)
  obtain ⟨κ₂, a₂, b₂, c₂⟩ := exists_contraction hγ two j
  let f : ExtendedRobbaInterval p →+ ExtendedRobbaInterval p := AddMonoidHom.mk' (fun x => w * (1 + u) * (γ • x - x)) fun x y => by
    rw [smul_add]; ring
  obtain ⟨b, mb, eb⟩ := exists_add_eq (IntegralLevelSubring p (j + 1 + k + 1)).toAddSubgroup (isClosed_integralLevelSubring _) f
    (fun x hx => (mul_mem mwu (sub_mem (smul_mem_integralLevelSubring γ hx) hx) :
      w * (1 + u) * (γ • x - x) ∈ IntegralLevelSubring p (j + 1 + k + 1)))
    (le_max_of_le_left a₁) (max_lt b₁ b₂) (fun x hx => by
      change ‖w * (1 + u) * (γ • x - x)‖ ≤ _
      have hx : x ∈ Lam p (j + 1 + k + 1) := hx.2
      rw [norm_robbaInterval_eq_max, norm_robbaInterval_eq_max]
      simp only [map_mul, map_add, map_sub, map_one, res_smul, frob_smul]
      refine max_le ((c₁ _ ?_ _ _ ?_ ?_).trans ?_) ((c₂ _ hx.2 _ _ ?_ ?_).trans ?_)
      · rw [show j + 1 + 1 + k + 1 = j + 1 + k + 1 + 1 by omega]; exact hx.1
      · rw [hu, map_mul, norm_mul, v₁, mul_one, map_sub, map_one]; rfl
      · rw [← map_mul, hw, map_one]
      · exact mul_le_mul (le_max_left _ _) (le_max_left _ _) (norm_nonneg _) (le_max_of_le_left a₁)
      · rw [hu, map_mul, norm_mul, v₂, mul_one, map_sub, map_one, frob_cyclotomicTeichmullerInterval]
      · rw [← map_mul, hw, map_one]
      · exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (norm_nonneg _) (le_max_of_le_left a₁))
    (a := w * a) (mul_mem mw ha : w * a ∈ IntegralLevelSubring p (j + 1 + k + 1))
  refine ⟨b, mb, ?_⟩
  change b + w * (1 + u) * (γ • b - b) = w * a at eb
  rw [smul_mul', ev]
  linear_combination (CyclotomicTeichmullerInterval p (j + 1 + k + 3) ^ i * u) * eb +
    (CyclotomicTeichmullerInterval p (j + 1 + k + 3) ^ i * (a - (1 + u) * (γ • b - b))) * hw

end DeRhamLocal.DaggerAux
