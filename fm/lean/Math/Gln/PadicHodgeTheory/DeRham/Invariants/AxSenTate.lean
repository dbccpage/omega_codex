import Gln.PadicHodgeTheory.DeRham.Invariants.Hilbert90
import Gln.PadicHodgeTheory.DeRham.Cyclotomic.Fields

noncomputable section

namespace DeRhamLocal

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

namespace InvariantsAux

open WittVector

theorem one_lt_p : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
theorem q_pos : 0 < 𝐪 := inv_pos.2 (one_pos.trans one_lt_p)
theorem q_lt_one : 𝐪 < 1 := inv_lt_one_of_one_lt₀ one_lt_p

theorem norm_res_le (b : ExtendedRobbaInterval p) : ‖res p b‖ ≤ ‖b‖ := by rw [norm_robbaInterval_eq_max]; exact le_max_left _ _
theorem norm_frob_le (b : ExtendedRobbaInterval p) : ‖frob p b‖ ≤ ‖b‖ := by rw [norm_robbaInterval_eq_max]; exact le_max_right _ _

theorem norm_p_mul_le (b : ExtendedRobbaInterval p) : ‖(p : ExtendedRobbaInterval p) * b‖ ≤ 𝐪 * ‖b‖ := by
  refine (norm_mul_le _ _).trans (le_of_eq ?_)
  rw [norm_robbaInterval_eq_max (p : ExtendedRobbaInterval p), map_natCast, map_natCast, norm_p_B, max_self]

theorem frobenius_teich (x : Flat p) : frobenius (teichmuller p x) = teichmuller p (x ^ p) := by
  rw [frobenius_eq_map_frobenius, map_teichmuller, frobenius_def]

theorem teich_near {η : ℝ} (pos : 0 < η) : ∃ δ > 0, ∀ x y : Flat p, nrm (x - y) ≤ δ →
    ‖ainfToRobbaInterval p (teichmuller p x) - ainfToRobbaInterval p (teichmuller p y)‖ ≤ η := by
  obtain ⟨δ, hδ, h⟩ := exists_teichmuller_near (p := p) pos
  refine ⟨δ, hδ, fun x y hxy => ?_⟩
  rw [norm_robbaInterval_eq_max, map_sub, map_sub, res_toInterval, res_toInterval, frob_toInterval, frob_toInterval, frobenius_teich, frobenius_teich]
  refine max_le (h x y hxy) (h _ _ ?_)
  rw [← sub_pow_char, nrm_pow]
  exact (pow_le_of_le_one (nrm_nonneg _) (nrm_le_one _) (Fact.out : p.Prime).ne_zero).trans hxy

theorem norm_sub_le_of_coeff {a a' : Ainf p} (h : a.coeff 0 = a'.coeff 0) : ‖ainfToRobbaInterval p a - ainfToRobbaInterval p a'‖ ≤ 𝐪 := by
  obtain ⟨b, hb, -⟩ := exists_eq_teichmuller_add (a - a')
  have : (a - a').coeff 0 = 0 := by
    change constantCoeff (a - a') = 0
    rw [map_sub, sub_eq_zero]; exact h
  rw [this, teichmuller_zero, zero_add] at hb
  rw [← map_sub, hb, map_mul, map_natCast]
  exact (norm_p_mul_le _).trans (mul_le_of_le_one_right q_pos.le (norm_toInterval_le_one _))

variable (p) in
def ainfInvariants₂ : Subring (Ainf p) where
  carrier := {a | ∀ g ∈ (chi p).ker, WittVector.map (flatMap g) a = a}
  zero_mem' g _ := map_zero _
  one_mem' g _ := map_one _
  add_mem' ha hb g hg := by rw [map_add, ha g hg, hb g hg]
  neg_mem' ha g hg := by rw [map_neg, ha g hg]
  mul_mem' ha hb g hg := by rw [map_mul, ha g hg, hb g hg]

theorem mem_ainfInvariants_iff₂ {a : Ainf p} : a ∈ ainfInvariants₂ p ↔ ∀ n, a.coeff n ∈ cycTilt p := by
  constructor
  · intro h n
    refine mem_cycTilt_of_fixed fun g hg => ?_
    have := congrArg (fun w : Ainf p => w.coeff n) (h g hg)
    simpa only [map_coeff, smul_flat_def] using this
  · intro h g hg
    ext1 n
    rw [map_coeff]
    exact smul_eq_of_mem_cycTilt hg (h n)

theorem teichmuller_mem_ainfInvariants₂ {x : Flat p} (h : x ∈ cycTilt p) : teichmuller p x ∈ ainfInvariants₂ p := fun g hg => by
  rw [map_teichmuller]
  exact congrArg _ (smul_eq_of_mem_cycTilt hg h)

theorem root_eps_mem_cycTilt₂ (n : ℕ) : rt n (epsF p) ∈ cycTilt p := fun η pos =>
  ⟨_, Subring.subset_closure ⟨n, rfl⟩, by rw [sub_self, nrm_eq_zero.2 rfl]; exact pos.le⟩

theorem cyclotomicTeichmullerInterval_mem_limit (n : ℕ) : CyclotomicTeichmullerInterval p n ∈ LamInf p :=
  Subalgebra.le_topologicalClosure _ (Algebra.subset_adjoin (.inr ⟨n, rfl⟩))

theorem inverse_mem : Ring.inverse (CyclotomicTeichmullerInterval p 2 - 1) ∈ LamInf p :=
  Subalgebra.le_topologicalClosure _ (Algebra.subset_adjoin (.inl rfl))

theorem cyclotomicTeichmullerRobba_mem_limitField (n : ℕ) : CyclotomicTeichmullerRobba p n ∈ CyclotomicLimitField p :=
  Subalgebra.le_topologicalClosure _ (Algebra.subset_adjoin (.inr ⟨n, rfl⟩))

theorem isClosed_LamInf : IsClosed (LamInf p : Set (ExtendedRobbaInterval p)) := Subalgebra.isClosed_topologicalClosure _
theorem isClosed_cyclotomicLimit : IsClosed (CyclotomicLimitField p : Set (ExtendedRobbaField p)) := Subalgebra.isClosed_topologicalClosure _

theorem mem_of_near {E : Type*} [SeminormedAddCommGroup E] {S : Set E} (closed : IsClosed S) {b : E}
    (h : ∀ η > 0, ∃ s ∈ S, ‖b - s‖ ≤ η) : b ∈ S := by
  rw [← closed.closure_eq, Metric.mem_closure_iff]
  intro η pos
  obtain ⟨s, hs, le⟩ := h (η / 2) (half_pos pos)
  exact ⟨s, hs, by rw [dist_eq_norm]; linarith⟩

theorem exists_lift {y : Flat p} (h : y ∈ Subring.closure (Set.range fun n => rt n (epsF p))) :
    ∃ w ∈ ainfInvariants₂ p, ainfToRobbaInterval p w ∈ LamInf p ∧ constantCoeff w = y := by
  induction h using Subring.closure_induction with
  | mem x hx =>
    obtain ⟨n, rfl⟩ := hx
    exact ⟨_, teichmuller_mem_ainfInvariants₂ (root_eps_mem_cycTilt₂ n), cyclotomicTeichmullerInterval_mem_limit n, teichmuller_coeff_zero p _⟩
  | zero => exact ⟨0, zero_mem _, by rw [map_zero]; exact zero_mem _, map_zero _⟩
  | one => exact ⟨1, one_mem _, by rw [map_one]; exact one_mem _, map_one _⟩
  | add x y _ _ hx hy =>
    obtain ⟨v, a, b, rfl⟩ := hx
    obtain ⟨w, a', b', rfl⟩ := hy
    exact ⟨v + w, add_mem a a', by rw [map_add]; exact add_mem b b', map_add _ _ _⟩
  | neg x _ hx =>
    obtain ⟨v, a, b, rfl⟩ := hx
    exact ⟨-v, neg_mem a, by rw [map_neg]; exact neg_mem b, map_neg _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨v, a, b, rfl⟩ := hx
    obtain ⟨w, a', b', rfl⟩ := hy
    exact ⟨v * w, mul_mem a a', by rw [map_mul]; exact mul_mem b b', map_mul _ _ _⟩

theorem step_le {η : ℝ} (pos : 0 < η) (n : ℕ) {x y : ExtendedRobbaInterval p} (hx : ‖x‖ ≤ η) (hy : ‖y‖ ≤ max η (𝐪 ^ n)) :
    ‖x + p * y‖ ≤ max η (𝐪 ^ (n + 1)) := by
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hx.trans (le_max_left _ _)) ?_)
  refine (norm_p_mul_le y).trans ((mul_le_mul_of_nonneg_left hy q_pos.le).trans ?_)
  rw [mul_max_of_nonneg _ _ q_pos.le, ← pow_succ']
  exact max_le_max (mul_le_of_le_one_left pos.le q_lt_one.le) le_rfl

theorem near_LamInf {η : ℝ} (pos : 0 < η) (n : ℕ) :
    ∀ a ∈ ainfInvariants₂ p, ∃ s ∈ LamInf p, ‖ainfToRobbaInterval p a - s‖ ≤ max η (𝐪 ^ n) := by
  induction n with
  | zero =>
    intro a _
    exact ⟨0, zero_mem _, by rw [sub_zero, pow_zero]; exact (norm_toInterval_le_one a).trans (le_max_right _ _)⟩
  | succ n ih =>
    intro a ha
    obtain ⟨δ, hδ, near⟩ := teich_near (p := p) pos
    obtain ⟨y, hy, hay⟩ := mem_ainfInvariants_iff₂.1 ha 0 δ hδ
    obtain ⟨w, hw, hwL, rfl⟩ := exists_lift hy
    obtain ⟨b, hb, hbc⟩ := exists_eq_teichmuller_add (a - w)
    have hbf : b ∈ ainfInvariants₂ p := mem_ainfInvariants_iff₂.2 fun m => by
      rw [hbc]; exact root_mem_cycTilt (mem_ainfInvariants_iff₂.1 (sub_mem ha hw) _) 1
    obtain ⟨s, hs, le⟩ := ih b hbf
    refine ⟨ainfToRobbaInterval p w + p * s, add_mem hwL (mul_mem (natCast_mem _ _) hs), ?_⟩
    have e : ainfToRobbaInterval p a - (ainfToRobbaInterval p w + p * s) = ainfToRobbaInterval p (teichmuller p ((a - w).coeff 0)) + p * (ainfToRobbaInterval p b - s) := by
      have := congrArg (ainfToRobbaInterval p) hb
      rw [map_sub, map_add, map_mul, map_natCast] at this
      linear_combination this
    rw [e]
    refine step_le pos n ?_ le
    have h0 : (a - w).coeff 0 = a.coeff 0 - constantCoeff w := map_sub constantCoeff a w
    have := near ((a - w).coeff 0) 0 (by rw [sub_zero, h0]; exact hay)
    rwa [teichmuller_zero, map_zero, sub_zero] at this

theorem ainfToInterval_mem_of_invariant {a : Ainf p} (h : a ∈ ainfInvariants₂ p) : ainfToRobbaInterval p a ∈ LamInf p := by
  refine mem_of_near isClosed_LamInf fun η pos => ?_
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one pos (q_lt_one (p := p))
  obtain ⟨s, hs, le⟩ := near_LamInf pos n a h
  exact ⟨s, hs, le.trans (max_le le_rfl hn.le)⟩

theorem map_inverse (f : ExtendedRobbaInterval p →ₐ[ℚ_[p]] ExtendedRobbaField p) : f (Ring.inverse (CyclotomicTeichmullerInterval p 2 - 1)) = (f (CyclotomicTeichmullerInterval p 2) - 1)⁻¹ := by
  have := congrArg f (Ring.mul_inverse_cancel _ (isUnit_cyclotomicTeichmullerInterval_sub_one (p := p) 0))
  rw [map_mul, map_sub, map_one] at this
  exact eq_inv_of_mul_eq_one_right this

theorem algHom_map_mem_cyclotomicLimit (f : ExtendedRobbaInterval p →ₐ[ℚ_[p]] ExtendedRobbaField p) (cont : Continuous f) (h₁ : ∀ n, f (CyclotomicTeichmullerInterval p n) ∈ CyclotomicLimitField p)
    (h₂ : (f (CyclotomicTeichmullerInterval p 2) - 1)⁻¹ ∈ CyclotomicLimitField p) {b : ExtendedRobbaInterval p} (h : b ∈ LamInf p) : f b ∈ CyclotomicLimitField p := by
  have : LamInf p ≤ (CyclotomicLimitField p).comap f := by
    refine Subalgebra.topologicalClosure_minimal (Algebra.adjoin_le ?_) (isClosed_cyclotomicLimit.preimage cont)
    rintro _ (rfl | ⟨n, rfl⟩)
    · change f _ ∈ CyclotomicLimitField p
      rw [map_inverse]; exact h₂
    · exact h₁ n
  exact this h

end InvariantsAux

open InvariantsAux

theorem jI_mem_LamInf_of_coeff_mem_cycTilt {a : Ainf p} (h : ∀ n, a.coeff n ∈ cycTilt p) : ainfToRobbaInterval p a ∈ LamInf p :=
  ainfToInterval_mem_of_invariant (mem_ainfInvariants_iff₂.2 h)
theorem res_and_frob_mem_cyclotomicLimit {b : ExtendedRobbaInterval p} (h : b ∈ LamInf p) : res p b ∈ CyclotomicLimitField p ∧ frob p b ∈ CyclotomicLimitField p := by
  refine ⟨algHom_map_mem_cyclotomicLimit _ continuous_res cyclotomicTeichmullerRobba_mem_limitField ?_ h, algHom_map_mem_cyclotomicLimit _ continuous_frob (fun n => ?_) ?_ h⟩
  · exact cyclotomicLevel_le_cyclotomicLimit 1 (Subalgebra.le_topologicalClosure _ (Algebra.subset_adjoin (.inr rfl)))
  · rw [← EI_succ_pow_p_eq n, map_pow, frob_cyclotomicTeichmullerInterval]
    exact pow_mem (cyclotomicTeichmullerRobba_mem_limitField n) _
  · rw [frob_cyclotomicTeichmullerInterval 1]
    exact Subalgebra.le_topologicalClosure _ (Algebra.subset_adjoin (.inl rfl))

namespace InvariantsAux

open WittVector

theorem smul_eq_of_mem {b : ExtendedRobbaInterval p} (h : b ∈ LamInf p) {g : PadicAbsoluteGaloisGroup₃ p} (hg : g ∈ (chi p).ker) : g • b = b := by
  have h₁ := smul_eq_of_mem_cyclotomicLimit hg (res_and_frob_mem_cyclotomicLimit h).1
  have h₂ := smul_eq_of_mem_cyclotomicLimit hg (res_and_frob_mem_cyclotomicLimit h).2
  rw [smul_eq_robbaMap] at h₁ h₂
  rw [← sub_eq_zero, ← norm_eq_zero, norm_robbaInterval_eq_max, map_sub, map_sub, smul_eq_robbaIntervalMap, res_robbaIntervalMap, frob_robbaIntervalMap, h₁, h₂,
    sub_self, sub_self, norm_zero, max_self]

theorem inv_p_lt_norm_cyclotomicTeichmullerRobba_sub_one₂ (n : ℕ) : 𝐪 < ‖CyclotomicTeichmullerRobba p (n + 1) - 1‖ := by
  rw [norm_cyclotomicTeichmullerRobba_sub_one]
  have two : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have h : (1 : ℝ) ≤ ((p : ℝ) - 1) * (p : ℝ) ^ n :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith))
  have : rad p / (((p : ℝ) - 1) * (p : ℝ) ^ n) < 1 :=
    (div_lt_one (by linarith)).2 (rad_lt_one.trans_le h)
  simpa using Real.rpow_lt_rpow_of_exponent_gt (q_pos (p := p)) q_lt_one this

theorem exists_inv_pi : ∃ c ∈ LamInf p, ainfToRobbaInterval p (teichmuller p (rt 2 (epsF p) - 1)) * c = 1 := by
  have le : ‖ainfToRobbaInterval p (teichmuller p (rt 2 (epsF p) - 1)) - (CyclotomicTeichmullerInterval p 2 - 1)‖ ≤ 𝐪 := by
    have := norm_sub_le_of_coeff (a := teichmuller p (rt 2 (epsF p) - 1))
      (a' := teichmuller p (rt 2 (epsF p)) - 1) (by
        change _ = constantCoeff (teichmuller p (rt 2 (epsF p)) - 1)
        rw [map_sub constantCoeff, map_one constantCoeff, constantCoeff_apply,
          teichmuller_coeff_zero, teichmuller_coeff_zero])
    rwa [map_sub (ainfToRobbaInterval p), map_one (ainfToRobbaInterval p)] at this
  refine exists_inv_mem (S := (LamInf p).toSubring) isClosed_LamInf
    (Ring.mul_inverse_cancel _ (isUnit_cyclotomicTeichmullerInterval_sub_one (p := p) 0)) inverse_mem
    (ainfToInterval_mem_of_invariant (teichmuller_mem_ainfInvariants₂ (sub_mem (root_eps_mem_cycTilt₂ 2) (one_mem _)))) ?_ ?_
  · refine ((norm_res_le _).trans le).trans_lt ?_
    rw [map_sub, map_one]; exact inv_p_lt_norm_cyclotomicTeichmullerRobba_sub_one₂ 1
  · refine ((norm_frob_le _).trans le).trans_lt ?_
    rw [map_sub, map_one, frob_cyclotomicTeichmullerInterval 1]; exact inv_p_lt_norm_cyclotomicTeichmullerRobba_sub_one₂ 0

theorem nrm_pi_lt (n : ℕ) : nrm (rt n (epsF p) - 1) < 1 := by
  rw [tiltNorm_root_eps_sub_one]
  have := one_lt_p (p := p)
  refine Real.rpow_lt_one q_pos.le q_lt_one ?_
  have : (0 : ℝ) < p - 1 := by linarith
  positivity

theorem pi_ne (n : ℕ) : rt n (epsF p) - 1 ≠ 0 := by
  rw [Ne, ← nrm_eq_zero, tiltNorm_root_eps_sub_one]
  exact (Real.rpow_pos_of_pos q_pos _).ne'

theorem exists_dvd_pow {u : Flat p} (ne : u ≠ 0) : ∃ m, u ∣ (rt 2 (epsF p) - 1) ^ m := by
  have pos : 0 < nrm u := (nrm_nonneg u).lt_of_ne' (mt nrm_eq_zero.1 ne)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one pos (nrm_pi_lt (p := p) 2)
  exact ⟨m, flat_dvd_iff.2 (by rw [nrm_pow]; exact hm.le)⟩

theorem exists_inv_teich {u : Flat p} (h : u ∈ cycTilt p) (ne : u ≠ 0) :
    ∃ c ∈ LamInf p, ainfToRobbaInterval p (teichmuller p u) * c = 1 := by
  obtain ⟨m, w, hw⟩ := exists_dvd_pow ne
  obtain ⟨c, hc, inv⟩ := exists_inv_pi (p := p)
  have hwc : w ∈ cycTilt p := mem_cycTilt_of_mul h ne (hw ▸ pow_mem (sub_mem (root_eps_mem_cycTilt₂ 2) (one_mem _)) m)
  refine ⟨ainfToRobbaInterval p (teichmuller p w) * c ^ m, mul_mem (ainfToInterval_mem_of_invariant (teichmuller_mem_ainfInvariants₂ hwc)) (pow_mem hc m), ?_⟩
  rw [← mul_assoc, ← map_mul, ← map_mul, ← hw, map_pow, map_pow, ← mul_pow, inv, one_pow]

theorem q_lt_norm (f : ExtendedRobbaInterval p →ₐ[ℚ_[p]] ExtendedRobbaField p) (hf : ∀ b, ‖f b‖ ≤ ‖b‖) {b u v : ExtendedRobbaInterval p} (inv : b * v = 1)
    (lt : ‖v‖ < p) (le : ‖b - u‖ ≤ 𝐪) : 𝐪 < ‖f u‖ := by
  by_contra! h
  have hb : ‖f b‖ ≤ 𝐪 := by
    have : f b = f (b - u) + f u := by rw [map_sub, sub_add_cancel]
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hf _).trans le) h)
  have one : ‖f b‖ * ‖f v‖ = 1 := by rw [← norm_mul, ← map_mul, inv, map_one, norm_one]
  have h₁ : ‖f b‖ * ‖f v‖ ≤ 𝐪 * ‖v‖ := mul_le_mul hb (hf v) (norm_nonneg _) q_pos.le
  have h₂ : 𝐪 * ‖v‖ < 𝐪 * p := mul_lt_mul_of_pos_left lt q_pos
  rw [inv_mul_cancel₀ (one_pos.trans (one_lt_p (p := p))).ne'] at h₂
  linarith

theorem inv_mem {w : Ainf p} (h : w ∈ ainfInvariants₂ p) {v : ExtendedRobbaInterval p} (inv : ainfToRobbaInterval p w * v = 1) (lt : ‖v‖ < p) :
    v ∈ LamInf p := by
  have le : ‖ainfToRobbaInterval p w - ainfToRobbaInterval p (teichmuller p (w.coeff 0))‖ ≤ 𝐪 :=
    norm_sub_le_of_coeff (teichmuller_coeff_zero _ _).symm
  have h₁ := q_lt_norm (res p) norm_res_le inv lt le
  have h₂ := q_lt_norm (frob p) norm_frob_le inv lt le
  have ne : w.coeff 0 ≠ 0 := fun e => by
    rw [e, teichmuller_zero, map_zero, map_zero, norm_zero] at h₁
    exact absurd h₁ q_pos.not_gt
  obtain ⟨c, hc, e⟩ := exists_inv_teich (mem_ainfInvariants_iff₂.1 h 0) ne
  obtain ⟨c', hc', e'⟩ := exists_inv_mem (S := (LamInf p).toSubring) isClosed_LamInf e hc (ainfToInterval_mem_of_invariant h)
    (((norm_res_le _).trans le).trans_lt h₁) (((norm_frob_le _).trans le).trans_lt h₂)
  have : v = c' := by linear_combination c' * inv - v * e'
  exact this ▸ hc'

def FinLevel (a : Ainf p) : Prop := ∃ T : Finset (Flat p), (∀ x ∈ T, IsIntegral (cycTilt p) x) ∧
  ∀ g : PadicAbsoluteGaloisGroup₃ p, (∀ x ∈ T, g • x = x) → WittVector.map (flatMap g) a = a

theorem near_finLevel {η : ℝ} (pos : 0 < η) (n : ℕ) :
    ∀ a : Ainf p, ∃ a', FinLevel a' ∧ ‖ainfToRobbaInterval p a - ainfToRobbaInterval p a'‖ ≤ max η (𝐪 ^ n) := by
  classical
  induction n with
  | zero =>
    intro a
    exact ⟨0, ⟨∅, by simp, fun g _ => map_zero _⟩, by
      rw [map_zero, sub_zero, pow_zero]; exact (norm_toInterval_le_one a).trans (le_max_right _ _)⟩
  | succ n ih =>
    intro a
    obtain ⟨δ, hδ, near⟩ := teich_near (p := p) pos
    obtain ⟨y, hy, hay⟩ := exists_isIntegral_near (a.coeff 0) hδ
    obtain ⟨b, hb, -⟩ := exists_eq_teichmuller_add a
    obtain ⟨s, ⟨T, hT, fix⟩, le⟩ := ih b
    refine ⟨teichmuller p y + p * s, ⟨insert y T, ?_, fun g hg => ?_⟩, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      exacts [hy, hT x hx]
    · rw [map_add, map_mul, map_natCast, fix g fun x hx => hg x (Finset.mem_insert_of_mem hx), map_teichmuller,
        ← smul_flat_def, hg y (Finset.mem_insert_self _ _)]
    · have e : ainfToRobbaInterval p a - ainfToRobbaInterval p (teichmuller p y + p * s) =
          (ainfToRobbaInterval p (teichmuller p (a.coeff 0)) - ainfToRobbaInterval p (teichmuller p y)) + p * (ainfToRobbaInterval p b - ainfToRobbaInterval p s) := by
        have := congrArg (ainfToRobbaInterval p) hb
        rw [map_add, map_mul, map_natCast] at this
        rw [map_add, map_mul, map_natCast]
        linear_combination this
      rw [e]
      exact step_le pos n (near _ _ hay) le

theorem exists_near (b : ExtendedRobbaInterval p) {η : ℝ} (pos : 0 < η) :
    ∃ V ∈ LamInf p, ∃ a, FinLevel a ∧ ‖b - V * ainfToRobbaInterval p a‖ ≤ η := by
  obtain ⟨a, k, b', e, le⟩ := exists_fraction_norm_sub_le_robbaInterval b pos
  have ne : pF p ≠ 0 := by rw [Ne, ← nrm_eq_zero, tiltNorm_pFlat]; exact q_pos.ne'
  obtain ⟨m, z, hz⟩ := exists_dvd_pow ne
  obtain ⟨c, hc, inv⟩ := exists_inv_pi (p := p)
  set d : ExtendedRobbaInterval p := algebraMap ℚ_[p] (ExtendedRobbaInterval p) (p : ℚ_[p])⁻¹ with hd
  have hpd : (p : ExtendedRobbaInterval p) * d = 1 := by
    rw [hd, ← map_natCast (algebraMap ℚ_[p] (ExtendedRobbaInterval p)), ← map_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero), map_one]
  have one : d * c ^ m * (ainfToRobbaInterval p (teichmuller p z) * ainfToRobbaInterval p (p * teichmuller p (pF p))) = 1 := by
    have h : ainfToRobbaInterval p (teichmuller p (pF p)) * ainfToRobbaInterval p (teichmuller p z) * c ^ m = 1 := by
      rw [← map_mul, ← map_mul, ← hz, map_pow, map_pow, ← mul_pow, inv, one_pow]
    rw [map_mul, map_natCast]
    linear_combination ((p : ExtendedRobbaInterval p) * d) * h + hpd
  set V := (d * c ^ m) ^ k with hV
  have hb' : b' = V * ainfToRobbaInterval p (teichmuller p z ^ k * a) := by
    rw [map_mul, map_pow, ← e, hV, ← mul_assoc (_ ^ k) (_ ^ k) b', ← mul_pow, ← mul_assoc, ← mul_pow, one,
      one_pow, one_mul]
  have pos' : 0 < η / (‖V‖ + 1) := by positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one pos' (q_lt_one (p := p))
  obtain ⟨a', fin, le'⟩ := near_finLevel pos' n (teichmuller p z ^ k * a)
  replace le' := le'.trans (max_le le_rfl hn.le)
  refine ⟨V, pow_mem (mul_mem (Subalgebra.algebraMap_mem _ _) (pow_mem hc m)) k, a', fin, ?_⟩
  have : b - V * ainfToRobbaInterval p a' = (b - b') + V * (ainfToRobbaInterval p (teichmuller p z ^ k * a) - ainfToRobbaInterval p a') := by
    rw [mul_sub, ← hb']; ring
  rw [this]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le ((norm_mul_le _ _).trans ?_))
  rw [le_div_iff₀ (by positivity)] at le'
  nlinarith [norm_nonneg (ainfToRobbaInterval p (teichmuller p z ^ k * a) - ainfToRobbaInterval p a')]

theorem map_mul_gal (g g' : PadicAbsoluteGaloisGroup₃ p) (a : Ainf p) :
    WittVector.map (flatMap (g * g')) a = WittVector.map (flatMap g) (WittVector.map (flatMap g') a) := by
  ext1 n
  rw [map_coeff, map_coeff, map_coeff]
  exact mul_smul g g' (a.coeff n)

theorem trace_mem (J : Subgroup (chi p).ker) [Fintype ((chi p).ker ⧸ J)] {a : Ainf p}
    (h : ∀ u ∈ J, WittVector.map (flatMap (u : PadicAbsoluteGaloisGroup₃ p)) a = a) :
    ∑ x : (chi p).ker ⧸ J, WittVector.map (flatMap (x.out : PadicAbsoluteGaloisGroup₃ p)) a ∈ ainfInvariants₂ p := by
  intro g hg
  rw [map_sum]
  refine Fintype.sum_equiv (MulAction.toPerm (⟨g, hg⟩ : (chi p).ker)) _ _ fun x => ?_
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul J ((⟨g, hg⟩ : (chi p).ker) * x.out)
  have e : MulAction.toPerm (⟨g, hg⟩ : (chi p).ker) x =
      (QuotientGroup.mk ((⟨g, hg⟩ : (chi p).ker) * x.out) : (chi p).ker ⧸ J) :=
    (MulAction.Quotient.mk_smul_out J (⟨g, hg⟩ : (chi p).ker) x).symm
  rw [e, hu, Subgroup.coe_mul, Subgroup.coe_mul, map_mul_gal, h u u.2, map_mul_gal]

theorem exists_average {V : ExtendedRobbaInterval p} (hV : V ∈ LamInf p) {a : Ainf p} (fin : FinLevel a) :
    ∃ (ι : Type) (s : Finset ι) (g : ι → PadicAbsoluteGaloisGroup₃ p) (c : ι → ExtendedRobbaInterval p), (∀ i, g i ∈ (chi p).ker) ∧ (∀ i, ‖c i‖ ≤ 2) ∧
      ∑ i ∈ s, c i = 1 ∧ ∑ i ∈ s, c i * g i • (V * ainfToRobbaInterval p a) ∈ LamInf p := by
  obtain ⟨T, hT, fix⟩ := fin
  obtain ⟨l, -, hl⟩ := exists_level Filter.univ_mem T hT
  obtain ⟨t, v, ht, hv, tr⟩ := l.exists_trace_one (c := 3 / 2) (by norm_num)
  have := l.finiteIndex
  have : Fintype ((chi p).ker ⧸ l.J) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype] at tr
  have two : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have ft : ∀ u ∈ l.J, WittVector.map (flatMap (u : PadicAbsoluteGaloisGroup₃ p)) (teichmuller p t) = teichmuller p t := fun u hu => by
    rw [map_teichmuller]; exact congrArg _ (ht u hu)
  have e : ∀ x : (chi p).ker ⧸ l.J,
      teichmuller p (x.out • t) = WittVector.map (flatMap (x.out : PadicAbsoluteGaloisGroup₃ p)) (teichmuller p t) := fun x => by
    rw [map_teichmuller]; rfl
  simp only [e] at tr
  have hvL : v ∈ LamInf p := inv_mem (trace_mem l.J ft) (by rw [map_sum]; exact tr) (by linarith)
  refine ⟨(chi p).ker ⧸ l.J, Finset.univ, fun x => (x.out : PadicAbsoluteGaloisGroup₃ p),
    fun x => ainfToRobbaInterval p (WittVector.map (flatMap (x.out : PadicAbsoluteGaloisGroup₃ p)) (teichmuller p t)) * v, fun x => x.out.2,
    fun x => ?_, by rw [← Finset.sum_mul]; exact tr, ?_⟩
  · refine (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (norm_toInterval_le_one _)).trans ?_)
    linarith
  · have hm := ainfToInterval_mem_of_invariant (trace_mem l.J (a := teichmuller p t * a) fun u hu => by
      rw [map_mul, ft u hu, fix u (hl u hu)])
    have := mul_mem (mul_mem hvL hV) hm
    rw [map_sum, Finset.mul_sum] at this
    convert this using 2 with x
    rw [smul_mul', smul_eq_of_mem hV x.out.2, smul_eq_robbaIntervalMap, robbaIntervalMap_toInterval, map_mul, map_mul]
    change _ * (V * ainfToRobbaInterval p (WittVector.map (flatMap _) a)) = _
    ring

theorem norm_sub_average {E : Type} [NormedCommRing E] [IsUltrametricDist E] [MulSemiringAction (PadicAbsoluteGaloisGroup₃ p) E]
    (iso : ∀ (g : PadicAbsoluteGaloisGroup₃ p) (x : E), ‖g • x‖ = ‖x‖) {ι : Type} {s : Finset ι} {g : ι → PadicAbsoluteGaloisGroup₃ p} {c : ι → E}
    (hc : ∀ i, ‖c i‖ ≤ 2) (one : ∑ i ∈ s, c i = 1) {b : E} (fix : ∀ i, g i • b = b) (b' : E) :
    ‖b - ∑ i ∈ s, c i * g i • b'‖ ≤ 2 * ‖b - b'‖ := by
  have : b - ∑ i ∈ s, c i * g i • b' = ∑ i ∈ s, c i * g i • (b - b') := by
    simp only [smul_sub, fix, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, one, one_mul]
  rw [this]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
  refine (norm_mul_le _ _).trans ?_
  rw [iso]
  exact mul_le_mul_of_nonneg_right (hc i) (norm_nonneg _)

end InvariantsAux

theorem mem_LamInf_iff {b : ExtendedRobbaInterval p} : b ∈ LamInf p ↔ ∀ g ∈ (chi p).ker, g • b = b := by
  refine ⟨fun h g hg => smul_eq_of_mem h hg, fun h => mem_of_near isClosed_LamInf fun η pos => ?_⟩
  obtain ⟨V, hV, a, fin, le⟩ := exists_near b (half_pos pos)
  obtain ⟨ι, s, g, c, hg, hc, one, mem⟩ := exists_average hV fin
  refine ⟨_, mem, (norm_sub_average (fun g x => norm_robbaIntervalMap _ x) hc one (fun i => h _ (hg i)) _).trans ?_⟩
  linarith
theorem mem_cyclotomicLimit_iff_fixed {b : ExtendedRobbaField p} : b ∈ CyclotomicLimitField p ↔ ∀ g ∈ (chi p).ker, g • b = b := by
  refine ⟨fun h g hg => smul_eq_of_mem_cyclotomicLimit hg h, fun h => mem_of_near isClosed_cyclotomicLimit fun η pos => ?_⟩
  obtain ⟨b', hb'⟩ := denseRange_res.exists_dist_lt b (half_pos pos)
  obtain ⟨V, hV, a, fin, le⟩ := exists_near b' (half_pos pos)
  obtain ⟨ι, s, g, c, hg, hc, one, mem⟩ := exists_average hV fin
  refine ⟨_, (res_and_frob_mem_cyclotomicLimit mem).1, ?_⟩
  have e : res p (∑ i ∈ s, c i * g i • (V * ainfToRobbaInterval p a)) = ∑ i ∈ s, res p (c i) * g i • res p (V * ainfToRobbaInterval p a) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, smul_eq_robbaIntervalMap, res_robbaIntervalMap, smul_eq_robbaMap]
  rw [e]
  refine (norm_sub_average (fun g x => norm_robbaMap _ x) (fun i => (norm_res_le _).trans (hc i))
    (by rw [← map_sum, one, map_one]) (fun i => h _ (hg i)) _).trans ?_
  have : ‖b - res p (V * ainfToRobbaInterval p a)‖ ≤ η / 2 := by
    have e' : b - res p (V * ainfToRobbaInterval p a) = (b - res p b') + res p (b' - V * ainfToRobbaInterval p a) := by rw [map_sub]; ring
    rw [e']
    rw [dist_eq_norm] at hb'
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hb'.le ((norm_res_le _).trans le))
  linarith

end DeRhamLocal
