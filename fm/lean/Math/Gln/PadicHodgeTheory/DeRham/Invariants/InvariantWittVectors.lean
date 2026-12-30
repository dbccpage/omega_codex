import Gln.PadicHodgeTheory.DeRham.Invariants.IntegralFractions

noncomputable section

namespace DeRhamLocal.IntegralAux

open WittVector HilbertAux

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

variable (p) in
def Lam₀ : Subring (ExtendedRobbaInterval p) :=
  (Subring.closure (insert (Ring.inverse (CyclotomicTeichmullerInterval p 2 - 1)) (Set.range (CyclotomicTeichmullerInterval p)))).topologicalClosure

theorem cyclotomicTeichmullerInterval_mem_closure (n : ℕ) : CyclotomicTeichmullerInterval p n ∈ Lam₀ p :=
  Subring.le_topologicalClosure _ (Subring.subset_closure (.inr ⟨n, rfl⟩))

theorem inverse_mem : Ring.inverse (CyclotomicTeichmullerInterval p 2 - 1) ∈ Lam₀ p :=
  Subring.le_topologicalClosure _ (Subring.subset_closure (.inl rfl))

theorem isClosed_Lam : IsClosed (Lam₀ p : Set (ExtendedRobbaInterval p)) := Subring.isClosed_topologicalClosure _

theorem smul_eq_of_mem {b : ExtendedRobbaInterval p} (h : b ∈ Lam₀ p) {g : PadicAbsoluteGaloisGroup₃ p} (hg : g ∈ (chi p).ker) : g • b = b := by
  have le : Lam₀ p ≤ (LamInf p).toSubring :=
    Subring.topologicalClosure_minimal _
      (Subring.closure_le.2 fun x hx => Subalgebra.le_topologicalClosure _ (Algebra.subset_adjoin hx))
      (Subalgebra.isClosed_topologicalClosure _)
  exact mem_LamInf_iff.1 (le h) g hg

theorem norm_p_mul_le (b : ExtendedRobbaInterval p) : ‖(p : ExtendedRobbaInterval p) * b‖ ≤ 𝐪 * ‖b‖ := by
  refine (norm_mul_le _ _).trans (le_of_eq ?_)
  rw [norm_robbaInterval_eq_max (p : ExtendedRobbaInterval p), map_natCast, map_natCast, norm_p_B, max_self]

theorem teich_near {η : ℝ} (pos : 0 < η) : ∃ δ > 0, ∀ x y : Flat p, nrm (x - y) ≤ δ →
    ‖ainfToRobbaInterval p (teichmuller p x) - ainfToRobbaInterval p (teichmuller p y)‖ ≤ η := by
  obtain ⟨δ, hδ, h⟩ := exists_teichmuller_near (p := p) pos
  refine ⟨δ, hδ, fun x y hxy => ?_⟩
  rw [norm_robbaInterval_eq_max, map_sub, map_sub, res_toInterval, res_toInterval, frob_toInterval, frob_toInterval, frobenius_teichmuller, frobenius_teichmuller]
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
def ainfInvariants : Subring (Ainf p) where
  carrier := {a | ∀ g ∈ (chi p).ker, WittVector.map (flatMap g) a = a}
  zero_mem' g _ := map_zero _
  one_mem' g _ := map_one _
  add_mem' ha hb g hg := by rw [map_add, ha g hg, hb g hg]
  neg_mem' ha g hg := by rw [map_neg, ha g hg]
  mul_mem' ha hb g hg := by rw [map_mul, ha g hg, hb g hg]

theorem mem_ainfInvariants_iff {a : Ainf p} : a ∈ ainfInvariants p ↔ ∀ n, a.coeff n ∈ cycTilt p := by
  constructor
  · intro h n
    refine mem_cycTilt_of_fixed fun g hg => ?_
    have := congrArg (fun w : Ainf p => w.coeff n) (h g hg)
    simpa only [map_coeff, smul_flat_def] using this
  · intro h g hg
    ext1 n
    rw [map_coeff]
    exact smul_eq_of_mem_cycTilt hg (h n)

theorem teichmuller_mem_ainfInvariants {x : Flat p} (h : x ∈ cycTilt p) : teichmuller p x ∈ ainfInvariants p := fun g hg => by
  rw [map_teichmuller]
  exact congrArg _ (smul_eq_of_mem_cycTilt hg h)

theorem root_eps_mem_cycTilt (n : ℕ) : rt n (epsF p) ∈ cycTilt p := fun η pos =>
  ⟨_, Subring.subset_closure ⟨n, rfl⟩, by rw [sub_self, nrm_eq_zero.2 rfl]; exact pos.le⟩

theorem mem_of_near {E : Type*} [SeminormedAddCommGroup E] {S : Set E} (closed : IsClosed S) {b : E}
    (h : ∀ η > 0, ∃ s ∈ S, ‖b - s‖ ≤ η) : b ∈ S := by
  rw [← closed.closure_eq, Metric.mem_closure_iff]
  intro η pos
  obtain ⟨s, hs, le⟩ := h (η / 2) (half_pos pos)
  exact ⟨s, hs, by rw [dist_eq_norm]; linarith⟩

theorem exists_lift {y : Flat p} (h : y ∈ Subring.closure (Set.range fun n => rt n (epsF p))) :
    ∃ w ∈ ainfInvariants p, ainfToRobbaInterval p w ∈ Lam₀ p ∧ constantCoeff w = y := by
  induction h using Subring.closure_induction with
  | mem x hx =>
    obtain ⟨n, rfl⟩ := hx
    exact ⟨_, teichmuller_mem_ainfInvariants (root_eps_mem_cycTilt n), cyclotomicTeichmullerInterval_mem_closure n, teichmuller_coeff_zero p _⟩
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

theorem near_Lam {η : ℝ} (pos : 0 < η) (n : ℕ) :
    ∀ a ∈ ainfInvariants p, ∃ s ∈ Lam₀ p, ‖ainfToRobbaInterval p a - s‖ ≤ max η (𝐪 ^ n) := by
  induction n with
  | zero =>
    intro a _
    exact ⟨0, zero_mem _, by rw [sub_zero, pow_zero]; exact (norm_toInterval_le_one a).trans (le_max_right _ _)⟩
  | succ n ih =>
    intro a ha
    obtain ⟨δ, hδ, near⟩ := teich_near (p := p) pos
    obtain ⟨y, hy, hay⟩ := mem_ainfInvariants_iff.1 ha 0 δ hδ
    obtain ⟨w, hw, hwL, rfl⟩ := exists_lift hy
    obtain ⟨b, hb, hbc⟩ := exists_eq_teichmuller_add (a - w)
    have hbf : b ∈ ainfInvariants p := mem_ainfInvariants_iff.2 fun m => by
      rw [hbc]; exact root_mem_cycTilt (mem_ainfInvariants_iff.1 (sub_mem ha hw) _) 1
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

theorem ainfToInterval_mem_closure {a : Ainf p} (h : a ∈ ainfInvariants p) : ainfToRobbaInterval p a ∈ Lam₀ p := by
  refine mem_of_near isClosed_Lam fun η pos => ?_
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one pos (q_lt_one (p := p))
  obtain ⟨s, hs, le⟩ := near_Lam pos n a h
  exact ⟨s, hs, le.trans (max_le le_rfl hn.le)⟩

theorem inv_p_lt_norm_cyclotomicTeichmullerRobba_sub_one (n : ℕ) : 𝐪 < ‖CyclotomicTeichmullerRobba p (n + 1) - 1‖ := by
  rw [norm_cyclotomicTeichmullerRobba_sub_one]
  have two : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have h : (1 : ℝ) ≤ ((p : ℝ) - 1) * (p : ℝ) ^ n :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith))
  have : rad p / (((p : ℝ) - 1) * (p : ℝ) ^ n) < 1 :=
    (div_lt_one (by linarith)).2 (rad_lt_one.trans_le h)
  simpa using Real.rpow_lt_rpow_of_exponent_gt (q_pos (p := p)) q_lt_one this

theorem exists_inv_pi : ∃ c ∈ Lam₀ p, ainfToRobbaInterval p (teichmuller p (rt 2 (epsF p) - 1)) * c = 1 := by
  have le : ‖ainfToRobbaInterval p (teichmuller p (rt 2 (epsF p) - 1)) - (CyclotomicTeichmullerInterval p 2 - 1)‖ ≤ 𝐪 := by
    have := norm_sub_le_of_coeff (a := teichmuller p (rt 2 (epsF p) - 1))
      (a' := teichmuller p (rt 2 (epsF p)) - 1) (by
        change _ = constantCoeff (teichmuller p (rt 2 (epsF p)) - 1)
        rw [map_sub constantCoeff, map_one constantCoeff, constantCoeff_apply,
          teichmuller_coeff_zero, teichmuller_coeff_zero])
    rwa [map_sub (ainfToRobbaInterval p), map_one (ainfToRobbaInterval p)] at this
  refine exists_inv_mem (S := Lam₀ p) isClosed_Lam
    (Ring.mul_inverse_cancel _ (isUnit_cyclotomicTeichmullerInterval_sub_one (p := p) 0)) inverse_mem
    (ainfToInterval_mem_closure (teichmuller_mem_ainfInvariants (sub_mem (root_eps_mem_cycTilt 2) (one_mem _)))) ?_ ?_
  · refine ((norm_res_le _).trans le).trans_lt ?_
    rw [map_sub, map_one]; exact inv_p_lt_norm_cyclotomicTeichmullerRobba_sub_one 1
  · refine ((norm_frob_le _).trans le).trans_lt ?_
    rw [map_sub, map_one, frob_cyclotomicTeichmullerInterval 1]; exact inv_p_lt_norm_cyclotomicTeichmullerRobba_sub_one 0

theorem nrm_pi_lt (n : ℕ) : nrm (rt n (epsF p) - 1) < 1 := by
  rw [tiltNorm_root_eps_sub_one]
  have := one_lt_p (p := p)
  refine Real.rpow_lt_one q_pos.le q_lt_one ?_
  have : (0 : ℝ) < p - 1 := by linarith
  positivity

theorem exists_dvd_pow {u : Flat p} (ne : u ≠ 0) : ∃ m, u ∣ (rt 2 (epsF p) - 1) ^ m := by
  have pos : 0 < nrm u := (nrm_nonneg u).lt_of_ne' (mt nrm_eq_zero.1 ne)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one pos (nrm_pi_lt (p := p) 2)
  exact ⟨m, flat_dvd_iff.2 (by rw [nrm_pow]; exact hm.le)⟩

theorem exists_inv_teich {u : Flat p} (h : u ∈ cycTilt p) (ne : u ≠ 0) :
    ∃ c ∈ Lam₀ p, ainfToRobbaInterval p (teichmuller p u) * c = 1 := by
  obtain ⟨m, w, hw⟩ := exists_dvd_pow ne
  obtain ⟨c, hc, inv⟩ := exists_inv_pi (p := p)
  have hwc : w ∈ cycTilt p := mem_cycTilt_of_mul h ne (hw ▸ pow_mem (sub_mem (root_eps_mem_cycTilt 2) (one_mem _)) m)
  refine ⟨ainfToRobbaInterval p (teichmuller p w) * c ^ m, mul_mem (ainfToInterval_mem_closure (teichmuller_mem_ainfInvariants hwc)) (pow_mem hc m), ?_⟩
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

theorem inv_mem {w : Ainf p} (h : w ∈ ainfInvariants p) {v : ExtendedRobbaInterval p} (inv : ainfToRobbaInterval p w * v = 1) (lt : ‖v‖ < p) :
    v ∈ Lam₀ p := by
  have le : ‖ainfToRobbaInterval p w - ainfToRobbaInterval p (teichmuller p (w.coeff 0))‖ ≤ 𝐪 :=
    norm_sub_le_of_coeff (teichmuller_coeff_zero _ _).symm
  have h₁ := q_lt_norm (res p) norm_res_le inv lt le
  have h₂ := q_lt_norm (frob p) norm_frob_le inv lt le
  have ne : w.coeff 0 ≠ 0 := fun e => by
    rw [e, teichmuller_zero, map_zero, map_zero, norm_zero] at h₁
    exact absurd h₁ q_pos.not_gt
  obtain ⟨c, hc, e⟩ := exists_inv_teich (mem_ainfInvariants_iff.1 h 0) ne
  obtain ⟨c', hc', e'⟩ := exists_inv_mem (S := Lam₀ p) isClosed_Lam e hc (ainfToInterval_mem_closure h)
    (((norm_res_le _).trans le).trans_lt h₁) (((norm_frob_le _).trans le).trans_lt h₂)
  have : v = c' := by linear_combination c' * inv - v * e'
  exact this ▸ hc'

theorem mem_integralIntervalSubring_of_mul_eq_one {w : Ainf p} {v : ExtendedRobbaInterval p} (inv : ainfToRobbaInterval p w * v = 1) (lt : ‖v‖ < p) : v ∈ AI₀ p := by
  have le : ‖ainfToRobbaInterval p w - ainfToRobbaInterval p (teichmuller p (w.coeff 0))‖ ≤ 𝐪 :=
    norm_sub_le_of_coeff (teichmuller_coeff_zero _ _).symm
  have h₁ := q_lt_norm (res p) norm_res_le inv lt le
  have h₂ := q_lt_norm (frob p) norm_frob_le inv lt le
  have ne : w.coeff 0 ≠ 0 := fun e => by
    rw [e, teichmuller_zero, map_zero, map_zero, norm_zero] at h₁
    exact absurd h₁ q_pos.not_gt
  obtain ⟨c', hc', e'⟩ := exists_inv_mem isClosed_integralIntervalSubring₂ (teich_mul_inverse ne) (inverse_teichmuller_mem_integralIntervalSubring₂ _) (toInterval_mem_integralIntervalSubring₂ w)
    (((norm_res_le _).trans le).trans_lt h₁) (((norm_frob_le _).trans le).trans_lt h₂)
  have : v = c' := by linear_combination c' * inv - v * e'
  exact this ▸ hc'

end DeRhamLocal.IntegralAux
