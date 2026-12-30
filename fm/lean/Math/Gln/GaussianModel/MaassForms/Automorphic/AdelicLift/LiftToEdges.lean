import Gln.GaussianModel.MaassForms.Automorphic.AdelicLift.HalfPlaneAction

noncomputable section
namespace Maass.Automorphic.Lift
open Adelic UpperHalfPlane Filter Topology MeasureTheory Set CongruenceSubgroup
open scoped MatrixGroups
variable {ℓ : ℕ} [Fact ℓ.Prime] {M N : ℕ} {E : Type} {F F' : Edges ℓ → E} {f : ℍ → E}

def Invariant (N : ℕ) (f : ℍ → E) : Prop := ∀ γ ∈ Gamma0 N, ∀ z : ℍ, f (γ • z) = f z

theorem Invariant.of_dvd (h : Invariant M f) (d : M ∣ N) : Invariant N f := fun γ m =>
  h γ (mem_Gamma0.2 ((Int.natCast_dvd_natCast.2 d).trans (mem_Gamma0.1 m)))

theorem Invariant.shift (h : Invariant M f) (z : ℍ) : f ((1 : ℝ) +ᵥ z) = f z := modular_T_smul z ▸ h _ (mem_Gamma0.2 (dvd_zero _)) z

theorem Invariant.map (h : Invariant M f) {E' : Type} (l : E → E') : Invariant M fun z => l (f z) := fun γ m z => congrArg l (h γ m z)

theorem dense_real : DenseRange fun r => (real (ℓ := ℓ) r : Edges ℓ) := QuotientGroup.mk_surjective.forall.2 fun g => mem_closure_iff_nhds.2 fun s m => by
  have c : Continuous fun u => (((fin u)⁻¹ * g : G ℓ) : Edges ℓ) := continuous_quot_mk.comp (by fun_prop)
  obtain ⟨M, n, l⟩ := hasBasis_principal.mem_iff.1 (c.tendsto' 1 g (by simp) m)
  obtain ⟨_, ⟨u, a, rfl⟩, r, γ, b, rfl⟩ := exists_level_real (ne_zero n) g
  exact ⟨_, l a, r, by simp only [mul_assoc, inv_mul_cancel_left, QuotientGroup.mk_mul_of_mem _ b]⟩

variable [NormedAddCommGroup E]

structure Over (F : Edges ℓ → E) (f : ℍ → E) : Prop where
  continuous : Continuous F
  eq (r) : F (real (ℓ := ℓ) r) = f (r⁻¹ • I)

theorem exists_over (n : ¬ℓ ∣ M) (c : Continuous f) (i : Invariant (M * ℓ) f) : ∃ F : Edges ℓ → E, Over F f ∧ ∀ g ∈ part ℓ M, F g = f (g⁻¹ • I) := by
  choose s m e using exists_part n
  have k g (a : g ∈ part ℓ M) : f ((s g)⁻¹ • I) = f (g⁻¹ • I) := by
    obtain ⟨γ, b, q⟩ := exists_int_of_mem n (mul_mem (inv_mem (m g)) a) (QuotientGroup.eq.1 (e g))
    rw [← i γ b (g⁻¹ • I), ← int_smul (ℓ := ℓ), q, mul_smul, smul_inv_smul]
  refine ⟨fun x => f ((s x)⁻¹ • I), ⟨continuous_iff_continuousAt.2 fun x => ?_, fun r => by rw [k _ (real_mem r), ← map_inv, real_smul]⟩, k⟩
  rw [← e x, ← QuotientGroup.isOpenQuotientMap_mk.continuousAt_comp_iff]
  exact ContinuousAt.congr_of_eventuallyEq (f := fun g : G ℓ => f (g⁻¹ • I)) (by fun_prop) (mem_of_superset ((isOpen_part n).mem_nhds (m x)) k)

namespace Over

theorem unique (h : Over F f) (k : Over F' f) : F = F' := dense_real.equalizer h.1 k.1 (funext fun r => (h.2 r).trans (k.2 r).symm)

theorem base (h : Over F f) : f = fun z => F (real (ℓ := ℓ) z.toSL2R⁻¹) := by simp only [h.2, inv_inv, toSL2R_smul_I]

theorem continuous_base (h : Over F f) : Continuous f :=
  h.base ▸ h.1.comp (continuous_quot_mk.comp (continuous_real.comp continuous_toSL2R.inv))

theorem norm_le (h : Over F f) {C} (b : ∀ z, ‖f z‖ ≤ C) (x) : ‖F x‖ ≤ C :=
  dense_real.induction_on x (isClosed_le h.1.norm continuous_const) fun r => h.2 r ▸ b _

theorem eq_part (h : Over F f) (n : ¬ℓ ∣ M) (i : Invariant (M * ℓ) f) : ∀ g ∈ part ℓ M, F g = f (g⁻¹ • I) :=
  let ⟨_, k, e⟩ := exists_over n h.continuous_base i
  k.unique h ▸ e

theorem invariant_iff (h : Over F f) (n : ¬ℓ ∣ M) : Invariant (M * ℓ) f ↔ ∀ u ∈ level ℓ 1 M, ∀ x, F (u • x) = F x := by
  refine ⟨fun i u m x => ?_, fun k γ m z => ?_⟩
  · obtain ⟨g, a, rfl⟩ := exists_part n x
    refine (h.eq_part n i _ (mul_mem (level_le m) a)).trans ?_
    rw [h.eq_part n i g a, mul_inv_rev, mul_smul, level_smul (inv_mem m)]
  · have e g (a : g ∈ part ℓ M) : F g = f (g⁻¹ • I) := by
      obtain ⟨r, u, a, rfl⟩ := a
      rw [(commute_real_level a r).eq, mul_inv_rev, mul_smul, level_smul (inv_mem a), ← map_inv, real_smul, ← h.2]
      exact k u a (real (ℓ := ℓ) r)
    obtain ⟨a, b⟩ := (mem_Gamma0_mul n).1 m
    have p := inv_mem (real_mem (ℓ := ℓ) (M := M) z.toSL2R)
    have q := e _ (mul_mem p (inv_mem (int_mem_part n a)))
    rw [QuotientGroup.mk_mul_of_mem _ (inv_mem b), e _ p] at q
    simpa only [mul_inv_rev, inv_inv, mul_smul, real_smul, toSL2R_smul_I, int_smul] using q.symm

end Over

def IsLift (v : H ℓ) (f : ℍ → ℝ) : Prop := ∃ F, Over F f ∧ v.toLp =ᵐ[volume] F

def Fixed (M : ℕ) (v : H ℓ) : Prop := ∀ u ∈ level ℓ 1 M, rep u v = v

theorem rep_eq {v : H ℓ} {F} (h : v.toLp =ᵐ[volume] F) (g : G ℓ) : (rep g v).toLp =ᵐ[volume] fun x => F (g⁻¹ • x) :=
  (rep_ae g v).trans ((measurePreserving_smul g⁻¹ volume).quasiMeasurePreserving.ae h)

theorem eq_iff {v w : H ℓ} {F F'} (h : v.toLp =ᵐ[volume] F) (k : w.toLp =ᵐ[volume] F') (a : Continuous F) (b : Continuous F') : v = w ↔ F = F' := by
  rw [← H.toLp.injective.eq_iff, Lp.ext_iff, h.congr_left, k.congr_right, a.ae_eq_iff_eq _ b]

namespace IsLift
variable {v w : H ℓ} {f g : ℍ → ℝ}

theorem eq_iff (h : IsLift v f) (k : IsLift w g) : v = w ↔ f = g := by
  obtain ⟨F, a, h⟩ := h
  obtain ⟨F', b, k⟩ := k
  rw [Lift.eq_iff h k a.1 b.1]
  exact ⟨fun e => by rw [a.base, b.base, e], fun e => a.unique (e ▸ b)⟩

theorem continuous (h : IsLift v f) : Continuous f := h.elim fun _ k => k.1.continuous_base

theorem zero : IsLift (0 : H ℓ) 0 := ⟨0, ⟨continuous_const, fun _ => rfl⟩, by rw [map_zero]; exact Lp.coeFn_zero _ _ _⟩

theorem add : IsLift v f → IsLift w g → IsLift (v + w) (f + g) := fun ⟨F, a, h⟩ ⟨F', b, k⟩ =>
  ⟨F + F', ⟨a.1.add b.1, fun r => congr($(a.2 r) + $(b.2 r))⟩, by rw [map_add]; exact (Lp.coeFn_add _ _).trans (h.add k)⟩

theorem smul (h : IsLift v f) (c : ℝ) : IsLift (c • v) (c • f) :=
  let ⟨F, a, h⟩ := h
  ⟨c • F, ⟨a.1.const_smul c, fun r => congr(c * $(a.2 r))⟩, by rw [map_smul]; exact (Lp.coeFn_smul _ _).trans (h.const_smul c)⟩

theorem fixed_iff (h : IsLift v f) (n : ¬ℓ ∣ M) : Fixed M v ↔ Invariant (M * ℓ) f := by
  obtain ⟨F, a, h⟩ := h
  have e g := Lift.eq_iff (rep_eq h g) h (a.1.comp (continuous_const_smul _)) a.1
  simp only [a.invariant_iff n, Fixed, e, funext_iff]
  exact ⟨fun k u m => inv_inv u ▸ k _ (inv_mem m), fun k u m => k _ (inv_mem m)⟩

end IsLift
end Maass.Automorphic.Lift
