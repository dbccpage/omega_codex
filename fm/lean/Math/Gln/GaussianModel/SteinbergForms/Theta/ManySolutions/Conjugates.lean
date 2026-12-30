import Gln.GaussianModel.SteinbergForms.Theta.ManySolutions.Cells
import Gln.GaussianModel.SteinbergForms.Legs.Heights.Main

noncomputable section
namespace SteinbergForms.Theta.Many
open Abelian Legs.Heights MvPowerSeries Matrix Filter Finset
open scoped Real ComplexOrder
open Real (exp)

variable {V ι : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] {A B : Torus V ι} {Λ Λ' : Submodule ℤ V} {H : Matrix ι ι ℂ} {σ : Qbar →+* Qbar}
  {F G : V → MvPowerSeries ι Qbar} {f : (ι → ℂ) → ℂ} {b b' ρ : ℝ}

def ValuesLe (F : V → MvPowerSeries ι Qbar) (b : ℝ) : Prop := ∀ a (e : Qbar →+* ℂ), ‖e (constantCoeff (F a))‖ ≤ b

structure IsConj (c : A.Conjugate Λ σ B Λ') (H : Matrix ι ι ℂ) (F : V → MvPowerSeries ι Qbar) (f : (ι → ℂ) → ℂ) : Prop where
  mem : f ∈ B.theta Λ' (c.cls H)
  jet {a b} : c.addr (Λ.mkQ a) = Λ'.mkQ b → HasTaylor ((toC (c.const H a b))⁻¹ • shift (c.cls H) (B.emb b) f) ((F a).map (toC.comp σ))

variable (c : A.Conjugate Λ σ B Λ')

@[simp] theorem norm_const (H a b) : ‖toC (c.const H a b)‖ = 1 :=
  let ⟨_, p, e⟩ := c.const_pow H a b
  Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, e, map_one]) p.ne'

theorem exists_isConj (h : A.Ample Λ H) (m : F ∈ A.Θ Λ H) : ∃ f, IsConj c H F f := by
  obtain ⟨G, m, e⟩ := c.exists_section h F m
  obtain ⟨f, m, j⟩ := Torus.mem_Θ.1 m
  refine ⟨f, m, fun {a b} r => ?_⟩
  convert (hasTaylor_taylor (differentiable_shift m.1 (c.cls H) (B.emb b))).smul (toC (c.const H a b))⁻¹ using 1
  rw [← Torus.jet, ← j, e a b r, eq_inv_smul_iff₀ (norm_ne_zero_iff.1 (by simp))]; ext; simp

variable {c} in
theorem IsConj.le (j : IsConj c H F f) (h : A.Ample Λ H) (l : ValuesLe F b) (z) : ‖f z‖ * weight (c.cls H) z ≤ b := by
  have := j.mem.1.continuous
  refine B.denseRange_emb.induction_on z (isClosed_le (by unfold weight herm; fun_prop) continuous_const) fun v => ?_
  obtain ⟨a, r⟩ := (c.addr.surjective.comp Λ.mkQ_surjective) (Λ'.mkQ v)
  have := l a (toC.comp σ)
  rw [← constantCoeff_map, (j.jet r).constantCoeff_eq] at this
  rw [← zero_add (B.emb v), ← norm_shift (c.ample h).posDef.isHermitian]
  simpa [-shift_apply, weight, herm] using this

def SupLe (ρ b : ℝ) (f : MvPowerSeries ι ℂ) : Prop := ∃ g, HasTaylor g f ∧ ∀ z, ‖z‖ ≤ ρ → ‖g z‖ ≤ b

open scoped Matrix.Norms.Elementwise in
theorem SupLe.linear {f : MvPowerSeries ι ℂ} (h : SupLe ρ b f) (p : 0 ≤ ρ) {P : Matrix ι ι ℂ} {S} (pS : 0 < S) (l : ∀ i, ∑ j, ‖P i j‖ ≤ S) :
    SupLe (ρ / S) b ((Germ.ofMatrix P).pull f) :=
  let ⟨_, t, k⟩ := h
  ⟨_, t.linear P, fun z m => k _ ((pi_norm_le_iff_of_nonneg p).2 fun i =>
    (norm_sum_le_of_le univ (n := fun j => ‖P i j‖ * (ρ / S)) fun j _ => norm_mul_le_of_le (le_refl ‖P i j‖) ((norm_le_pi_norm z j).trans m)).trans (by grw [← sum_mul, l]; exact le_of_eq (by field)))⟩

theorem SupLe.sum_le {f : MvPowerSeries ι ℂ} (h : SupLe ρ b f) (p : 0 ≤ ρ) (S : Finset (ι →₀ ℕ)) : ∑ d ∈ S, ‖coeff d f‖ * (ρ / 2) ^ d.degree ≤ b * 2 ^ Fintype.card ι := by
  obtain ⟨g, t, k⟩ := h
  have pb : 0 ≤ b := (norm_nonneg _).trans (k 0 (by simpa))
  have geo : HasSum (fun d : ι →₀ ℕ => (1 / 2 : ℝ) ^ d.degree) (2 ^ Fintype.card ι) := Complex.hasSum_ofReal.1 (by
    simpa [Finsupp.degree_eq_sum, prod_pow_eq_pow_sum] using Polydisc.hasSum_prod fun _ : ι => Complex.hasSum_ofReal.2 hasSum_geometric_two)
  refine (sum_le_sum fun d _ => ?_).trans (sum_le_hasSum S (fun _ _ => by positivity) (geo.mul_left b))
  grw [← norm_coeff_taylor_le t.differentiable (r := fun _ => ρ) (fun _ => p) (fun z l => k z ((pi_norm_le_iff_of_nonneg p).2 l)) d, t.taylor_eq,
    prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum, mul_assoc, ← mul_pow, mul_one_div]

variable [Λ.IsLattice ℚ] [A.Algebraic]

variable (A Λ) in
theorem exists_conjugates : ∃ s : Finset (Torus V ι × Submodule ℤ V × (Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ)), (∀ x ∈ s, x.2.1.IsLattice ℚ) ∧
    ∀ σ, ∃ (B Λ' : _) (c : A.Conjugate Λ σ B Λ'), (B, Λ', c.cls) ∈ s :=
  let ⟨s, i, h⟩ := A.exists_finite_conjugates Λ
  ⟨s, fun x m => (i x m).2, fun σ => let ⟨_, m, c, e⟩ := h σ; ⟨_, _, c, e ▸ m⟩⟩

theorem eventually_valuesLe (h : A.Ample Λ H) (m : F ∈ A.Θ Λ H) : ∀ᶠ b in atTop, ValuesLe F b := by
  obtain ⟨s, inst, all⟩ := exists_conjugates A Λ
  obtain ⟨K, rat⟩ := Torus.overNumberField h m 0
  have each (x) (m : x ∈ s) (ρ : fld K →+* ℂ) : ∀ᶠ b in atTop, ∀ f ∈ x.1.theta x.2.1 (x.2.2 H), (x.2.2 H).IsHermitian → HasTaylor f (fun d => ρ ⟨_, rat d⟩) →
      ∀ z, ‖f z‖ * weight (x.2.2 H) z ≤ b := by
    have := inst x m
    by_cases! e : ∀ f ∈ x.1.theta x.2.1 (x.2.2 H), (x.2.2 H).IsHermitian → ¬HasTaylor f fun d => ρ ⟨_, rat d⟩
    · exact .of_forall fun _ f m h t => (e f m h t).elim
    obtain ⟨f, m, h, t⟩ := e
    obtain ⟨b, l⟩ := Torus.exists_norm_le h m
    exact (eventually_ge_atTop b).mono fun _ k g _ _ u z => t.unique u ▸ (l z).trans k
  filter_upwards [s.eventually_all.2 fun x m => eventually_all.2 (each x m)] with b l a e
  obtain ⟨σ, rfl⟩ := exists_toC_comp_eq e
  obtain ⟨B, Λ', c, i⟩ := all σ
  obtain ⟨f, j⟩ := exists_isConj c h m
  obtain ⟨v, r⟩ := Λ'.mkQ_surjective (c.addr (Λ.mkQ a))
  have her := (c.ample h).posDef.isHermitian
  have := l _ i ((toC.comp σ).comp (fld K).subtype) _ (Submodule.smul_mem _ (toC (c.const H 0 0))⁻¹ j.mem) her
    (by have := j.jet (a := 0) (b := 0) (by simp); rwa [show shift (c.cls H) (B.emb 0) f = f by ext; simp [herm]] at this) (0 + B.emb v)
  rw [← norm_shift her] at this
  rw [← constantCoeff_map, (j.jet r.symm).constantCoeff_eq]
  simpa [-shift_apply, weight, herm] using this

open scoped Matrix.Norms.Elementwise in
variable (A Λ) in
theorem exists_supLe : ∃ C ≥ (0 : ℝ), ∀ {H F b}, A.Ample Λ H → F ∈ A.Θ Λ H → ValuesLe F b → ∀ a e ρ, SupLe ρ (b * exp (C * ‖H‖ * ρ ^ 2)) ((F a).map e) := by
  obtain ⟨s, -, all⟩ := exists_conjugates A Λ
  obtain ⟨C, p, le⟩ := ((eventually_ge_atTop 0).and (s.eventually_all.2 fun x _ => 
    show ∀ᶠ C in atTop, ∀ H, ‖x.2.2 H‖ ≤ C * ‖H‖ from (SemilinearMapClass.bound_of_continuous x.2.2 x.2.2.continuous_of_finiteDimensional).elim fun C h =>
      (eventually_ge_atTop C).mono fun _ l H => by grw [h.2, l])).exists
  refine ⟨π / 2 * Fintype.card ι ^ 2 * C, by positivity, fun {H F b} h m l a e ρ => ?_⟩
  obtain ⟨σ, rfl⟩ := exists_toC_comp_eq e
  obtain ⟨B, Λ', c, i⟩ := all σ
  obtain ⟨f, j⟩ := exists_isConj c h m
  obtain ⟨v, r⟩ := Λ'.mkQ_surjective (c.addr (Λ.mkQ a))
  refine ⟨_, j.jet r.symm, fun z k => ?_⟩
  have main := j.le h l (z + B.emb v)
  rw [← norm_shift (c.ample h).posDef.isHermitian, weight, neg_div, neg_mul, Real.exp_neg, mul_inv_le_iff₀ (by positivity)] at main
  have := (norm_nonneg _).trans (l 0 toC)
  have := (norm_nonneg _).trans k
  have entry (u w) : ‖c.cls H u w‖ ≤ C * ‖H‖ := (norm_entry_le_entrywise_sup_norm _).trans (le _ i H)
  have form : ‖herm (c.cls H) z z‖ ≤ ∑ _ : ι, ρ * ∑ _ : ι, C * ‖H‖ * ρ := norm_sum_le_of_le _ fun u _ => norm_mul_le_of_le (by simpa using (norm_le_pi_norm z u).trans k)
    (norm_sum_le_of_le _ fun w _ => norm_mul_le_of_le (entry u w) ((norm_le_pi_norm z w).trans k))
  grw [Pi.smul_apply, norm_smul, norm_inv, norm_const, main, Complex.re_le_norm, form]; simp; ring_nf; rfl

end SteinbergForms.Theta.Many
