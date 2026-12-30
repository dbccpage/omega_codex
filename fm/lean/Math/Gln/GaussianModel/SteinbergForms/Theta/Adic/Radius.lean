import Gln.GaussianModel.SteinbergForms.Theta.Adic.DifferentialOperators
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Galois.Main
import Gln.GaussianModel.SteinbergForms.Theta.OrdinaryConfigurations.ElementaryDivisors

noncomputable section
namespace SteinbergForms.Theta
open Filter SteinbergRankThree SteinbergRankThree.Half Matrix MvPowerSeries Abelian


variable [SteinbergRankThree.Datum] {num : Qbar →+* Cl} {ι κ : Type} [Fintype ι] [Fintype κ] {f g F : MvPowerSeries ι Qbar} {𝕜 : Coef} {ρ : ι → ℝ} {n : ℝ}

theorem inv_mem_disc {k v : ℕ} (z : k ≠ 0) (l : padicValNat ℓ k ≤ v) : (k : Qbar)⁻¹ ∈ disc num 𝕜 (v * Real.log ℓ) := by
  refine ⟨by simp, ?_⟩
  have p := (Fact.out : ℓ.Prime).pos
  rw [map_inv₀, map_natCast, norm_inv, ← map_natCast (algebraMap ℚ_[ℓ] Cl), norm_algebraMap', Padic.norm_eq_zpow_neg_valuation (mod_cast z), Padic.valuation_natCast,
    _root_.zpow_neg, inv_inv, zpow_natCast, Real.exp_nat_mul, Real.exp_log (by positivity)]
  gcongr; exact mod_cast p

theorem inv_fact_mem_disc (d : ι →₀ ℕ) : (fact d)⁻¹ ∈ disc num 𝕜 (d.degree * Real.log ℓ) := by
  classical
  rw [fact, Finsupp.degree_eq_sum]
  induction (Finset.univ : Finset ι) using Finset.induction with
  | empty => simpa using disc_one
  | insert a s n h =>
    rw [Finset.prod_insert n, Finset.sum_insert n, Nat.cast_add, add_mul, mul_inv]
    exact disc_mul (inv_mem_disc (Nat.factorial_ne_zero _) (padicValNat_factorial_le ..)) h

omit [Fintype ι] in
theorem grows_pderiv (h : f ∈ grows num 𝕜 ρ n) (i) : pderiv i f ∈ grows num 𝕜 ρ (n + ρ i) := fun d => by
  rw [coeff_pderiv, mul_comm, ← Nat.cast_succ, ← nsmul_eq_mul]
  exact nsmul_mem (disc_mono (h _) (by simp [Finsupp.weight_single]; linarith)) _

namespace Converges

theorem of_pderiv (h : ∀ i, Converges num (pderiv i f)) : Converges num f := by
  obtain ⟨B, h, c⟩ := ((eventually_all.2 h).and (eventually_disc num (constantCoeff f))).exists
  refine of (𝕜 := B.1) (ρ := fun _ => B.2 + Real.log ℓ) (n := B.2) fun d => ?_
  induction d using exponent_induction with
  | zero => simpa
  | step d i _ =>
    have := disc_mul (h i d) (inv_mem_disc (k := d i + 1) (v := d.degree + 1) (by simp) ((padicValNat_le_nat_log _).trans ((Nat.log_le_self ..).trans (by simp [Finsupp.le_degree]))))
    rw [coeff_pderiv, Nat.cast_succ (d i), mul_inv_cancel_right₀ (Nat.cast_add_one_ne_zero _)] at this
    exact disc_mono this (by simp; linarith [B.2.cast_nonneg (α := ℝ)])

theorem converges_of_ode {x : Germ ι ι Qbar} {E : ι → ι → MvPowerSeries ι Qbar} {Z : ι → MvPowerSeries ι Qbar} (e : ∀ i k, Converges num (E i k)) (z : ∀ i, Converges num (Z i))
    (hx : ∀ i k, pderiv i (x k) = x.pull (E i k)) (hF : ∀ i, pderiv i F = F * x.pull (Z i)) (c : Converges num g) : Converges num (F * x.pull g) := by
  obtain ⟨⟨𝕜, B⟩, e, z, c, f⟩ := ((eventually_all.2 fun i => eventually_all.2 (e i)).and <| (eventually_all.2 z).and <| c.and (eventually_disc num (constantCoeff F))).exists
  have key (d : ι →₀ ℕ) : ∀ {g n}, g ∈ grows num 𝕜 (fun _ => B) n → fact d * coeff d (F * x.pull g) ∈ disc num 𝕜 (B + n + d.degree * (2 * B)) := by
    induction d using exponent_induction with
    | zero => exact fun h => by simpa using disc_mul f (h 0)
    | step d i ih =>
      intro g n h
      rw [fact_mul_coeff, show pderiv i (F * x.pull g) = F * x.pull (∑ k, pderiv k g * E i k + g * Z i) by simp [Legs.Congr.pderiv_pull, hx, hF]; ring]
      exact disc_mono (ih (n := n + B + B) (add_mem (sum_mem fun k _ => grows_mul (grows_pderiv h k) (e i k)) (grows_mono (grows_mul h (z i)) (by simp)))) (by simp; linarith)
  refine of (𝕜 := 𝕜) (ρ := fun _ => 2 * B + Real.log ℓ) (n := B + B) fun d => ?_
  exact inv_mul_cancel_left₀ (fact_ne_zero d) (coeff d _) ▸ disc_mono (disc_mul (inv_fact_mem_disc d) (key d c)) (by simp; linarith)

theorem of_pull {x : Germ ι ι Qbar} (c : ∀ i, Converges num (x i)) (t : ∀ i, x i - X i ∈ deep ι Qbar 2) (h : Converges num (x.pull f)) : Converges num f := by
  classical
  obtain ⟨⟨𝕜, B⟩, h, b⟩ := (h.and (eventually_all.2 fun i => ((c i).sub (.monomial (Finsupp.single i 1) 1)).eventually_small (ω := fun _ => 1) (m := 1) (by simp)
    (fun d l => mem_deep.1 (t i) d (by simp at l; omega)) 0)).exists
  have m d : x.mono d ∈ grows num 𝕜 (fun _ => B) (-(d.degree * B)) := by
    induction d using exponent_induction with
    | zero => simpa using grows_one
    | step d i ih =>
      have : x i ∈ grows num 𝕜 (fun _ => B) (-B) := by simpa [Pi.smul_def] using add_mem (b i) (grows_monomial (d := Finsupp.single i 1) (c := 1) (by simpa using disc_one))
      simpa [add_mul, add_comm] using grows_mul ih this
  refine of (𝕜 := 𝕜) (ρ := fun _ => B) (n := B) fun e => ?_
  induction k : e.degree using Nat.strong_induction_on generalizing e with | _ n ih
  subst k
  have : coeff e f = coeff e (x.pull f) - ∑ d ∈ (Finsupp.finite_of_degree_le e.degree).toFinset, coeff d f * coeff e (x.mono d - Germ.id.mono d) := by
    simp only [map_sub, mul_sub, Finset.sum_sub_distrib, ← Germ.coeff_pull]; simp
  rw [this]; refine sub_mem (h e) (sum_mem fun d _ => ?_)
  obtain l | l := lt_or_ge d.degree e.degree
  · rw [map_sub, show (Germ.id.mono d : MvPowerSeries ι Qbar) = monomial d 1 from (monomial_one_eq d).symm, coeff_monomial_ne (ne_of_apply_ne _ l.ne'), sub_zero]
    exact disc_mono (disc_mul (ih _ l d rfl) (m d e)) (by simp)
  rw [mem_deep.1 (Germ.mono_sub_mem (y := .id) t d) e (by omega), mul_zero]; exact zero_mem _

end Converges

variable {V : Type} [AddCommGroup V] [Module ℚ V] {A : Torus V ι} (num)

theorem _root_.SteinbergForms.Abelian.Eisenstein.converges (h : Eisenstein f) : Converges num f := by
  obtain ⟨⟨s, m⟩, ⟨N, z, i⟩, -⟩ := h
  obtain ⟨𝕜, k⟩ := Coef.exists_subset (s.finite_toSet.image num)
  refine .of (𝕜 := 𝕜) (ρ := fun _ => -Real.log ‖(N : Cl)‖) (n := -Real.log ‖(N : Cl)‖) fun d =>
    ⟨Subfield.closure_le (t := 𝕜.field.toSubfield.comap num) |>.2 (fun _ h => k ⟨_, h, rfl⟩) (m d), ?_⟩
  have p : 0 < ‖(N : Cl)‖ := by simp [z.ne']
  rw [weight_const, Real.exp_add, Real.exp_nat_mul, ← _root_.pow_succ', Real.exp_neg, Real.exp_log p, inv_pow, ← one_div, le_div_iff₀' (by positivity)]
  simpa using norm_le_one_of_isIntegral num (x := N ^ (d.degree + 1) * coeff d f) (by convert i d; exact Subsingleton.elim _ _)

theorem converges_exp (t : A.Coords) (k) : Converges num (t.exp k) := by
  simpa using Converges.converges_of_ode (F := 1) (x := t.exp) (g := X k) (fun i j => (t.deriv i j).converges num) (fun _ => .monomial 0 0)
    (by simp [← Germ.comp_pull, t.log_exp]) (by simp) (.monomial ..)

variable [A.Algebraic] {Λ : Submodule ℤ V} [Λ.IsLattice ℚ] {H : Matrix ι ι ℂ} {F G : V → MvPowerSeries ι Qbar}

omit [SteinbergRankThree.Datum] [A.Algebraic] in
theorem hirotaDeriv_mem (h : A.Ample Λ H) (m : F ∈ A.Θ Λ H) (i j) :
    (fun a => F a * pderiv j (pderiv i (F a)) - pderiv i (F a) * pderiv j (F a)) ∈ A.Θ Λ (H + H) := by
  classical
  have step (e : ι →₀ ℕ) i (f s : MvPowerSeries ι Qbar) : (e i + 1 : Qbar) • square (-1) (e + Finsupp.single i 1) f s = square (-1) e (pderiv i f) s - square (-1) e f (pderiv i s) := by
    have k c f : pderiv (.inr i) ((along c).pull f) = c • (along c).pull (pderiv i f) := by
      simp [Legs.Congr.pderiv_pull, show ∀ i : ι, along c i = X (.inl i) + c • X (.inr i) from fun _ => rfl, pderiv_X, Pi.single_apply]
    ext d
    have := coeff_pderiv (i := .inr i) ((along (-1)).pull s * (along 1).pull f) (d.sumElim e)
    rw [show d.sumElim e + Finsupp.single (.inr i) 1 = d.sumElim (e + Finsupp.single i 1) by ext (_ | _) <;> simp [Finsupp.single_apply]] at this
    simpa [coeff_square, k, mul_comm, sub_eq_neg_add] using this.symm
  have zero (f s : MvPowerSeries ι Qbar) : square (-1) 0 f s = s * f := by
    have e (d : ι →₀ ℕ) : d.embDomain .inl = d.sumElim (0 : ι →₀ ℕ) := Finsupp.embDomain_inl d
    have k c (f : MvPowerSeries ι Qbar) : killCompl .inl ((along c).pull f) = f := by
      ext d; simpa [coeff_killCompl, e, show fact (d.sumElim (0 : ι →₀ ℕ)) = fact d by simp [fact]] using fact_mul_coeff_along c (d.sumElim 0) f
    conv_rhs => rw [← k (-1) s, ← k 1 f, ← map_mul]
    ext d; rw [coeff_killCompl, e]; rfl
  have k := A.slice_mem_Θ h.posDef.1 h.posDef.1 m m (P := (-1 : Qbar) • 1) (Q := (1 : Qbar) • 1) (by simp [Matrix.map_neg, neg_add_cancel (H * _)]) (0 + Finsupp.single j 1 + Finsupp.single i 1)
  rw [← along_eq, ← along_eq] at k
  convert Submodule.smul_mem _ 2⁻¹ (Submodule.smul_mem _ ((0 + Finsupp.single j 1 : ι →₀ ℕ) i + 1 : Qbar) k) using 1
  ext a : 1
  rw [Pi.smul_apply, Pi.smul_apply, ← square]
  have one (f s : MvPowerSeries ι Qbar) := step 0 j f s
  simp only [Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, zero_add (1 : Qbar), one_smul] at one
  rw [step, one, one, eq_inv_smul_iff₀ two_ne_zero]; simp only [zero, two_smul]; ring

theorem converges_jet (h : A.Ample Λ H) (m : F ∈ A.Θ Λ H) (a) : Converges num (F a) := by
  obtain ⟨t, -⟩ := A.exists_coords 0
  have ratio {H F G} (h : A.Ample Λ H) (f : F ∈ A.Θ Λ H) (g : G ∈ A.Θ Λ H) (u : constantCoeff (G a) ≠ 0) : Converges num (F a * (G a)⁻¹) := by
    simpa only [← Germ.comp_pull, t.log_exp, Germ.id_pull] using ((t.ratio h F f G g a u).converges num).pull (converges_exp num t)
  obtain ⟨G, g, u⟩ := A.exists_Θ_unit h.posDef h.even {a}
  replace u := u a (by simp)
  have v := MvPowerSeries.mul_inv_cancel _ u
  have z (i : ι) : Converges num (pderiv i (G a) * (G a)⁻¹) := .of_pderiv fun j => by
    convert ratio (h.add h) (hirotaDeriv_mem h g i j) (A.mul_mem_Θ g g) (by simpa) using 1
    simp only [Derivation.leibniz, pderiv_inv', smul_eq_mul, Pi.mul_apply, MvPowerSeries.mul_inv_rev]
    linear_combination -(G a)⁻¹ * pderiv j (pderiv i (G a)) * v
  have c := Converges.converges_of_ode (F := G a) (x := .id) (g := 1) (E := fun i k => pderiv i (X k))
    (fun i k => let ⟨_, h⟩ := (Converges.monomial (num := num) (Finsupp.single k 1) 1).exists; .of (grows_pderiv h i)) z (by simp)
    (fun i => by rw [Germ.id_pull, mul_left_comm, v, mul_one]) (.monomial 0 1)
  simpa [mul_left_comm (G a), v] using c.mul (ratio h m g u)

end SteinbergForms.Theta
