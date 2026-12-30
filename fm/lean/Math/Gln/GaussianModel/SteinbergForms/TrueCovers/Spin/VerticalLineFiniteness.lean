import Gln.GaussianModel.SteinbergForms.Automorphic.StrongMultiplicityOne
import Gln.GaussianModel.QuaternionForms.LocalFactors.NewtonPotentialPoles

noncomputable section
namespace SteinbergForms.Actual
open Filter Topology Complex GaussianFoundations.Zeros.LFun
variable {σ : ℝ} {f g A : ℂ → ℂ}

def FiniteZerosPolesOnLine (σ : ℝ) (f : ℂ → ℂ) : Prop := ∃ M : ℂ → ℂ, Meromorphic M ∧ (∀ᶠ t : ℝ in cofinite, AnalyticAt ℂ M (σ + t * I) ∧ M (σ + t * I) ≠ 0) ∧
  ∀ s : ℂ, 1 < s.re → f s = M s

namespace FiniteZerosPolesOnLine

theorem of_entire (d : Differentiable ℂ f) (h : ∀ᶠ t : ℝ in cofinite, f (σ + t * I) ≠ 0) : FiniteZerosPolesOnLine σ f :=
  ⟨f, fun z => (d.analyticAt z).meromorphicAt, h.mono fun _ n => ⟨d.analyticAt _, n⟩, fun _ _ => rfl⟩

theorem one : FiniteZerosPolesOnLine σ fun _ => 1 := of_entire (by fun_prop) (by simp)

theorem congr : FiniteZerosPolesOnLine σ f → (∀ s : ℂ, 1 < s.re → g s = f s) → FiniteZerosPolesOnLine σ g := fun ⟨M, m, a, e⟩ k => ⟨M, m, a, fun s l => (k s l).trans (e s l)⟩

theorem mul : FiniteZerosPolesOnLine σ f → FiniteZerosPolesOnLine σ g → FiniteZerosPolesOnLine σ fun s => f s * g s := fun ⟨M, m, a, e⟩ ⟨N, n, b, k⟩ =>
  ⟨M * N, m.mul n, (a.and b).mono fun _ h => ⟨h.1.1.mul h.2.1, mul_ne_zero h.1.2 h.2.2⟩, by simp +contextual [e, k]⟩

theorem inv : FiniteZerosPolesOnLine σ f → FiniteZerosPolesOnLine σ fun s => (f s)⁻¹ := fun ⟨M, m, a, e⟩ => ⟨M⁻¹, m.inv, a.mono fun _ h => ⟨h.1.inv h.2, inv_ne_zero h.2⟩, by simp +contextual [e]⟩

theorem prod {ι : Type} (T : Multiset ι) {f : ι → ℂ → ℂ} (h : ∀ i, FiniteZerosPolesOnLine σ (f i)) : FiniteZerosPolesOnLine σ fun s => (T.map (f · s)).prod :=
  T.induction_on one fun i _ k => by simpa using (h i).mul k

theorem gamma (m : ℂ) : FiniteZerosPolesOnLine σ fun s => Gammaℝ (s + m) := by
  refine (of_entire (differentiable_Gammaℝ_inv.comp (differentiable_id.add_const m)) ((eventually_cofinite_ne (-m.im)).mono fun t n z => n ?_)).inv.congr (by simp)
  obtain ⟨k, e⟩ := Gammaℝ_eq_zero_iff.1 (inv_eq_zero.1 z)
  simpa [eq_neg_iff_add_eq_zero] using congrArg im e

end FiniteZerosPolesOnLine

def quiet (σ : ℝ) : Submodule ℂ (ℂ → ℂ) where
  carrier := {A | ∃ G : ℂ → ℂ, Meromorphic G ∧ (∀ᶠ t : ℝ in cofinite, AnalyticAt ℂ G (σ + t * I)) ∧ ∀ s : ℂ, 1 < s.re → HasDerivAt A (G s) s}
  zero_mem' := ⟨0, fun _ => .const 0 _, .of_forall fun _ => analyticAt_const, fun _ _ => hasDerivAt_const ..⟩
  add_mem' := fun ⟨G, m, a, d⟩ ⟨H, n, b, e⟩ => ⟨G + H, m.add n, (a.and b).mono fun _ h => h.1.add h.2, fun s l => (d s l).add (e s l)⟩
  smul_mem' := fun c _ ⟨G, m, a, d⟩ => ⟨(c * G ·), fun z => .mul (.const c z) (m z), a.mono fun _ => analyticAt_const.mul, fun s l => (d s l).const_mul c⟩

theorem mem_logFiniteOnLine_of_finiteOnLine_exp (d : ∀ s : ℂ, 1 < s.re → DifferentiableAt ℂ A s) : FiniteZerosPolesOnLine σ (fun s => exp (A s)) → A ∈ quiet σ := fun ⟨M, m, a, e⟩ =>
  ⟨deriv M / M, fun z => (m z).deriv.div (m z), a.mono fun _ h => h.1.deriv.div h.1 h.2, fun s l => (d s l).hasDerivAt.congr_deriv <| by
    simp [((d s l).hasDerivAt.cexp.congr_of_eventuallyEq ((GaussianFoundations.HeckeCharacters₂.eventually_re l).mono fun s l => (e s l).symm)).deriv, ← e s l]⟩

theorem shift_mem_logFiniteOnLine (τ : ℝ) : A ∈ quiet σ → (fun s => A (s - τ * I)) ∈ quiet σ := fun ⟨G, m, a, d⟩ =>
  ⟨G ∘ (· - τ * I), fun z => (m _).comp_analyticAt (by fun_prop), ((sub_left_injective (b := τ)).tendsto_cofinite.eventually a).mono fun t h =>
    h.comp_of_eq (by fun_prop) (by push_cast; ring), fun s l => (d (s - τ * I) (by simpa)).comp_sub_const ..⟩

theorem eventually_ne_zero_of_mem_logFiniteOnLine {τ : ℝ} (d : Differentiable ℂ f) (e : ∀ s : ℂ, τ < s.re → f s = exp (A s)) : A ∈ quiet σ → ∀ᶠ t : ℝ in cofinite, f (σ + t * I) ≠ 0 :=
  fun ⟨G, m, a, k⟩ => a.mono fun t a z => by
    have ne : f ≠ 0 := Function.ne_iff.2 ⟨τ + 1, by simp [e]⟩
    have same := Analysis.agree (σ := σ - 1) (τ := τ ⊔ 1) (s := σ + t * I) (fun s _ => (Analysis.residue_logDeriv d ne s).1) (fun s _ => m s)
      (Analysis.near_re fun s l => by
        rw [max_lt_iff] at l
        simp [logDeriv_apply, ((k s l.2).cexp.congr_of_eventuallyEq ((GaussianFoundations.HeckeCharacters₂.eventually_re l.1).mono e)).deriv, e s l.1]) (by simp)
    have := tendsto_nhds_unique_of_eventuallyEq (Analysis.residue_logDeriv d ne _).2
      (((continuous_sub_right (σ + t * I)).continuousAt.mul a.continuousAt).mono_left nhdsWithin_le_nhds) (EventuallyEq.rfl.mul same)
    simp [analyticOrderNatAt, Analysis.order_ne_top d ne, analyticOrderAt_eq_zero, z, d.analyticAt] at this

def bounded : Submodule ℂ (ℕ → ℂ) where
  carrier := {b | ∃ d, ∀ k, ‖b k‖ ≤ d}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, fun k => norm_add_le_of_le (a k) (b k)⟩
  smul_mem' := fun c _ ⟨_, a⟩ => ⟨_, fun k => norm_mul_le_of_le (le_refl ‖c‖) (a k)⟩

variable {a b : ℕ → ℂ} {s : ℂ} (p : Nat.Primes)

theorem loc_add (h : a ∈ bounded) (k : b ∈ bounded) (l : 0 < s.re) : loc (a + b) p s = loc a p s + loc b p s := by
  have sum {a : ℕ → ℂ} : a ∈ bounded → Summable fun j : ℕ+ => a j / (j : ℕ) * (p : ℂ) ^ (-((j : ℕ) : ℂ) * s) := fun ⟨d, le⟩ =>
    (((summable_geometric_of_lt_one (norm_nonneg ((p : ℂ) ^ (-s))) (by
      rw [norm_natCast_cpow_of_pos p.2.pos]; exact Real.rpow_lt_one_of_one_lt_of_neg (mod_cast p.2.one_lt) (by simpa))).mul_left d).comp_injective
      PNat.coe_injective).of_norm_bounded fun j => norm_mul_le_of_le (by simpa using (div_le_self (by simp) (mod_cast j.2)).trans (le j))
        (by rw [neg_mul_comm, cpow_nat_mul, norm_pow])
  simp only [loc, Pi.add_apply, add_div, add_mul, (sum h).tsum_add (sum k)]

theorem loc_smul (c : ℂ) : loc (c • a) p s = c * loc a p s := by simp only [loc, ← tsum_mul_left, Pi.smul_apply, smul_eq_mul, mul_div_assoc, mul_assoc]

@[simp] theorem loc_zero : loc 0 p s = 0 := by simp [loc]

theorem loc_shift (τ : ℝ) : loc (fun k => a k * exp (τ * (k * Real.log p : ℝ) * I)) p s = loc a p (s - τ * I) := tsum_congr fun k => by
  simp only [cpow_def_of_ne_zero (Nat.cast_ne_zero.2 p.2.ne_zero)]
  rw [mul_div_right_comm, mul_assoc, ← exp_add]; push_cast; ring_nf

theorem differentiableAt_loc (h : a ∈ bounded) (l : 0 < s.re) : DifferentiableAt ℂ (loc a p) s :=
  (differentiableOn_loc p.2 fun j _ => h.choose_spec j).differentiableAt ((GaussianFoundations.HeckeCharacters₂.isOpen_re 0).mem_nhds l)

end SteinbergForms.Actual
