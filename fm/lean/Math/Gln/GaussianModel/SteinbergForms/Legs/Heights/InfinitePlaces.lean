import Gln.GaussianModel.SteinbergForms.Legs.Heights.ReductionsAtInfinity
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Galois.Main
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.FormalMaps

noncomputable section
namespace SteinbergForms.Legs.Heights
open Abelian MvPowerSeries Filter Matrix

variable {V ι : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] {C D : ℝ} {f g : MvPowerSeries ι ℂ}

def Grows (C : ℝ) (f : MvPowerSeries ι ℂ) : Prop := ∃ g, Differentiable ℂ g ∧ taylor g = f ∧ ∀ z, ‖g z‖ ≤ Real.exp (C * (1 + ‖z‖ ^ 2))

theorem Grows.mono (l : C ≤ D) : Grows C f → Grows D f | ⟨g, d, t, b⟩ => ⟨g, d, t, fun z => by grw [b, l]⟩

theorem Grows.mul : Grows C f → Grows D g → Grows (C + D) (f * g)
  | ⟨_, d, t, b⟩, ⟨_, e, u, c⟩ => ⟨_, d.mul e, by rw [taylor_mul d e, t, u], fun z => by grw [Pi.mul_apply, norm_mul, b, c, add_mul, Real.exp_add]⟩

theorem Grows.sum_le (h : Grows C f) (c : 0 ≤ C) {R : ℝ} (r : 1 ≤ R) (S : Finset (ι →₀ ℕ)) :
    ∑ d ∈ S, ‖coeff d f‖ * R ^ d.degree ≤ 2 ^ Fintype.card ι * Real.exp (5 * C * R ^ 2) := by
  classical
  obtain ⟨g, diff, rfl, b⟩ := h
  have key (d : ι →₀ ℕ) : ‖coeff d (taylor g)‖ * R ^ d.degree ≤ (∏ i, (1 / 2) ^ d i) * Real.exp (5 * C * R ^ 2) := by
    have := norm_coeff_taylor_le diff (r := fun _ => 2 * R) (fun _ => by dsimp; positivity) (c := Real.exp (5 * C * R ^ 2)) (fun z l => by
      grw [b, (pi_norm_le_iff_of_nonneg (by positivity)).2 l]; gcongr 1; nlinarith [one_le_pow₀ (n := 2) r]) d
    grw [← this, mul_left_comm, ← Finset.prod_mul_distrib]
    simp only [← mul_pow, Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]; simp
  grw [Finset.sum_le_sum fun d _ => key d, ← Finset.sum_mul]
  gcongr
  calc _ = ∑ d ∈ S.image fun d : ι →₀ ℕ => ⇑d, ∏ i, (1 / 2 : ℝ) ^ d i := by rw [Finset.sum_image DFunLike.coe_injective.injOn]
    _ ≤ ∑ d ∈ Fintype.piFinset fun i => Finset.range (S.sup (· i) + 1), ∏ i, (1 / 2 : ℝ) ^ d i := by
      gcongr; exact Finset.image_subset_iff.2 fun d m => Fintype.mem_piFinset.2 fun i => Finset.mem_range_succ_iff.2 (Finset.le_sup (f := fun d : ι →₀ ℕ => d i) m)
    _ ≤ ∏ _ : ι, 2 := by rw [← Finset.prod_univ_sum]; gcongr; exact sum_geometric_two_le _
    _ = _ := by simp

theorem exists_toC_comp_eq (e : Qbar →+* ℂ) : ∃ σ : Qbar →+* Qbar, toC.comp σ = e := by
  let _ := toC.toAlgebra
  have : IsAlgClosure ℚ Qbar := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  exact ⟨e.toRatAlgHom.restrictNormal Qbar, RingHom.ext (e.toRatAlgHom.restrictNormal_commutes Qbar)⟩

variable {A : Torus V ι} {Λ : Submodule ℤ V} [Λ.IsLattice ℚ] {H : Matrix ι ι ℂ} {F : V → MvPowerSeries ι Qbar}

theorem exists_grows (h : H.IsHermitian) (m : F ∈ A.Θ Λ H) (a) (P : Matrix ι ι ℂ) : ∃ C, Grows C ((Germ.ofMatrix P).pull ((F a).map toC)) := by
  obtain ⟨f, m, j⟩ := Torus.mem_Θ.1 m
  obtain ⟨c, b⟩ := Torus.exists_norm_le h m
  have d : Differentiable ℂ (shift H (A.emb a) f) := by have := m.1; rw [funext (shift_apply H _ f)]; simp only [herm, mulVec, dotProduct]; fun_prop
  have lin (P : Matrix ι ι ℂ) : ∃ c > 0, ∀ z, ‖P *ᵥ z‖ ≤ c * ‖z‖ := P.mulVecLin.toContinuousLinearMap.bound
  obtain ⟨p, p0, x⟩ := lin P
  obtain ⟨q, q0, y⟩ := lin H
  refine ⟨|c| + Real.pi / 2 * (Fintype.card ι * q * p ^ 2), fun z => shift H (A.emb a) f (P *ᵥ z), d.comp P.mulVecLin.toContinuousLinearMap.differentiable,
    by rw [taylor_linear d, j]; rfl, fun z => ?_⟩
  have l : (herm H (P *ᵥ z) (P *ᵥ z)).re ≤ ∑ _ : ι, p * ‖z‖ * (q * (p * ‖z‖)) := (Complex.re_le_norm _).trans <| norm_sum_le_of_le _ fun i _ => by
    grw [norm_mul, Pi.star_apply, norm_star, norm_le_pi_norm _ i, norm_le_pi_norm _ i, y, x, x]
  have := b (P *ᵥ z + A.emb a)
  rw [← norm_shift h, weight, ← le_div_iff₀ (Real.exp_pos _)] at this
  grw [this, show c / _ ≤ Real.exp |c| / _ from div_le_div_of_nonneg_right (by linarith [le_abs_self c, Real.add_one_le_exp |c|]) (Real.exp_pos _).le,
    ← Real.exp_sub, neg_div, neg_mul, sub_neg_eq_add, l, add_mul]
  gcongr Real.exp (?_ + ?_)
  · exact le_mul_of_one_le_right (abs_nonneg c) (by simp)
  grw [← show ‖z‖ ^ 2 ≤ 1 + ‖z‖ ^ 2 by simp]; apply le_of_eq; simp; ring

theorem eventually_grows [A.Algebraic] (h : A.Ample Λ H) (m : F ∈ A.Θ Λ H) (a) (P : Matrix ι ι Qbar) :
    ∀ᶠ C in atTop, ∀ e : Qbar →+* ℂ, Grows C (((Germ.ofMatrix P).pull (F a)).map e) := by
  have one (e : Qbar →+* ℂ) : ∃ C, Grows C ((Germ.ofMatrix (P.map e)).pull ((F a).map e)) := by
    obtain ⟨σ, rfl⟩ := exists_toC_comp_eq e
    obtain ⟨B, L, _, _, ⟨c⟩⟩ := A.exists_conjugate Λ σ
    obtain ⟨G, g, k⟩ := c.exists_section h F m
    obtain ⟨b, e⟩ := L.mkQ_surjective (c.addr (Λ.mkQ a))
    obtain ⟨n, p, o⟩ := c.const_pow H a b
    have z : c.const H a b ≠ 0 := fun z => by simp [z, p.ne'] at o
    simpa [k a b e.symm, z] using exists_grows (c.ample h).posDef.1 (Submodule.smul_mem _ (c.const H a b)⁻¹ g) b (P.map (toC.comp σ))
  obtain ⟨K₀, k⟩ := Torus.overNumberField h m a
  obtain ⟨K, l, p⟩ := ((eventually_ge_atTop K₀).and (eventually_all.2 fun i => eventually_all.2 fun j => eventually_mem (P i j))).exists
  filter_upwards [(Set.toFinite (.range fun e : Qbar →+* ℂ => e.comp (fld K).subtype)).eventually_all
    (p := fun u C => ∃ e : Qbar →+* ℂ, e.comp (fld K).subtype = u ∧ Grows C ((Germ.ofMatrix (P.map e)).pull ((F a).map e))).2
    fun u ⟨e, x⟩ => (one e).elim fun C g => (eventually_ge_atTop C).mono fun _ l => ⟨e, x, g.mono l⟩] with C c e
  obtain ⟨u, x, g⟩ := c _ ⟨e, rfl⟩
  rw [Germ.map_pull, Germ.map_ofMatrix]
  rwa [show P.map e = P.map u from Matrix.ext fun i j => congr($x.symm ⟨_, p i j⟩),
    show (F a).map e = (F a).map u from MvPowerSeries.ext fun d => congr($x.symm ⟨_, fld_mono l (k d)⟩)]

end SteinbergForms.Legs.Heights
