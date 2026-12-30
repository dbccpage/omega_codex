import Gln.GaussianModel.Varieties.Statement
import Gln.GaussianModel.Varieties.Tate.MeanClassCycle
import Gln.GaussianModel.Varieties.Tate.Spectrum
import Gln.GaussianModel.Varieties.Tate.LieLFunction
import Gln.GaussianModel.Varieties.WeilCohomology.ClosedFields
import Gln.GaussianModel.Varieties.Transfer.Main

noncomputable section

namespace GaussianVarieties.Tate
open Filter Topology Setting Statement GaussianFoundations.Laurent MeasureTheory

section
variable [Setting] {γ : Germs F R} {σ : Z →* Qbar ≃+* Qbar} {T : EquivariantWeilCohomology γ modulus σ fun z => actOp z} {X : Factor}

theorem tate (lc : ∀ x, IsLocallyConstant (σ · x)) (sym : ∀ z, γ.IsSymmetry (σ z) (modulus z) (actOp z)) (test : CoordinatesAreTests T.toOfCycles X) : T.Tate X := by
  have one (g : G) : modulus (1, g) = 1 := Real.exp_zero
  have all {P : Z → Prop} : (∀ z, modulus z = 1 → P z) ↔ ∀ g, P (1, g) := ⟨fun h g => h _ (one g), fun h ⟨t, g⟩ e => (show t = 1 from (Real.exp_eq_one_iff _).1 e) ▸ h g⟩
  have mem {x} : x ∈ T.fixed X ↔ ∀ g, T.act (1, g) x = x := by simp only [EquivariantWeilCohomology.fixed, Submodule.mem_iInf, all]; rfl
  have move (g) (W : Cycle γ X) := (T.act_cl (1, g) W).2
  replace sym (g) := sym (1, g)
  simp only [one, actOp_inr] at move sym
  simp only [EquivariantWeilCohomology.Tate, all, actOp_inr]
  refine le_antisymm (fun x m => (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun f h => ?_)
    (Submodule.span_le.2 (by rintro _ ⟨W, -, h, rfl⟩; exact ⟨mem.2 fun g => by rw [← move, h], T.cl_mem W⟩))
  borelize G
  let μ : Measure G := .haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  have int (x) : Integrable (fun g : G => f (T.act (1, g⁻¹) x)) μ := ((T.continuous_dual X f x).comp (by fun_prop)).integrable_of_hasCompactSupport (.of_compactSpace _)
  let ℓ : Module.Dual ℂ (T.H X) := ⟨⟨fun x => ∫ g, f (T.act (1, g⁻¹) x) ∂μ, fun x y => by simpa using integral_add (int x) (int y)⟩, by simp [integral_const_mul]⟩
  have fix {x} (h : ∀ g, T.act (1, g) x = x) : ℓ x = f x := by simp [ℓ, h]
  have inv (g x) : ℓ (T.act (1, g) x) = ℓ x := (integral_mul_left_eq_self _ g).symm.trans (by simp [ℓ, ← AlgHom.mul_apply, ← map_mul])
  refine (fix (mem.1 m.1)).symm.trans ((iSup_le fun j => (T.span j).trans (Submodule.span_le.2 ?_) : _ ≤ ℓ.ker) m.2)
  rintro _ ⟨W, pt, -, rfl⟩
  suffices ∀ c : ℂ, ((c • ℓ) (T.cl W.problem)).re = 0 from Complex.ext (by simpa using this 1) (by simpa using this .I)
  intro c
  obtain ⟨_, _, _, o⟩ := exists_over
  obtain ⟨V, pt, e, k⟩ := test.exists_fixed (σ := σ.comp (.inr ..)) o faithful_galAction (fun x => (lc x).comp_continuous (.prodMk_right 1))
    (c • ℓ) W pt (fun g V a l => by
      simpa [actOp_inr, Blocks.vol, show X.blocks.units (1 : ℝ) = 1 from rfl] using (sym g).dim_move V a fun i => one_pos.trans_le (l i))
    (fun V h => have ⟨a₀, h⟩ := eventually_atTop.1 h; (γ.defect_move one_pos 1 a₀).mono fun a k g => by
      obtain ⟨grid, C, l, k⟩ := k _ _ _ (sym g) (by simp)
      exact actOp_inr g ▸ ((k _ V).trans_eq (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun b m => h b (l b m)))).antisymm γ.defect_nonneg)
    fun g V => congrArg (c * ·) ((congrArg ℓ (move g V)).trans (inv ..))
  rw [← k, LinearMap.smul_apply, fix fun g => (move g V).symm.trans (congrArg _ (e g)), (Submodule.mem_dualAnnihilator _).1 h _ (Submodule.subset_span ⟨V, pt, e, rfl⟩)]
  simp

theorem exists_counts (h : Statement.FrobeniusCountsPoints T) (X) {A : Type} [NormedRing A] [NormedAlgebra ℝ A] (ρ : G →* A) (c : Continuous ρ) :
    ∃ (N : ℕ) (g : ℕ → G), (∀ᶠ p : ℕ in atTop, p.Prime → T.Counts X p (.ofAdd (Real.log p), g p)) ∧ ∀ n (π : G →ₜ* Matrix (Fin n) (Fin n) ℂ), (∀ k ∈ ρ.ker, π k = 1) →
      ∃ F, GaussianFoundations.Statement.IsLFunction (fun p => π (g p)⁻¹) N (Module.finrank ℂ ↥(⨅ x, LinearMap.ker (π x - 1).toLin')) F :=
  have ⟨N, g, a, b⟩ := exists_classes ρ c (Q := fun x => (∃ z, modulus z = x.1 ∧ Fixes z x.2) ∧ ∀ z, modulus z = x.1 → Fixes z x.2 → T.Counts X x.1 z)
    (GaussianFoundations.Integers.likely_iff.2 (h X))
  ⟨N, g, a.mono fun _ a i => have ⟨_, q, f⟩ := a i; q.2 _ (Real.exp_log (Nat.cast_pos.2 i.pos)) f, b⟩

theorem theorem3 (lc : ∀ x, IsLocallyConstant (σ · x)) (sym : ∀ z, γ.IsSymmetry (σ z) (modulus z) (actOp z)) (test : ∀ X, CoordinatesAreTests T.toOfCycles X)
    (h : Statement.FrobeniusCountsPoints T) : Statement.TateAndRiemannHypothesis T := fun X => ⟨tate lc sym (test X), fun θ k j =>
  have ⟨_, _, _, ρ, c, H⟩ := EquivariantWeilCohomology.exists_riemann T X j
  have ⟨N, g, a, b⟩ := exists_counts h X ρ c
  H N g a b θ k⟩

end

theorem hasseWeil (h : Theorems) : HasseWeil := fun d c S s => by
  obtain ⟨_, γ, σ, T, -, -, two, three⟩ := h
  obtain ⟨X, rfl, pts⟩ := Count.exists_points s
  obtain ⟨-, g, C, -⟩ := exists_counts two X (1 : G →* ℝ) continuous_const
  have log {p : ℕ} (i : p.Prime) : modulus (.ofAdd (Real.log p), g p) = p := Real.exp_log (Nat.cast_pos.2 i.pos)
  obtain ⟨N, r, h⟩ := (((Set.finite_Iic (2 * X.d)).eventually_all.2 fun j _ => (three X).2 _ (C.mono fun p h i => ⟨log i, h i⟩) j).and
    (eventually_forall_ge_atTop.2 (C.and pts))).exists
  refine ⟨N, fun j p => if j ≤ 2 * X.d then T.spec X j (.ofAdd (Real.log p), g p) else 0, fun j => ?_, fun p l i => ⟨fun j a m => ?_, fun K _ _ m e => ?_⟩⟩
  · by_cases l : j ≤ 2 * X.d <;> simp only [l, ite_true, ite_false]
    exacts [⟨_, r j l⟩, ⟨0, fun _ => 1, differentiableOn_const _, by simp, by simp [hasProd_one]⟩]
  · exact log i ▸ EquivariantWeilCohomology.norm_spec (T := T) (X := X) (by beta_reduce at m; split_ifs at m <;> simp_all)
  have := Fact.mk i
  have := Fintype.ofFinite K
  have := charP_of_card_eq_prime_pow (Fintype.card_eq_nat_card.trans e)
  rw [← (h p l).2, (h p l).1 i K m e]
  exact Finset.sum_congr rfl fun j k => by simp only [T.trace_pow, Finset.mem_range_succ_iff.1 k, ite_true, GaussianCohomology.Weil.powerSum]

end GaussianVarieties.Tate
