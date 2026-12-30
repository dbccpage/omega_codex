import Gln.GaussianModel.Ramanujan.Automorphic.Spectrum.TranslateAverages
import Gln.GaussianModel.Ramanujan.Automorphic.Volume.Reduction
import Gln.GaussianModel.Foundations.Ideles.SiteEquidistribution

noncomputable section
namespace RamanujanBound.Cusp.Spectrum
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement Topology Filter
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {V : Set (GA n E)}

theorem gap_or_near {t : Fin n → ℝ} (a : Antitone t) {T : ℝ} (p : 0 ≤ T) :
    (∃ k, 0 < k ∧ k < n ∧ ∀ i j : Fin n, i < k ∧ k ≤ j → T ≤ t i - t j) ∨ ∃ s, ∀ i, t i - s ∈ Set.Icc (-(n * T)) 0 := by
  obtain _ | n := n
  · simp
  refine or_iff_not_imp_left.2 fun h => ⟨t 0, fun i => ⟨?_, sub_nonpos.2 (a i.zero_le)⟩⟩
  suffices t 0 - t i ≤ i.1 * T by linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.2 i.2.le) p]
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    contrapose! h
    refine ⟨i + 1, by omega, by omega, fun j k ⟨l, m⟩ => ?_⟩
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_succ] at ih h
    linarith [@a j i.castSucc (Nat.le_of_lt_succ l), @a i.succ k m]

theorem eventually_round {W : Set (Adele E)} (m : W ∈ 𝓝 0) : ∀ᶠ s in atTop, ∀ x, ∃ a : E, (dilate E (-s)).1 * (algebraMap E (Adele E) a + x) ∈ W := by
  have : Tendsto (fun s => dilate E (-s)) atTop (fine E) := tendsto_comap_iff.2 <| (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop (Nat.cast_pos.2 (Module.finrank_pos (R := ℚ) (M := E))))).congr (by simp)
  filter_upwards [this.eventually (exists_round m)] with s h x
  obtain ⟨a, round, -⟩ := h 0
  exact ⟨-a (dilate E (-s) * x), by convert round (dilate E (-s) * x) using 1; simp [site]; ring⟩

theorem exists_core (m : V ∈ 𝓝 1) : ∃ K, IsCompact K ∧ ∀ g, (∃ γ z, ∃ k ∈ K, g = global γ * (centre z * k)) ∨
    ∀ (φ : Fn n E) ε, IsCusp φ → (∀ g, ∀ h ∈ V, ‖φ (g * h) - φ g‖ ≤ ε) → ‖φ g‖ ≤ ε := by
  obtain ⟨C, compact, red⟩ := reduction n E
  have near (k : Fin n) : ∀ᶠ x : Fin n × Fin n → Adele E in 𝓝 0, ∀ c ∈ C, c⁻¹ * unipotent k x.curry * c ∈ V :=
    compact.eventually_forall_of_forall_eventually fun c _ => Continuous.tendsto' (f := fun p : (_ → _) × GA n E => p.2⁻¹ * unipotent k p.1.curry * p.2)
      (by unfold Function.curry; fun_prop) _ _ (by simp [show Function.curry (0 : Fin n × Fin n → Adele E) = 0 from rfl]) m
  obtain ⟨I, -, W, w, near⟩ := mem_pi.1 (nhds_pi.ge (eventually_all.2 near))
  obtain ⟨T, high⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun i => eventually_round (w i))).exists_forall_of_atTop
  refine ⟨_, ((isCompact_pi_infinite fun _ => isCompact_Icc (a := -(n * T)) (b := 0)).image continuous_torus).mul compact, fun g => ?_⟩
  obtain ⟨γ, t, anti, c, mem, rfl⟩ := red g
  obtain ⟨k, a, b, gap⟩ | ⟨s, h⟩ := gap_or_near anti (high T le_rfl).1
  swap
  · refine .inl ⟨γ, dilate E s, _, ⟨_, ⟨fun i => t i - s, h, rfl⟩, c, mem, rfl⟩, ?_⟩
    rw [show centre (dilate E s) = torus E fun _ : Fin n => s from Units.ext rfl, ← mul_assoc (torus ..), ← torus_add]
    simp [Pi.add_def, mul_assoc]
  refine .inr fun φ ε cusp l => ?_
  rw [mul_assoc, cusp.1]
  have this (x : Fin n → Fin n → Adele E) : ‖φ (unipotent k x * (torus E t * c)) - φ (torus E t * c)‖ ≤ ε := by
    choose a round using fun i j => (high _ (le_max_left T (t i - t j))).2 (i, j) (x i j)
    have e : (torus E t)⁻¹ * (global (unipotent k a) * unipotent k x) * torus E t =
        unipotent k fun i j => (dilate E (-max T (t i - t j))).1 * (algebraMap E (Adele E) (a i j) + x i j) := by
      refine Units.ext (Matrix.ext fun i j => ?_)
      rw [map_unipotent, ← unipotent_add, conj_torus, unipotent_apply, unipotent_apply]
      split_ifs with p q q
      exacts [by omega, by simp [p], by simp [gap i j q], by simp]
    refine le_of_eq_of_le ?_ (l (torus E t * c) _ (near (a := fun p => _) (fun p _ => round p.1 p.2) ⟨k, b⟩ c mem))
    rw [← cusp.1 (unipotent k a) (unipotent k x * _)]
    unfold Function.curry
    simp only [← e]; group
  have := norm_integral_le_of_norm_le_const (μ := box n E) (.of_forall this)
  rw [integral_sub (integrable_comp _ (continuous_unipotent.mul_const _).measurable φ) (integrable_const _), cusp.2 k a b] at this
  simpa using this

theorem exists_cocompact {z : Idele E} (p : 0 < pos (z : Class E)) :
    ∃ K, IsCompact K ∧ ∀ y, ∃ (a : Eˣ) (m : ℤ), GaussianFoundations.Ideles.diag a * (z ^ m * y) ∈ K := by
  obtain ⟨C, c, h⟩ := exists_compact (K := E)
  refine ⟨_, ((isCompact_Icc (a := 0) (b := pos (z : Class E))).image continuous_realIdele).mul c, fun y => ?_⟩
  obtain ⟨m, l, -⟩ := existsUnique_add_zsmul_mem_Ioc p (pos (y : Class E)) 0
  obtain ⟨a, h⟩ := h ((realIdele E (pos (K := E) (z ^ m * y : Idele E)))⁻¹ * (z ^ m * y)) <| by
    rw [map_mul, map_inv, inorm_realIdele, ← inorm_eq_exp, inv_mul_cancel₀ (inorm_pos _).ne']
  exact ⟨a, m, _, ⟨pos (K := E) (z ^ m * y : Idele E), Set.Ioc_subset_Icc_self (by simpa [add_comm] using l), rfl⟩, _, h, by
    rw [mul_comm (GaussianFoundations.Ideles.diag a)]; group⟩

end RamanujanBound.Cusp.Spectrum
