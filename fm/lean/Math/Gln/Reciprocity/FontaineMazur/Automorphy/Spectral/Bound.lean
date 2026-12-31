import Gln.Reciprocity.FontaineMazur.Automorphy.Spectral.Periodic
import Gln.Reciprocity.FontaineMazur.Automorphy.Spectral.Forms

open MeasureTheory Filter Topology Set
open scoped ComplexConjugate

namespace FontaineMazurTheory.Automorphy.Spectral

variable {K : Type} [Field K] [NumberField K] {n k N Y W Q m j : ℕ} {C M Λ δ Z : ℝ} {F F' : G K n → ℂ}
  {T H H' : (G K n → ℂ) → G K n → ℂ} {σ ν : Measure (G K n)} {a : ℝ → G K n} {z : G K n}

theorem IsConvolution.periodic (h : IsConvolution C T) (hF : IsPeriodic z F) : IsPeriodic z (T F) :=
  ⟨fun γ => h.invariant (hF.1 γ), h.invariant hF.2⟩

theorem IsConvolution.constantTerm_comm (h : IsConvolution C T) (hF : Bounded F) (k : ℕ) :
    constantTerm k (T F) = T (constantTerm k F) :=
  (h.integral _ (Facts.measurable_radical k) hF).symm

protected theorem Bounded.constantTerm (hF : Bounded F) (k : ℕ) : Bounded (constantTerm k F) :=
  hF.integral _ (Facts.measurable_radical k).mul_const fun _ => by fun_prop

private theorem constantTerm_le (h : ∀ g, ‖F g‖ ≤ M) (k g) : ‖constantTerm k F g‖ ≤ M :=
  (norm_integral_le_of_norm_le_const (.of_forall fun _ => h _)).trans (by simp)

private theorem oscillation_difference (h : HasOscillation Y (m + 1) M F) (hY : 0 < Y) (hQ : 0 < Q) {u} (hu : u ∈ near K n (Y * Q)) :
    HasOscillation Y m (M / Q) fun g => F (g * u) - F g := by
  refine Facts.oscillation_mono (h.2 u (near_anti (dvd_mul_right ..) (by positivity) hu)) le_rfl ?_
  have := mul_le_mul_of_nonneg_right hu.2 ((norm_nonneg _).trans (h.1 1))
  rw [le_div_iff₀ (by positivity)]
  push_cast at this; linarith

namespace IsSmoothing

variable (hσ : IsSmoothing N Y m σ)
include hσ

theorem isConvolution : IsConvolution 1 (mean σ) := have := hσ.1; isConvolution_mean σ

theorem bound (h : ∀ g, ‖F g‖ ≤ M) (g) : ‖mean σ F g‖ ≤ M := (hσ.isConvolution.bound h g).trans_eq (one_mul M)

theorem level (h : Level N F) : Level N (mean σ F) := fun r hr fin g =>
  integral_congr_ae <| hσ.support.mono fun u hu => by
    beta_reduce; rw [mul_assoc, Facts.comm hu.1 fin, ← mul_assoc, h r hr fin]

theorem comm (h : IsCombination {r | displacement r = 0} C T) (hF : Bounded F) : mean σ (T F) = T (mean σ F) :=
  have := hσ.1
  h.mean_comm (hσ.support.mono fun _ hu _ => Facts.comm hu.1) hF

theorem norm_le (two : 2 ≤ N) (hT : IsConvolution Λ T) {η : ℝ} (hη : 0 ≤ η)
    (small : ∀ F M, IsAutomorphic F → Continuous F → Level N F → (∀ g, ‖F g‖ ≤ M) → ∀ g, ‖T (mean σ F) g‖ ≤ η * M)
    (aut : IsAutomorphic F) (osc : HasOscillation N j M F) (g) : ‖T F g‖ ≤ (2 * η + Λ / N ^ j) * M := by
  have := hσ.1
  have pos : 0 < N := by omega
  induction j generalizing F M with
  | zero => rw [pow_zero, div_one]; linarith [hT.bound osc g, mul_nonneg hη ((norm_nonneg _).trans (osc g))]
  | succ j ih =>
    have hF : Bounded F := ⟨Facts.continuous_of_oscillation osc pos, _, osc.1⟩
    have int (g) := hF.integrable_comp σ (measurable_const_mul g)
    have rest := Facts.oscillation_integral (fun g => (int g).sub' (integrable_const (F g)))
      (hσ.support.mono fun u hu => oscillation_difference osc pos pos (sq N ▸ hu.2.1))
    simp only [integral_sub (int _) (integrable_const _), integral_const, probReal_univ, one_smul] at rest
    have h1 := ih (F := fun g => mean σ F g - F g) (fun γ g => by simp only [hσ.isConvolution.invariant (aut γ), aut γ]) rest
    have h2 := small F M aut hF.1 (Facts.level_of_oscillation osc) osc.1 g
    have e := congrFun (hT.add hF ((hσ.isConvolution.bounded hF).sub hF)) g
    rw [show F + (fun g => mean σ F g - F g) = mean σ F from add_sub_cancel F _] at e
    have h3 : η * (M / N) ≤ η * (M / 2) := by have := (norm_nonneg _).trans (osc.1 g); gcongr; exact_mod_cast two
    grw [eq_sub_of_add_eq e.symm, norm_sub_le, h1, h2]
    linear_combination 2 * h3

end IsSmoothing

theorem IsHecke.isConvolution (h : IsHecke N Λ H) : IsConvolution Λ H := h.1.isConvolution

theorem IsHecke.mean_comm (h : IsHecke N Λ H) (hσ : IsSmoothing N Y m σ) (hF : Bounded F) : mean σ (H F) = H (mean σ F) :=
  hσ.comm (h.1.mono (fun _ => And.left) le_rfl) hF

structure Admissible (N : ℕ) (z : G K n) (F : G K n → ℂ) : Prop where
  bounded : Bounded F
  periodic : IsPeriodic z F
  level : Level N F

theorem Admissible.hecke (hF : Admissible N z F) (h : IsHecke N Λ H) : Admissible N z (H F) :=
  ⟨h.isConvolution.bounded hF.1, h.isConvolution.periodic hF.2, h.level hF.3⟩

theorem Admissible.smooth (hF : Admissible N z F) (h : IsSmoothing N Y m σ) : Admissible N z (mean σ F) :=
  ⟨h.isConvolution.bounded hF.1, h.isConvolution.periodic hF.2, h.level hF.3⟩

theorem IsInvariant.swap (inv : IsInvariant z ν) (hF : Admissible N z F) (hF' : Admissible N z F') (u) :
    ∫ g, F g * conj (F' (g * u⁻¹)) ∂ν = ∫ g, F (g * u) * conj (F' g) ∂ν := by
  simpa using (inv _ (hF.1.mul (hF'.1.star.comp (continuous_mul_const u⁻¹)))
    (hF.2.comp₂ (hF'.2.translate u⁻¹) (· * conj ·)) u).symm

theorem IsAdjoint.integral_eq [IsFiniteMeasure ν] (adj : IsAdjoint N H H') (h : IsHecke N Λ H) (h' : IsHecke N Λ H')
    (inv : IsInvariant z ν) (hF : Admissible N z F) (hF' : Admissible N z F') :
    ∫ g, H F g * conj (F' g) ∂ν = ∫ g, F g * conj (H' F' g) ∂ν := by
  have coeff {H} {F F' : G K n → ℂ} (h : IsHecke N Λ H) (hF : Bounded F) (hF' : Bounded F') :
      H (fun u => ∫ g, F (g * u) * conj (F' g) ∂ν) 1 = ∫ g, H F g * conj (F' g) ∂ν := by
    obtain ⟨ι, s, w, r, -, -, rfl⟩ := h.1
    simp only [one_mul, Finset.sum_mul, mul_assoc, ← integral_const_mul]
    exact (integral_finsetSum _ fun i _ => (((hF.comp (continuous_mul_const _)).mul hF'.star).integrable ν).const_mul _).symm
  rw [← coeff h hF.1 hF'.1, adj _ (fun u l d g => by simp only [← mul_assoc, hF.3 u l d])
    fun u l d g => by simp only [← inv.swap hF hF', inv_inv, ← mul_assoc, hF'.3 u l d]]
  simp only [← inv.swap hF hF', inv_inv, ← integral_conj, map_mul, Complex.conj_conj, mul_comm (conj (F _))]
  simp only [coeff h' hF'.1 hF.1, ← integral_conj, map_mul, Complex.conj_conj, mul_comm (F _)]

structure SmallOnPieces (Y m : ℕ) (δ : ℝ) (H : (G K n → ℂ) → G K n → ℂ) : Prop where
  constant : ∀ k, 0 < k → k < n → ∀ F M, IsParabolic k F → HasOscillation Y m M F → ∀ g, ‖H F g‖ ≤ δ * M
  cusp : ∀ β φ, HasComplexity Y m β → IsForm Y β φ → ∀ g, ‖H φ g‖ ≤ δ * ‖φ g‖

structure Setting (N Y W m j : ℕ) (Λ δ : ℝ) (a : ℝ → G K n) (σ : Measure (G K n)) (H H' : (G K n → ℂ) → G K n → ℂ) : Prop where
  pos : 0 < Y
  pos' : 0 < W
  dvd : N ∣ Y
  one_le : 1 ≤ Λ
  le : ((Y : ℝ) ^ j)⁻¹ ≤ δ
  ray : IsRay a
  dichotomy : ∀ g, IsUnstable Y j ((Y : ℝ) ^ j)⁻¹ g ∨ ∃ γ t, ∃ y ∈ ball K n W, g = rat K γ * (a t * y)
  smoothing : IsSmoothing N Y (m * j + m + j + 1) σ
  hecke : IsHecke N Λ H
  hecke' : IsHecke N Λ H'
  adjoint : IsAdjoint N H H'
  small : SmallOnPieces Y m δ H

namespace Setting

variable (S : Setting N Y W m j Λ δ a σ H H')
include S

theorem delta_pos : 0 < δ := lt_of_lt_of_le (by have := S.pos; positivity) S.le

theorem div_le (hM : 0 ≤ M) : M / Y ^ j ≤ δ * M := by grw [div_eq_inv_mul, S.le]

theorem constant (hF : Admissible N z F) (h0 : 0 < k) (lt : k < n) (le : ∀ g, ‖constantTerm k F g‖ ≤ M) (g) :
    ‖constantTerm k (H (mean σ F)) g‖ ≤ δ * M := by
  have hS := hF.smooth S.smoothing
  rw [S.hecke.isConvolution.constantTerm_comm hS.1]
  refine S.small.constant k h0 lt _ M (Facts.isParabolic hS.2.1 hS.1.1 k) ?_ g
  rw [S.smoothing.isConvolution.constantTerm_comm hF.1]
  exact Facts.oscillation_mono (S.smoothing.osc (hF.1.constantTerm k).1
    (fun u l d g => by simp only [constantTerm, ← mul_assoc, hF.3 u l d]) le) (by omega) le_rfl

theorem constant' (hF : Admissible N z F) (h0 : 0 < k) (lt : k < n) (le : ∀ g, ‖constantTerm k F g‖ ≤ M) (g) :
    ‖constantTerm k (H' (H (mean σ F))) g‖ ≤ δ * (Λ * (Λ * M)) := by
  rw [S.hecke'.isConvolution.constantTerm_comm ((hF.smooth S.smoothing).hecke S.hecke).1, mul_left_comm]
  exact S.hecke'.isConvolution.bound (S.constant hF h0 lt fun g =>
    (le g).trans (le_mul_of_one_le_left ((norm_nonneg _).trans (le g)) S.one_le)) g

theorem osc (hF : Admissible N z F) (le : ∀ g, ‖F g‖ ≤ M) : HasOscillation Y (m * j + m + j + 1) (Λ * M) (H (mean σ F)) :=
  S.hecke.mean_comm S.smoothing hF.1 ▸
    S.smoothing.osc (hF.hecke S.hecke).1.1 (hF.hecke S.hecke).3 (S.hecke.isConvolution.bound le)

theorem hasOscillation_comp_mean (hF : Admissible N z F) (le : ∀ g, ‖F g‖ ≤ M) :
    HasOscillation Y (m * j + m + j + 1) (Λ * (Λ * M)) (H' (H (mean σ F))) := by
  have h := hF.hecke S.hecke
  rw [← S.hecke.mean_comm S.smoothing hF.1, ← S.hecke'.mean_comm S.smoothing h.1]
  exact S.smoothing.osc (h.hecke S.hecke').1.1 (h.hecke S.hecke').3
    (S.hecke'.isConvolution.bound (S.hecke.isConvolution.bound le))

theorem unstable {g} (hg : IsUnstable Y j ((Y : ℝ) ^ j)⁻¹ g) (aut : IsAutomorphic F) (osc : HasOscillation Y (m * j + m + j + 1) M F)
    (le : ∀ k, 0 < k → k < n → ∀ y, ‖constantTerm k F y‖ ≤ δ * M) : ‖F g‖ ≤ 2 * δ * M := by
  obtain ⟨k, h0, lt, y, h⟩ := hg
  linarith [h F M aut (Facts.oscillation_mono osc (by omega) le_rfl), le k h0 lt y, norm_sub_norm_le (F g) (constantTerm k F y),
    mul_le_mul_of_nonneg_right S.le ((norm_nonneg _).trans (osc.1 g))]

theorem exists_net (hZ : 0 < Z) : ∃ s : Finset (G K n), ∀ F, Admissible N (a Z) F → ∀ M, (∀ g, ‖F g‖ ≤ M) →
    ∀ g, ∃ y ∈ s, ‖H' (H (mean σ F)) g‖ ≤ 2 * δ * Λ ^ 2 * M + ‖H' (H (mean σ F)) y‖ := by
  classical
  have hY := S.pos
  obtain ⟨s, -, cover⟩ := (((isCompact_Icc (a := 0) (b := Z)).image S.ray.continuous).mul
    (isCompact_ball S.pos')).elim_nhds_subcover (fun y => (y⁻¹ * ·) ⁻¹' near K n (Y * Y ^ j)) fun y _ =>
    (continuous_const_mul _).tendsto' _ _ (inv_mul_cancel y) (near_mem_nhds (by positivity))
  refine ⟨insert 1 s, fun F hF M le g => ?_⟩
  have per := (((hF.smooth S.smoothing).hecke S.hecke).hecke S.hecke').2
  have osc := S.hasOscillation_comp_mean hF le
  rcases S.dichotomy g with hg | ⟨γ, t, x, hx, rfl⟩
  · refine ⟨1, by simp, le_add_of_le_of_nonneg ?_ (norm_nonneg _)⟩
    linarith [S.unstable hg per.1 osc fun k h0 lt => S.constant' hF h0 lt (constantTerm_le le k)]
  generalize H' (H (mean σ F)) = A at per osc
  obtain ⟨t', mem, e⟩ := Function.Periodic.exists_mem_Ico₀ (f := fun t => A (a t * x))
    (fun t => by simp only [add_comm t, S.ray.add, mul_assoc, per.2]) hZ t
  obtain ⟨y, hy, close⟩ := mem_iUnion₂.1 (cover (mul_mem_mul (mem_image_of_mem a (Ico_subset_Icc_self mem)) hx))
  have h := (HasOscillation.norm_le (oscillation_difference osc hY (by positivity) close) y).trans
    (Nat.cast_pow (α := ℝ) Y j ▸ S.div_le ((norm_nonneg _).trans (osc.1 1)))
  rw [mul_inv_cancel_left] at h
  refine ⟨y, by simp [hy], ?_⟩
  rw [per.1, e]
  linarith [norm_sub_norm_le (A (a t' * x)) (A y), norm_nonneg (A (a t' * x) - A y)]

theorem eq_zero (hF : Admissible N z F) {c : ℂ} (big : δ * Λ ^ 2 < ‖c‖) (e : H' (H (mean σ F)) = c • F)
    (hecke : ∀ v, ¬Divides v N → ∀ t, ∃ c : ℂ, heckeAt v t F = c • F)
    (central : ∀ z : (Adele K)ˣ, ∃ c : ℂ, ∀ g, F (Matrix.GeneralLinearGroup.scalar (Fin n) z * g) = c * F g) : F = 0 := by
  have hδ := S.delta_pos
  have pos : 0 < ‖c‖ := lt_of_le_of_lt (by positivity) big
  have zero {F : G K n → ℂ} (h : Bounded F) (le : ∀ M, (∀ g, ‖F g‖ ≤ M) → ∀ g, ‖c * F g‖ ≤ δ * (Λ * (Λ * M))) : F = 0 :=
    h.eq_zero (by positivity) ((div_lt_one pos).2 big) fun M hM g => by
      rw [div_mul_eq_mul_div, le_div_iff₀' pos, ← norm_mul]; linarith [le M hM g]
  choose! β hβ using fun v hv => exists_isEigenAt (F := F)
    (fun k hk => hF.3 _ (Facts.hasLevel_single hv hk) (Facts.displacement_single v k)) (hecke v hv)
  have form : IsForm Y β F := by
    refine ⟨hF.1.1, hF.2.1, fun k h0 lt => zero (hF.1.constantTerm k) fun M le g => ?_,
      fun z => hF.1.exists_unitary (central z).choose_spec,
      fun v hv => hβ v fun h => hv (Ideal.mem_of_dvd _ (Nat.cast_dvd_cast S.dvd) h)⟩
    simpa only [e, constantTerm, Pi.smul_apply, smul_eq_mul, integral_const_mul] using S.constant' hF h0 lt le g
  refine zero hF.1 fun M le g => ?_
  have hM := (norm_nonneg _).trans (le g)
  have hΛ := S.hecke.isConvolution.nonneg
  by_cases h : HasComplexity Y m β
  · rw [← smul_eq_mul, ← Pi.smul_apply, ← e, ← S.hecke.mean_comm S.smoothing hF.1, mul_left_comm]
    exact S.hecke'.isConvolution.bound (S.smoothing.bound fun g => (S.small.cusp β F h form g).trans
      (mul_le_mul_of_nonneg_left ((le g).trans (le_mul_of_one_le_left hM S.one_le)) hδ.le)) g
  · have osc := e ▸ S.hasOscillation_comp_mean hF le
    exact (norm_le_of_not_hasComplexity S.pos h j (isForm_const_mul form hF.1 c)
      (Facts.oscillation_mono osc (by omega) le_rfl) g).trans (S.div_le (by positivity))

theorem integral_le [IsProbabilityMeasure ν] (hZ : 0 < Z) (inv : IsInvariant (a Z) ν) (hF : Admissible N (a Z) F)
    (le : ∀ g, ‖F g‖ ≤ 1) : ∫ g, ‖H (mean σ F) g‖ ^ 2 ∂ν ≤ 3 * δ * Λ ^ 2 := by
  have pos : 0 < δ * Λ ^ 2 := by have := S.delta_pos; have := S.one_le; positivity
  have hσ := S.smoothing
  have := hσ.1; have := hσ.2
  let V : Submodule ℂ (G K n → ℂ) :=
    { carrier := {F | (∀ γ g, F (rat K γ * g) = F g) ∧ (∀ g, F (a Z * g) = F g) ∧ Level N F}
      zero_mem' := by simp [Level]
      add_mem' := by simp +contextual [Level]
      smul_mem' := by simp +contextual [Level] }
  have closed : IsClosed (V : Set (G K n → ℂ)) := by
    refine IsClosed.and ?_ (IsClosed.and ?_ ?_) <;> simp only [Level, setOf_forall] <;>
      repeat first | exact isClosed_eq (continuous_apply _) (continuous_apply _) | refine isClosed_iInter fun _ => ?_
  have adm {F} (h : F ∈ V) (b : Bounded F) : Admissible N (a Z) F := ⟨b, ⟨h.1, h.2.1⟩, h.2.2⟩
  have mem {F} (h : Admissible N (a Z) F) : F ∈ V := ⟨h.2.1, h.2.2, h.3⟩
  let T : (Σ v : {v : Place K // ¬Divides v N}, GL (Fin n) (v.1.adicCompletion K)) ⊕ (Adele K)ˣ → (G K n → ℂ) → G K n → ℂ :=
    Sum.elim (fun t => heckeAt t.1.1 t.2) fun z F g => F (Matrix.GeneralLinearGroup.scalar (Fin n) z * g)
  have hT : ∀ i, ∃ C, IsConvolution C (T i)
    | .inl t => (isCombination_heckeAt _ t.2).imp fun _ h => h.isConvolution
    | .inr z => ⟨_, IsCombination.isConvolution (S := univ) ⟨Unit, .univ, fun _ => 1,
      fun _ => Matrix.GeneralLinearGroup.scalar (Fin n) z, fun _ _ => trivial, le_rfl,
      by simp [T, Matrix.GeneralLinearGroup.scalar_commute]⟩⟩
  have hA := S.hecke'.isConvolution.comp (S.hecke.isConvolution.comp hσ.isConvolution)
  have adj {F F'} (h : Admissible N (a Z) F) (h' : Admissible N (a Z) F') :=
    S.adjoint.integral_eq S.hecke S.hecke' inv h ((h'.smooth hσ).hecke S.hecke)
  obtain ⟨s, net⟩ := S.exists_net hZ
  refine le_trans ?_ (hA.norm_integral_le V closed ν (fun F h b => mem ((((adm h b).smooth hσ).hecke S.hecke).hecke S.hecke'))
    T hT (fun i F h b => mem ⟨(hT i).choose_spec.bounded b, (hT i).choose_spec.periodic (adm h b).2, ?_⟩) ?_ ?_ ?_
    (ε := 2 * δ * Λ ^ 2) (by linarith) (by linarith) s (fun F h c M le => net F (adm h ⟨c, M, le⟩) M le)
    (fun c F h b big e eigen => S.eq_zero (adm h b) (by linarith) e (fun v hv t => eigen (.inl ⟨⟨v, hv⟩, t⟩))
      fun z => (eigen (.inr z)).imp fun _ => congrFun) (mem hF) hF.1.1 le (hF.smooth hσ).1.1 (hσ.bound le))
  · simp only [← adj (hF.smooth hσ) hF, Complex.mul_conj, ← Complex.sq_norm, integral_complex_ofReal, Complex.norm_real]
    exact le_abs_self _
  · rcases i with t | z
    · exact Facts.level_heckeAt t.1.2 _ h.2.2
    · exact fun u l d g => by simp only [T, Sum.elim_inr, ← mul_assoc, h.2.2 u l d]
  · rintro i (t | z) F h
    · rcases i with s | z
      · exact Facts.heckeAt_comm s.1.2 t.1.2 _ _ h.2.2
      · exact (funext ((hT (.inl t)).choose_spec.left _ F)).symm
    · exact funext ((hT i).choose_spec.left _ F)
  · rintro (t | z) F h b
    · simp only [T, Sum.elim_inl]
      rw [hσ.comm (isCombination_heckeAt _ _).choose_spec b, S.hecke.comm _ t.1.2 _ (hσ.level h.2.2),
        S.hecke'.comm _ t.1.2 _ (S.hecke.level (hσ.level h.2.2))]
    · exact funext (hA.left _ F)
  · intro F h F' h' b b'
    have h := adm h b; have h' := adm h' b'
    rw [← adj h' h, ← S.hecke.mean_comm hσ b, integral_mean_symm σ ν (h.hecke S.hecke).1 (h'.hecke S.hecke).1
      (inv.swap (h'.hecke S.hecke) (h.hecke S.hecke)), S.hecke.mean_comm hσ b']
    simpa only [← integral_conj, map_mul, Complex.conj_conj, mul_comm (conj _)] using congrArg conj (adj h h')

theorem norm_le_periodic [IsProbabilityMeasure ν] (hZ : 0 < Z) (inv : IsInvariant (a Z) ν) {V : ℝ} (hV : 1 ≤ V)
    (mass : ∀ F η, Bounded F → IsAutomorphic F → (∀ u ∈ near K n (W ^ 3), η ≤ ‖F u‖ ^ 2) → η ≤ V * ∫ g, ‖F g‖ ^ 2 ∂ν)
    (hQ : 0 < Q) (dvd : Y * Q ∣ W) (hδ : δ ≤ (3 * V * Q ^ 2)⁻¹) (hF : Admissible N (a Z) F) (le : ∀ g, ‖F g‖ ≤ 1) (g) :
    ‖H (mean σ F) g‖ ≤ 2 * (Λ / Q) := by
  have adm := (hF.smooth S.smoothing).hecke S.hecke
  have osc := mul_one Λ ▸ S.osc hF le
  have sq := S.integral_le hZ inv hF le
  have hΛ := S.one_le
  have one : (1 : ℝ) ≤ Q := mod_cast hQ
  rcases S.dichotomy g with hg | ⟨γ, t, x, hx, rfl⟩
  · grw [S.unstable hg adm.2.1 osc fun k h0 lt => S.constant hF h0 lt (constantTerm_le (fun g => (le g).trans hΛ) k),
      hδ, mul_assoc, inv_mul_eq_div]
    gcongr; nlinarith
  generalize H (mean σ F) = A at adm osc sq
  rw [adm.2.1]
  by_contra! big
  have pos : 0 < Λ / Q := by positivity
  have h := mass (fun u => A (u * (a t * x))) ((‖A (a t * x)‖ - Λ / Q) ^ 2) (adm.1.comp (by fun_prop))
    (adm.2.translate _).1 fun u hu => pow_le_pow_left₀ (by linarith) (by
      have := HasOscillation.norm_le (oscillation_difference osc S.pos hQ
        (near_anti dvd S.pos' (Facts.conj_mem hx hu))) (a t * x)
      rw [show a t * x * (x⁻¹ * u * x) = u * (a t * x) by rw [← S.ray.left_comm]; group, norm_sub_rev] at this
      linarith [norm_sub_norm_le (A (a t * x)) (A (u * (a t * x)))]) 2
  have e := inv _ (adm.1.mul adm.1.star) (adm.2.comp₂ adm.2 (· * conj ·)) (a t * x)
  simp only [Complex.mul_conj, ← Complex.sq_norm, integral_complex_ofReal, Complex.ofReal_inj] at e
  grw [e, sq, hδ, show V * (3 * (3 * V * Q ^ 2)⁻¹ * Λ ^ 2) = (Λ / Q) ^ 2 by field_simp] at h
  linarith [le_of_pow_le_pow_left₀ two_ne_zero pos.le h]

theorem norm_le_of_periodic {η : ℝ} (hZ : 4 * (Λ + N) ≤ Z)
    (h : ∀ F, Admissible N (a Z) F → (∀ g, ‖F g‖ ≤ 1) → ∀ g, ‖H (mean σ F) g‖ ≤ η) (F M) (aut : IsAutomorphic F)
    (cont : Continuous F) (level : Level N F) (le : ∀ g, ‖F g‖ ≤ M) (g) : ‖H (mean σ F) g‖ ≤ η * M := by
  have conv := S.hecke.isConvolution.comp S.smoothing.isConvolution
  rcases ((norm_nonneg _).trans (le g)).eq_or_lt with rfl | pos
  · simpa using conv.bound le g
  have norm : ‖(M : ℂ)⁻¹‖ = M⁻¹ := by simp [pos.le]
  obtain ⟨F', per, cont', level', le', eq⟩ := S.ray.exists_periodic (N := N) (F := (M : ℂ)⁻¹ • F) (M := 1)
    (lt_of_lt_of_le (by have := S.one_le; positivity) hZ) (degree g) (fun γ g => by simp [aut γ]) (cont.const_smul _)
    (fun u l d g => by simp [level u l d]) fun g => by rw [Pi.smul_apply, norm_smul, norm, inv_mul_le_one₀ pos]; exact le g
  have e : H (mean σ F') g = H (mean σ ((M : ℂ)⁻¹ • F)) g := S.hecke.1.congr fun r hr =>
    integral_congr_ae <| S.smoothing.support.mono fun u hu => eq _ <| by
      rw [mul_assoc, degree_mul, add_sub_cancel_left, degree_mul]
      linarith [abs_add_le (degree r) (degree u), hr.2, hu.2.2]
  have := h F' ⟨⟨cont', 1, le'⟩, per, level'⟩ le' g
  rwa [e, conv.smul, Pi.smul_apply, norm_smul, norm, inv_mul_le_iff₀' pos] at this

end Setting

variable (K n) in
theorem exists_bound (hn : 0 < n) : ∃ c > 0, ∀ B C : ℕ, ∃ j, ∀ m, ∀ᶠ N : ℕ in divisible, ∀ H H' : (G K n → ℂ) → G K n → ℂ,
    IsHecke N (N ^ C) H → IsHecke N (N ^ C) H' → IsAdjoint N H H' → SmallOnPieces (N ^ c) m ((N : ℝ) ^ j)⁻¹ H →
    ∀ F M, IsAutomorphic F → HasOscillation N (B + C + 1) M F → ∀ g, ‖H F g‖ ≤ ((N : ℝ) ^ B)⁻¹ * M := by
  obtain ⟨c, hc, smooth⟩ := Facts.exists_smoothing K n
  obtain ⟨a, ray, d, -, dichotomy⟩ := Facts.exists_dichotomy K n hn
  obtain ⟨s, measure⟩ := ray.exists_mean hn
  refine ⟨c, hc, fun B C => ?_⟩
  obtain ⟨w, hw⟩ : ∃ w, w = c * d + c + (B + C + 1) := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = 1 + w * 3 * s + (B + C + 1) * 2 := ⟨_, rfl⟩
  refine ⟨j, fun m => ?_⟩
  filter_upwards [eventually_ge_nat 8, smooth (m * j + m + j + 1),
    (tendsto_pow_divisible hc.ne').eventually (dichotomy j (by omega)),
    (tendsto_pow_divisible (c := w * 3) (by omega)).eventually measure]
  rintro N big ⟨σ, hσ⟩ dichotomy measure H H' hH hH' adj small F M aut osc g
  have pos : 0 < N := by omega
  have big' : (8 : ℝ) ≤ N := mod_cast big
  have one (i : ℕ) : (1 : ℝ) ≤ N ^ i := one_le_pow₀ (by linarith)
  have S : Setting N (N ^ c) (N ^ w) m j (N ^ C) ((N : ℝ) ^ j)⁻¹ a σ H H' :=
    ⟨by positivity, by positivity, dvd_pow_self _ hc.ne', one C, by gcongr; exact Nat.le_self_pow hc.ne' N, ray,
      fun g => (dichotomy g).imp_right fun ⟨γ, t, y, hy, e⟩ =>
        ⟨γ, t, y, ball_mono (pow_mul N c d ▸ pow_dvd_pow _ (by omega)) (by positivity) hy, e⟩, hσ, hH, hH', adj, small⟩
  obtain ⟨ν, _, inv, mass⟩ := measure (N ^ (C + 2)) (le_trans (by omega) (Nat.le_self_pow (by omega) N))
    (Nat.pow_le_pow_right pos (by omega))
  rw [Nat.cast_pow, ← pow_mul, pow_mul N] at mass
  have h := S.norm_le_of_periodic (by
    have := mul_le_mul_of_nonneg_left big' (by positivity : (0 : ℝ) ≤ N ^ C * N)
    rw [Nat.cast_pow, pow_add]; nlinarith [one C]) fun F =>
    S.norm_le_periodic (F := F) (Q := N ^ (B + C + 1)) (by positivity) inv (one _) mass (by positivity)
      (pow_add N .. ▸ pow_dvd_pow _ (by omega)) (by
        rw [hj, pow_add, pow_add, pow_one, Nat.cast_pow, ← pow_mul]; gcongr; linarith)
  refine (hσ.norm_le (by omega) hH.isConvolution (by positivity) h aut osc g).trans
    (mul_le_mul_of_nonneg_right ?_ ((norm_nonneg _).trans (osc.1 g)))
  simp only [Nat.cast_pow, pow_add, Nat.cast_mul]
  field_simp
  linarith

end FontaineMazurTheory.Automorphy.Spectral
