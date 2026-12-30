import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.InvariantMean
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Modulus
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.HoweMoore.RootGroupsMautner
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.HoweMoore.WeakPairing

noncomputable section

namespace SteinbergRankThree.Howe

open Filter Topology MeasureTheory Γ
open scoped MatrixGroups

variable [Datum] {C : ℝ} {f F ψ : AllPlacesGroup₂ → ℝ}

scoped instance : (volume : Measure AllPlacesGroup₂).IsHaarMeasure := inferInstanceAs (volume.prod volume : Measure AllPlacesGroup₂).IsHaarMeasure
scoped instance : (volume : Measure AllPlacesGroup₂).IsMulRightInvariant := inferInstanceAs (volume.prod volume : Measure AllPlacesGroup₂).IsMulRightInvariant

theorem domain_spec : MeasurableSet domain ∧ IsCompact (closure domain) ∧ ∀ x, ∃! γ, diag γ * x ∈ domain := exists_domain.choose_spec

theorem volume_domain : volume domain ≠ ⊤ := ne_top_of_le_ne_top domain_spec.2.1.measure_ne_top (measure_mono subset_closure)

theorem Bdd.exists_test (b : Bdd C F) : ∃ ψ : AllPlacesGroup₂ → ℝ, Integrable ψ ∧ ∀ f : AllPlacesGroup₂ → ℝ, ∫ x, f x * ψ x = ∫ x, f x * F x ∂prob := by
  have := isFiniteMeasure_restrict.2 volume_domain
  refine ⟨_, (integrable_indicator_iff domain_spec.1).2 (b.integrable.const_mul (volume domain)⁻¹.toReal), fun f => ?_⟩
  simp only [← Set.indicator_mul_right, integral_indicator domain_spec.1, fun x => mul_left_comm (f x), integral_const_mul, prob,
    integral_smul_measure, smul_eq_mul]

theorem ae_eq_of_prob (p : Periodic f) (q : Periodic F) (h : f =ᵐ[prob] F) : f =ᵐ[volume] F := by
  have := ae_imp_of_ae_restrict ((Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.2 volume_domain)).1 h)
  filter_upwards [ae_all_iff.2 fun γ => (measurePreserving_mul_left volume (diag γ)).quasiMeasurePreserving.ae this] with x h
  obtain ⟨γ, m, -⟩ := domain_spec.2.2 x
  rw [← p γ, ← q γ, h γ m]

theorem periodic_mul (p : Periodic f) (a) : Periodic fun x => f (x * a) := fun γ x => by simp only [mul_assoc, p γ]

def shift (p : Periodic f) (b : Bdd C f) : GroupSeminorm AllPlacesGroup₂ :=
  have e u v : ∫ x, |f (x * (u * v)) - f (x * u)| ∂prob = ∫ x, |f (x * v) - f x| ∂prob := by
    simpa only [mul_assoc] using Periodic.integral_mul_right (f := fun x => |f (x * v) - f x|) (fun γ x => by simp only [mul_assoc, p γ]) u
  { toFun a := ∫ x, |f (x * a) - f x| ∂prob
    map_one' := by simp
    inv' a := by rw [← e a a⁻¹]; simp only [mul_inv_cancel, mul_one, abs_sub_comm]
    mul_le' u v := by
      have i a := (b.comp (measurable_mul_const a)).integrable (μ := prob)
      rw [← e u v, add_comm]
      exact (integral_mono ((i _).sub b.integrable).abs (((i _).sub (i u)).abs.add ((i u).sub b.integrable).abs) fun x => abs_sub_le ..).trans_eq
        (integral_add' ((i _).sub (i u)).abs ((i u).sub b.integrable).abs) }

theorem shift_apply (p : Periodic f) (b : Bdd C f) (a) : shift p b a = ∫ x, |f (x * a) - f x| ∂prob := rfl

theorem tendsto_shift (p : Periodic f) (b : Bdd C f) : Tendsto (shift p b) (𝓝 1) (𝓝 0) := by
  have := (b.tendsto_right (μ := volume) domain_spec.1 domain_spec.2.1).const_mul (volume domain)⁻¹.toReal
  rw [mul_zero] at this
  exact this.congr fun a => (integral_smul_measure ..).symm

theorem shift_eq_zero (p : Periodic f) (b : Bdd C f) {a} : shift p b a = 0 ↔ (fun x => f (x * a)) =ᵐ[prob] f :=
  (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) ((b.comp (measurable_mul_const a)).integrable.sub b.integrable).abs).trans <| by
    simp only [EventuallyEq, Pi.zero_apply, Pi.sub_apply, abs_eq_zero, sub_eq_zero]

def Limit (l : Filter AllPlacesGroup₂) (f F : AllPlacesGroup₂ → ℝ) : Prop := ∀ ψ : AllPlacesGroup₂ → ℝ, Integrable ψ → Tendsto (fun a => ∫ x, f (x * a) * ψ x) l (𝓝 (∫ x, F x * ψ x))

theorem exists_limit (l : Ultrafilter AllPlacesGroup₂) (p : Periodic f) (b : Bdd C f) : ∃ F, Periodic F ∧ Bdd C F ∧ Limit l f F := by
  obtain ⟨F, B, w⟩ := exists_weak volume l fun a => b.comp (measurable_mul_const a)
  have k γ : (fun x => F (diag γ * x)) =ᵐ[volume] F := by
    have i {f : AllPlacesGroup₂ → ℝ} (b : Bdd C f) s (_ : MeasurableSet s) (h : volume s < ⊤) : IntegrableOn f s := have := isFiniteMeasure_restrict.2 h.ne; b.integrable
    have e (f ψ : AllPlacesGroup₂ → ℝ) : ∫ x, f x * ψ ((diag γ)⁻¹ * x) = ∫ x, f (diag γ * x) * ψ x := by
      rw [← integral_mul_left_eq_self _ (diag γ)]; simp only [inv_mul_cancel_left]
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (i (B.comp (measurable_const_mul _))) (i B) fun s m h => ?_
    have j := (integrable_indicator_iff m).2 (integrableOn_const (C := (1 : ℝ)) h.ne)
    have t := w _ (j.comp_mul_left (diag γ)⁻¹)
    simp only [e, mul_assoc, p γ] at t
    simpa only [← Set.indicator_mul_right _ F, ← Set.indicator_mul_right _ fun x => F (diag γ * x), integral_indicator m, mul_one] using
      tendsto_nhds_unique t (w _ j)
  let s := {x | ∀ γ, F (diag γ * x) = F x}
  have m : MeasurableSet s := measurableSet_setOfPred.2 (.forall fun γ => (B.meas.comp (measurable_const_mul _)).eq B.meas)
  have c γ {x} (h : x ∈ s) : diag γ * x ∈ s := fun δ => by rw [← mul_assoc, ← map_mul, h, h]
  refine ⟨s.indicator F, fun γ x => ?_, ⟨B.meas.indicator m, fun x => (norm_indicator_le_norm_self F x).trans (B.le x)⟩, fun ψ i => ?_⟩
  · by_cases h : x ∈ s
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (c γ h), h]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun k => h (by simpa only [map_inv, inv_mul_cancel_left] using c γ⁻¹ k)]
  · rw [integral_congr_ae ((ae_all_iff.2 k).mono fun x (h : x ∈ s) => congrArg (· * ψ x) (Set.indicator_of_mem h F))]
    exact w ψ i

theorem Limit.fixed {l} [NeBot l] (w : Limit l f F) (p : Periodic f) (b : Bdd C f) (B : Bdd C F) {v : AllPlacesGroup₂ → AllPlacesGroup₂} {u} (s : Tendsto v l (𝓝 1))
    (t : Tendsto (fun a => a * v a * a⁻¹) l (𝓝 u)) : (fun x => F (x * u)) =ᵐ[prob] F := by
  have B' := B.comp (measurable_mul_const u)
  have b' a := b.comp (measurable_mul_const a)
  have d : Bdd (C + C) fun x => F (x * u) - F x := ⟨B'.meas.sub B.meas, fun x => norm_sub_le_of_le (E := ℝ) (B.le _) (B.le _)⟩
  obtain ⟨ψ, i, e⟩ := d.exists_test
  have k := (weak_translate b' w t i).dist (w ψ i)
  simp only [e] at k
  have := le_of_tendsto_of_tendsto' k (((tendsto_shift p b).comp s).const_mul (C + C)) fun a => by
    simp only [fun x => mul_comm (f x)]
    refine (d.dist_le ((b' a).comp (measurable_mul_const _)).integrable (b' a).integrable).trans_eq (congrArg _ ?_)
    simpa only [mul_assoc, inv_mul_cancel, mul_one, Function.comp, shift_apply] using
      Periodic.integral_mul_right (f := fun x => |f (x * v a) - f x|) (fun γ x => by simp only [mul_assoc, p γ]) a
  rw [mul_zero, dist_le_zero, ← sub_eq_zero, ← integral_sub (B'.mul d.integrable) (B.mul d.integrable)] at this
  simp only [← sub_mul] at this
  exact ((integral_eq_zero_iff_of_nonneg (fun _ => mul_self_nonneg _) (d.mul d.integrable)).1 this).mono fun x h => sub_eq_zero.1 (mul_self_eq_zero.1 h)

theorem ergodic {H : Type*} {ι : H → AllPlacesGroup₂} (normal : ∀ g m, ∃ n, g * ι m * g⁻¹ = ι n) (dense : DenseRange fun p : Γ × H => diag p.1 * ι p.2)
    (p : Periodic f) (b : Bdd C f) (h : ∀ m, (fun x => f (x * ι m)) =ᵐ[volume] f) (i : Integrable ψ) :
    ∫ x, f x * ψ x = (∫ x, f x ∂prob) * ∫ x, ψ x := by
  have c := b.continuous_convolution i
  have := b.meas
  have k m : (fun y => ∫ x, f (y * ι m * x) * ψ x) = fun y => ∫ x, f (y * x) * ψ x := by
    have : ∀ᵐ y, ∀ᵐ x, f (y * ι m * x) = f (y * x) := by
      have : MeasurableSet {z : AllPlacesGroup₂ × AllPlacesGroup₂ | f (z.1 * ι m * z.2) = f (z.1 * z.2)} := measurableSet_eq_fun (by fun_prop) (by fun_prop)
      refine (Measure.ae_ae_comm this).2 (ae_of_all _ fun x => ?_)
      obtain ⟨n, e⟩ := normal x⁻¹ m
      simpa only [← e, mul_assoc, mul_inv_cancel_left, inv_inv] using (measurePreserving_mul_right volume x).quasiMeasurePreserving.ae (h n)
    exact Measure.eq_of_ae_eq (μ := volume) (this.mono fun y e => integral_congr_ae (EventuallyEq.mul e .rfl)) (c.comp (continuous_mul_const _)) c
  have e : (fun y => ∫ x, f (y * x) * ψ x) = fun _ => ∫ x, f x * ψ x :=
    dense.equalizer c continuous_const (funext fun q => (congrFun (k q.2) _).trans (by simp only [p q.1, Function.comp]))
  have := integral_integral_swap (μ := prob) (f := fun y x => f (y * x) * ψ x) ((b.comp measurable_mul).mul (i.comp_snd prob))
  rw [e] at this
  simpa [integral_mul_const, p.integral_mul_right, integral_const_mul] using this

theorem mixing {K : Type*} [NontriviallyNormedField K] [ProperSpace K] (ι : SL(3, K) →* AllPlacesGroup₂) (c : Continuous ι) {π : AllPlacesGroup₂ → SL(3, K)}
    (conj : ∀ g m, g * ι m * g⁻¹ = ι (π g * m * (π g)⁻¹)) (dense : DenseRange fun p : Γ × SL(3, K) => diag p.1 * ι p.2) :
    Mixing ((cocompact _).comap π) := by
  rintro f ψ p m ⟨C, le⟩ i
  have b : Bdd C f := ⟨m, le⟩
  refine (tendsto_iff_ultrafilter ..).2 fun l h => ?_
  obtain ⟨F, P, B, w⟩ := exists_limit l p b
  obtain ⟨k, r⟩ := exists_root (tendsto_iff_comap.2 h)
  let j := ι.comp (MulAut.conj k).toMonoidHom
  have cj : Continuous j := show Continuous fun m => ι (k * m * k⁻¹) by fun_prop
  have z := seminorm_eq_zero (ν := (shift P B).comp j) ((tendsto_shift P B).comp (cj.tendsto' _ _ (map_one j))) fun t => by
    obtain ⟨v, s, t⟩ := r t
    exact (shift_eq_zero P B).2 (w.fixed p b B ((c.tendsto' _ _ (map_one ι)).comp s) (((c.tendsto _).comp t).congr fun a => (conj ..).symm))
  replace z m : shift P B (ι m) = 0 := by obtain ⟨n, rfl⟩ := (MulAut.conj k).surjective m; exact z n
  obtain ⟨φ, o, e⟩ := Bdd.exists_test (C := 1) (F := fun _ => 1) ⟨measurable_const, by simp⟩
  have := w φ o
  simp only [e, mul_one, p.integral_mul_right, tendsto_const_nhds_iff] at this
  rw [this, ← ergodic (fun g m => ⟨_, conj g m⟩) dense P B (fun m => ae_eq_of_prob (periodic_mul P _) P ((shift_eq_zero P B).1 (z m))) i]
  exact w ψ i

end SteinbergRankThree.Howe
