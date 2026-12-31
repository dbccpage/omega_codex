import Gln.Motives.AbelianVarieties.Shtukas.Theta.GaussianFlags.GaussianSequences
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory.Theta.GaussianFlags
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology

variable {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] {y z : ∀ i, W.Flag (Ω i)} {σ : ℝ}
  {ω : I → W.Place} {Δ H : I → ℝ}

theorem hasLaw_iff : HasLaw W y σ ↔ Gaussian y σ :=
  ⟨fun h => ⟨fun _ => W.total_eq _, h.pos, h.tame, h.tendsto⟩, fun h => ⟨h.pos, h.tame, h.tendsto⟩⟩

theorem sectionAt_flag {S T : System} (f : S.Hom T) {Ω : Type} [Finite Ω] [Nonempty Ω] (y : S.Flag Ω) (t : ℝ) :
    ct (f.flag y) t = f.sub (ct y t) := f.cut_flag y t

theorem step_eq (θ : ℝ) (i : I) : step W y θ i = ct (y i) (θ * √(I.U i)) := rfl

theorem gaussian_red (h : HasLaw W y σ) (ω : I → W.Place) (Δ : I → ℝ) : Gaussian (fun i => (W.red (ω i) (Δ i)).flag (y i)) σ :=
  ⟨fun _ => System.total_eq _ _, h.pos, by simpa only [System.Hom.flag_eq_map] using h.tame.push fun i => (W.red (ω i) (Δ i)).grade _, fun θ =>
    (h.tendsto θ).congr fun i => by rw [sectionAt_flag, System.Hom.len_sub, step_eq]⟩

theorem generic_flag (c : ℝ) (i : I) {Ω : Type} (y : W.Flag Ω) : ((W.generic I).red c i).flag y = y := FiniteCoverTheory.Flags.push_id y

theorem same_iff : (W.generic I).Same y z ↔ Close y z := by
  simp only [Fibre.Same, generic_flag]
  exact ⟨fun h ε p => (h ε p).exists.choose_spec, fun h ε p => .of_forall fun _ => h ε p⟩

theorem dist_sub {Ω : Type} [Finite Ω] [Nonempty Ω] (ω : W.Place) (Δ : ℝ) (X Y : W.L Ω) :
    dist ((W.red ω Δ).sub X) ((W.red ω Δ).sub Y) = GaussianFoundations.rk X + GaussianFoundations.rk Y - 2 * W.meet ω Δ X Y := by
  rw [dist_eq_len, System.Hom.len_sub, System.Hom.len_sub]; rfl

theorem sameAt (h : HasLaw W y σ) (k : HasLaw W z σ) :
    W.SameAt ω Δ y z ↔ ∀ θ, ∀ ε > 0, ∀ᶠ i in I.𝒰, tail σ θ - ε ≤ W.meet (ω i) (Δ i) (step W y θ i) (step W z θ i) := by
  refine ⟨fun s θ ε p => ?_, fun s => (gaussian_red h ω Δ).close (gaussian_red k ω Δ).tame fun θ ε p => ?_⟩
  · filter_upwards [(gaussian_red h ω Δ).steps s θ p,
      ((h.tendsto θ).add (k.tendsto θ)).eventually_const_lt (sub_lt_self _ p)] with i a b
    rw [dist_comm, sectionAt_flag, sectionAt_flag, dist_sub] at a
    simp only [step_eq] at b ⊢
    linarith
  · filter_upwards [s θ (ε / 4) (by positivity),
      ((h.tendsto θ).add (k.tendsto θ)).eventually_lt_const (lt_add_of_pos_right _ (half_pos p))] with i a b
    rw [dist_comm, sectionAt_flag, sectionAt_flag, dist_sub]
    simp only [step_eq] at a b
    linarith

theorem same (h : HasLaw W y σ) (k : (W.generic I).Same y z) :
    HasLaw W z σ ∧ ∀ θ, Tendsto (fun i => dist (step W y θ i) (step W z θ i)) I.𝒰 (𝓝 0) :=
  ⟨hasLaw_iff.2 ((hasLaw_iff.1 h).congr (same_iff.1 k)), fun θ => Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun _ p =>
    ((hasLaw_iff.1 h).steps (same_iff.1 k) θ p).mono fun i k => by rw [dist_comm] at k; simpa [step_eq] using k⟩

theorem oppAt (h : HasLaw W y σ) (k : HasLaw W z σ)
    (m : ∀ θ, ∀ ε > 0, ∀ᶠ i in I.𝒰, W.meet (ω i) (Δ i) (step W y θ i) (step W z (-θ) i) ≤ ε) : OppAt W ω Δ y z := by
  intro ε p
  filter_upwards [opp_iff.1 ((gaussian_red h ω Δ).opp (gaussian_red k ω Δ) (by simp only [sectionAt_flag]; exact m)) ε p] with i e
  rw [size_sq_coneAdd, System.Hom.size_flag, System.Hom.size_flag] at e
  linarith

theorem light [HeightAverageLaws] (θ : ℝ) (h : HasLaw W y σ) (l : W.Light y H) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in I.𝒰, ∃ Q, dist Q (step W y θ i) ≤ ε ∧ W.ht Q ≤ .ofReal (H i) := by
  obtain ⟨a, δ, p, q, e⟩ := (hasLaw_iff.1 h).near θ hε
  filter_upwards [e, l δ p] with i e ⟨z, d, ht⟩
  have hu := I.sqrt_pos i
  by_contra! n
  have n (t) (m : t ∈ Set.Icc (θ * √(I.U i)) ((θ + a) * √(I.U i))) := n _ (e z t d m.1 m.2)
  rcases le_or_gt (H i) 0 with s | s
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos p.le s) hu.le)] at ht
    exact (n _ ⟨le_rfl, by gcongr; linarith⟩).ne_bot ((W.height_eq_zero z).1 (nonpos_iff_eq_zero.1 ht) _)
  · have := (setLIntegral_mono' (μ := volume) measurableSet_Icc fun t m => (n t m).le).trans ((setLIntegral_le_lintegral _ _).trans ht)
    rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul s.le, ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
    nlinarith [mul_pos s hu]

end ShtukaTheory.Theta.GaussianFlags
