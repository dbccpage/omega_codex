import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Measure.TruncatedPoles
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Measure.RandomValuationLimit
import Gln.GaussianModel.AllRanks.ModeratePlaces.Existence
import Mathlib.MeasureTheory.Measure.Prokhorov

namespace FormsAsCovers.Graph
open Grand Grand.Place Grand.Toric Filter Topology MeasureTheory
open QuaternionForms (Pt Entire CField Within pole)
open Chow (of)
open scoped ENNReal
variable {L E : Type} [CField L] [AddCommGroup E] {m d : ℕ} {Y : Numbers E m} {S : Set (Val E)} {H Q : Val E → ℝ} {A : Place.Ambient L d Y}
  {μ : Measure (Pt (Entire L))} {b : E → L}

def IsModerate (A : Place.Ambient L d Y) (Q : Val E → ℝ) (μ : Measure (Pt (Entire L))) : Prop := ∀ ⦃t : ℚ⦄, 0 ≤ t → ∀ ⦃c⦄, A.Sec ((t : ℝ) • Q) c →
  Place.height μ c ≤ .ofReal t ∧ (IsUnit c → Place.height μ (Ring.inverse c) ≤ .ofReal t)

theorem ofReal_integral_lenTo [IsFiniteMeasure μ] (n a) : .ofReal (∫ y, y.lenTo n a ∂μ) = ∫⁻ y, .ofReal (y.lenTo n a) ∂μ :=
  ofReal_integral_eq_lintegral_ofReal ((Pt.continuous_lenTo n a).integrable_of_hasCompactSupport (.of_compactSpace _)) (.of_forall (by simp))

theorem isClosed_isModerate : IsClosed {μ : ProbabilityMeasure (Pt (Entire L)) | IsModerate A Q μ} := by
  have h (c : L) (t) : IsClosed {μ : ProbabilityMeasure (Pt (Entire L)) | Place.height μ c ≤ t} := by
    convert isClosed_iInter fun n : ℕ => isClosed_le (ENNReal.continuous_ofReal.comp
      (ProbabilityMeasure.continuous_integral_continuousMap (ContinuousMap.mk _ (Pt.continuous_lenTo n (Place.resolvent c))))) (continuous_const (y := t))
    ext μ
    have e : Place.height μ c = ⨆ n : ℕ, ∫⁻ y, .ofReal (y.lenTo n (Place.resolvent c)) ∂(μ.toMeasure) :=
      lintegral_iSup (by fun_prop) fun _ _ l y => ENNReal.ofReal_le_ofReal (y.lenTo_mono _ (by simpa))
    simp [e, ofReal_integral_lenTo]
  simp only [IsModerate, Set.ofPred_forall, Set.ofPred_and]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => (h ..).inter (isClosed_iInter fun _ => h ..)

namespace IsModerate
variable (h : IsModerate A Q μ) (dense : Fractions fun b => ∃ a : ℕ, A.Sec (a • Q) b)
include h dense

theorem exists_near (a : L) {ε : ℝ} (p : 0 < ε) : ∃ c, ‖a - c‖ ≤ ε ∧ Place.height μ c ≠ ∞ := by
  obtain ⟨β, σ, ⟨i, x⟩, ⟨j, y⟩, u, l⟩ := dense a ε p
  rw [← Nat.cast_smul_eq_nsmul ℝ, ← Rat.cast_natCast] at x y
  exact ⟨_, (rank_sub_fraction u).trans_le l, ne_top_of_le_ne_top (by simp)
    ((height_mul_le ..).trans (add_le_add (h i.cast_nonneg x).1 ((h j.cast_nonneg y).2 u)))⟩

variable [IsProbabilityMeasure μ]

theorem ae_finite (a : L) : ∀ᵐ y ∂μ, a ∈ (special y).finite := ae_finite_of_closure <| Metric.mem_closure_iff.2 fun ε p =>
  (h.exists_near dense a (half_pos p)).imp fun _ c => ⟨c.2, by rw [dist_eq_norm]; linarith [c.1]⟩

theorem exists_val [Module ℚ E] (values : ∀ s : Set E, s.Countable → ∀ᵐ y ∂μ, ∃ G ∈ S, ∀ φ ∈ s, Within (-G φ) (-G φ) (special y (b φ))) :
    ∃ G : Pt (Entire L) → Val E, (∀ φ, Integrable (G · φ) μ) ∧ (∀ s : Set E, s.Countable → ∀ᵐ y ∂μ, ∃ G' ∈ S, ∀ φ ∈ s, G' φ = G y φ) ∧
      ∀ φ, ∀ᵐ y ∂μ, pole (special y (b φ)) = .ofReal (G y φ) ∧ ∀ n : ℕ, y.lenTo n (Place.resolvent (b φ)) = min (n : ℝ) (max (G y φ) 0) := by
  have fin := h.ae_finite dense
  have poles {y : Pt (Entire L)} {a} {s : ℝ} (w : Within (-s) (-s) (special y a)) : pole (special y a) = .ofReal s := by
    rw [← QuaternionForms.Valued.LengthLaw.len_inverse w.unit]
    simpa using w.inverse.len_le.antisymm (QuaternionForms.le_len w.inv)
  obtain ⟨f, meas, e⟩ : ∃ f : E → Pt (Entire L) → ℝ, (∀ φ, Measurable (f φ)) ∧
      ∀ s : Set E, s.Countable → ∀ᵐ y ∂μ, ∃ G ∈ S, ∀ φ ∈ s, f φ y = G φ ∧ Within (-G φ) (-G φ) (special y (b φ)) := by
    refine ⟨fun φ y => (y.len (Place.resolvent (b φ))).toReal - (y.len (Place.resolvent (b (-φ)))).toReal,
      fun _ => (Pt.measurable_len _).ennreal_toReal.sub (Pt.measurable_len _).ennreal_toReal, fun s c => ?_⟩
    filter_upwards [values _ (c.union (c.image (-·))), (ae_ball_iff c).2 fun φ _ => (fin (b φ)).and (fin (b (-φ)))] with y ⟨G, m, w⟩ f
    refine ⟨G, m, fun φ m => ⟨?_, w φ (.inl m)⟩⟩
    simp [← pole_special (f φ m).1, ← pole_special (f φ m).2, poles (w φ (.inl m)), poles (w (-φ) (.inr ⟨φ, m, rfl⟩)), ENNReal.toReal_ofReal']
  obtain ⟨G, same⟩ := Place.exists_val (μ := μ) (f := f) fun φ ψ => (e {φ, ψ, φ + ψ} (by simp)).mono fun y ⟨G, _, e⟩ => by
    rw [(e _ (by simp)).1, (e _ (by simp)).1, (e _ (by simp)).1, map_add]
  have within (φ) : ∀ᵐ y ∂μ, Within (-G y φ) (-G y φ) (special y (b φ)) := by
    filter_upwards [same φ, e {φ} (by simp)] with y s ⟨_, _, e⟩
    rw [s, (e φ rfl).1]; exact (e φ rfl).2
  have int (φ) : Integrable (fun y => max (G y φ) 0) μ := by
    obtain ⟨c, l, t⟩ := h.exists_near dense (b φ) one_half_pos
    refine integrable_toReal_of_lintegral_ne_top ((meas φ).aemeasurable.congr (EventuallyEq.symm (same φ))).ennreal_ofReal fun e => t ?_
    have := (lintegral_mono_ae ((within φ).mono fun y w => trimPole_pure w _)).trans (lintegral_trimPole_le fin l)
    simp only [neg_neg] at this
    rwa [lintegral_const_mul' _ _ (by simp), e, ENNReal.mul_top (by norm_num), top_le_iff] at this
  refine ⟨G, fun φ => by simpa using (int φ).sub' (int (-φ)), fun s c => ?_, fun φ => ?_⟩
  · filter_upwards [e s c, (ae_ball_iff c).2 fun φ _ => same φ] with y ⟨G, m, e⟩ s using ⟨G, m, fun φ m => ((s φ m).trans (e φ m).1).symm⟩
  · filter_upwards [within φ, fin (b φ)] with y w f using ⟨poles w, fun n => by rw [← poleTo_special f, poleTo_pure w, neg_neg]⟩

end IsModerate

theorem livesOn_of_ambient [Module ℚ E] (dim : m = d + 1) (q : IsPolytope Q) (q0 : 0 ≤ Q) (pos : 0 < Y.num (of Q ^ (d + 1)))
    (dense : Fractions fun b => ∃ a : ℕ, A.Sec (a • Q) b) (unit : ∀ φ, IsUnit (b φ)) (sec : ∀ φ, A.Sec (lin φ) (b φ))
    (values : ∀ μ [IsProbabilityMeasure μ], IsModerate A Q μ → ∀ s : Set E, s.Countable →
      ∀ᵐ y ∂μ, ∃ G ∈ S, ∀ φ ∈ s, Within (-G φ) (-G φ) (special y (b φ))) : LivesOn Y S := by
  let M := {μ : ProbabilityMeasure (Pt (Entire L)) | IsModerate A Q μ}
  have : CompactSpace M := isCompact_iff_compactSpace.1 isClosed_isModerate.isCompact
  choose G int mem law using fun μ : M => IsModerate.exists_val μ.2 dense (values _ μ.2)
  let W (μ : M) : Random S := ⟨_, μ.1.toMeasure, G μ, int μ, mem μ⟩
  have fits (H) (p : IsPolytope H) (l : Q ≤ H) : ∃ μ, (W μ).Fits d Y H := by
    have vol : 0 < Y.num (of H ^ (d + 1)) := pos.trans_le (by simpa using Y.prod_mono (s := .range (d + 1)) (fun _ _ => q) (fun _ _ => p) fun _ _ => l)
    obtain ⟨μ, prob, up, low⟩ := A.exists_measure_cut p (q0.trans l) vol (dense.mono fun _ => .imp fun a s => s.mono (p.nsmul a) (by gcongr))
    have mod : IsModerate A Q μ := fun t z c s => by
      have z : (0 : ℝ) ≤ t := by positivity
      have k : ENNReal.ofReal (Y.num (of ((t : ℝ) • Q) * of H ^ d) / Y.num (of H ^ (d + 1))) ≤ .ofReal t := ENNReal.ofReal_le_ofReal <| by
        grw [div_le_iff₀ vol, Chow.of_ratCast_smul q.toric, smul_mul_assoc, map_smul, smul_eq_mul, pow_succ',
          num_mono Y q.toric p.toric l (pow_mem (of_mem_nef p) d)]
      exact (up (a := ⌈(t : ℝ)⌉₊) s (smul_nonneg z q0) fun G => by simpa using mul_le_mul (Nat.le_ceil (t : ℝ)) (l G) (q0 G) (by simp)).imp
        (·.trans k) fun h u => (h u).trans k
    obtain ⟨ν, rfl⟩ : ∃ ν : M, ν.1.toMeasure = μ := ⟨⟨⟨μ, prob⟩, mod⟩, rfl⟩
    have fin := mod.ae_finite dense
    refine ⟨ν, fun {P} ⟨p', o⟩ l => ?_, fun {φ} k => (low (sec φ) (unit φ) ((lin_le_seg φ).trans (sub_nonneg.1 k.2)) k.1).trans_eq
      (integral_congr_ae ((law ν φ).mono fun _ e => e.2 1))⟩
    obtain ⟨s, x, y⟩ := isPolytope_iff.1 p'
    obtain ⟨c, w, z⟩ := Ambient.Sec.exists_sample p' o fun φ : s => (sec φ).mono p' (x φ φ.2)
    choose t m z using z
    refine (ENNReal.ofReal_le_ofReal_iff (div_nonneg (Y.mul_pow_nonneg o p d) vol.le)).1 <|
      (ofReal_integral_eq_lintegral_ofReal (p'.toric.integrable (int ν)) (.of_forall fun _ => o _)).trans_le <|
        (lintegral_mono_ae ?_).trans ((height_eq (fin c)).ge.trans (up (a := 1) w o (by simpa)).1)
    filter_upwards [ae_all_iff.2 fun φ : s => law ν φ, fin c] with x w f
    obtain ⟨φ, i, e⟩ := y (G ν x)
    rw [← e, ← (w ⟨φ, i⟩).1, z, (special x).map_mul f ((special x).entire_le (m _))]
    exact QuaternionForms.Valued.LengthLaw.pole_mul_int (special_coe (y := x) (.mk _ (m ⟨φ, i⟩)) ▸ QuaternionForms.𝒪.v_nonneg _) _
  have : Nonempty M := (fits Q q le_rfl).nonempty
  choose! μ fits using fits
  refine livesOn_of_random dim ⟨q, q0⟩ pos (W <| μ ·) fits fun 𝒲 => ?_
  obtain ⟨ν, -, lim⟩ := isCompact_univ.ultrafilter_le_nhds (𝒲.map μ) (by simp)
  refine ⟨W ν, fun n P ⟨⟨s, h, e⟩, o⟩ => (Continuous.tendsto (f := fun μ => (W μ).cut n P) ?_ ν).comp lim⟩
  refine ((ProbabilityMeasure.continuous_integral_continuousMap (ContinuousMap.mk _ (Continuous.finset_sup'_apply h fun φ _ =>
    Pt.continuous_lenTo n (Place.resolvent (b φ))))).comp continuous_subtype_val).congr fun μ => integral_congr_ae ?_
  filter_upwards [(eventually_all_finset s).2 fun φ _ => law μ φ] with y w
  refine (Finset.sup'_congr h rfl fun φ m => (w φ m).2 n).trans ?_
  change _ = min (n : ℝ) (P (G μ y))
  rw [← max_eq_left (show 0 ≤ P (G μ y) from o _), e]
  exact (Finset.apply_sup'_eq_sup'_comp h (f := G μ y) (fun x : ℝ => min (n : ℝ) (max x 0)) (by grind)).symm

end FormsAsCovers.Graph
