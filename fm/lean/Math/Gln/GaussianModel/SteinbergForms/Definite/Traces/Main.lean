import Gln.GaussianModel.SteinbergForms.Definite.Traces.BuildingEulerCharacteristic
import Gln.GaussianModel.SteinbergForms.Definite.OrbitalIntegralsBits.Main
import Gln.GaussianModel.SteinbergForms.Canonical.Atoms.BumpFunctions.Centre

noncomputable section
namespace SteinbergForms.Definite
open MeasureTheory Finset Module
open scoped ENNReal
set_option maxSynthPendingDepth 3
variable [Datum] {U : Wide} {e ψ : LeafGroup → ℝ}

namespace Traces

variable (U) in
def frame : Frame U (NormOneGroup D FullAdeleRing) :=
  have o := Full.isOpenQuotientMap_toGc
  have := Measure.isHaarMeasure_map volume Full.toGc o.continuous o.surjective (isProperMap_iff_tendsto_cocompact.1 Canonical.Share.isProperMap_toGc).2
  { H := ⊤, π := Full.toGc, continuous := o.continuous, σ := U.P.full.sl, mem _ := trivial, eq _ := rfl, conj x := ⟨x, rfl, U.P.full.conj_sl x⟩
    c := (volume.map Full.toGc).haarScalarFactor volume
    pos := (Measure.haarScalarFactor_pos_of_isHaarMeasure ..).ne'
    map := by rw [OpenSubgroup.coe_top, Measure.restrict_univ]; exact Measure.isMulLeftInvariant_eq_smul .. }

theorem finrank_frame (t : IsTest U e) : FiniteDimensional ℝ ((frame U).op (NormOneGroup.of (B := D) FullAdeleRing) (tame t)).range ∧
    finrank ℝ ((frame U).op (NormOneGroup.of (B := D) FullAdeleRing) (tame t)).range ≤ finrank ℂ (image e) := by
  have := t.finite
  refine (fun h => ⟨rank_lt_aleph0_iff.1 (lt_of_le_of_lt h Cardinal.natCast_lt_aleph0), finrank_le_of_rank_le h⟩) (rank_le (n := finrank ℂ (image e)) fun s h => ?_)
  have mem (φ : ((frame U).op (NormOneGroup.of (B := D) FullAdeleRing) (tame t)).range) : algebraMap ℝ ℂ ∘ φ.1.1 ∈ image e := by
    obtain ⟨_, φ, rfl⟩ := φ
    refine Submodule.subset_span ⟨fun x => (((frame U).c : ℝ)⁻¹ * φ.1 x : ℝ), Complex.continuous_ofReal.comp (φ.2.1.const_mul _), fun γ x => by simp only [φ.2.2 γ x],
      funext fun x => .trans (congrArg _ (funext fun g => ?_)) (integral_complex_ofReal (f := fun g => (frame U).lift e g * φ.1 (x * g)))⟩
    rw [Frame.lift, ite_eq_left (by trivial), ← Complex.ofReal_mul, mul_left_comm, mul_assoc]; rfl
  rw [← Fintype.card_coe]
  refine LinearIndependent.fintype_card_le_finrank (b := fun φ : s => (⟨_, mem φ⟩ : image e)) (.of_comp (image e).subtype ?_)
  replace h := Fintype.linearIndependent_iff.1 ((h.map' _ (Submodule.ker_subtype _)).map' _ (Submodule.ker_subtype _))
  refine Fintype.linearIndependent_iff.2 fun c z i => Complex.ext (h (fun i => (c i).re) (funext fun x => ?_) i) (h (fun i => (c i).im) (funext fun x => ?_) i)
  exacts [by simpa using congr(($z x).re), by simpa using congr(($z x).im)]

theorem Frame.lift_neg {X : Type} [Group X] [TopologicalSpace X] [MeasureSpace X] (𝓕 : Frame U X) (x) : -𝓕.lift ψ x = 𝓕.lift (-ψ) x := by
  unfold lift; split <;> simp

theorem Tame.neg (h : Tame ψ) : Tame (-ψ) := ⟨h.continuous.neg, by simpa only [Pi.neg_apply, enorm_neg] using h.le⟩

theorem mass_frameAt {S} (ne) : (mass Γ.diag fun x => .ofReal ((frameAt U (S := S) ne).lift ψ x)) = traceAt S (.ofReal <| ψ ·) := by
  simp only [traceAt, ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (volume_parahoric ne).1), ← ENNReal.tsum_mul_left]
  refine lintegral_congr fun x => tsum_congr fun γ => ?_
  generalize x⁻¹ * Γ.diag γ * x = y
  dsimp only [Frame.lift]; split_ifs with k
  · rw [Set.indicator_of_mem (by exact k), ENNReal.ofReal_mul (by positivity), ← NNReal.coe_inv, ENNReal.ofReal_coe_nnreal, ENNReal.coe_inv (Frame.pos _),
      ← ENNReal.coe_toNNReal (volume_parahoric ne).2]; rfl
  · rw [Set.indicator_of_notMem (by exact k)]; simp

theorem mass_frame : (frame U).c * (mass (NormOneGroup.of (B := D) FullAdeleRing) fun x => .ofReal ((frame U).lift ψ x)) = trace (.ofReal <| ψ ·) := by
  simp only [mass, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top, ← ENNReal.tsum_mul_left]
  refine lintegral_congr fun x => tsum_congr fun γ => ?_
  rw [Frame.lift, ite_eq_left (by trivial), ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel_left₀ (NNReal.coe_ne_zero.2 (Frame.pos _))]; rfl

theorem nonempty_of_face {k S} (h : S ∈ faces k) : ∀ i, (S i).Nonempty := by rw [faces, mem_filter] at h; exact h.2.1

theorem mass_eq (h : Tame ψ) (s : Stable ψ) (r : Regular U.P ψ) : (mass (NormOneGroup.of (B := D) FullAdeleRing) fun x => .ofReal ((frame U).lift ψ x)).toReal =
    ∑ S ∈ faces 0, (traceAt S (.ofReal <| ψ ·)).toReal - ∑ S ∈ faces 1, (traceAt S (.ofReal <| ψ ·)).toReal := by
  have k := trace_eq (P := U.P) (ψ := (.ofReal <| ψ ·)) (c := (frame U).c) (.trans (congrArg _ Measure.restrict_univ.symm) (frame U).map) h.continuous.measurable.ennreal_ofReal
    (fun c => (s c).imp fun _ => .imp_right fun k u => congrArg _ (k u)) fun g z => r g fun e => z (by simp [e])
  have fin {k} (S) (p : S ∈ faces k) : traceAt S (.ofReal <| ψ ·) ≠ ∞ :=
    (mass_frameAt (U := U) (nonempty_of_face p)).symm.trans_ne ((Frame.tame _ h).mass_ne_top _ fun _ => Real.ofReal_le_enorm _)
  rw [← mass_frame (U := U), ← mul_add, ENNReal.mul_right_inj (ENNReal.coe_ne_zero.2 (Frame.pos _)) ENNReal.coe_ne_top] at k
  rw [← ENNReal.toReal_sum fin, ← ENNReal.toReal_sum fin, k,
    ENNReal.toReal_add (ENNReal.sum_ne_top.2 fin) (((frame U).tame h).mass_ne_top _ fun _ => Real.ofReal_le_enorm _), add_sub_cancel_left]

end Traces
open Traces

theorem IsTest.finrank_le (t : IsTest U e) (zero : ∫ u, e u = 0) : Module.finrank ℝ (steinberg e) ≤ Module.finrank ℂ (image e) := by
  obtain ⟨_, le⟩ := finrank_frame t
  obtain ⟨s, p, start, next⟩ := (frame U).exists_traces (NormOneGroup.of (B := D) FullAdeleRing) t
  choose! r q first later using fun S ne => have := (finrank_range (S := S) ne t).1; (frameAt U ne).exists_traces Γ.diag t
  have mem (k) : ∑ S ∈ faces k, r S ∈ recurrent := sum_mem fun S p => q S (nonempty_of_face p)
  have k := eq_zero_of_recurrent (sub_mem p (sub_mem (mem 0) (mem 1))) fun k => by
    have e (j) : ∑ S ∈ faces j, r S (k + 1) = ∑ S ∈ faces j, ((traceAt S (.ofReal <| power U e k ·)).toReal - (traceAt S (.ofReal <| (-power U e k) ·)).toReal) :=
      sum_congr rfl fun S p => by simp only [later S (nonempty_of_face p), diagonal, Frame.lift_neg, mass_frameAt]
    simp only [Pi.sub_apply, Finset.sum_apply, e, next, diagonal, Frame.lift_neg, sum_sub_distrib]
    rw [mass_eq (tame_power t k) (stable_power t k) (regular_power t k), mass_eq (tame_power t k).neg
      (fun c => (stable_power t k c).imp fun _ => .imp_right fun k u => congrArg Neg.neg (k u)) fun g z => regular_power t k g (neg_ne_zero.1 z)]
    ring
  have e (j) : ∑ S ∈ faces j, r S 0 = ∑ S ∈ faces j, (finrank ℝ (invariants t S) : ℝ) :=
    sum_congr rfl fun S p => by rw [first S (nonempty_of_face p), (finrank_range _ t).2]
  simp only [Pi.sub_apply, Finset.sum_apply, e, start, sub_eq_zero] at k
  exact (Nat.cast_le.1 ((steinberg_le t zero).trans k.ge)).trans le

end SteinbergForms.Definite
