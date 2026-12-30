import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.TotalSpace.Phase

noncomputable section
namespace FormsAsCovers.Summit.Finer
open Grand Grand.Chain FormsAsCovers.Graph FormsAsCovers.Tube MeasureTheory NumberField
open Infinity.Phase (inPhasePairs)

variable {n : ℕ} {w : ℝ} {c c' : Chain n}

def stretch (c : Chain n) (p : 0 < w) : Chain n := ⟨c.fwd.move 1 p, c.bwd.move 1 p, c.dim_ne_zero,
  fun φ a b => (Radii.integral_move 1 p _ a b).trans (.trans (by simp only [inv_one, one_smul, c.dual]) (Radii.integral_move 1 p φ _ _).symm),
  fun φ a b => (Radii.integral_move 1 p _ a b).trans (.trans (by simp only [inv_one, one_smul, c.dual']) (Radii.integral_move 1 p φ _ _).symm)⟩

theorem green_move (S : Side n) (p : 0 < w) (a b) : (S.move 1 p).green a b = ENNReal.ofReal w • S.green a b := by simp [Side.move, Radii.move]

theorem below_move (S : Side n) (p : 0 < w) (s φ) : (S.move 1 p).below s φ = w * S.below s φ := by
  have e : (S.move 1 p).early s = ENNReal.ofReal w • S.early s := Measure.ext fun U m => by
    simp only [Radii.early, green_move, Measure.smul_apply, Measure.sum_apply _ m, smul_eq_mul, ENNReal.tsum_mul_left]
  change ∫ x, _ ∂(S.move 1 p).early s = w * ∫ x, _ ∂S.early s
  rw [e, integral_smul_measure, ENNReal.toReal_ofReal p.le, smul_eq_mul]

theorem G_stretch (p : 0 < w) (φ) : (stretch c p).G φ = w * c.G φ := by
  simp only [Chain.G, LinearMap.add_apply, LinearMap.comp_apply, upto_apply, stretch, Chain.mirror, below_move]; ring

theorem stays_of_green (p : 0 < w) (e : ∀ a b, c'.fwd.green a b = ENNReal.ofReal w • c.fwd.green a b) (z : c.z = 0) : Stays c' → Stays c := by
  rintro ⟨-, _, ⟨s, a : c'.Atomic s, rfl⟩, eq⟩
  have stab : c'.fwd.stab s = c.fwd.stab s := SetLike.ext fun u => forall₃_congr fun a b _ => by
    rw [e, Measure.map_smul]; exacts [(ENNReal.isUnit_iff.2 ⟨by simpa, by simp⟩).smul_left_cancel, by fun_prop]
  have b : c.Atomic s := by rwa [Atomic, ← stab]
  exact ⟨z, _, b.time_mem 1, .trans (by simp only [Tube.points, a.group_time 1, b.group_time 1, stab]) eq⟩

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] [NeZero n]

theorem graph_eq_zero {c : Chain (base n)} (z : c.val = 0) (σ) : graph c σ = 0 := not_not.1 fun k =>
  let ⟨g, _, _, s⟩ := FormsAsCovers.Graph.exists_frame (fun _ _ => by rw [z]; rfl) k; Square.not_stays_view z g s

theorem exists_small_pair {h : Pair n} (m : h ∈ Graph.whole n) (z : h.det.val = 0) {c : Chain (base n)} (zc : c.val = 0) (p : 0 < w) :
    ∃ q : Pair n, q.det = c ∧ (∀ φ, q.chain.val φ = w * h.chain.val φ) ∧ ∀ (K : Infinity.Patch.Complexify n (frank n)) K' ε δ₀, q ∈ inPhasePairs K K' ε δ₀ := by
  have val (φ) : (stretch h.chain p).val φ = w * h.chain.val φ := G_stretch p _
  have sharp {c : Chain (base n)} (z : c.val = 0) : c.z = 0 := by simp [Chain.z, Chain.anomaly, Square.green_eq_zero z]
  let q : Pair n := ⟨stretch h.chain p, c, fun a φ => by rw [val, val, h.fixed], fun _ _ => by rw [zc]; rfl,
    fun a => by rw [← val_anomalyExponent, ← val_anomalyExponent, val, val_anomalyExponent h.chain, ← h.first, ← val_anomalyExponent, z, zc]; exact (mul_zero w).symm,
    fun a => by
      rw [← val_fmirror_anomalyExponent, ← val_fmirror_anomalyExponent, val, val_fmirror_anomalyExponent h.chain, ← h.second, ← val_fmirror_anomalyExponent, z, zc]
      exact (mul_zero w).symm⟩
  have zero : q.chain.z = 0 := (Infinity.Pole.legs_det q).1.symm.trans (sharp zc)
  refine ⟨q, rfl, val, fun _ _ _ _ => ⟨⟨⟨⟨fun g l s => ?_, m.2.fwd.move 1 p, m.2.bwd.move 1 p⟩, isPlanar_of_sharp zero⟩,
    fun k => (k.choose_spec.1.z_pos.ne' zero).elim⟩, fun k => (k.choose_spec.1.z_pos.ne' zero).elim⟩⟩
  replace s : Stays (view h.chain g) := stays_of_green p (fun a b => by
    change _ • Measure.map _ ((h.chain.fwd.move 1 p).green a b) = _ • _ • Measure.map _ _
    rw [green_move, Measure.map_smul, smul_comm]; exact (continuous_mulVec _).aemeasurable)
     (by rw [view_z, ← (Infinity.Pole.legs_det h).1, sharp z]) s
  obtain ⟨i, a⟩ := (m.1 g l s).le
  exact ((a.trans_eq (graph_eq_zero z _)).not_gt (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg s.duration_pos (s.age_nonneg _)) (s.mirror.age_nonneg _))).elim

end FormsAsCovers.Summit.Finer
