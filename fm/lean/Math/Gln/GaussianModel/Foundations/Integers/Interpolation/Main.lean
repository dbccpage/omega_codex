import Gln.GaussianModel.Foundations.Integers.Interpolation.InterpolationLemma
import Gln.GaussianModel.Foundations.Integers.Interpolation.LowPoints
import Gln.GaussianModel.Foundations.Integers.CoverAsCurve
import Gln.GaussianModel.Foundations.Integers.ThetaCode
import Gln.GaussianModel.Foundations.Limit.Main

noncomputable section
namespace GaussianFoundations.Integers
open Filter Topology MeasureTheory Places Galois _root_.GaussianFoundations.Flow Set

namespace Interpolation
variable {L L' : Lin} [World L] [World L'] [Sheaves L'] [Places L'] {Θ : Theta L} {F : Above Θ .line} {φ : Ext L L'} {c : Curve L' .line}
  {ψ : PartialFieldEmb F.field L'} (low : IsLow F φ c.C ψ)
include low

theorem IsLow.val_eq {v σ} (h : ∀ t, val v (φ (Θ.A t)) = val v (ψ (F.act σ (Θ.A t)))) {D : L.Sub Unit} (m : Θ.field D) :
    val v (φ D) = val v (ψ (F.act σ D)) := by
  let τ := ψ.comp (F.act σ) fun _ _ _ => F.act.mem σ
  let e := φ.toPartialRankEmbedding F.field.toClass
  have inv {ι : Type} [Finite ι] {X : L.Sub ι} (m : F.field X) : e.symm (φ X) = X := e.symm_apply_apply m
  let A := (PartialRankEmbedding.id _).agree (τ.toPartialRankEmbedding.comp e.symm fun _ _ _ => e.symm_mem) v fun m => c.C.neutral (low.const (F.act.mem σ (e.symm_mem m)))
  have iff {ι : Type} [Finite ι] {X : L.Sub ι} (m : F.field X) : A (φ X) ↔ val v (φ X) = val v (τ X) :=
    (and_iff_right ⟨X, m, rfl⟩).trans (by simp [inv m])
  suffices Θ.field.toClass ≤ A.preimage φ.toHom from (iff (F.le m)).1 (this m)
  rw [Theta.field, fieldOf_toClass, ((PartialRankEmbedding.closed_agree _ _ v _ (e.closed_range F.field.closed)).preimage φ.toEmb).span_le]
  refine ⟨fun _ _ X n => (iff (F.act.constants_le n)).2 ?_, fun p => (iff (F.field.perm_mem _ (F.le (Θ.mem _)))).2 ?_⟩
  · simp [τ, n, low.fix n]
  · simp only [τ.map_perm _ (F.le (Θ.mem _)), φ.map_perm, val_perm, h]; rfl

theorem IsLow.values {S : L.Sub Unit} (m : F.field S) (s : line) :
    (Continuous fun σ => ψ (F.act (σ * s) S)) ∧ ∀ σ, c.C (ψ (F.act (σ * s) S)) ∧ rk (ψ (F.act (σ * s) S)) ≤ rk S :=
  ⟨ψ.continuous (fun _ => F.act.mem _ m) ((F.act.continuous m).comp (continuous_mul_const s)), fun _ => ⟨low.const (F.act.mem _ m), by simp [m]⟩⟩

variable [MovingDivisors c] [Graphs c] (theta : ∀ z, c.A z = φ (Θ.A (line.pos z))) {y : c.Point} {s : line} (f : y.Fine)
  (point : ∀ z, y (c.A z) = ψ (Θ.A (line.pos (z * s))))
include theta f point

theorem IsLow.takes_self : ∀ᶠ π in 𝓝[>] 0, ∀ X, F.field X → Takes y (φ X) (rk X) 0 π := by
  have pure {v} (m : v ∈ given F φ ψ) : ∃ σ, y.Pure v σ ∧ ∀ X : L.Sub Unit, F.field X → val v (φ X) = val v (ψ (F.act (σ * s) X)) := by
    obtain ⟨σ, e, h⟩ := pure_of_given m
    exact ⟨σ * s⁻¹, fun z => by rw [point, theta, e]; simp [add_assoc], by simpa using h⟩
  have o : IsOpen (given F φ ψ) := isOpen_interior
  obtain ⟨n, pos⟩ : ∃ n : ℕ, 0 < volume ((y.graph ((Metric.ball 1 n).indicator fun _ => 1)).support ∩ given F φ ψ) := by
    refine exists_measure_pos_of_not_measure_iUnion_null fun z => o.measure_ne_zero volume low.nonempty (measure_mono_null_ae ?_ z)
    filter_upwards [f.ae_unit_pos] with v u m
    obtain ⟨n, l⟩ := exists_nat_gt (dist (y.offset v) 1)
    exact mem_iUnion.2 ⟨n, mul_ne_zero (u ((pure m).imp fun _ h => ⟨trivial, h.1⟩)).ne' (by simpa using l), m⟩
  have p := IsProfile.const (Metric.isOpen_ball (x := (1 : line)) (ε := n)).measurableSet Metric.isBounded_ball zero_le_one
  generalize (Metric.ball (1 : line) n).indicator (fun _ => (1 : ℝ)) = χ at *
  rw [← setIntegral_pos_iff_support_of_nonneg_ae (.of_forall (y.graph_nonneg p)) (f.integrable_graph p.2).integrableOn] at pos
  have mass := pos.trans_le ((setIntegral_le_integral (f.integrable_graph p.2) (y.ae_graph_nonneg p)).trans_eq (f.integral_graph p.2.1))
  filter_upwards [Ioo_mem_nhdsGT (div_pos pos mass)] with π l X x
  refine ⟨χ, _, p, mass, o.measurableSet, ((lt_div_iff₀ mass).1 l.2).le, _, (low.values x s).1, (low.values x s).2, fun v m σ u => ?_⟩
  obtain ⟨τ, u', e⟩ := pure m
  simp [u.unique u', e X x]

theorem IsLow.takes {D Y X S δ ε} (h : Controls D Y X S δ ε) (pos : 0 ≤ δ) (d : Θ.field D) (hY : F.field Y) (hX : F.field X) (hS : F.field S) :
    Takes y (φ X) (rk S) ε 1 := by
  have p := IsProfile.const (Metric.isOpen_ball (x := (1 : line)) (ε := 1)).measurableSet Metric.isBounded_ball zero_le_one
  refine ⟨_, univ, p, ?_, .univ, by rw [one_mul, setIntegral_univ, f.integral_graph p.2.1], _, (low.values hS s).1, (low.values hS s).2, fun v _ σ u => ?_⟩
  · rw [integral_indicator_const _ measurableSet_ball]
    exact smul_pos (ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_ne_top) one_pos
  let τ := ψ.comp (F.act (σ * s)) fun _ _ _ => F.act.mem _
  let w : PartialRankEmbedding (Neutral (L := L')) (Fib v) := ⟨⟨fun X => val v X, val_inf v, fun f _ => val_map v f, fun f _ => val_comap v f⟩, fun _ => (val v).rk_eq _⟩
  refine h (Fib v) ⟨⟨(val v).toLax.comp φ.toLax, by simp⟩, by simp [φ.map_perm, val_perm]⟩ _
    (w.comp τ.toPartialRankEmbedding fun _ _ _ m => c.C.neutral (low.const (F.act.mem _ m)))
    (fun g _ m => ⟨F.field.perm_mem g m, by simp [w, τ.map_perm g m, val_perm]⟩) (F.le d) hY hX hS
    ((dist_eq_zero.2 (low.val_eq (fun t => ?_) d)).trans_le pos)
  have := u (line.real t)
  rw [point, theta] at this
  simpa [F.act_theta, add_assoc] using this

end Interpolation
open Interpolation

class CurveGraphs : Prop where
  out {L : Lin} [World L] [Sheaves L] [Places L] (c : Curve L .line) : c.Reg ≤ c.Alg ∧ ∃ (_ : MovingDivisors c) (_ : Graphs c), PurePlaces c

instance interpolation [ThetaIsCurve] [CurveGraphs] : Interpolation where
  out {L _ _ _ _ Θ} F θ code := by
    obtain ⟨L₁, _, ⟨Λ⟩⟩ := HasLimits.out (hyperfilter ℕ) (fun _ => L) (fun _ => 1) Nat.hyperfilter_le_atTop fun _ => one_pos
    obtain ⟨j, keeps, -, diag⟩ := Λ.exists_ext
    obtain ⟨L', _, _, _, φ, c, keeps', swaps, theta, const⟩ := ThetaIsCurve.out (Θ.map j.weak) (Λ.hasSwaps_neutral fun _ => HasCopies.swaps)
    obtain ⟨reg, _, _, _⟩ := CurveGraphs.out c
    have low := (frequently_low Λ F code j φ @diag c theta const).and_eventually c.fine
    have above : c.Alg ≤ (φ.comp j).above Θ.field.toClass := c.alg_le (Ext.closed_above _ Θ.field.closed)
      (fun _ _ _ h => Ext.neutral_le_above _ Θ.constants_le (c.C.neutral h)) fun g z => by
        simpa [theta, j.map_perm, φ.map_perm] using (φ.comp j).above_self (Θ.field.perm_mem g (Θ.mem (line.pos z)))
    have copy {X : L.Sub Unit} {r ρ} : (∃ U, c.Reg U ∧ rk U ≤ r ∧ exc (φ.comp j X) U ≤ ρ) → ∃ U, Θ.field U ∧ rk U ≤ r ∧ exc X U ≤ ρ :=
      fun ⟨U, m, l, l'⟩ => ((φ.comp j).exists_near (keeps'.comp keeps) swaps (above (reg m)) X).imp fun _ h => ⟨h.1, h.2.1.trans_le l, h.2.2.1.trans_le l'⟩
    refine ⟨?_, fun ε e => ?_⟩
    · obtain ⟨π, p, h⟩ := exists_frequently (low.mono fun y ⟨⟨ψ, s, low, point⟩, f⟩ => low.takes_self theta f point)
      exact ⟨2 / π, fun X x η o => copy (interpolate (h.mono fun _ h => h X x) le_rfl (half_pos p) (half_lt_self p)
        (by field_simp; nlinarith) (by nlinarith))⟩
    obtain ⟨t, p, small, l⟩ : ∃ t > 0, t < 1 ∧ t < (1 - t) * ε :=
      ((eventually_lt_nhds one_pos).and (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa))).exists_gt
    exact ⟨t * ε / 2, by positivity, fun D Y X S d y x s δ o h => copy (interpolate (τ := 1 - t)
      (low.mono fun _ ⟨⟨ψ, _, low, point⟩, f⟩ => low.takes theta f point h o.le d y x s) (by positivity) (by linarith) (by linarith)
      (by nlinarith [rk_le_one S]) (by nlinarith))⟩

end GaussianFoundations.Integers
