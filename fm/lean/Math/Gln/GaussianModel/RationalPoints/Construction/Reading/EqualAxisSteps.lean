import Gln.GaussianModel.RationalPoints.Construction.Reading.NearDiagonal
import Gln.GaussianModel.RationalPoints.Construction.Reading.HarderNarasimhanSteps

noncomputable section
namespace GaussianFoundations.Points.Construction
open Lin.Sub MeasureTheory Galois Topology
open Filter hiding mem_bot mem_top mem_map mem_comap mem_sup map comap pi ker
open Zeros (Spectrum)
variable {Z : Flow} {S : Spectrum Z} {k : Type} [Field k] [Ground k] {ι κ σ τ E U X : Type} [Finite ι] [Finite κ] [Fintype σ] [Fintype τ] [Variety k X]
  [AddCommGroup E] [Module ℝ E] [ShiftRightModule S E] [AddCommGroup U] [Module ℝ U] [ShiftRightModule S U] {K : Lin} [Ranked K] [Module k K.M] [Linear k K]

namespace Param
variable {ι : Type} [Fintype ι] {A A' : K.Sub ι} {ℓ : ι → k} {u : ι → Module.End k K.M} (p : Param A ℓ u)
include p

theorem rk_scalarMap (l : A' ≤ A) : rk (A'.scalarMap₂ (.of fun _ : Unit => ℓ)) = rk A' := rank_scalarMap_eq_of_injOn fun v m e => funext fun i => by
  have : ∑ j, ℓ j • v j = 0 := by simpa [act_apply] using congrFun e ()
  rw [← p.eq (l m), this]; simp

theorem exists_image (l : A' ≤ A) (B : K.Sub κ) :
    ∃ f : Matrix κ (ι × κ) k, ∀ Y ≤ A'.tens B, rk (Y.scalarMap₂ f) = rk Y ∧ Y.scalarMap₂ f ≤ B ⊓ (A'.scalarMap₂ (.of fun _ : Unit => ℓ)).pow κ := by
  refine ⟨scalarMatrixOf k fun z j => ∑ i, ℓ i • z (i, j), fun Y h => ⟨rank_scalarMap_eq_of_injOn fun z m e => funext fun ⟨i, j⟩ => ?_, scalarMap_le_iff_le_scalarComap.2 fun z m => ?_⟩⟩
  · rw [act_scalarMatrix_of_formula, funext_iff] at e; rw [← p.eq (l ((mem_tens.1 (h m)).1 j)) i, e]; simp
  · rw [mem_scalarComap, act_scalarMatrix_of_formula]
    exact ⟨fun_sum_mem fun i _ => B.smul_mem (ℓ i) ((mem_tens.1 (h m)).2 i), mem_pow.2 fun j => mem_scalarMap.2 ⟨_, (mem_tens.1 (h m)).1 j, act_eq ..⟩⟩

end Param

variable [Uncountable k]

theorem acts_of_keepers (P : Point k K) {A : K.Sub ι} (h : P.ring ≤ A.stabilizerSubalgebra k) : Acts P.coords.c A (P pencil) := by
  have p := P.coords.pencil
  have inj {z} (m : z ∈ P pencil) (e : z 1 = P.coords.c • z 0) : z = 0 := funext fun i => by rw [← p.eq m]; simp [e]
  refine ⟨P.rk_pencil_eq, inj, .trans (rank_scalarMap_eq_of_injOn (f := contract ι P.coords.c) fun z m e => funext fun i => ?_).symm <|
    congrArg rk (((scalarMap₂_mono _ inf_le_left).trans (scalarMap_contract_le A)).antisymm fun z m => ?_)⟩
  · exact congrFun (inj ((mem_tens.1 m).2 i.1) (by simpa [contract, sub_eq_zero] using congrFun e i.1)) i.2
  · refine mem_scalarMap.2 ⟨fun i => ![P.coords.s, P.coords.t] i.2 (z i.1), mem_tens.2 ⟨Fin.forall_fin_two.2 ⟨h P.s_mem z m, h P.t_mem z m⟩, fun i => p.mem (z i)⟩, ?_⟩
    simp [contract, Point.Chart.t_eq]

namespace FlatSheafReading
variable {W : FlatSheaf k (Fin 2 → E) K} (y : FlatSheafReading σ W) {H H' : ℕ+} {i j : Fin 2} {a b : σ → GaussianInt} {u : E} {G : ℝ → K.Sub Unit} {s t : ℝ}

theorem ring_le_keepers : (y.point H' j b).ring ≤ (y.point H i a pencil).stabilizerSubalgebra k := by
  rw [← y.point_mul (H := H') H, ← y.point_mul (H := H) H', y.point_apply .pencil, mul_comm]; exact LPoint.ring_le_keepers (by fun_prop) _

theorem crossed (d : i ≠ j) : W.Crossed (Pi.single i u) (Pi.single j u) (y.point H i a pencil) (y.point H j a pencil) (y.point H j a).coords.c :=
  ⟨acts_of_keepers _ y.ring_le_keepers, Point.rk_pencil_eq _, y.fin_point, y.neutral_point (by simp [d]), y.neutral_point (by simp [d]), y.fin_point⟩

structure Peaks (H : ℕ+) (a : σ → GaussianInt) (u : E) (G : ℝ → K.Sub Unit) : Prop where
  invariant (s : ℝ) : y.Invariant (G s)
  peak (i : Fin 2) (s : ℝ) : W.Peak (Pi.single i u) (y.point H i a pencil) s (y.point H i a pencil ⊓ (G s).pow _)

namespace Peaks
variable {y} (h : y.Peaks H a u G)
include h

theorem mono : Monotone G := fun s t l => inf_eq_left.1 <| eq_of_le_of_rk_le inf_le_left <| by
  rw [← (h.1 s).rk_pencil (H := H) (i := 0) (a := a), ← ((h.1 s).inf (h.1 t)).rk_pencil (H := H) (i := 0) (a := a), pow_inf, ← inf_assoc]
  exact rk_mono (le_inf le_rfl (((h.2 0 s).mono (h.2 0 t) l).trans inf_le_right))

theorem eta_le (s) : y.eta H a (G s) u ≤ s * rk (G s) := by
  simpa [(h.2 0 s).h1_eq, (h.1 s).ht_pencil, (h.1 s).rk_pencil] using W.le_h1 (W.isBundleQuotientAlong_bot (h.2 0 s).fin) (Class.bot _) le_rfl bot_le s

theorem bot (l : s < 0) : G s = ⊥ := rk_eq_zero.1 (by nlinarith [y.eta_nonneg.trans (h.eta_le s), rk_nonneg (G s)])

theorem right (s) : Tendsto G (𝓝[>] s) (𝓝 (G s)) := by
  refine tendsto_iff_dist_tendsto_zero.2 ((tendsto_sub_nhds_zero_iff.2 ((continuous_rk.tendsto _).comp (W.tendsto_peak (s := s) fun t _ => h.2 0 t))).congr' ?_)
  exact eventually_nhdsWithin_of_forall fun t l => by simp [dist_comm, dist_of_le (h.mono l.le), (h.1 _).rk_pencil]

theorem top : Tendsto G atTop (𝓝 ⊤) := by
  have := ((continuous_rk.tendsto _).comp ((tendsto_step_atBot (isSubbundlePair_bot (W.bundle_eval_of_fin (h.2 0 0).top))).comp tendsto_neg_atTop_atBot)).const_sub 1
  rw [tendsto_iff_dist_tendsto_zero]
  simpa [← (h.2 0 _).eq, (h.2 0 _).fin, (h.2 0 0).top, (h.1 _).rk_pencil, Point.rk_pencil_eq, dist_of_le] using this

end Peaks

variable [FiniteDimensional ℝ E] [S.Growth] (flat : W.IsFlat)
include flat

theorem attains (d : i ≠ j) {A : K.Sub (Fin 2)} (keep : (y.point H j a).ring ≤ A.stabilizerSubalgebra k) (sub : W.IsBundleQuotientAlong (Pi.single i u) A (y.point H i a pencil)) (fin : W.Fin (Pi.single j u) A)
    (same : ∀ t ≤ s, W.h0 (Pi.single i u) ⊥ A t = W.h0 (Pi.single i u) ⊥ (y.point H i a pencil) t) (c)
    (bound : ∀ Y, W.Fin (Pi.single j u) Y → Y ≤ y.point H j a pencil ⊓ (A.scalarMap₂ (.of fun _ => ![-(y.point H i a).coords.c, 1])).pow _ →
      s * rk Y - W.ht (Pi.single j u) Y ≤ c) : W.h0 (Pi.single j u) ⊥ (y.point H j a pencil) s ≤ c := by
  have q i := W.isBundleQuotientAlong_bot (y.fin_point (H := H) (i := i) (a := a) (x := Pi.single i u) (A := pencil))
  obtain z | pos := le_or_gt s 0
  · simpa [W.h0_of_nonpos (q j) (Class.bot _) z] using bound ⊥ (Class.bot _) bot_le
  let n i := W.h0 (Pi.single i u) ⊥ (y.point H i a pencil)
  have key {i j} (d : i ≠ j) {A : K.Sub (Fin 2)} (keep : (y.point H j a).ring ≤ A.stabilizerSubalgebra k) sub fin same {M : ℝ → ℝ} (mono : Monotone M)
      (bound : ∀ t ≤ s, ∀ Y, W.Fin (Pi.single j u) Y → Y ≤ y.point H j a pencil ⊓ (A.scalarMap₂ (.of fun _ => ![-(y.point H i a).coords.c, 1])).pow _ →
        t * rk Y - W.ht (Pi.single j u) Y ≤ M t) : ∫ t in 0..s, n i t ≤ ∫ t in 0..s, M t := le_of_forall_pos_le_add fun ε p =>
    let ⟨ψ, m, b, small⟩ := exists_error_le (y.eta H a ⊤) (fun _ => y.eta_nonneg) u s (div_pos p pos)
    ((y.crossed d).integral_le b (y.near d b H a u m) flat (acts_of_keepers _ keep) sub pos same mono (fun t l Y f m => by
      obtain ⟨g, e⟩ := (y.point H i a).coords.pencil.exists_image sub.3 (y.point H j a pencil)
      grw [← bound t l _ (Class.kmap _ f) (e Y m).2, (e Y m).1, W.flatHeight_scalarMap_le g f]) fin).trans (add_le_add_right ((le_div_iff₀' pos).1 small) _)
  have le {j t Y Y'} (f : W.Fin (Pi.single j u) Y) (l : Y ≤ y.point H j a pencil ⊓ Y') : t * rk Y - W.ht (Pi.single j u) Y ≤ n j t := by
    simpa [sub_eq_neg_add] using W.le_h0 (q j) f bot_le (l.trans inf_le_left) t
  by_contra! big
  have cont := W.continuous_h0 (q j)
  exact ((key d.symm y.ring_le_keepers ⟨y.fin_point, y.fin_point, le_rfl⟩ y.fin_point (fun _ _ => rfl) (W.h0_mono (q i)) fun _ _ _ => le).trans
    (key d keep sub fin same ((W.h0_mono (q j)).min (monotone_const (c := c))) fun t l Y f m => le_min (le f m) (by grw [← bound Y f m, l]; simp))).not_gt
      (intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt pos (by fun_prop) cont.continuousOn (fun _ _ => min_le_left ..)
        ⟨s, ⟨pos.le, le_rfl⟩, min_lt_of_right_lt big⟩)

theorem exists_peaks [Complete K] (H a u) : ∃ G, y.Peaks H a u G := by
  choose Y p using fun j s => W.exists_peak (s := s) (y.fin_point (H := H) (i := j) (a := a) (x := Pi.single j u) (A := pencil)) fun t _ c b =>
    (exists_ne j).elim fun i d => y.attains flat d y.ring_le_keepers ⟨y.fin_point, y.fin_point, le_rfl⟩ y.fin_point (fun _ _ => rfl) c fun Y f l => b Y f (l.trans inf_le_left)
  have keep {i j} (d : i ≠ j) s H b : (y.point H j b).ring ≤ (Y i s).stabilizerSubalgebra k := fun r m =>
    (p i s).mem_keepers (Point.ring_le_ops (y.neutral_point (by simp [d])) m) (y.ring_le_keepers m)
  have neutral {i x} (z : x i = 0) s : W.Neutral x (Y i s) := by
    obtain l | l := lt_or_ge s 0
    · have := W.le_h1 (W.isBundleQuotientAlong_bot (p i s).fin) (Class.bot _) le_rfl bot_le s
      simp [(p i s).h1_eq] at this
      exact rk_eq_zero.1 (by nlinarith [W.ht_nonneg (p i s).fin, rk_nonneg (Y i s)] : rk (Y i s) = 0) ▸ Class.bot _
    obtain ⟨G⟩ := flat.sections (Pi.single i u) ⊥
    exact (G.on (s + 1) (by linarith)).neutral_step y.fin_point (y.neutral_point z) (p i s).fin (p i s).eq l (by simp)
  let G i s : K.Sub Unit := (Y i s).scalarMap₂ (.of fun _ => ![-(y.point H i a).coords.c, 1])
  have cross {i j} (d : i ≠ j) s : Y j s ≤ (G i s).pow _ := by
    have c : Continuous fun Y : K.Sub (Fin 2) => (Y.scalarMap₂ (.of fun _ => ![-(y.point H i a).coords.c, 1])).pow (Fin 2) := by fun_prop
    have le t (l : s < t) : Y j s ≤ (G i t).pow _ := (p j s).le_of_attains l fun c =>
      y.attains flat d (keep d t H a) (p i t).isBundleQuotientAlong_step (W.fin_of_neutral (neutral (x := Pi.single j u) (by simp [d]) t)) (fun _ => (p i t).h0_bot) c
    exact ge_of_tendsto ((c.tendsto _).comp (W.tendsto_peak (s := s) fun t _ => p i t)) (eventually_nhdsWithin_of_forall le)
  have same s : ∀ i, G i s = G 0 s := by
    have le {i j} (d : i ≠ j) : G j s ≤ G i s := scalarMap_le_iff_le_scalarComap.2 ((cross d s).trans (pow_le_scalarComap _ (G i s))) |>.trans_eq (pow_unit _)
    exact Fin.forall_fin_two.2 ⟨rfl, (le (by simp)).antisymm (le (by simp))⟩
  have inv s : y.Invariant (G 0 s) := by
    classical
    refine ⟨fun x => ?_, fun H => LPoint.preserves_iff.2 fun ⟨j, l⟩ r m => ?_⟩
    · rw [show x = ![0, x 1] + ![x 0, 0] by simp [funext_iff]]
      exact W.neutral_add (Class.kmap _ (neutral rfl s)) (same s 1 ▸ Class.kmap _ (neutral rfl s))
    obtain ⟨i, d⟩ := exists_ne j
    rw [← same s i]; rintro _ ⟨z, n, rfl⟩
    exact ⟨_, keep d s H (Pi.single l 1) (by simpa [point] using m) z n, act_linear ..⟩
  refine ⟨G 0, inv, fun j s => ?_⟩
  obtain ⟨i, d⟩ := exists_ne j
  convert p j s
  exact (eq_of_le_of_rk_le (le_inf (p j s).isBundleQuotientAlong_step.3 (same s i ▸ cross d s))
    (by rw [(inv s).rk_pencil, ← same s j, (y.point H j a).coords.pencil.rk_scalarMap (p j s).isBundleQuotientAlong_step.3])).symm

end FlatSheafReading
end GaussianFoundations.Points.Construction
