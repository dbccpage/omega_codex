import Gln.GaussianModel.RationalPoints.Construction.Reading.OperatorGraphs
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Basic

noncomputable section
namespace GaussianFoundations.Points.Construction
open Lin.Sub MeasureTheory Topology
open Filter hiding mem_bot mem_top mem_map mem_comap mem_sup map comap pi ker
open Zeros (Spectrum)
variable {Z : Flow} {S : Spectrum Z} {k : Type} [Field k] {ι κ U : Type} [Finite ι] [Finite κ] [AddCommGroup U] [Module ℝ U] [ShiftRightModule S U]
  {K : Lin} [Ranked K] [Module k K.M] [Linear k K]

namespace FlatSheaf
variable {W : FlatSheaf k U K} {x : U} {E E' X Y : K.Sub ι} {s t : ℝ}

structure Peak (W : FlatSheaf k U K) (x : U) (Y : K.Sub ι) (s : ℝ) (E : K.Sub ι) : Prop where
  top : W.Fin x Y
  fin : W.Fin x E
  eq : W.ev x E = step ⊥ (W.ev x Y) (-s)

theorem excess_step_le₃ (h : W.IsBundleQuotientAlong x X Y) (s t : ℝ) :
    (t - s) * exc (step ⊥ (W.ev x Y) (-s)) (W.ev x X) ≤ W.h0 x ⊥ Y t - (t * rk X - W.ht x X) ∧
      (s - t) * exc (W.ev x X) (step ⊥ (W.ev x Y) (-s)) ≤ W.h0 x ⊥ Y t - (t * rk X - W.ht x X) := by
  have q := GaussianFoundations.isSubbundlePair_bot (W.bundle_eval_of_fin h.2)
  have b := bundle_step q (-s)
  have e := h0_step q (-s)
  have u := GaussianFoundations.le_h0 q (Bdl.sup b h.ev.1) bot_le (sup_le (step_le q _) h.ev.3)
  have v := GaussianFoundations.le_h0 q (Bdl.inf b h.ev.1) bot_le (inf_le_right.trans h.ev.3)
  have d := GaussianFoundations.ht_sup_add_inf b h.ev.1
  have r := eq_sub_of_add_eq (rk_sup_add_inf (step ⊥ (W.ev x Y) (-s)) (W.ev x X))
  simp only [excess_eq_rank_sub_rank_inf₂, inf_comm (W.ev x X), FlatSheaf.h0, FlatSheaf.ht]
  simp only [r, (W.ev x).rk_eq h.1, PHom.map_bot, GaussianFoundations.ht_bot, rk_bot, neg_neg] at *
  constructor <;> linarith [u s, u t, v s, v t]

namespace Peak
variable (h : W.Peak x Y s E)
include h

private theorem q : GaussianFoundations.IsSubbundlePair ⊥ (W.ev x Y) := GaussianFoundations.isSubbundlePair_bot (W.bundle_eval_of_fin h.top)

theorem isBundleQuotientAlong_step : W.IsBundleQuotientAlong x E Y := ⟨h.fin, h.top, ((W.ev x).le_iff h.fin h.top).1 (h.eq ▸ step_le h.q _)⟩

theorem h1_eq : W.h1 x ⊥ E s = 0 := by simpa [FlatSheaf.h1, h.eq] using (slopesGe_step h.q (-s)).h1_eq (w := s) (subquotient_left_step h.q _) (by simp)

theorem h0_eq : W.h0 x E Y s = 0 := by simpa [FlatSheaf.h0, h.eq] using (slopesLe_step h.q (-s)).h0_eq (w := s) (subquotient_step_right h.q _) (by simp)

theorem h0_bot (l : t ≤ s) : W.h0 x ⊥ E t = W.h0 x ⊥ Y t := (W.h0_sub_le (W.isBundleQuotientAlong_bot h.fin) h.isBundleQuotientAlong_step t).antisymm <| by
  simpa [W.h0_eq_zero h.isBundleQuotientAlong_step h.h0_eq l] using W.h0_subadd (W.isBundleQuotientAlong_bot h.fin) h.isBundleQuotientAlong_step t

theorem le_of_h1 (l : W.IsBundleQuotientAlong x X Y) (z : W.h1 x ⊥ X s ≤ 0) : X ≤ E := by
  rw [← (W.ev x).le_iff l.1 h.fin, h.eq]
  exact SlopesGe.le_step h.q ((slopesGe_iff (GaussianFoundations.isSubbundlePair_bot l.ev.1)).2 (by simpa [FlatSheaf.h1] using z)) (GaussianFoundations.isSubbundlePair_bot l.ev.1) bot_le l.ev.3

theorem mono (h' : W.Peak x Y t E') (l : s ≤ t) : E ≤ E' := h'.le_of_h1 h.isBundleQuotientAlong_step (W.h1_eq_zero (W.isBundleQuotientAlong_bot h.fin) h.h1_eq l).le

theorem mem_keepers {r} (n : r ∈ (W.Neutral x).ops k) (m : r ∈ Y.stabilizerSubalgebra k) : r ∈ E.stabilizerSubalgebra k := by
  obtain ⟨F, n, e⟩ := n
  let R : K.Sub (ι ⊕ ι) := inter fun i => F.graph.comap (.pull (Sum.map (fun _ => i) fun _ => i))
  have mem z : z ∈ R ↔ ∀ i, r (z (.inl i)) = z (.inr i) := by simp [R, Lin.Map.mem_graph, e, funext_iff]
  have n : W.Neutral x R := Class.inter _ fun _ => Class.comap _ n
  have f := Class.inf _ (Class.comap (f := .fst) _ h.fin) (W.fin_of_neutral n)
  have up {z} (m : z ∈ E) : Sum.elim z (fun i => r (z i)) ∈ E.comap .fst ⊓ R := mem_inf.2 ⟨by simpa, (mem _).2 fun _ => rfl⟩
  have inj (z) (m : z ∈ E.comap .fst ⊓ R) (e : Mat.fst.app z = 0) : z = 0 := by simp_all [funext_iff, eq_comm (a := (0 : K.M))]
  have onto : (E.comap .fst ⊓ R).map .fst = E := le_antisymm (map_le_iff.2 inf_le_left) fun z m => ⟨_, up m, by simp⟩
  refine fun z i => h.le_of_h1 (X := (E.comap .fst ⊓ R).map .snd) ⟨Class.map _ f, h.top, map_le_iff.2 fun z i => ?_⟩ ?_ ⟨_, up i, by simp⟩
  · simpa [(mem z).1 i.2] using m _ (h.isBundleQuotientAlong_step.3 (mem_comap.1 i.1))
  have a := W.h1_scalarMap_le (Mat.snd.toK k) (W.isBundleQuotientAlong_bot f) s
  have b := W.h0_le_of_injective (f := Mat.fst.toK k) (W.isBundleQuotientAlong_bot f) (W.isBundleQuotientAlong_bot h.fin) (by rw [scalarMap_toK_eq_map, onto])
    (by rw [scalarComap_toK]; exact le_bot_iff.1 fun z m => inj z m.1 m.2) s
  have c := W.h0_sub_h1 (W.isBundleQuotientAlong_bot f) s
  rw [← rk_map_eq inj, onto] at c; rw [scalarMap_bot, scalarMap_toK_eq_map] at a
  have d := W.h0_sub_h1 (W.isBundleQuotientAlong_bot h.fin) s
  simp only [W.ht_bot, rk_bot] at c d
  linarith [h.h1_eq, W.ht_inf_neutral (Class.comap (f := .fst) _ h.fin) n, W.ht_comap_le (Mat.fst (κ := ι)) h.fin]

theorem le_of_attains (l : s < t) (a : ∀ c, (∀ E, W.Fin x E → E ≤ Y ⊓ X → t * rk E - W.ht x E ≤ c) → W.h0 x ⊥ Y t ≤ c) : E ≤ X := by
  have := a (W.h0 x ⊥ Y t - (t - s) * exc E X) fun E' f i => by
    have := (excess_step_le₃ ⟨f, h.top, i.trans inf_le_left⟩ s t).1
    rw [← h.eq, (W.ev x).exc_apply_apply h.fin f] at this
    nlinarith [excess_mono₃ (le_refl E) (i.trans inf_le_right)]
  exact excess_eq_zero₂.1 (by nlinarith [exc_nonneg E X])

end Peak

theorem tendsto_peak {E : ℝ → K.Sub ι} (h : ∀ t ≥ s, W.Peak x Y t (E t)) : Tendsto E (𝓝[>] s) (𝓝 (E s)) := by
  have e : ∀ᶠ t in 𝓝[>] s, W.Peak x Y t (E t) := eventually_nhdsWithin_of_forall fun t l => h t l.le
  rw [← (W.ev x).tendsto_iff (e.mono fun _ h => h.fin) (h s le_rfl).fin, (h s le_rfl).eq]
  exact ((tendsto_step (h s le_rfl).q (-s)).comp (tendsto_neg_nhdsGT.mono_right (nhdsWithin_mono _ Set.Iio_subset_Iic_self))).congr' (e.mono fun _ h => h.eq.symm)

theorem exists_peak [Complete K] (f : W.Fin x Y)
    (a : ∀ t > s, ∀ c, (∀ E, W.Fin x E → E ≤ Y → t * rk E - W.ht x E ≤ c) → W.h0 x ⊥ Y t ≤ c) : ∃ E, W.Peak x Y s E := by
  have q := GaussianFoundations.isSubbundlePair_bot (W.bundle_eval_of_fin f)
  let C := {E : K.Sub ι | W.Fin x E ∧ W.ht x E ≤ (|s| + 1) * Nat.card ι + 1}
  have : CompleteSpace C := (W.closed x _).completeSpace_coe
  have i : Isometry fun E : C => W.ev x E.1 := .of_dist_eq fun a b => (W.ev x).dist_eq a.2.1 b.2.1
  suffices step ⊥ (W.ev x Y) (-s) ∈ Set.range fun E : C => W.ev x E.1 from this.elim fun E e => ⟨E, f, E.2.1, e⟩
  refine (Metric.mem_of_closed' i.isClosedEmbedding.isClosed_range).2 fun ε p => ?_
  obtain ⟨δ, d, near⟩ := Metric.tendsto_nhdsWithin_nhds.1 (tendsto_step q (-s)) (ε / 3) (by positivity)
  obtain ⟨θ, pos, l₁, l₂⟩ : ∃ θ, 0 < θ ∧ θ < δ / 2 ∧ θ < 1 := by simpa using exists_between (lt_min (half_pos d) one_pos)
  have near := near (x := -(s + 2 * θ)) (by simp [pos.le]) (by simp [abs_of_pos pos]; linarith)
  have := mt (a (s + θ) (by simpa) (W.h0 x ⊥ Y (s + θ) - min 1 (θ * (ε / 3)))) (not_le.2 (sub_lt_self _ (by positivity)))
  push Not at this
  obtain ⟨E, e, l, big⟩ := this
  have u := (excess_step_le₃ ⟨e, f, l⟩ s (s + θ)).1
  have v := (excess_step_le₃ ⟨e, f, l⟩ (s + 2 * θ) (s + θ)).2
  refine ⟨_, ⟨⟨E, e, ?_⟩, rfl⟩, ?_⟩
  · nlinarith [W.h0_nonneg (W.isBundleQuotientAlong_bot f) (s + θ), min_le_left 1 (θ * (ε / 3)), rk_le_card E, rk_nonneg E, le_abs_self s, abs_nonneg s]
  · have := (excess_triangle₄ (W.ev x E) (step ⊥ (W.ev x Y) (-(s + 2 * θ))) _).trans_lt (add_lt_add_right ((excess_le_dist₂ ..).trans_lt near) _)
    rw [dist_eq_excess_add_excess]; nlinarith [min_le_right 1 (θ * (ε / 3))]

end FlatSheaf
end GaussianFoundations.Points.Construction
