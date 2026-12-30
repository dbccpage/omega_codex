import Gln.Reciprocity.FontaineMazur.BaseCurve.Construction.GridDivisors
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Contact

noncomputable section

open MeasureTheory Real Filter Topology MetricLattice

namespace FontaineMazurTheory

open Weil

variable {Λ : DepthSpace} {E : Bundle Λ} {S : (ℝ → ℝ) → E.Sub} {L D D' : ℝ → ℝ} {η : Λ} {a δ : ℝ} {p : ℕ} {j : ℤ}

namespace BaseCurve

section

variable {X Y : ℕ → E.Sub} {X' Y' : E.Sub} (hX : Tendsto X atTop (𝓝 X')) (hY : Tendsto Y atTop (𝓝 Y'))

include hX hY

theorem red_le_of_tendsto (h : ∀ᶠ n in atTop, (X n).red η ≤ (Y n).red η) : X'.red η ≤ Y'.red η :=
  le_of_tendsto_of_tendsto (tendsto_const_nhds.subRed hX) (tendsto_const_nhds.subRed hY) h

theorem contact_eq_zero_of_tendsto (h : ∀ᶠ n in atTop, contact η (X n) (Y n) = 0) : contact η X' Y' = 0 :=
  tendsto_nhds_unique ((tendsto_const_nhds.contact hX hY).congr' h) tendsto_const_nhds

end

def boxed (D : ℝ → ℝ) (n : ℕ) : ℝ → ℝ := D ⊓ (n : ℝ) • block (-n) n

theorem regular_box (n : ℕ) : Regular ((n : ℝ) • block (-n) n) := (Regular.block _ _).smul _

theorem tendsto_boxed (D : ℝ → ℝ) (u : ℝ) : Tendsto (boxed D · u) atTop (𝓝 (D u)) := by
  have large (x : ℝ) := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop x
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [large (-u), large u, large (D u)] with n h₁ h₂ h₃
  simp [boxed, block_apply, neg_lt.1 h₁, h₂.le, h₃.le]

theorem IsDivisor.meanLimit_boxed (h : IsDivisor D) : MeanLimit (boxed D) D :=
  .of_ae (fun n => h.inf (.of_regular (regular_box n) (smul_nonneg n.cast_nonneg (block_nonneg _ _)))) h h.2
    (fun _ => inf_le_left) (.of_forall (tendsto_boxed D))

theorem isDivisor_lowered (hD : IsDivisor D) (hD' : IsDivisor D') : IsDivisor (lowered a δ id D D') := by
  refine ⟨lowered_nonneg hD'.1, hD'.2.mono' (AEMeasurable.aestronglyMeasurable ?_) (.of_forall fun u => ?_)⟩
  · exact hD'.2.aemeasurable.min (aemeasurable_const.max ((hD.2.comp_add_right a).aemeasurable.sub (by fun_prop)))
  · exact (Real.norm_of_nonneg (lowered_nonneg hD'.1 u)).trans_le (lowered_le u)

theorem Dominates.deg_le (dom : Dominates a δ D D') (hδ : 0 ≤ δ) (hD : IsDivisor D) (hD' : IsDivisor D') :
    deg D' ≤ deg D := by
  refine (integral_mono hD'.2 (hD.2.comp_add_right a) fun u => ?_).trans_eq (integral_add_right_eq_self D a)
  rcases le_or_gt (D' u) 0 with le | pos
  exacts [le.trans (hD.apply_nonneg _), (le_add_of_nonneg_right (by positivity)).trans (dom u pos)]

theorem Apart.of_le {A A' : ℝ → ℝ} (h : Apart p D D') (hA : 0 ≤ A) (hA' : 0 ≤ A') (le : A ≤ D) (le' : A' ≤ D') :
    Apart p A A' := fun u j =>
  (h u j).imp (fun e => ((le u).trans_eq e).antisymm (hA u)) fun e => ((le' _).trans_eq e).antisymm (hA' (u + _))

theorem fermat_of_compact (roch : ∀ M, RochBelow S M) (hp : p.Prime) (hδ : 0 ≤ δ)
    (h : ∀ {L D D'}, IsCompactDivisor L → IsCompactDivisor D → IsCompactDivisor D' → deg (L + D) < E.dim →
      deg (L + D') < E.dim → Dominates (j * log p) δ D D' → (S (L + D)).red η ≤ (S (L + D')).red η)
    (hL : IsDivisor L) (hD : IsDivisor D) (hD' : IsDivisor D') (dom : Dominates (j * log p) δ D D') :
    (S (L + D)).red η ≤ (S (L + D')).red η := by
  rcases le_or_gt E.dim (deg (L + D)) with large | lt
  · rw [(roch _).eq_bot (hL.add hD) le_rfl large]
    exact Bundle.Sub.red_mono bot_le _
  have l := hL.meanLimit_boxed
  have d := hD.meanLimit_boxed
  have d' : MeanLimit (fun n => lowered (j * log p) δ id (boxed D n) (boxed D' n)) D' :=
    .of_ae (fun n => isDivisor_lowered (d.1 n) (hD'.meanLimit_boxed.1 n)) hD' hD'.2
      (fun _ => lowered_le.trans inf_le_left) <| .of_forall fun u =>
      dom.tendsto_lowered (r := fun _ => id) tendsto_const_nhds (tendsto_boxed ..) (tendsto_boxed ..)
  refine red_le_of_tendsto ((l.add d).tendsto_sub' roch) ((l.add d').tendsto_sub' roch) ?_
  filter_upwards [(l.add d).tendsto_deg.eventually_lt_const lt] with n lt
  obtain ⟨A, hA⟩ := (l.1 n).exists_gridLimit hp (regular_box n) inf_le_right
  obtain ⟨B, hB⟩ := (d.1 n).exists_gridLimit hp (regular_box n) inf_le_right
  obtain ⟨C, hC⟩ := (d'.1 n).exists_gridLimit hp (regular_box n) (lowered_le.trans inf_le_right)
  obtain ⟨C, hC, dom⟩ := hB.exists_dominates hC hp hδ (dominates_lowered hδ fun _ => le_rfl)
  refine red_le_of_tendsto ((hA.mean.add hB.mean).tendsto_sub' roch) ((hA.mean.add hC.mean).tendsto_sub' roch) ?_
  filter_upwards [(hA.mean.add hB.mean).tendsto_deg.eventually_lt_const lt] with k lt
  refine h (hA.grid k).compact (hB.grid k).compact (hC.grid k).compact lt ?_ (dom k)
  linarith [(dom k).deg_le hδ (hB.mean.1 k) (hC.mean.1 k), (hA.mean.1 k).deg_add (hB.mean.1 k),
    (hA.mean.1 k).deg_add (hC.mean.1 k)]

theorem unramified_of_compact (roch : ∀ M, RochBelow S M) (pos : 0 < E.dim) (hp : p.Prime) (hη : 0 ≤ η)
    (h : ∀ {L D D'}, IsCompactDivisor L → IsCompactDivisor D → IsCompactDivisor D' → deg (L + D + D') < E.dim →
      Apart p D D' → contact η (S (L + D)) (S (L + D')) = 0)
    (hL : IsDivisor L) (hD : IsDivisor D) (hD' : IsDivisor D') (apart : Apart p D D') :
    contact η (S (L + D)) (S (L + D')) = 0 := by
  have small {L D D'} (hL : IsDivisor L) (hD : IsDivisor D) (hD' : IsDivisor D') (apart : Apart p D D')
      (lt : deg (L + D + D') < E.dim) : contact η (S (L + D)) (S (L + D')) = 0 := by
    have l := hL.meanLimit_boxed
    have d := hD.meanLimit_boxed
    have d' := hD'.meanLimit_boxed
    refine contact_eq_zero_of_tendsto ((l.add d).tendsto_sub' roch) ((l.add d').tendsto_sub' roch) ?_
    filter_upwards [((l.add d).add d').tendsto_deg.eventually_lt_const lt] with n lt
    obtain ⟨A, hA⟩ := (l.1 n).exists_gridLimit hp (regular_box n) inf_le_right
    obtain ⟨B, hB⟩ := (d.1 n).exists_gridLimit hp (regular_box n) inf_le_right
    obtain ⟨C, hC⟩ := (d'.1 n).exists_gridLimit hp (regular_box n) inf_le_right
    obtain ⟨B, C, hB, hC, apart⟩ := hB.exists_apart hC hp (apart.of_le (d.1 n).1 (d'.1 n).1 inf_le_left inf_le_left)
    refine contact_eq_zero_of_tendsto ((hA.mean.add hB.mean).tendsto_sub' roch)
      ((hA.mean.add hC.mean).tendsto_sub' roch) ?_
    filter_upwards [((hA.mean.add hB.mean).add hC.mean).tendsto_deg.eventually_lt_const lt] with k lt
    exact h (hA.grid k).compact (hB.grid k).compact (hC.grid k).compact lt (apart k)
  rcases lt_or_ge (deg (L + D + D')) E.dim with lt | large
  · exact small hL hD hD' apart lt
  have lim : Tendsto (fun x => size η * (E.dim - x)) (𝓝[<] E.dim) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  refine le_antisymm (ge_of_tendsto lim ?_) (contact_nonneg hη _ _)
  filter_upwards [Ioo_mem_nhdsLT pos] with x hx
  have total := pos.trans_le large
  obtain ⟨t, t0, t1, eq⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ deg (t • L + t • D + t • D') = x :=
    ⟨x / deg (L + D + D'), (div_pos hx.1 total).le, (div_le_one total).2 (hx.2.le.trans large), by
      rw [← smul_add, ← smul_add, deg_smul, div_mul_cancel₀ _ total.ne']⟩
  have le {A} (hA : IsDivisor A) : t • A ≤ A := fun u => mul_le_of_le_one_left (hA.1 u) t1
  have l := hL.smul t0
  have d := hD.smul t0
  have d' := hD'.smul t0
  have apart' := apart.of_le d.1 d'.1 (le hD) (le hD')
  refine (contact_le_of_le hη ((roch _).anti (l.add d) (hL.add hD) (add_le_add (le hL) (le hD)) le_rfl)
    ((roch _).anti (l.add d') (hL.add hD') (add_le_add (le hL) (le hD')) le_rfl)).trans ?_
  rw [small l d d' apart' (eq.trans_lt hx.2), (roch _).inf_of_disjoint l d d' apart'.disjoint le_rfl,
    (roch _).val_of_le ((l.add d).add d') le_rfl (eq.trans_le hx.2.le), eq, zero_add]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (CompleteMetricLattice.val_nonneg _)) (size_nonneg hη)

end BaseCurve

end FontaineMazurTheory
