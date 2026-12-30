import Gln.GaussianModel.SteinbergForms.Canonical.GaussPointTypes.PositionLaw
import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.Connectedness.Main

noncomputable section
namespace SteinbergForms.Canonical
open GaussianFoundations RankTwoForms Filter Topology MeasureTheory Filling
open SteinbergRankThree (Bop)
open scoped MatrixGroups Pointwise

namespace Graph
open SteinbergRankThree.Datum (ℓ)
variable [SteinbergRankThree.Datum] {n j q r s : ℕ} [n.AtLeastTwo] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] {Γ : Subgroup (G × SL(n, ℚ_[ℓ]))} {A : Set (G × SL(n, ℚ_[ℓ]))}

theorem nearby_at (big : (10 * n) ^ 6 ≤ ℓ) : Nearby j Γ fun Y M => Cover.Points.Tubular Y {j} → ∀ᶠ x in Y.gauss.mean.ae,
    ∀ {A : Set _}, Cover.Points.OfLabels Γ {j} (· ∈ A) → (Cover.Points.label Y {j} x ∈ A ↔ position j Y M x ∈ A) := by
  filter_upwards [eventually_isNearGraph big (det_step (j := j)) univ_mem] with M ⟨s, U, _, cU, _, nigh⟩ I O 𝒰 _ K _ _ V _ out y Y bumps circle t
  replace nigh := nigh bumps (by simpa [Cover.Points.step] using circle)
  obtain ⟨_, -, h, -⟩ := nigh.exists_cut (A := .univ) (.of t.lattice t.faithful) cU ⟨isOpen_univ, ⟨U, by simp [Stable]⟩, by simp⟩ (by simp [Stable])
  have core := t.core (r := 0) (.inl rfl)
  simp only [Cover.Points.deep, Pi.zero_apply, ite_self] at core; erw [Y.toric.vertex_zero] at core
  filter_upwards [h, core] with x h core A inv using (t.apply_eq inv (t.at_label core) (Spot.toAt (Classical.epsilon_spec h.2.1) t core nigh.big)).to_iff

theorem nearby_separated [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure] (big : (10 * n) ^ 6 ≤ ℓ)
    (st : ∀ᶠ u in 𝓝 1, ∀ γ ∈ Γ, ∀ w ∈ A, γ * w * (1, u) ∈ A) (null : ∀ k, ∀ᵐ g ∂μ, (g, k) ∉ frontier A) (L : Embeds Γ) : Nearby j Γ fun Y M => ∀ Z : Y.Pt → Bool,
      (∀ᶠ x in Y.gauss.mean.ae, position j Y M x ∉ frontier A ∧ (Z x ↔ position j Y M x ∈ A)) → Y.toric.Separated Z (ℓ ^ j) (M / 20) := by
  filter_upwards [eventually_isNearGraph big (det_step (j := j)) st] with M ⟨s, U, sub, cU, le, nigh⟩ I O 𝒰 _ K _ _ V _ out y Y bumps circle Z side δ p k
  have st : Stable Γ U A := fun γ a u b => sub b γ a
  replace nigh := nigh bumps (by simpa [Cover.Points.step] using circle)
  obtain ⟨e, peaks, H⟩ := nigh.exists_forms L cU (st.partition null) k p
  rw [Fintype.sum_bool] at peaks
  refine ⟨e, fun b => ⟨(H b).1, _, rfl, ?_⟩, fun b => peaks.deep fun j i => (b j i).trans (by linarith), fun l => peaks.unit ⟨l.1, by linarith [l.2]⟩⟩
  filter_upwards [side, Y.gauss.ae_le (H b).2, Y.gauss.ae_le (H b).1.lattice_le, Y.toric.vertex_zero ▸ ord_vertex (Y := Y) 0] with x side far int o
  choose _ _ o using o
  simp only [weight_term, o, Pi.zero_apply, sub_zero, mul_zero, add_zero, neg_zero] at far int
  split_ifs with z; swap; · exact Bop.deep_iff.2 int
  refine (far fun w spot m => ?_).mono (by gcongr; exact le_trans (by linarith [s.cast_nonneg (α := ℝ)]) (le_mul_of_one_le_right s.cast_nonneg (Nat.one_le_cast.2 NeZero.one_le)))
  replace m := nigh.mem_of_spot ((st.partition null).stable b).closure spot (show Spot _ Y _ x (position j Y M x) from Classical.epsilon_spec ⟨w, spot⟩) m
  rw [closure_compl] at m
  rw [z] at side
  cases b <;> exact m (interior_mono subset_closure ((self_sdiff_frontier _).le ⟨by simpa using side.2, by simpa using side.1⟩))

omit [n.AtLeastTwo] [T2Space G] in
theorem IsOpenNullBoundary.of [m : MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure] {U} (o : IsOpen A) (s : Stable Γ U A) (null : ∀ k, ∀ᵐ g ∂μ, (g, k) ∉ frontier A) : IsOpenNullBoundary Γ A := by
  obtain rfl : m = borel G := BorelSpace.measurable_eq
  let _ := borel G
  exact ⟨o, ⟨_, s⟩, fun k => (Measure.absolutelyContinuous_isHaarMeasure _ μ).ae_le (null k)⟩

end Graph

theorem ae_slice {G H A Q : Type} [Group G] [Group H] [Group A] [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace A] [IsTopologicalGroup G] [IsTopologicalGroup H]
    [IsTopologicalGroup A] [MeasurableSpace G] [MeasurableSpace H] [MeasurableSpace A] [BorelSpace G] [BorelSpace H] [BorelSpace A] [SecondCountableTopology G]
    [SecondCountableTopology H] [SecondCountableTopology A] [LocallyCompactSpace G] [LocallyCompactSpace H] [LocallyCompactSpace A] (μ : Measure G) (ν : Measure H) (ρ : Measure A)
    [μ.IsHaarMeasure] [ν.IsHaarMeasure] [ρ.IsHaarMeasure] (e : G × H ≃ₜ* A) (f : A → Q) {S} (h : ρ (f ⁻¹' S) = 0) (st : ∀ᶠ u in 𝓝 1, ∀ w, f (e w) ∈ S → f (e (w * (1, u))) ∈ S) (k) :
    ∀ᵐ g ∂μ, f (e (g, k)) ∉ S := by
  have := e.isHaarMeasure_map (μ.prod ν)
  have null := ae_of_ae_map (p := (· ∉ f ⁻¹' S)) (map_continuous e).aemeasurable
    ((Measure.absolutelyContinuous_isHaarMeasure ((μ.prod ν).map e) ρ).ae_le (measure_eq_zero_iff_ae_notMem.1 h))
  obtain ⟨v, a, b⟩ := (Measure.dense_of_ae (Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae null))).inter_nhds_nonempty
    ((continuous_const_mul k⁻¹).tendsto' k 1 (by simp) st)
  exact Eventually.mono a fun g a m => a (by simpa using b _ m)

namespace Position
variable [Datum] {S : Set Position}

theorem volume_null (h : haar S = 0) : volume (of ⁻¹' S) = 0 := by
  have := Measure.preimage_null_of_map_null continuous_of.aemeasurable h
  rw [IsLattice.prob, Measure.smul_apply, smul_eq_mul] at this
  obtain ⟨m, c, -⟩ := (IsLattice.exists_domain (NormOneGroup.of (B := D) FullAdeleRing)).choose_spec
  refine (IsLattice.isFundamentalDomain (NormOneGroup.of (B := D) FullAdeleRing)).measure_zero_of_invariant _ ?_ ((Measure.restrict_apply' m).symm.trans
    ((mul_eq_zero.1 this).resolve_left (ENNReal.inv_ne_zero.2 (measure_ne_top_of_subset subset_closure c.measure_ne_top))))
  rintro ⟨_, γ, rfl⟩; ext g
  rw [Set.mem_smul_set_iff_inv_smul_mem]; exact (congrArg (· ∈ S) (by simpa [Subgroup.smul_def] using of_mul γ⁻¹ g)).to_iff

variable [SteinbergRankThree.Datum] (c : Local.Choice)

theorem ae_notMem (h : haar S = 0) (st : ∀ᶠ u in 𝓝 1, ∀ w, Types.place c w ∈ S → Types.place c (w * (1, u)) ∈ S) (k) :
    ∀ᵐ g, Types.place c (g, k) ∉ S := by
  simp only [Types.place, Types.lift_eq] at st ⊢
  exact ae_slice volume volume volume (Types.unlift c).symm of (volume_null h) st k

end Position
end SteinbergForms.Canonical
