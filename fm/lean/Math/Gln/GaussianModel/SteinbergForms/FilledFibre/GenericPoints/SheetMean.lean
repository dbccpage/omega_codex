import Gln.GaussianModel.SteinbergForms.FilledFibre.GenericPoints.Defs
import Gln.GaussianModel.SteinbergForms.FilledFibre.GenericPoints.Tiling
import Gln.GaussianModel.SteinbergForms.FilledFibre.Irreducible.Level
import Gln.GaussianModel.SteinbergForms.FilledFibre.DiscFractions.DiagonalSchwarz
import Gln.GaussianModel.SteinbergForms.Local.GoodPoints

noncomputable section
namespace SteinbergForms.Filling.Typical
open GaussianFoundations Maass RankTwoForms Filter Topology Set MeasureTheory
open SteinbergRankThree (AdicField)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Pt Setting)
open Cells (apart)
open scoped MatrixGroups Pointwise
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Λ G : Type} [Group Λ] [Group G] [TopologicalSpace G]
  [MeasureSpace G] {L : Setting K (m + 1) Λ G} {v : Leaf.Vertex m} {R : Finset Leaf.Rim} {B V : Set (Pt (m + 1))}

theorem exists_mem_tube {v R} (X : L.Listing v R) (j) {t : ℝ} (o : 0 ≤ t) : ∃ z ∈ X.piece j, z ∈ (X.node j).tube t t :=
  ((X.hasMass j).exists_centre ⟨_, (X.point_mem j).2⟩ (r := Leaf.pw t) (Leaf.negPower_pos _) (Leaf.negPower_le_one.2 o)).imp fun z ⟨i, c⟩ =>
    ⟨i, (X.affinoid j).bounded.log_ne i, fun i =>
      ((div_le_iff₀ (Leaf.negPower_pos _)).1 (NNReal.coe_le_coe.1 (c i))).trans (mul_le_of_le_of_le_one (by cases (X.node j).2.1.1 i <;> rfl) (by simp))⟩

theorem exists_smul_piece (X : L.Listing v R) {j k} (e : X.node k = X.node j) : ∃ s : SL(m + 1, ℚ_[ℓ]), s • X.piece j = X.piece k := by
  obtain ⟨r, near, p⟩ := ((Chow.exists_radius (Leaf.Potential.tight_mem (X.affinoid k))).and self_mem_nhdsWithin).exists
  obtain ⟨t, o, orbit⟩ := ((eventually_ge_atTop 0).and (Leaf.Grid.Node.eventually_orbit v R ((X.affinoid k).bounded.union (X.affinoid j).bounded) p)).exists
  have h (j) := exists_mem_tube X j o
  obtain ⟨⟨z, a, b⟩, w, c, d⟩ := And.intro (h k) (h j)
  obtain ⟨s, l⟩ := orbit _ z ⟨.inl a, e ▸ b⟩ w ⟨.inr c, d⟩
  exact ⟨s, (X.eq_or_disjoint s e).resolve_right (not_disjoint_iff.2 ⟨_, smul_mem_smul_set c, (near _ _ l).2 a⟩)⟩

variable [MeasurableSpace SL(m + 1, ℚ_[ℓ])] [BorelSpace SL(m + 1, ℚ_[ℓ])] [BorelSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G]
  [(volume : Measure G).IsHaarMeasure] (μ : Measure SL(m + 1, ℚ_[ℓ])) [μ.IsHaarMeasure] {Γ : Subgroup (G × SL(m + 1, ℚ_[ℓ]))} [Countable Γ]
  {𝒜 : Set (Set (Pt (m + 1)))} {C : Set G} {ε : ℝ} {f : G × Pt (m + 1) → ℝ}

scoped instance instSecondCountableTopologySpecialLinearGroupFinHAddNatOfNatPadicℓ : SecondCountableTopology SL(m + 1, ℚ_[ℓ]) := inferInstanceAs (SecondCountableTopology {a : Fin (m + 1) → Fin (m + 1) → ℚ_[ℓ] | Matrix.det a = 1})

scoped instance instLocallyCompactSpaceSpecialLinearGroupFinHAddNatOfNatPadicℓ : LocallyCompactSpace SL(m + 1, ℚ_[ℓ]) :=
  IsClosed.locallyCompactSpace (s := {a : Fin (m + 1) → Fin (m + 1) → ℚ_[ℓ] | Matrix.det a = 1}) (isClosed_eq continuous_id.matrix_det continuous_const)

variable (L) in
omit [MeasurableSpace SL(m + 1, ℚ_[ℓ])] [BorelSpace SL(m + 1, ℚ_[ℓ])] [BorelSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G]
  [(volume : Measure G).IsHaarMeasure] in
theorem finite_lattice {C : Set (G × SL(m + 1, ℚ_[ℓ]))} (c : IsCompact C) : (↑(L.toG.prod L.toSL).range ∩ C).Finite :=
  ((L.proper (c.image continuous_fst) (c.image continuous_snd)).image (L.toG.prod L.toSL)).subset <| by
    rintro _ ⟨⟨γ, rfl⟩, i⟩; exact ⟨γ, ⟨⟨_, i, rfl⟩, _, i, rfl⟩, rfl⟩

scoped instance : Countable (L.toG.prod L.toSL).range :=
  ((countable_iUnion fun k => (finite_lattice L (isCompact_compactCovering _ k)).countable).mono (by simp [← inter_iUnion, iUnion_compactCovering]) :
    ((L.toG.prod L.toSL).range : Set (G × SL(m + 1, ℚ_[ℓ]))).Countable).to_subtype

open Classical in
abbrev nodeTiling (X : L.Listing v R) (j : X.J) : Tiling (L.toG.prod L.toSL).range :=
  have h (k) := (X.affinoid j).bounded.exists_isCompact (X.affinoid k).bounded
  { J := {k // X.node k = X.node j}
    cell k := X.leaves k ×ˢ {s | s • (X.point j).2 ∈ X.piece k}
    measurable k := (X.measurable k).prod <| IsOpen.measurableSet <| isOpen_iff_eventually.2 fun s i =>
      (eventually_prod_principal_iff.1 ((Leaf.Potential.tight_smul (X.affinoid j).bounded s).eventually (Leaf.Potential.tight_mem (X.affinoid k)))).mono
        fun _ h => (h _ (X.point_mem j).2).2 i
    hull := closure L.window ×ˢ ⋃ k, (h k).choose
    compact := L.isCompact_window.prod (isCompact_iUnion fun k => (h k).choose_spec.1)
    subset k := prod_mono ((X.leaves_subset k).trans subset_closure) fun s i => mem_iUnion_of_mem k.1 ((h k).choose_spec.2 s _ (X.point_mem j).2 i)
    unique x := by
      have o := (X.affinoid j).bounded.log_ne (X.point_mem j).2
      obtain ⟨p, h, u⟩ := X.unique (X.node j) x.1 (z := x.2 • (X.point j).2) (by simpa) fun i =>
        (Leaf.Grid.Node.dist_smul _ o ..).trans_le (X.dist_le j _ (X.point_mem j).2 i)
      refine ⟨(⟨_, p.1, rfl⟩, ⟨p.2, h.1⟩), by simpa [mul_smul] using h.2, ?_⟩
      rintro ⟨⟨_, γ, rfl⟩, k, e⟩ i
      cases u (γ, k) ⟨e, by simpa [mul_smul] using i⟩; rfl }

theorem weight_node (X : L.Listing v R) (j k) : (nodeTiling X j).weight (volume.prod μ) k = volume.real (X.leaves k) / X.covolume := by
  classical
  have h (k) : (volume.prod μ).real ((nodeTiling X j).cell k) = volume.real (X.leaves k) * μ.real {s | s • (X.point j).2 ∈ X.piece j} := by
    obtain ⟨s, e⟩ := exists_smul_piece X k.2
    rw [measureReal_prod_prod, ← e, Measure.real.eq_1 μ, ← measure_preimage_mul μ s]; simp [mul_smul, Measure.real]
  have p := (nodeTiling X j).sum_pos (volume.prod μ)
  simp only [Tiling.weight, h, ← Finset.sum_mul] at p ⊢
  rw [mul_div_mul_right _ _ (right_ne_zero_of_mul p.ne'), ← X.sum_volume (X.node j), Finset.sum_indicator_eq_sum_filter]
  exact congrArg _ (Finset.sum_subtype _ (by simp) fun k => volume.real (X.leaves k)).symm

variable (Γ) in
def sheetMean (f : G × Pt (m + 1) → ℝ) (z : Pt (m + 1)) : ℝ := lowerMean Γ (volume.prod μ) fun x => f (x.1, x.2 • z)

theorem sheetMean_smul (f) (s : SL(m + 1, ℚ_[ℓ])) (z) : sheetMean μ Γ f (s • z) = sheetMean μ Γ f z := by
  simpa [sheetMean, mul_smul] using lowerMean_right (Γ := Γ) (volume.prod μ) (fun x => f (x.1, x.2 • z)) (1, s)

namespace Gauge
variable (h : Gauge Γ 𝒜 C B ε f) (A : Tiling Γ)
include h

theorem mean_le {z : Pt (m + 1)} {c : A.J → ℝ} (l : ∀ j, ∀ x ∈ A.cell j, f (x.1, x.2 • z) ≤ c j) : sheetMean μ Γ f z ≤ A.mean (volume.prod μ) c :=
  A.lower_le _ (fun _ => (h.mem _).1) (fun γ i x => by simp [mul_smul, h.inv γ i]) l

include A in
theorem mean_mem (z) : sheetMean μ Γ f z ∈ Icc 0 1 :=
  ⟨(A.mean_const _ 0).ge.trans (A.le_lower _ (fun _ => (h.mem _).2) fun _ _ _ => (h.mem _).1), (h.mean_le μ A fun _ _ _ => (h.mem _).2).trans (A.mean_const _ 1).le⟩

theorem eventually_le (b : Leaf.Bounded B) (x : G × SL(m + 1, ℚ_[ℓ])) : ∀ᶠ p in 𝓝 x ×ˢ 𝓝 x, ∀ z : Pt (m + 1), (p.1.1, p.1.2 • z) ∈ C ×ˢ B →
    (p.2.1, p.2.2 • z) ∈ C ×ˢ B → f (p.1.1, p.1.2 • z) ≤ f (p.2.1, p.2.2 • z) + ε := by
  obtain ⟨U, u, r, p, near⟩ := h.near
  rw [← nhds_prod_eq]
  filter_upwards [(Continuous.tendsto' (f := fun p : (G × SL(m + 1, ℚ_[ℓ])) × G × SL(m + 1, ℚ_[ℓ]) => p.1.1⁻¹ * p.2.1) (by fun_prop) (x, x) 1 (by simp)).eventually_mem u,
    (Continuous.tendsto' (f := fun p : (G × SL(m + 1, ℚ_[ℓ])) × G × SL(m + 1, ℚ_[ℓ]) => (p.2.2 * p.1.2⁻¹).toGL) (by fun_prop) (x, x) 1 (by simp)).eventually
      (b.tame.eventually_smul p)] with p a c z i j
  have k : apart ((p.2.2 * p.1.2⁻¹) • p.1.2 • z) (p.1.2 • z) ≤ r := by 
    have := c (p.1.2 • z) i.2
    generalize p.2.2 * p.1.2⁻¹ = s at this; generalize p.1.2 • z = w at this; exact this
  rw [mul_smul, inv_smul_smul, Cells.apart_comm] at k
  exact near (p.1.1, p.1.2 • z) i (p.2.1, p.2.2 • z) j a k

theorem near_mean (k : ∀ x ∈ A.hull, x.1 ∈ C ∧ x.2 • V ⊆ B) : ∀ᶠ r in 𝓝[>] 0, ∀ z ∈ V, ∀ w ∈ V, apart z w ≤ r → sheetMean μ Γ f z ≤ sheetMean μ Γ f w + ε := by
  obtain ⟨U, u, r, p, near⟩ := h.near
  refine (Stage.Making.moves_near (A.compact.image continuous_snd) p).mono fun _ move z i w j a => csSup_le ⟨_, A, 0, fun _ _ _ => (h.mem _).1, rfl⟩ ?_
  rintro _ ⟨T, c, l, rfl⟩
  rw [← add_neg_le_iff_le_add, ← T.mean_add]
  refine T.le_lower _ (fun _ => (h.mem _).2) fun t x b => add_neg_le_iff_le_add.2 ((l t x b).trans ?_)
  obtain ⟨⟨γ, _⟩, c, -⟩ := A.unique x
  replace c := A.subset _ c
  simpa [mul_smul, h.inv _ γ.2] using near (_, _) ⟨(k _ c).1, (k _ c).2 ⟨z, i, rfl⟩⟩ (_, _) ⟨(k _ c).1, (k _ c).2 ⟨w, j, rfl⟩⟩
    ((inv_mul_cancel (γ.1 * x).1).symm ▸ mem_of_mem_nhds u) (move _ ⟨_, c, rfl⟩ z w a)

theorem touched_mean (b : Leaf.Bounded B) (k : ∀ x ∈ A.hull, x.1 ∈ C ∧ x.2 • V ∈ 𝒜 ∧ x.2 • V ⊆ B) : Touched V (3 * ε) (sheetMean μ Γ f) := fun z i => by
  obtain ⟨T, c, sub, fine⟩ := A.exists_fine (R := fun x y => ∀ z : Pt (m + 1), (x.1, x.2 • z) ∈ C ×ˢ B → (y.1, y.2 • z) ∈ C ×ˢ B →
    f (x.1, x.2 • z) ≤ f (y.1, y.2 • z) + ε) (h.eventually_le b)
  choose hc fine using fine
  have mem {x z} (a : x ∈ A.hull) (i : z ∈ V) : (x.1, x.2 • z) ∈ C ×ˢ B := ⟨(k x a).1, (k x a).2.2 ⟨z, i, rfl⟩⟩
  choose ψ psh top le using fun j => h.touched _ (k _ (hc j)).2.1 (k _ (hc j)).2.2 _ (k _ (hc j)).1 _ (smul_mem_smul_set i)
  refine ⟨fun z => T.mean (volume.prod μ) fun j => ψ j ((c j).2 • z) + -ε, .sum _ fun j _ =>
    (((psh j).smul (c j).2 fun _ => smul_mem_smul_set).add (Chow.IsWeight.const (-ε)).1).const_mul (T.weight_nonneg _ j), ?_, fun z i => ?_⟩
  · rw [← T.mean_add]; exact h.mean_le μ T fun j x a => by linarith [(fine j x a).1 z (mem (sub j a) i) (mem (hc j) i), top j]
  · exact T.le_lower _ (fun _ => (h.mem _).2) fun j x a => by linarith [(fine j x a).2 z (mem (hc j) i) (mem (sub j a) i), le j _ (smul_mem_smul_set i)]

end Gauge

theorem Gauge.eventually_node (h : Gauge (L.toG.prod L.toSL).range 𝒜 C B ε f) (w : L.window ⊆ C) : ∀ᶠ X in Limit.lists L v R, (∀ j, X.piece j ⊆ B) → ∀ j, ∀ z ∈ X.piece j,
    sheetMean μ (L.toG.prod L.toSL).range f z ≤ (nodeTiling X j).mean (volume.prod μ) (fun k => f (X.point k)) + ε := by
  obtain ⟨U, u, r, p, near⟩ := h.near
  refine (Filling.Limit.eventually_fine (inv_mem_nhds_one G u) p).mono fun X fine sub j z i => ?_
  rw [← Tiling.mean_add]
  refine h.mean_le μ _ fun k x ⟨a, b⟩ => ?_
  have c : x.2 • z ∈ X.piece k := (X.eq_or_disjoint x.2 k.2).resolve_right (not_disjoint_iff.2 ⟨_, smul_mem_smul_set (X.point_mem j).2, b⟩) ▸ smul_mem_smul_set i
  exact near _ ⟨w (X.leaves_subset k a), sub k c⟩ _ ⟨w (X.leaves_subset k (X.point_mem k).1), sub k (X.point_mem k).2⟩
    (by simpa [mem_smul_set_iff_inv_smul_mem] using (fine k).1 a) ((Cells.apart_comm ..).trans_le ((fine k).2 _ c))

end SteinbergForms.Filling.Typical
