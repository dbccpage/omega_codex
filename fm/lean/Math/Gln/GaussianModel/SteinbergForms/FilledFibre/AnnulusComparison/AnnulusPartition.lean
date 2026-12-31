import Gln.GaussianModel.SteinbergForms.FilledFibre.Restriction.Main
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Points.LabelHaarMeasure
import Gln.GaussianModel.SteinbergForms.Crossing.Diagonal.LevelSets
import Gln.GaussianModel.SteinbergForms.FilledFibre.GenericFibre.LatticeInverseTranspose

noncomputable section
namespace SteinbergForms.Cover.Points
open GaussianFoundations Maass RankTwoForms ValuedField MeasureTheory Filter Topology Set Filling Filling.Stokes
open SteinbergRankThree (AdicField)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Setting Shtuka)
open scoped MatrixGroups Pointwise
variable [SteinbergRankThree.Datum]

section
variable {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m j : ℕ} {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G] [MeasureSpace G]
  {L : Setting K (m + 1) Γ G} [IsTopologicalGroup G] [m.AtLeastTwo] {A : Set (G × SL(m + 1, ℚ_[ℓ]))} {z y : Leaf.Pt (m + 1)} {k : SL(m + 1, ℚ_[ℓ])}

variable (j A) in
def colour (Λ : Set (Fin (m + 1) → ℚ_[ℓ])) : Set G := {g | ∃ (z : Leaf.Pt (m + 1)) (k : SL(m + 1, ℚ_[ℓ])), z.lattice j = Λ ∧ Placed {j} (k⁻¹ • z) ∧ (g, k) ∈ A}

variable (big : (10 * (m + 1)) ^ 6 ≤ ℓ) (inv : OfLabels (L.toG.prod L.toSL).range {j} (· ∈ A))
include big inv

theorem colour_eq (h : Placed {j} (k⁻¹ • z)) : colour j A (z.lattice j) = (·, k) ⁻¹' A := by
  refine Subset.antisymm (fun g ⟨y, s, e, p, a⟩ => ?_) fun _ a => ⟨z, k, rfl, h, a⟩
  have : s⁻¹ * k ∈ Points.level (m + 1) {j} := h.mem_level big (placed_iff.2 fun i n => ⟨(h i n).1, fun u => by
    have := p.single n u; cases Finset.mem_singleton.1 n
    rw [← mem_sites, Shtuka.mem_lattice_sl_smul] at this ⊢
    have r (a : SL(m + 1, ℚ_[ℓ])) : step j u • a.1 u = Matrix.vecMul (Pi.single u (step j u)) a.1 := (Matrix.single_vecMul ..).symm
    rwa [r, Matrix.vecMul_vecMul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel_right, ← e]⟩)
  simpa using (inv 1 (one_mem _) _ this (g, s)).mpr a

theorem colouring (o : IsOpen A) (null : ∀ k, volume (frontier ((·, k) ⁻¹' A)) = 0) : Colouring L (colour j A) := by
  have := L.borel
  have e (Λ) : colour j A Λ = ∅ ∨ ∃ k, colour j A Λ = (·, k) ⁻¹' A := (eq_empty_or_nonempty _).imp_right fun ⟨_, _, k, e, p, _⟩ => ⟨k, e ▸ colour_eq big inv p⟩
  have le (γ Λ g) : g ∈ colour j A Λ → L.toG γ * g ∈ colour j A {s | Matrix.vecMul s (L.toSL γ).1 ∈ Λ} := fun ⟨z, k, e, p, a⟩ =>
    ⟨L.toSL γ • z, L.toSL γ * k, Set.ext fun _ => e ▸ Shtuka.mem_lattice_sl_smul .., by simpa [mul_smul] using p, by simpa using (inv _ ⟨γ, rfl⟩ 1 (one_mem _) (g, k)).mpr a⟩
  refine ⟨fun Λ => ?_, fun Λ => by obtain h | ⟨k, h⟩ := e Λ <;> simp [h, null], fun γ Λ => Subset.antisymm (fun g h => mem_smul_set_iff_inv_smul_mem.2 ?_) (smul_set_subset_iff.2 (le γ Λ))⟩
  · obtain h | ⟨k, h⟩ := e Λ <;> rw [h]; exacts [.empty, (o.preimage (by fun_prop)).measurableSet]
  · simpa [← Matrix.SpecialLinearGroup.coe_mul, -Matrix.SpecialLinearGroup.coe_inv] using le γ⁻¹ _ g h

variable [T2Space G] [LocallyCompactSpace G] [SigmaCompactSpace G] {𝒦 : Ultrafilter ℕ} {S : Shared L}

theorem sideOf_colour (B : Stokes.Built 𝒦 S) {J} (t : Tubular B.filled J) (mem : j ∈ J) (off : ∀ᶠ y in B.fibre.gauss.mean.ae, label B.filled J y ∉ frontier A) :
    ∀ᶠ y in B.fibre.gauss.mean.ae, sideOf j (colour j A) (B.place y) ↔ label B.filled J y ∈ A := by
  have core := t.core (r := 0) (.inl rfl)
  rw [deep_zero] at core
  filter_upwards [off, core, B.levels.stages.ae_mean (1, 0) (p := fun y => ∀ i, S.back.rep (y i) = y i) fun l i =>
    S.back.rep_eq (S.leaves_eq ▸ (B.levels.level i).leaves_subset _ _ (((B.levels.level i).list (1, 0)).point_mem (l i)).1)] with y off c home
  obtain ⟨leaf, placed⟩ := t.at_label c
  let w := label B.filled J y
  have near : ∀ᶠ u in 𝓝 w, u ∈ A ↔ w ∈ A := by
    obtain h | h := (compl_frontier_eq_union_interior (s := A)).le off <;> filter_upwards [mem_interior_iff_mem_nhds.1 h] with u k
    exacts [iff_of_true k (interior_subset h), iff_of_false k (interior_subset h)]
  simp only [sideOf, decide_eq_true_eq]
  simp only [Stokes.Built.place, B.back, Ultrafilter.coe_map, eventually_map]
  refine (eventually_congr ?_).trans eventually_const
  filter_upwards [(leaf.prodMk_nhds (tendsto_const_nhds (x := w.2))).eventually near, placed] with i a p
  rw [home i]; exact (Set.ext_iff.1 (colour_eq big inv (z := (y i).2) (k := w.2) fun _ n => p _ (Finset.mem_singleton.1 n ▸ mem)) _).trans a

end

variable [Datum] {P : SplitPrime D ℓ} {J : Finset ℕ} {A : Set (Pos P)}

theorem OfLabels.null_slice (i : OfLabels (leafLattice P) J (· ∈ A)) (z : haar P (frontier A) = 0) (k) : volume (frontier ((·, k) ⁻¹' A)) = 0 := by
  classical
  rw [haar, Measure.map_apply (map_continuous flip).measurable isClosed_frontier.measurableSet] at z
  have null : volume (flip ⁻¹' frontier A) = 0 := by
    simpa using indicator_ae_eq_zero.1 (Howe.ae_eq_of_prob (d := P.diag) (f := (flip ⁻¹' frontier A).indicator (1 : Pos P → ℝ)) (φ := 0)
      (fun γ z => if_congr (by rw [mem_preimage, map_mul]; exact (i.frontier.left ⟨γ, rfl⟩ _).to_iff) rfl rfl) (fun _ _ => rfl) (indicator_meas_zero z))
  have sub : frontier ((·, k) ⁻¹' A) ×ˢ {s | k⁻¹ * (flip ((1, s) : Pos P)).2 ∈ Points.level n J} ⊆ flip ⁻¹' frontier A := fun w ⟨a, b⟩ => by
    simpa using! (i.frontier 1 (one_mem _) _ b (w.1, k)).mpr ((show Continuous ((·, k) : P.G → _) by fun_prop).frontier_preimage_subset _ a)
  refine (mul_eq_zero.1 ((Measure.prod_prod ..).symm.trans (measure_mono_null sub null))).resolve_right
    ((isOpen_level.preimage (by fun_prop)).measure_ne_zero _ ⟨(flip.symm ((1, k) : Pos P)).2, ?_⟩)
  change k⁻¹ * (flip (flip.symm ((1, k) : Pos P))).2 ∈ Points.level n J
  simp

theorem _root_.SteinbergForms.Crossing.IsForm.isOpen_labels {a φ} (f : Crossing.IsForm a φ) (j s) : IsOpen (Crossing.labels P φ j s) :=
  have := f.continuous; isOpen_lt continuous_const (by fun_prop)

theorem _root_.SteinbergForms.Filling.Stokes.Passage.cuts_labels {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {Λ : FilledFibreOverMultiple.Leaves P K} {S : Shared Λ.setting} {𝒦 X j}
    {Y : Fin 2 → Stokes.Built 𝒦 S} (p : Passage Y X) (kind : ∀ y ∈ X.A.set 0, HasKind j y) (big : (10 * n) ^ 6 ≤ ℓ) (o : IsOpen A)
    (inv : ∀ {J}, j ∈ J → OfLabels (leafLattice P) J (· ∈ A)) (null : haar P (frontier A) = 0) :
    p.annulus.Cuts (fun i y => sideOf j (colour j A) ((Y i).place y)) (ℓ ^ j) ∧ ∀ i J, Tubular (Y i).filled J → j ∈ J →
      ∀ᶠ y in (Y i).fibre.gauss.mean.ae, sideOf j (colour j A) ((Y i).place y) ↔ label (Y i).filled J y ∈ A := by
  have own := inv (Finset.mem_singleton_self j)
  have col := colouring (L := Λ.setting) (j := j) (A := A) big own o (own.null_slice null)
  refine ⟨p.cuts (j := j) (lab := colour j A) big kind col, fun i J t k => sideOf_colour (L := Λ.setting) (j := j) (A := A) big own (Y i) t k ?_⟩
  have := t.prob_le (spreads (P := P)) (r := 0) (.inl rfl) (inv k).frontier isClosed_frontier
  rw [deep_zero, Measure.real, null] at this
  exact ((Y i).filled.gauss.mean.prob_mono fun _ => not_not.1).trans this

end SteinbergForms.Cover.Points
