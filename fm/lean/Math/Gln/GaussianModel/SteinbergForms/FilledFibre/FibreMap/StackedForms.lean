import Gln.GaussianModel.SteinbergForms.FilledFibre.FibreMap.GeneratorWeights
import Gln.GaussianModel.SteinbergForms.FilledFibre.FibreMap.LoebMeasure
import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.Defs
import Gln.GaussianModel.SteinbergForms.Theta.KernelFormula
import Gln.GaussianModel.SteinbergRankThree.Lamination.Products.ImagesKernels

noncomputable section

namespace SteinbergForms.Filling.Map
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology Theta
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Datum (ℓ)
open scoped MatrixGroups

variable [SteinbergRankThree.Datum] {σ : Scale} {m : ℕ} {G H Δ A I O : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] [Group Δ] {toH : Δ →* H}
  {mat : Δ →* GL (Fin (m + 1)) ℚ_[ℓ]} {𝒰 : Ultrafilter I} {k K₀ K : Lin} [Tensor k] [Tensor K₀] [Tensor K] [ValuedField K] [AdicField σ K] [Complete K₀]
  {Γ : Subgroup (G × SL(m + 1, ℚ_[ℓ]))} {V : ValuedPow 𝒰 1 K} {out : I → O} {y : O → SteinbergForms.Leaf.Roots SteinbergRankThree.Half.Cl} (Y : Filled Γ V out y)
  (𝒮 : Local.Sections σ A toH mat) (ι : G →* H) (c : Chow.Generic (m := m) (H := H) (A := A) k K₀ K) (p : Pattern k A)

structure Step (s t w ε : ℝ) (a : Fin 2 → Y.Pt → Bop V.K) : Prop where
  mem (j) : a j ∈ Y.forms (w • Stokes.border m)
  rank : rk ((p.map c.far).step c.family s) - ε ≤ Y.gauss.mean fun x => rk ((a 0 x).val.range ⊔ (a 1 x).val.range)
  exc_le : ∀ᶠ x in Y.large, c.Good 𝒮 ι V (Y.pt x) → ∀ j, exc (a j x).val.range ((p.map ((V.diag one_pos).comp c.const)).step (c.value 𝒮 ι V (Y.pt x)) t) ≤ ε

structure Stack (ε : ℝ) (B : Y.Pt → V.K.Sub Unit) : Prop where
  rank : rk ((p.map c.far).value c.family) - ε ≤ Y.gauss.mean fun x => rk (B x)
  exc_le : ∀ᶠ x in Y.large, c.Good 𝒮 ι V (Y.pt x) → exc (B x) ((p.map ((V.diag one_pos).comp c.const)).value (c.value 𝒮 ι V (Y.pt x))) ≤ ε

variable {Y 𝒮 ι c p} {s t w ε : ℝ} {S : Set Site}

theorem _root_.SteinbergForms.Filling.Filled.Steps.step {a} (h : Y.Steps 𝒮 ι c p s t w ε a) : Step Y 𝒮 ι c p s t w ε fun j => limFun V (a j) ∘ Y.pt :=
  ⟨fun j => Y.regular_mem (h.mem j), h.rank, (eventually_proper Y (Set.countable_range _)).mono fun _ a g j => h.exc_le j a.1 a.2 g⟩

theorem range_perm {K : Lin} [Tensor K] [ValuedField K] (g : Equiv.Perm Site) (a : Bop K) : (g • a).val.range = perm g a.val.range := by
  simp [Lin.Map.range, Lin.Map.image]

theorem Step.move {a} {q : Pattern k A} (h : Step Y 𝒮 ι c p s t w ε a) {g}
    (e : ∀ {L : Lin} [Tensor L] [Complete L] (j : SitedFieldEmbedding k L) x t, (q.map j).step x t = perm g ((p.map j).step x t)) : Step Y 𝒮 ι c q s t w ε (g • a) :=
  ⟨fun j => Y.perm_mem g (h.mem j), by simpa only [e, Pi.smul_apply, range_perm, ← Hom.map_sup, Emb.rk_eq] using h.rank,
    by simpa only [e, Pi.smul_apply, range_perm, Emb.excess_hom_eq] using h.exc_le⟩

omit [SteinbergRankThree.Datum] in
theorem map_move {L : Lin} [Tensor L] (p : Pattern k A) (g) (j : SitedFieldEmbedding k L) : (p.move g).map j = (p.map j).move g := by simp [Pattern.map, Pattern.move]; ext; simp

theorem Step.exists_off {a g} (h : Step Y 𝒮 ι c (p.move g) s t w ε a) {R : Set Site} (r : R.Countable) (u : S.Countable) (d : Disjoint R S) (o : ∀ i, On R (p.mark i)) :
    ∃ a, Step Y 𝒮 ι c p s t w ε a ∧ ∀ j, Off S (a j) := by
  replace h := h.move (q := p) (g := g⁻¹) fun j x t => by rw [map_move, ← Pattern.perm_step]; simp
  obtain ⟨T, t, on⟩ := Y.exists_sites fun j => ⟨_, h.mem j⟩
  obtain ⟨π, fix, far⟩ := GaussianFoundations.exists_copy (T := T \ R) r (t.mono Set.sdiff_subset) u Set.disjoint_sdiff_right
  refine ⟨_, h.move (g := π) fun j x t => (On.fixed (Pattern.on_step (p := p.map j) _ (fun i => j.on (o i)) t) fix).symm, fun j x => ?_⟩
  have := On.mono (On.copy (T := T \ R) (On.mono (on j x) (by simp)) fix) (d.symm.union_right far).subset_compl_left
  rwa [Hom.map_graph] at this

variable {N : ℕ} [NeZero N] {a : Fin N → Fin 2 → Y.Pt → Bop V.K}

variable (c p a) in
def mixture (x : Y.Pt) : V.K.Sub Unit := ((p.map ((V.diag one_pos).comp c.const)).slots N).mix fun i => (a i 0 x).val.range ⊔ (a i 1 x).val.range

variable (h : ∀ i : Fin N, Step Y 𝒮 ι c p (p.slack * (i / N)) (p.slack * ((i + 1) / N)) w ε (a i)) (on : p.label.In (On S)) (off : ∀ i j, Off S (a i j))
include h on off

theorem stack (e : 0 ≤ ε) : Stack Y 𝒮 ι c p (ε + ε + 4 / N) (mixture c p a) := by
  have o (x i) : ((p.map ((V.diag one_pos).comp c.const)).slots N).Off ((a i 0 x).val.range ⊔ (a i 1 x).val.range) :=
    Label.off_partition (Label.In.off (S := S) (fun U => ((V.diag one_pos).comp c.const).on (on U)) (Class.sup _ (Class.HasMap.image (off ..) (Class.top _)) (Class.HasMap.image (off ..) (Class.top _))))
  have step {L : Lin} [Tensor L] [Complete L] (q : Pattern L A) (x t) : (q.slots N).Off (q.step x t) := Label.off_partition (q.off_step x t)
  have near {L : Lin} [Tensor L] [Complete L] (q : Pattern L A) (x) {τ : ℝ} (m : τ ∈ Set.Icc 0 2) :=
    have := q.slack_pos
    q.dist_mix_of_le (x := x) (I := fun i : Fin N => q.step x (q.slack * ((i + τ) / N))) (fun _ => q.off_step x _) (fun _ => q.step_mono _ (by grw [m.2]))
      fun _ => q.step_mono _ (by grw [← m.1, add_zero])
  constructor
  · have := (abs_le.1 ((abs_rk_sub_le ..).trans (near (p.map c.far) c.family (τ := 0) (by simp)))).1
    rw [Maass.Partition.rk_mix _ fun _ => step _ _ _] at this
    simp only [mixture, Maass.Partition.rk_mix _ (o _), Weight.map_sum, Weight.const_mul]
    refine le_trans ?_ (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i).rank (rk_nonneg _))
    simp [mul_sub, ← Finset.sum_mul] at this ⊢; linarith
  filter_upwards [eventually_all.2 (h · |>.exc_le)] with x h g
  exact (excess_triangle₄ ..).trans (add_le_add (Maass.Partition.excess_mix_le _ (o x) (fun _ => step _ _ _) fun i =>
    (excess_sup_le₂ ..).trans (add_le_add (h i g 0) (h i g 1))) ((excess_le_dist₂ ..).trans (near _ _ (τ := 1) (by simp))))

theorem isMatrix_mixture (u : S.Countable) : ∃ f : Y.Pt → V.K.Map (Fin N × Fin 2) Unit, Y.IsMatrix (w • Stokes.border m) f ∧ ∀ x, (f x).range = mixture c p a x := by
  obtain ⟨T, t, o⟩ := Y.exists_sites fun q : Fin N × Fin 2 => ⟨_, (h q.1).mem q.2⟩
  choose e oe _ _ range using fun i => Bop.exists_proj_off (t.mono (Set.sdiff_subset (t := S))) (X := (p.map ((V.diag one_pos).comp c.const)).slots N i)
    (On.mono (S := S) (by rw [Pattern.slots_map]; exact SitedFieldEmbedding.on _ (on _)) fun _ m n => n.2 m)
  refine ⟨_, ⟨.of fun _ q => (fun _ => e q.1) * a q.1 q.2, fun _ q => Y.mul_mem' (Y.const_mem _) ((h _).mem _), fun _ => rfl⟩, fun x => ?_⟩
  have oa (i j) : (a i j x).On (T \ S) := On.inter (o (i, j) x) (off i j x)
  have ind (i j) := On.indep (Class.HasMap.image (oe i) (Class.top _)) (Class.HasMap.image (oa i j) (Class.top _)) disjoint_compl_left
  rw [range_row, ← Finset.univ_product_univ, Finset.sup_product_left]
  simp only [mixture, Maass.Partition.mix, Lin.Sub.pow_unit, ← range, inf_comm _ (e _).val.range, Indep.inf_sup (ind _ 0) (ind _ 1)]
  congr! 2 with i
  simp [Finset.univ_fin2, ← Bop.On.range_mul (oe i) (oa i _) disjoint_compl_left]

omit h on off in
theorem _root_.SteinbergForms.Filling.Filled.HasSteps.stack (h : Y.HasSteps 𝒮 ι c) (d b) {η : ℝ} (e : 0 < ε) (z : 0 < η) : ∃ B > 0, ∀ (p : Pattern k A) (M : ℝ),
    (p.map c.far).Regular c.family d b → η * M ≤ p.slack → p.degree + p.slack ≤ M → (∀ i, p.order i ≤ M) →
      ∃ (κ : Type) (_ : Fintype κ) (f : Y.Pt → V.K.Map κ Unit), Y.IsMatrix ((B * M) • Stokes.border m) f ∧ Stack Y 𝒮 ι c p ε fun x => (f x).range := by
  obtain ⟨N, N0, small⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ)).eventually_le_const (half_pos e))).exists
  have := NeZero.of_pos N0
  obtain ⟨δ, δ0, δε, δη⟩ : ∃ δ > 0, δ ≤ ε / 4 ∧ δ ≤ η / N := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
  refine (h d b δ δ0).imp fun B => .imp_right fun h p M r lo hi order => ?_
  obtain ⟨R, S, cr, cs, dis, mark, on⟩ := p.apart
  obtain ⟨g, far⟩ := Site.exists_disjoint cr Y.countable
  have s0 := p.slack_pos
  have M0 : 0 < M := by linarith [p.degree_pos]
  have this (i : Fin N) : ∃ a, Step Y 𝒮 ι c p (p.slack * (i / N)) (p.slack * ((i + 1) / N)) (B * M) δ a ∧ ∀ j, Off S (a j) := by
    obtain ⟨a, h⟩ := h (p.move g) (p.slack * (i / N)) (p.slack * ((i + 1) / N)) M (map_move p g c.far ▸ r.move g) (fun i => On.mono (On.image (mark i) g) far.subset_compl_left)
      (by positivity) (by grw [δη, div_mul_eq_mul_div, lo]; exact Eq.le (by ring))
      (le_trans (add_le_add le_rfl (mul_le_of_le_one_right s0.le (div_le_one_of_le₀ (mod_cast i.2) (by simp)))) hi) M0 order
    exact h.step.exists_off cr cs dis mark
  choose a step off using this
  obtain ⟨f, m, q⟩ := isMatrix_mixture step on off cs
  have s := Map.stack step on off δ0.le
  exact ⟨_, _, f, m, by simp only [q]; exact ⟨by linarith [s.1], s.2.mono fun _ h g => by linarith [h g]⟩⟩

end SteinbergForms.Filling.Map
