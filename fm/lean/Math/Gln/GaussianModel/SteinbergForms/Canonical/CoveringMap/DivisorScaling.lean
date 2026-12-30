import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.Fibre.Defs
import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.Main

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open scoped NNReal MatrixGroups

variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] {s : ℝ} {D : Divisor n}

theorem Divisor.combination_smul (f : Wall n → ℝ) : Finsupp.linearCombination ℝ (s * f ·) D = Finsupp.linearCombination ℝ f (s • D) := by
  rw [map_smul]; simp [Finsupp.linearCombination_apply, Finsupp.mul_sum, mul_left_comm]

abbrev Forms.stretch (Y : Forms n K) (p : 0 < s) : Forms n K where
  Pt := Y.Pt
  large := Y.large
  ord y l := s * Y.ord y l
  ord_coord := Y.ord_coord.mono fun _ h k => by simpa [← Set.range_comp, Function.comp_def] using (monotone_mul_left_of_nonneg p.le).map_isLeast (h k)
  forms D := Y.forms (s • D)
  forms_mono _ _ l := Y.forms_mono (smul_le_smul_of_nonneg_left l p.le)
  const_mem := by simpa using Y.const_mem
  mul_mem a b := by simpa using Y.mul_mem a b
  perm_mem := Y.perm_mem
  exists_on := Y.exists_on
  bounded m := by simpa only [Divisor.combination_smul] using Y.bounded m

theorem Forms.weight_stretch (Y : Forms n K) (p : 0 < s) (y) : (Y.stretch p).weight y D = Y.weight y (s • D) := Divisor.combination_smul _

abbrev Frames.stretch (Y : Frames n K) (p : 0 < s) : Frames n K where
  toForms := Y.toForms.stretch p
  sites := Y.sites
  countable := Y.countable
  dim D := Y.dim (s • D)
  act D E := Y.act (s • D) (s • E)
  act_add a b := Y.act_add (by rwa [← smul_sub]) (by rwa [← smul_sub])
  act_mul a b := Y.act_mul (by rwa [← smul_sub]) (by rwa [← smul_sub])
  act_const _ := Y.act_const _
  act_perm a := Y.act_perm (by rwa [← smul_sub])
  act_le h := Y.act_le (by rw [← smul_sub]; exact ⟨h.1, by simpa only [Forms.weight_stretch] using h.2⟩)
  unit := Y.unit * s ^ (2 * (n - 1))
  unit_pos := mul_pos Y.unit_pos (pow_pos p _)
  rk_frame D := by rw [Y.rk_frame, Divisor.volume_smul p.le, mul_assoc]

namespace Frames
variable {Y : Frames n K}

abbrev List.stretch (v : Y.List) (p : 0 < s) : (Y.stretch p).List where
  metric k y := s * v.metric k y
  mean := v.mean
  full_le := v.full_le
  height := v.height.comp (s • .id)
  height_eq D := (v.height_eq (s • D)).mono fun y h => .trans (by rw [Y.weight_stretch p]; simp [mul_left_comm, mul_assoc]) h
  value := v.value
  jet D E := v.jet (s • D) (s • E)

theorem List.weight_stretch (v : Y.List) (p : 0 < s) (y) : (v.stretch p).weight y D = v.weight y (s • D) :=
  congr($(Y.weight_stretch p y) + $(by simp [mul_left_comm, mul_assoc]))

theorem List.integral_stretch (v : Y.List) (p : 0 < s) {a} : (v.stretch p).Integral D a ↔ v.Integral (s • D) a :=
  ⟨fun h => ⟨h.1, by simpa only [List.weight_stretch] using h.2⟩, fun h => ⟨h.1, by simpa only [List.weight_stretch] using h.2⟩⟩

theorem List.vanishes_stretch (v : Y.List) (p : 0 < s) {t a} : (v.stretch p).Vanishes D t a ↔ v.Vanishes (s • D) t a :=
  ⟨fun h => ⟨h.1, by simpa only [List.weight_stretch] using h.2⟩, fun h => ⟨h.1, by simpa only [List.weight_stretch] using h.2⟩⟩

theorem List.Sections.stretch {v : Y.List} (h : v.Sections) (p : 0 < s) : (v.stretch p).Sections := by
  intro J A ι _ _ _ D F E X c θ ε S e t u x k
  simp only [List.integral_stretch, smul_sub] at k ⊢
  obtain ⟨a, m, h⟩ := h (D := (s • D ·)) (F := (s • F ·)) (E := (s • E ·)) (X := X) e t u x k
  refine ⟨a, m, fun b => ⟨(h b).1, ?_⟩⟩
  exact (smul_add s (F b) (E b)).symm.subst (motive := fun H => ∀ M ≤ v.lattice H, (∀ r, v.Integral (s • E b) r → Off (Y.sites ∪ S) r →
    (Y.act (s • F b) H r).act ((∑ j, (Y.act (s • D j) (s • F b) (c b j)).comp (X j)).act (ball 0)) ≤ M) →
      rk (Y.frame (s • E b)) * v.depth (s • F b) (θ b) (∑ j, c b j * a j) ≤ len M (twist (θ b) (v.lattice H)) + ε) (h b).2

theorem List.Saturated.stretch {v : Y.List} (h : v.Saturated) (p : 0 < s) : (v.stretch p).Saturated := by
  intro J _ D E ε a q c f S 𝒰 t u x y z k
  simp only [List.integral_stretch, smul_add, smul_comm s (ε _)] at x y ⊢
  exact h (D := (s • D ·)) 𝒰 t u x y z fun i => ⟨_, (k i).choose_spec⟩

abbrev Vertex.stretch (v : Y.Vertex) (p : 0 < s) : (Y.stretch p).Vertex where
  toList := v.toList.stretch p
  value_add := v.value_add
  value_mul := v.value_mul
  value_const := v.value_const
  value_perm := v.value_perm
  lenIn_value := v.lenIn_value
  rank_value := v.rank_value
  len_jets _ := v.len_jets _
  on_jet _ _ := v.on_jet ..
  jet_act _ a := v.jet_act _ (by rwa [← smul_sub])
  bounded _ := v.bounded _
  onto l := v.onto (by simpa only [map_smul] using smul_le_smul_of_nonneg_left l p.le)
  into l := v.into (by simpa only [map_smul] using smul_le_smul_of_nonneg_left l p.le)
  range_le _ _ := v.range_le ..
  maximum m h := by simpa only [List.weight_stretch] using v.maximum m h

theorem Vertex.Graded.stretch {v : Y.Vertex} {l} (h : v.Graded l) (p : 0 < s) : (v.stretch p).Graded l := by
  classical
  lift s to ℝ≥0 using p.le
  have e (D f) : (Y.stretch p).part D (.mono l f) = Y.part ((s : ℝ) • D) (.mono l (s • f)) :=
    congrArg (Y.act · _ 1 |>.range) (by simp only [smul_sub, Divisor.mono, Finset.smul_sum, Finsupp.smul_single]; rfl)
  refine ⟨fun D t f => ?_, fun D t => ?_⟩
  · have k (a) : s • (a ⊔ f) = s • a ⊔ s • f := by ext1; ext1; simp [NNReal.mul_sup]
    simpa only [e, k, Finset.sup_image, Function.comp_def] using h.distrib ((s : ℝ) • D) (t.image (s • ·)) (s • f)
  · simpa only [e, Finset.sup_image, Function.comp_def] using! h.saturated ((s : ℝ) • D) (t.image (s • ·))

end Frames

abbrev Fibre.stretch (Y : Fibre n K) (p : 0 < s) : Fibre n K where
  toFrames := Y.toFrames.stretch p
  gauss := Y.gauss.stretch p
  gauss_metric := by ext; simp [Y.gauss_metric]
  gauss_height k i := (map_smul Y.gauss.height s _).trans (by simp [Y.gauss_height])
  gauss_lattice _ := Y.gauss_lattice _
  graded := Y.graded.stretch p
  sections := Frames.List.Sections.stretch Y.sections p
  limit := Frames.List.Saturated.stretch Y.limit p

variable {Y : Fibre n K} {G : Type} [Group G]

abbrev Fibre.Toric.stretch (T : Y.Toric G) (p : 0 < s) : (Y.stretch p).Toric G where
  size := s • T.size
  size_pos k := mul_pos p (T.size_pos k)
  ord_smul a b := (T.ord_smul a b).mono fun _ e => by simp [e, mul_add, mul_left_comm]
  ord_add a b c := (T.ord_add a b c).mono fun _ e => by simpa [p] using e
  vertex b r := (T.vertex b (s⁻¹ • r)).stretch p
  metric_eq b r k y := by simp [T.metric_eq, Real.mul_iSup_of_nonneg p.le, mul_sub, p.ne']
  height_eq b r k i := (map_smul (T.vertex b _).height s _).trans (by simp [T.height_eq, p.ne'])
  vertex_zero := by rw [smul_zero, T.vertex_zero]
  graded _ _ := (T.graded ..).stretch p
  sections _ _ := Frames.List.Sections.stretch (T.sections _ _) p
  limit _ _ := Frames.List.Saturated.stretch (T.limit _ _) p
  lattice_le h := T.lattice_le (by simpa only [Frames.List.weight_stretch] using! h)
  concave b r r' D c c' t m := by simpa only [smul_add, smul_comm s⁻¹] using! T.concave b (s⁻¹ • r) (s⁻¹ • r') (s • D) c c' m
  move := T.move
  move_one := T.move_one
  move_mul := T.move_mul
  tendsto_move := T.tendsto_move
  ord_move g l := (T.ord_move g l).mono fun _ e => by simp [e, mul_add]
  move_mem g m := by simpa only [Finsupp.mapDomain_smul] using T.move_mem g m
  length_move g b r := T.length_move g b _

theorem Fibre.Toric.Ergodic.stretch {T : Y.Toric G} (h : T.Ergodic) (p : 0 < s) : (T.stretch p).Ergodic := fun ε e =>
  let ⟨k, g, h⟩ := h ε e; ⟨k, g, fun b _ _ => h b _ _⟩

end SteinbergForms.Filling
