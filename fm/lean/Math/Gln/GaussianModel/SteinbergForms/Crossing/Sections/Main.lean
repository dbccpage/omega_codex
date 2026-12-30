import Gln.GaussianModel.SteinbergForms.Crossing.Sections.RegularSections
import Gln.GaussianModel.SteinbergForms.Crossing.Gauge.MeanOfNumbers
import Gln.GaussianModel.SteinbergForms.Crossing.Stokes.KernelFormula
import Gln.GaussianModel.SteinbergForms.HodgeMetric.FractionRing.SiegelOreCondition
noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms Filter Topology Asymptotics Finset Sections Lifting
open SteinbergRankThree (Bop)
open Divisor (std deg hodge volume)
variable [SteinbergRankThree.Datum] {n q : ℕ} [NeZero n] [NeZero q] {D E F : Divisor n} {ι Λ : Type} [Fintype ι] {l : Filter Λ} {K : Λ → Lin} [∀ j, Tensor (K j)]
  [∀ j, ValuedField (K j)] {Y : ∀ j, Fibre n (K j)} {Z : ∀ j, (Y j).Pt → Bool} {A B : ∀ j, (Y j).Pt → (K j).Sub Unit} {b c e u v : ∀ j, (Y j).Pt → Bop (K j)} {ε δ : Λ → ℝ}
  {x y : ℝ}

theorem exists_common_denominator (t : Tendsto ε l (𝓝 0)) (p : ∀ j, 0 < ε j) (h : ∀ j, (Y j).Narrow (ε j) (u j)) (k : ∀ j, (Y j).Narrow (ε j) (v j)) :
    ∃ e f : ∀ j, (Y j).Pt → Bop (K j), (∀ j, e j ∈ (Y j).forms (√(ε j) • std n 1) ∧ f j ∈ (Y j).forms (√(ε j) • std n 1) ∧ u j * e j =ᶠ[(Y j).large] v j * f j) ∧
      Tendsto (fun j => (Y j).gauss.rank (e j)) l (𝓝 1) ∧ Tendsto (fun j => (Y j).gauss.rank (f j)) l (𝓝 1) := by
  choose e me f mf eq le using fun j => (Y j).exists_ore (h j).mem (k j).mem (√(ε j) • std n 1)
  have a : Tendsto (fun j => (Y j).gauss.rank (e j)) l (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ((Continuous.tendsto' (f := fun ε => 2 - ε - (√ε + 1) ^ (2 * (n - 1))) (by fun_prop) 0 1 (by norm_num)).comp t)
      tendsto_const_nhds (fun j => ?_) fun j => Frames.List.rank_le_one ..
    have le := le j
    rw [add_sub_cancel_left, show ε j • std n 1 + √(ε j) • std n 1 = (√(ε j) + 1) • √(ε j) • std n 1 by rw [add_smul, smul_smul, Real.mul_self_sqrt (p j).le, one_smul],
      Divisor.volume_smul (t := _ + 1) (by positivity), mul_comm (_ ^ _), ← mul_sub] at le
    have := le_of_mul_le_mul_left le (Divisor.ample_std.smul (Real.sqrt_pos.2 (p j))).volume_pos
    dsimp; linarith [(k j).rank]
  refine ⟨e, f, fun j => ⟨me j, by simpa using mf j, eq j⟩, a,
    tendsto_of_tendsto_of_tendsto_of_le_of_le (sub_zero (1 : ℝ) ▸ a.sub t) tendsto_const_nhds (fun j => ?_) fun j => Frames.List.rank_le_one ..⟩
  have := (Y j).gauss.mean.mono_ae (f := fun y => (u j y).rank + (e j y).rank) (g := fun y => 1 + (f j y).rank) (((eq j).filter_mono (Y j).gauss.ae_le).mono fun y h => by
    have : (u j y).rank ≤ (u j y * e j y).rank + (1 - (e j y).rank) := (rk_le_rk_add_excess _ ((Bop.val (u j y)).image (Bop.val (e j y)).range)).trans
      (add_le_add (congrArg rk (Lin.Map.image_comp ..)).ge ((Lin.Map.excess_image_le₄ ..).trans (by simp [exc, Bop.rank])))
    linarith [Bop.rank_mul_le_right (v j y) (f j y), show (u j y * e j y).rank = (v j y * f j y).rank from congrArg _ h])
  have : (Y j).gauss.rank (u j) + (Y j).gauss.rank (e j) ≤ 1 + (Y j).gauss.rank (f j) := by simpa using! this
  dsimp; linarith [(h j).rank]

omit [NeZero q] in
theorem frame_below (t : Tendsto δ l (𝓝 0)) (r : Tendsto (fun j => (Y j).gauss.rank (e j)) l (𝓝 1)) (k : ∀ j, (Y j).Acts (D - δ j • std n 1) D (e j)) (a) :
    Below l (fun j => (Y j).unit) (fun j => (Y j).frame (D + hodge n a)) fun j => ((Y j).act _ _ (e j)).image ((Y j).frame (D - δ j • std n 1 + hodge n a)) := by
  refine .below_of_excess_le (f := fun j => (Y j).unit * (volume (D + hodge n a) - volume (D - δ j • std n 1 + hodge n a) * (Y j).gauss.rank (e j))) (Fibre.isLittleO_unit.2 ?_) fun j => ?_
  · simpa [(Frames.unit_pos _).ne', neg_add_eq_sub, sub_add_eq_add_sub] using
      ((((Divisor.continuous_volume (-std n 1) (D + hodge n a)).tendsto 0).comp t).mul r).const_sub (volume (D + hodge n a))
  have k' : (Y j).Acts (D - δ j • std n 1 + hodge n a) (D + hodge n a) (e j) := .of_mem (k j).mem (k j).off
  have := (Y j).gauss.le_rk_act k'
  rw [Frames.rk_frame] at this
  rw [excess_eq_rank_sub_rank_inf₂, inf_eq_right.2 (k'.image_le _), k'.image_frame, Frames.rk_frame]; linarith

omit [NeZero q] in
theorem Gauge.like_mul {S : Λ → _} (G : ∀ j, Gauge (Y j) (Z j) (S j)) (t : Tendsto δ l (𝓝 0)) (r : Tendsto (fun j => (Y j).gauss.rank (e j)) l (𝓝 1))
    (p : ∀ j, (Y j).Acts D E (b j)) (k : ∀ j, (Y j).Acts (D - δ j • std n 1) D (e j)) (o : ∀ j y, (b j y).On (S j)) (o' : ∀ j y, (e j y).On (S j)) :
    Piece.Like l (fun j => (Y j).unit) (fun j => (G j).of ((p j).mul (k j)) fun y => (o j y).mul (o' j y)) fun j => (G j).of (p j) (o j) := by
  refine Piece.like_of_near (M := fun j => (G j).of (p j) (o j)) _ fun a => .of_abs_le (frame_below t r k a) fun j => ?_
  have k' : (Y j).Acts (D - δ j • std n 1 + hodge n a) (D + hodge n a) (e j) := .of_mem (k j).mem (k j).off
  have p' : (Y j).Acts (D + hodge n a) (E + hodge n a) (b j) := .of_mem (p j).mem (p j).off
  change |dist (((Y j).act _ _ (b j * e j)).image ((Y j).frame _)) (((Y j).act _ _ (b j)).image ((Y j).frame _))| ≤ _
  rw [abs_dist, p'.act_mul k', Lin.Map.image_comp, dist_eq_excess_add_excess, excess_eq_zero₂.2 (Lin.Map.image_mono _ (k'.image_le _)), zero_add]
  exact Lin.Map.excess_image_le₄ ..

omit [NeZero q] in
theorem Gauge.like_of_under {S : Λ → _} (G : ∀ j, Gauge (Y j) (Z j) (S j)) {D : Λ → Divisor n} (p : ∀ j, (Y j).Acts (D j) E (b j)) (k : ∀ j, (Y j).Acts (D j) F (c j))
    (o : ∀ j y, (b j y).On (S j)) (o' : ∀ j y, (c j y).On (S j)) (x : Under l (fun j y => (Bop.val (b j y)).ker) fun j y => (Bop.val (c j y)).ker)
    (y : Under l (fun j y => (Bop.val (c j y)).ker) fun j y => (Bop.val (b j y)).ker) :
    Piece.Like l (fun j => (Y j).unit) (fun j => (G j).of (p j) (o j)) fun j => (G j).of (k j) (o' j) := by
  refine Piece.like_of_kernels (fun j => (G j).hom ⟨_, _, _, (p j).mem, (p j).off, o j⟩) (fun j => (G j).hom ⟨_, _, _, (k j).mem, (k j).off, o' j⟩) fun a => ?_
  have s := (Tendsto.const_mul (volume (F + hodge n a)) x).add (Tendsto.const_mul (volume (E + hodge n a)) y)
  simp only [mul_zero, add_zero] at s
  refine Fibre.isLittleO_unit.2 (squeeze_zero (fun j => div_nonneg dist_nonneg (Y j).unit_pos.le) (fun j => ?_) s)
  have r : (Y j).Acts (D j + hodge n a) (E + hodge n a) _ := .of_mem (p j).mem (p j).off
  have r' : (Y j).Acts (D j + hodge n a) (F + hodge n a) _ := .of_mem (k j).mem (k j).off
  rw [div_le_iff₀' (Y j).unit_pos, dist_eq_excess_add_excess]
  exact (add_le_add (Fibre.excess_ker_le r r') (Fibre.excess_ker_le r' r)).trans_eq (by simp only [Frames.rk_frame, mul_add, mul_assoc])

namespace Presents
theorem tendsto_number [∀ j, HasRationals (K j)] (cut : ∀ j, (Y j).HasCut (Z j) q) (p : Presents l Y A D E b) (p' : Presents l Y B D F c)
    (near : Tendsto (fun j => (Y j).gauss.mean fun y => dist (A j y) (B j y)) l (𝓝 0)) (reg : ∀ W, Tendsto (fun j => (Y j).defect (Z j) q D F (c j) W) l (𝓝 0)) :
    (∀ W, Tendsto (fun j => (Y j).defect (Z j) q D E (b j) W) l (𝓝 0)) ∧ Tendsto (fun j => (Y j).number (Z j) q D E (b j) - (Y j).number (Z j) q D F (c j)) l (𝓝 0) := by
  obtain ⟨ε, u, t, h⟩ := p.cuts
  obtain ⟨δ, v, t', k⟩ := p'.cuts
  have sum := add_zero (0 : ℝ) ▸ t.add t'
  obtain ⟨e, f, m, re, rf⟩ := exists_common_denominator sum (fun j => add_pos (h j).1 (k j).1) (fun j => (h j).2.narrow.mono (le_add_of_nonneg_right (k j).1.le))
    fun j => (k j).2.narrow.mono (le_add_of_nonneg_left (h j).1.le)
  choose g fix off using fun j => (Y j).exists_perm_off (a := ![u j, v j]) (b := ![e j, f j]) (Y j).countable (Fin.forall_fin_two.2 ⟨⟨_, (h j).2.narrow.mem⟩, _, (k j).2.narrow.mem⟩)
    (Fin.forall_fin_two.2 ⟨(h j).2.off, (k j).2.off⟩) (Fin.forall_fin_two.2 ⟨⟨_, (m j).1⟩, _, (m j).2.1⟩)
  have pe (j) : (Y j).Acts (D - √(ε j + δ j) • std n 1) D (g j • e j) := .of_mem ((Y j).perm_mem _ (m j).1) (off j 0)
  have pf (j) : (Y j).Acts (D - √(ε j + δ j) • std n 1) D (g j • f j) := .of_mem ((Y j).perm_mem _ (m j).2.1) (off j 1)
  have eq (j) : ∀ᶠ y in (Y j).gauss.mean.ae, ∀ X, (Bop.val ((g j • e j) y)).preimage ((Bop.val (u j y)).preimage X) = (Bop.val ((g j • f j) y)).preimage ((Bop.val (v j y)).preimage X) :=
    ((m j).2.2.filter_mono (Y j).gauss.ae_le).mono fun y h X => by
      rw [← show g j • u j = u j from fix j 0, ← show g j • v j = v j from fix j 1, ← Lin.Map.preimage_comp, ← Lin.Map.preimage_comp]
      simpa only [Pi.mul_apply, smul_mul', map_mul] using! congr((Bop.val (g j • $h)).preimage X)
  have same := Under.of_dist (A := fun j y => (Bop.val ((g j • e j) y)).preimage ((Bop.val (u j y)).preimage (A j y)))
    (B := fun j y => (Bop.val ((g j • f j) y)).preimage ((Bop.val (v j y)).preimage (B j y))) near fun j => Weight.mono_ae _ <| (eq j).mono fun y h => by
      simp only [h, dist_eq_excess_add_excess]; grw [Lin.Map.excess_preimage_le₄, Lin.Map.excess_preimage_le₄, Lin.Map.excess_preimage_le₄, Lin.Map.excess_preimage_le₄]
  have x := Under.of_dist t fun j => (h j).2.near
  have y := Under.of_dist t' fun j => (k j).2.near
  choose S count on using fun j => (Y j).exists_sites (a := ![b j, c j, g j • e j, g j • f j])
    (by intro i; fin_cases i; exacts [⟨_, (p.acts j).mem⟩, ⟨_, (p'.acts j).mem⟩, ⟨_, (pe j).mem⟩, ⟨_, (pf j).mem⟩])
  replace on (i j y) := (on j i y).mono (Set.subset_union_left (t := (Y j).sites))
  choose G α long using fun j => cut j _ ((count j).union (Y j).countable) Set.subset_union_right
  let μ (j) : (Y j).ImageMeasurementData (Z j) q D E (b j) := ⟨_, (count j).union (Y j).countable, p.acts j, on 0 j, G j, α j, long j⟩
  let ν (j) : (Y j).ImageMeasurementData (Z j) q D F (c j) := ⟨_, (count j).union (Y j).countable, p'.acts j, on 1 j, G j, α j, long j⟩
  have root : Tendsto (fun j => √(ε j + δ j)) l (𝓝 0) := by simpa using sum.sqrt
  have like : Piece.Like (S := fun j => (G j).sides) l (fun j => (Y j).unit) (fun j => (μ j).piece) fun j => (ν j).piece := by
    have a := Gauge.like_mul (e := fun j => g j • e j) G root (by simpa only [Frames.List.rank_perm] using re) p.acts pe (on 0) (on 2)
    have a' := Gauge.like_mul (e := fun j => g j • f j) G root (by simpa only [Frames.List.rank_perm] using rf) p'.acts pf (on 1) (on 3)
    refine a.symm.trans (.trans (Gauge.like_of_under G _ _ _ _ ?_ ?_) a')
    · simpa only [← Lin.Map.preimage_comp] using! (x.2.preimage _).trans (same.1.trans (y.1.preimage _))
    · simpa only [← Lin.Map.preimage_comp] using! (y.2.preimage _).trans (same.2.trans (x.1.preimage _))
  have r := (Fibre.ImageMeasurementData.regular_iff ν).2 reg
  have new := (Fibre.ImageMeasurementData.regular_iff μ).1 (like.regular r)
  refine ⟨new, Tendsto.congr (fun j => ?_) (by simpa only [sub_zero, add_zero] using
    ((Fibre.isLittleO_unit.1 (like.number (F := α) r long)).sub (Fibre.ImageMeasurementData.tendsto_number μ new)).add (Fibre.ImageMeasurementData.tendsto_number ν reg))⟩
  simp only [Fibre.ImageMeasurementData.number, μ, ν]; ring
end Presents

theorem Fibre.HasCut.nonempty_imageMeasurementData {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {Z b} (cut : Y.HasCut Z q) (p : Y.Acts D E b) : Nonempty (Y.ImageMeasurementData Z q D E b) :=
  have ⟨_, c, o⟩ := Y.exists_on p.mem
  have ⟨G, F, long⟩ := cut _ (c.union Y.countable) Set.subset_union_right
  ⟨_, c.union Y.countable, p, fun y => (o y).mono Set.subset_union_left, G, F, long⟩

variable (q) in
def Divisor.most (D : Divisor n) : ℝ := Scheme.Cut.bound n q * ∑ a ∈ Nets.window (Fin 2) (Scheme.Cut.bound n q), volume (D + hodge n a) + 1

theorem eventually_abs_number_le [∀ j, HasRationals (K j)] (cut : ∀ j, (Y j).HasCut (Z j) q) (p : ∀ j, (Y j).Acts D E (b j))
    (reg : ∀ W, Tendsto (fun j => (Y j).defect (Z j) q D E (b j) W) l (𝓝 0)) : ∀ᶠ j in l, |(Y j).number (Z j) q D E (b j)| ≤ D.most q := by
  have μ (j) := ((cut j).nonempty_imageMeasurementData (p j)).some
  filter_upwards [((Fibre.ImageMeasurementData.tendsto_number μ reg).abs.add ((reg (Scheme.Cut.bound n q)).const_mul (Scheme.Cut.bound n q : ℝ))).eventually_le_const (u := 1) (by simp)] with j h
  have size (W) : (μ j).piece.size W ≤ (Y j).unit * ∑ a ∈ Nets.window (Fin 2) W, volume (D + hodge n a) := by
    rw [mul_sum]; exact sum_le_sum fun a _ => (Lin.Map.rk_image_le ..).trans_eq ((Y j).rk_frame _)
  have : |(μ j).number| ≤ Scheme.Cut.bound n q * (μ j).defect (Scheme.Cut.bound n q) + (D.most q - 1) := by
    have := (Y j).unit_pos
    rw [Fibre.ImageMeasurementData.number, abs_div, abs_of_pos this]
    grw [(μ j).piece.abs_number_le (μ j).long, size]
    simp only [Fibre.ImageMeasurementData.defect, Divisor.most]; field_simp; simp [mul_add, mul_left_comm, mul_assoc]
  rw [(μ j).defect_eq] at this
  grind

namespace Split
variable [GaussianFoundations.Unbounded l] {A : ∀ j, ι → (Y j).Pt → (K j).Sub Unit} {m : Fin 2 → ℝ} (h : Split l Y A m)
include h

theorem exists_cutsOut (D) {T : Λ → Set Site} (count : ∀ j, (T j).Countable) (off : ∀ j o y, On (T j)ᶜ (A j o y)) :
    ∃ (ε : Λ → ℝ) (u b : ∀ j, (Y j).Pt → Bop (K j)), Tendsto ε l (𝓝 0) ∧ ∀ j, (0 < ε j ∧ (Y j).CutsOut (total A j) (ε j) (u j) (b j)) ∧
      (Y j).Acts D (D + std n (m + 1)) (b j) ∧ Off (T j) (u j) ∧ Off (T j) (b j) := by
  obtain ⟨ε, t, k⟩ := exists_errors (p := fun j ε => (Y j).Splits (A j) (.corner m 0) (min ε 1)) (fun ε p => h.splits 0 _ (lt_min p one_pos)) (by simp [Fibre.splits_one])
  choose S c d on using h.off
  choose u p s o o' using fun j => (k j).2.exists_off (S := S j ∩ (T j)ᶜ) ((c j).mono (by simp)) ((Y j).countable.union (count j))
    (Set.disjoint_union_right.2 ⟨(d j).inter_left _, disjoint_compl_left.inter_left' _⟩) fun o y => On.inter (on j o y) (off j o y)
  have ob (j) := (o j).sub (.sum (s := univ) fun i _ => o' j i)
  refine ⟨fun j => (Fintype.card ι + 1) * ε j, u, fun j => u j - ∑ o, p j o, by simpa using t.const_mul _, fun j => ?_⟩
  have ⟨pos, _⟩ := k j
  have r := (s j).mono le_rfl (min_le_left ..)
  have w := (s j).mono (E := std n m) (Divisor.std_apply m).ge (min_le_right ..)
  refine ⟨⟨by positivity, r.narrow.mono (le_mul_of_one_le_left pos.le (by simp)), (o j).left, ?_⟩, .of_mem (sub_mem ((Y j).forms_mono
    (le_add_of_nonneg_left (Divisor.std_nonneg h.nonneg)) w.narrow.mem) (sum_mem fun o _ => w.mem o)) (ob j).left (by simp), (o j).right, (ob j).right⟩
  refine le_trans ?_ ((add_le_add r.fixes (sum_le_sum (s := univ) fun o _ => r.into o)).trans (by simp; linarith))
  rw [← Weight.map_sum, ← Weight.map_add]
  refine Weight.mono _ fun y => ?_
  simp only [dist_eq_excess_add_excess, Pi.sub_apply, Finset.sum_apply, total]
  refine add_le_add le_rfl ((excess_mono₃ (fun z k => ?_) le_rfl).trans ((Lin.Map.excess_preimage_le₄ ..).trans (exc_finsetSup_le_sum ..)))
  have : Bop.val (u j y) z = ∑ o, Bop.val (p j o y) z := by simpa [sub_eq_zero] using k
  exact Lin.Map.mem_preimage.2 (this ▸ sum_mem fun o m => le_sup (f := fun o => (Bop.val (p j o y)).range) m (Lin.Map.mem_image.2 ⟨z, by simp, rfl⟩))

theorem exists_presents (D) : ∃ b, Presents l Y (total A) D (D + std n (m + 1)) b :=
  have ⟨ε, u, b, t, k⟩ := h.exists_cutsOut D (T := fun _ => ∅) (by simp) fun j o y => (h.off j).elim fun _ k => On.mono (k.2.2 o y) (by simp)
  ⟨b, fun j => (k j).2.1, ε, u, t, fun j => (k j).1⟩

variable [∀ j, HasRationals (K j)] (cut : ∀ j, (Y j).HasCut (Z j) q) (big : n ^ 3 • m ≤ deg D)
include cut big

theorem tendsto_defect (p : Presents l Y (total A) D E b) : ∀ W, Tendsto (fun j => (Y j).defect (Z j) q D E (b j) W) l (𝓝 0) :=
  have μ (j) := ((cut j).nonempty_imageMeasurementData (p.acts j)).some
  (Fibre.ImageMeasurementData.regular_iff μ).1 (regular h p big (μ · |>.G) (μ · |>.on))
end Split

variable [∀ j, HasRationals (K j)] (cut : ∀ j, (Y j).HasCut (Z j) q)
include cut

theorem Split.exists_number {𝒰 : Ultrafilter Λ} [GaussianFoundations.Unbounded (𝒰 : Filter Λ)] {A : ∀ j, ι → (Y j).Pt → (K j).Sub Unit} {m} (h : Split (𝒰 : Filter Λ) Y A m)
    (big : n ^ 3 • m ≤ deg D) : ∃ x, |x| ≤ D.most q ∧ HasNumber (𝒰 : Filter Λ) Y Z q (total A) D x := by
  obtain ⟨b, p⟩ := h.exists_presents D
  have reg := h.tendsto_defect cut big p
  obtain ⟨x, m, t⟩ := isCompact_Icc.ultrafilter_le_nhds' (𝒰.map fun j => (Y j).number (Z j) q D _ (b j))
    (Ultrafilter.mem_map.2 ((eventually_abs_number_le cut p.acts reg).mono fun _ => abs_le.1))
  exact ⟨x, abs_le.2 m, _, b, p, reg, t⟩

namespace HasNumber
theorem tendsto (h : HasNumber l Y Z q B D x) (p : Presents l Y A D E b) (near : Tendsto (fun j => (Y j).gauss.mean fun y => dist (A j y) (B j y)) l (𝓝 0)) :
    (∀ W, Tendsto (fun j => (Y j).defect (Z j) q D E (b j) W) l (𝓝 0)) ∧ Tendsto (fun j => (Y j).number (Z j) q D E (b j)) l (𝓝 x) :=
  have ⟨_, _, k, reg, t⟩ := h
  (p.tendsto_number cut k near reg).imp_right fun s => by simpa using s.add t

theorem unique [l.NeBot] : HasNumber l Y Z q A D x → HasNumber l Y Z q B D y → Tendsto (fun j => (Y j).gauss.mean fun y => dist (A j y) (B j y)) l (𝓝 0) → x = y :=
  fun ⟨_, _, p, _, t⟩ h near => tendsto_nhds_unique t (h.tendsto cut p near).2
end HasNumber

end SteinbergForms.Filling
