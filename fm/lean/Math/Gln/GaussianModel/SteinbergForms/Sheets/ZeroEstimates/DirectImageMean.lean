import Gln.GaussianModel.SteinbergForms.Theta.SolutionCounts
import Gln.GaussianModel.SteinbergForms.Sheets.Splitting.Galois

noncomputable section
namespace SteinbergForms.Sheets.Zeros
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms Filter Topology Lin.Sub MeasureTheory
open SteinbergForms.Theta (Config)

variable {L Ω Ω' : Lin} [World L] [Tensor Ω] [Tensor Ω'] [Complete Ω] [Complete Ω'] {Θ : GaussianFoundations.Integers.Theta L} {Z : GaussianFoundations.Flow} {N : GaussianFoundations.Integers.Cover Θ Z}
  {J : Type} [Fintype J] {ι : J → Type} [∀ j, Finite (ι j)] {X X' : ∀ j, L.Sub (ι j)} (m : ∀ j, Mat (ι j) Unit)

def mixed (Y : ∀ j, Ω.Sub (ι j)) (x : PartialFieldEmb N.field Ω) (X : ∀ j, L.Sub (ι j)) (j : J) : Ω.Sub Unit := (Y j ⊓ x (X j)).map (m j)

omit [Complete Ω] in
theorem dist_count_mixed (C : Config Ω J) (Y) (x : PartialFieldEmb N.field Ω) (h : ∀ j, N.field (X j)) (k : ∀ j, N.field (X' j)) :
    |C.count (mixed m Y x X) - C.count (mixed m Y x X')| ≤ ∑ j, dist (X j) (X' j) :=
  (C.dist_count_le ..).trans (Finset.sum_le_sum fun j _ => by grw [mixed, mixed, dist_map_le, dist_inf_inf]; simp [h, k])

variable [Large L]

theorem exists_mean_count (h : ∀ j, N.field (X j)) {R : Set Site} (r : R.Countable) : ∃ (A : ∀ j, L.Sub (ι j)) (μ : Measure Z.ker), (∀ j, Θ.field (A j)) ∧
    IsProbabilityMeasure μ ∧ μ.IsOpenPosMeasure ∧ ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] (x : PartialFieldEmb N.field Ω) (C : Config Ω J) Y, (∀ j, On R (Y j)) →
      C.count (mixed m Y x A) = ∫ g, C.count (mixed m Y x fun j => N.act g.1 (X j)) ∂μ := by
  obtain ⟨T, t, o⟩ := GaussianFoundations.exists_on_family X
  have rich := GaussianFoundations.Integers.rich Θ.constants_le
  obtain ⟨u, S, d, b⟩ := (Theory.out L).exists_normal N.galExt rich (r.union t)
  have f := (Theory.out L).normalFacts rich b
  rw [Set.disjoint_union_left] at d
  have o' (j) := On.mono (o j) d.2.subset_compl_right
  have := u.prob
  have : u.law.IsMulRightInvariant := ⟨fun g => Measure.ext fun V v => by
    rw [Measure.map_apply (by fun_prop) v, ← measureReal_eq_measureReal_iff, ← u.rk_eq v, ← (N.galExt g⁻¹).rk_eq (b.mem V), b.normal _ v, inv_inv,
      u.rk_eq (v.preimage (by fun_prop))]⟩
  have : u.law.inv.IsOpenPosMeasure := isOpenPosMeasure_of_mulLeftInvariant_of_compact _ isCompact_univ (by simp)
  have : u.law.IsOpenPosMeasure := u.law.inv_inv ▸ continuous_inv.isOpenPosMeasure_map inv_surjective
  refine ⟨_, u.law, fun j => f.direct_image (h j) (o' j), u.prob, inferInstance, fun {Ω} _ _ x C Y oY => ?_⟩
  obtain ⟨v, rfl⟩ := u.exists_image N.field.incl.toEmb fun V => N.field.exists_incl (b.mem V)
  have ov (V) : On S (x.toSitedFieldEmbedding (v V)) := x.toSitedFieldEmbedding.on (N.field.incl.on_iff.1 (b.on V))
  set A := fun j => (v.image N.field.incl.toEmb).integral fun g => N.galExt g (X j)
  have I (j) : (v.image x.toSitedFieldEmbedding.toEmb).HasIntegral (fun g => x (N.act g.1 (X j))) (x (A j)) := by
    have oA (g : Z.ker) : On Sᶜ (N.field.toLin (N.act g.1 (X j))) := N.field.toLin.toPPoint.on (N.act.mem _ (h j)) (N.act.on _ (h j) (o' j))
    have c := (N.act.continuous (h j)).comp (continuous_subtype_val (p := (· ∈ Z.ker)))
    have k := v.hasIntegral (N.field.toLin.continuous (fun g : Z.ker => N.act.mem g.1 (h j)) c).stronglyMeasurable (fun V => x.toSitedFieldEmbedding.on_iff.1 (ov V)) oA
    have one := k.of_emb N.field.incl.toEmb fun g V => (On.indep_compl (b.on V) (N.field.incl.on (oA g))).symm
    have two := k.of_emb x.toSitedFieldEmbedding.toEmb fun g V => (On.indep_compl (ov V) (x.toSitedFieldEmbedding.on (oA g))).symm
    have e (g : Z) : N.field.incl (N.field.toLin (N.act g (X j))) = N.act g (X j) := N.field.incl_toLin (N.act.mem _ (h j))
    simp only [e, PartialFieldEmb.toFEmb_apply] at one two
    rwa [show A j = _ from dist_eq_zero.1 (((Label.hasIntegral c.stronglyMeasurable b.on fun _ => N.act.on _ (h j) (o' j)).dist_eq one).trans (by simp))]
  obtain ⟨U, cU, oU⟩ := GaussianFoundations.exists_on_family (mixed m Y x A)
  obtain ⟨g, k⟩ := C.exists_disjoint ((r.union t).union (cU.union b.countable))
  simp only [← C.count_move g]
  generalize C.move g = C at k ⊢
  simp only [Set.disjoint_union_right] at k
  rw [Config.count_eq fun j => On.mono (oU j) k.2.1.subset_compl_left]
  refine (Label.HasIntegral.inter fun j => (Label.hasIntegral_const fun V => On.indep (C.on j) (ov V) k.2.2).sup
    (((Label.hasIntegral_const fun V => On.indep (oY j) (ov V) d.1).inf (I j)).map (m j))).rk_eq.trans (integral_congr_ae (.of_forall fun g => ?_))
  exact (Config.count_eq fun j => Class.map _ (Class.inf _ (On.mono (oY j) k.1.1.subset_compl_left)
    (x.toPPoint.on (N.act.mem _ (h j)) (N.act.on _ (h j) (On.mono (o j) k.1.2.subset_compl_left))))).symm

theorem exists_of_mean (Y : ∀ j, Ω.Sub (ι j)) (Y' : ∀ j, Ω'.Sub (ι j)) (h : ∀ j, N.field (X j)) {δ : ℝ} (l : 0 < δ) :
    ∃ A : ∀ j, L.Sub (ι j), (∀ j, Θ.field (A j)) ∧ ∃ ε > 0, ∀ {C : Config Ω J} {c : ℕ → Config Ω' J} {x : PartialFieldEmb N.field Ω} {e : ℕ → PartialFieldEmb N.field Ω'},
      (∀ X, (∀ j, N.field (X j)) → ∀ s < C.count (mixed m Y x X), ∀ᶠ n in atTop, s < (c n).count (mixed m Y' (e n) X)) →
      (∀ᶠ n in atTop, (c n).count (mixed m Y' (e n) A) < C.count (mixed m Y x A) + ε) →
      ∀ᶠ n in atTop, (c n).count (mixed m Y' (e n) X) < C.count (mixed m Y x X) + δ := by
  obtain ⟨⟨S, cS, a⟩, T, cT, b⟩ := And.intro (GaussianFoundations.exists_on_family Y) (GaussianFoundations.exists_on_family Y')
  obtain ⟨A, μ, k, _, _, mean⟩ := exists_mean_count m h (cS.union cT)
  have M (g : Z.ker) (j) := N.act.mem g.1 (h j)
  have D (X' : ∀ j, L.Sub (ι j)) : Continuous fun g : Z.ker => ∑ j, dist (N.act g.1 (X j)) (X' j) :=
    continuous_finsetSum _ fun j _ => ((N.act.continuous (h j)).comp continuous_subtype_val).dist continuous_const
  have cont {Ω : Lin} [Tensor Ω] (C : Config Ω J) (Y) (x : PartialFieldEmb N.field Ω) : Continuous fun g : Z.ker => C.count (mixed m Y x fun j => N.act g.1 (X j)) :=
    continuous_iff_continuousAt.2 fun g => tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun g' => dist_count_mixed m C Y x (M g') (M g)) ((D _).tendsto' _ _ (by simp)))
  have int {f : Z.ker → ℝ} (c : Continuous f) : Integrable f μ := c.integrable_of_hasCompactSupport (.of_compactSpace _)
  let w (g : Z.ker) := max (δ - 2 * ∑ j, dist (N.act g.1 (X j)) (X j)) 0
  have cw : Continuous w := (continuous_const.sub ((D X).const_mul 2)).max continuous_const
  have pos : 0 < ∫ g, w g ∂μ := integral_pos_of_integrable_nonneg_nonzero (x := 1) cw (int cw) (fun _ => le_max_right ..)
    (by simpa [w, N.act.one_apply, h] using l)
  refine ⟨A, k, _, half_pos pos, fun {C c x e} low up => by_contra fun no => ?_⟩
  obtain ⟨n, t, bad⟩ := exists_seq_forall_of_frequently (not_eventually.1 no)
  let ψ (i) (g : Z.ker) := (c (n i)).count (mixed m Y' (e (n i)) fun j => N.act g.1 (X j)) - C.count (mixed m Y x fun j => N.act g.1 (X j))
  have cψ (i) : Continuous (ψ i) := (cont ..).sub (cont ..)
  have lim : Tendsto (fun i => ∫ g, min (ψ i g) 0 ∂μ) atTop (𝓝 (∫ _, 0 ∂μ)) := tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun i => ((cψ i).min continuous_const).aestronglyMeasurable) (integrable_const _)
    (fun i => .of_forall fun g => abs_le.2 ⟨le_min (by simpa only [zero_sub] using sub_le_sub (Config.count_nonneg ..) (C.count_le_one _)) (by simp), by simp⟩)
    (.of_forall fun g => tendsto_order.2 ⟨fun r l => (t.eventually (low _ (M g) _ (add_lt_of_neg_left _ l))).mono fun i k => lt_min (lt_sub_iff_add_lt.2 k) l,
      fun r l => .of_forall fun _ => min_lt_of_right_lt l⟩)
  obtain ⟨i, p, q⟩ := ((lim.eventually_const_lt (u := -((∫ g, w g ∂μ) / 2)) (by simpa)).and (t.eventually up)).exists
  have le := integral_mono (int (cw.add ((cψ i).min (continuous_const (y := 0))))) (int (cψ i)) fun g => by
    have u := abs_le.1 (dist_count_mixed m C Y x (M g) h)
    have v := abs_le.1 (dist_count_mixed m (c (n i)) Y' (e (n i)) (M g) h)
    have := bad i
    simp only [w, ψ, Pi.add_apply]; grind
  rw [integral_add' (int cw) (int ((cψ i).min continuous_const)), integral_sub (int (cont ..)) (int (cont ..)),
    ← mean _ _ _ fun j => On.mono (b j) Set.subset_union_right, ← mean _ _ _ fun j => On.mono (a j) Set.subset_union_left] at le
  linarith

end SteinbergForms.Sheets.Zeros
