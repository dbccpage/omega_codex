import Gln.GaussianModel.MaassForms.Reduction.ValuationRanks.Scales
import Gln.GaussianModel.MaassForms.Reduction.Valuation.OrderComparison
import Gln.GaussianModel.Foundations.MovingDivisors.RegularDivisors.RankOneReduction

namespace Maass.Reduction.ValuationRanks.Valuations
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Motives GaussianFoundations.Sheaf Lin.Sub Filter Topology MeasureTheory Remote
open Adic (Scalars)
open Set (Iic Ioi Ioc univ)
noncomputable section

theorem ScalesPos.ae_eq {t f g} (h : ScalesPos t f g) (m : Monotone f) : ∀ᵐ s, 0 < s → f s = g (t * s) := by
  filter_upwards [m.countable_not_continuousAt.ae_notMem volume] with s c p
  have c := (not_not.1 c).tendsto
  exact le_antisymm (le_of_tendsto (c.mono_left nhdsWithin_le_nhds) (mem_of_superset (Ioo_mem_nhdsLT p) fun _ m => (h m.1 m.2).1))
    (ge_of_tendsto (x := 𝓝[>] s) (c.mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun _ l => (h p l).2))

variable {L : Lin} [World L] [Sheaves L] [Places L] {v : L.Place} {ι κ : Type} [Finite ι] [Finite κ] {s t : ℝ} {V : L.Div} {A : L.Sub ι}

def ord (V : L.Div) (v : L.Place) : ℝ := (ordAt V v).toReal

theorem le_of_ae_near {f g : L.Place → ℝ} {P : L.Place → Prop} (n : ∀ᶠ w in 𝓝 v, P w) (h : ∀ᵐ w, P w → f w ≤ g w) (c : Continuous f) (d : Continuous g) :
    f v ≤ g v := le_of_not_gt fun l =>
  let ⟨_, a, b⟩ := (Measure.dense_of_ae h).inter_nhds_nonempty (n.and (d.continuousAt.eventually_lt c.continuousAt l)); (a b.1).not_gt b.2

structure Numbers (V : L.Div) where
  toFun : ℝ → Scalars L
  nonneg : 0 ≤ V
  ne_zero (s : ℝ) : toFun s ≠ 0
  bdl (s : ℝ) : Bdl (Scalars.val (toFun s)).graph
  mul_le {v : L.Place} : 0 < ord V v → ∀ s t, pol (val v) (Scalars.val (toFun s * toFun t / toFun (s + t))) ≤ 0
  le_mul {v : L.Place} : 0 < ord V v → ∀ s t, pol (val v) (Scalars.val (toFun (s + t) / (toFun s * toFun t))) ≤ 0
  order {v : L.Place} {s a : ℝ} : 0 < ord V v → 0 ≤ a → rkAt v (ord V v * a) .snd (Scalars.val (toFun s)).graph = if a < s then 0 else 1

theorem Powers.r_diag_le [HasCopies L] (ϖ : Powers v) {a : L.Map ι κ} {d : L.Map Unit Unit} (i : Indep a.graph d.graph) (h : pol (val v) d ≤ 0) (s) :
    ϖ.r s ((diag κ d).comp a) ≤ ϖ.r s a * rk d.range := by
  obtain ⟨c, -, j, k⟩ := ϖ.exists_smith_indep .top trivial i s
  have j : (GaussianFoundations.Apart d.graph).HasMap (a.comp (c.comp a)) := .comp i (.comp j i)
  rw [← k.rk_eq, ← rk_inf_pow (Indep.symm (Class.HasMap.image (P := GaussianFoundations.Apart _) (Indep.symm (j.image (Class.top _))) (Class.top _))),
    show (diag κ d).comp a = (diag κ d).comp (a.comp (c.comp a)) + (diag κ d).comp (a.comp (1 - c.comp a)) by simp [← Lin.Map.comp_add]]
  grw [ϖ.r_add, ϖ.r_le_rk, ϖ.r_comp_left _ (pol_diag h).le, k.rest, add_zero]
  exact rk_mono (Lin.Map.image_le_iff.2 fun u _ => Lin.Map.mem_preimage.2 (mem_inf.2 ⟨Lin.Map.mem_image.2 ⟨_, mem_top, apply_diag j u⟩,
    mem_pow.2 fun i => Lin.Map.mem_image.2 ⟨fun _ => a (c (a u)) i, mem_top, by simp [diag_apply]⟩⟩))

omit [Sheaves L] [Places L] in
private theorem exists_maps {Φ : L.Sub (κ ⊕ Unit)} {d : L.Map Unit Unit} (p : IsPacking Φ) (n : Neutral Φ) (m : Neutral.HasMap d) (k : ∀ u, d u ∈ packBase Φ) :
    ∃ (g : L.Map κ Unit) (j : L.Map Unit κ), Neutral.HasMap g ∧ Neutral.HasMap j ∧ (∀ x y, g x = y ↔ Φ.Rel (diag κ d x) y) ∧ ∀ x, j (g x) = diag κ d x := by
  let j := Lin.Map.ofGraph Φ.relSymm (top_unique fun y _ => mem_map_fst.2 ((p.packs.target y).imp fun _ => rel_relSymm.2))
    (le_bot_iff.1 fun x m => mem_bot.2 ((p.packs.zero_iff (rel_relSymm.1 (mem_comap_inr.1 m))).2 rfl))
  let g := Lin.Map.ofGraph (Φ.relComp (diag κ d).graph) (top_unique fun x _ => mem_map_fst.2
    (((p.packs.source (diag κ d x)).2 (mem_pow.2 fun i => by simpa [diag_apply] using k _)).imp fun _ m => by simpa))
    (le_bot_iff.1 fun x m => mem_bot.2 ((p.packs.zero_iff (show Φ.Rel 0 x by simpa using mem_comap_inr.1 m)).1 rfl))
  have rel (x y) : g x = y ↔ Φ.Rel (diag κ d x) y := by rw [← Lin.Map.rel_graph]; simp [g]
  exact ⟨g, j, by simpa [g, Class.HasMap] using Neutral.relComp n (hasMap_diag m), by simpa [j, Class.HasMap] using Neutral.relSymm n, rel,
    fun x => (Lin.Map.rel_graph (f := j)).1 (by simpa [j] using (rel x _).1 rfl)⟩

theorem Powers.r_le_of_eq {μ ν : Type} [Finite μ] [Finite ν] (ϖ : Powers v) {a : L.Map ι κ} {b : L.Map μ ν} {f : L.Map ν κ} {g : L.Map ι μ}
    (p : pol (val v) f ≤ 0) (q : pol (val v) g ≤ 0) (e : ∀ u, f (b (g u)) = a u) : ϖ.r s a ≤ ϖ.r s b := by
  obtain rfl : f.comp (b.comp g) = a := Lin.Map.ext e
  exact (ϖ.r_comp_left s p).trans (ϖ.r_comp_right s q)

theorem exists_rescaled [HasCopies L] [Nonempty κ] (ϖ : Powers v) (f : Mat ι κ) (b : Bdl A) : ∃ B : L.Sub (ι ⊕ Unit), Bdl B ∧
    (∀ a, rkAt v a .snd B = rkAt v a f A / Nat.card κ) ∧ ∀ s t, s < t →
      ϖ.rOn s B (.ofMat .snd) ≤ ϖ.rOn s A (.ofMat f) / Nat.card κ ∧ ϖ.rOn s A (.ofMat f) / Nat.card κ ≤ ϖ.rOn t B (.ofMat .snd) := by
  obtain ⟨e, -, h⟩ := exists_proj v .top (A := A) trivial
  obtain ⟨S, c, (o : (On S).HasMap e)⟩ := exists_on e.graph
  obtain ⟨Φ, p, bΦ, z, off⟩ := exists_fresh_packing L κ c
  have n : Neutral Φ := ⟨bΦ, z⟩; have oA : On S A := h.range ▸ o.image (Class.top _)
  obtain ⟨d, md, k⟩ := exists_proj v ((OverConsts.of_le le_rfl).off c) (Class.packBase _ ⟨n, off⟩)
  obtain ⟨g, j, ng, nj, rel, inv⟩ := exists_maps p n md.1 k.mem
  have i : Indep ((Lin.Map.ofMat f).comp e).graph d.graph := ⟨S, Class.HasMap.comp (.ofMat f) o, md.2⟩
  refine ⟨A.comap .fst ⊓ Φ.comap (f.prod 1), by in_class, fun a => ?_, fun s t l => ?_⟩
  · rw [rkAt_eq _ _ _ b, rkAt_eq _ _ _ (by in_class), sub_div, ← p.tail_pack n ⟨S, Class.map _ (lies_sheaf oA), lies_sheaf off⟩,
      sheaf_inf (Bdl.comap b) (Bdl.comap bΦ), sheaf_comap _ b, sheaf_comap _ bΦ, div_self (by simp [Nat.card_pos.ne'])]
    simp only [Nat.card_unique, Nat.cast_one]; congr 2; ext; rw [mem_map_snd, mem_pack]; simp; rfl
  rw [div_eq_mul_inv, ← p.rk_base, ← k.range, ϖ.rOn_eq _ _ h]; constructor
  · obtain ⟨q, -, m⟩ := exists_proj v .top (A := A.comap .fst ⊓ Φ.comap (f.prod (1 : Mat Unit Unit))) trivial
    rw [ϖ.rOn_eq _ _ m]
    refine le_trans (ϖ.r_le_of_eq (pol_neutral ng).le ((pol_mat_comp .fst _).trans m.pol) fun u => ?_) (ϖ.r_diag_le i k.pol s)
    obtain ⟨x, y⟩ := rel_inf.1 (mem_iff_rel.1 (m.mem u)); rw [rel_comap_prod] at y
    have fix {x} (m : x ∈ (packBase Φ).pow κ) : diag κ d x = x := by ext i; simp [diag_apply, k.fix (mem_pow.1 m i)]
    simpa [rel, h.fix (rel_comap_fst.1 x), fix ((p.packs.source _).1 ⟨_, y⟩)] using y
  have idem (x) : diag κ d (diag κ d x) = diag κ d x := by ext; simp [diag_apply, k.fix (k.mem _)]
  have comm (x) : f.app (diag ι d x) = diag κ d (f.app x) := apply_diag (Class.HasMap.ofMat (P := GaussianFoundations.Apart _) f) x
  grw [← ϖ.r_proj k.pol (fun _ => k.fix (k.mem _)) (sub_pos.2 l), ϖ.le_r_tens i, sub_add_cancel]
  refine le_trans (ϖ.r_le_of_eq (pol_neutral nj).le pol_one.le fun u => ?_)
    (ϖ.le_rOn t _ (b := ((Lin.Map.pair 1 (g.comp (.ofMat f))).comp (diag ι d)).comp e) ?_ fun u => ?_)
  · simp [inv, comm, idem]
  · grw [pol_comp, pol_comp, pol_pair, pol_comp, h.pol]; simp [pol_neutral ng, pol_diag k.pol]
  · refine rel_inf.2 ⟨rel_comap_fst.2 (by simpa using diag_mem ⟨S, oA, md.2⟩ (h.mem u)), ?_⟩
    simpa [comm, idem] using (rel (diag κ d (f.app (e u))) _).1 rfl

namespace Numbers
variable (N : Numbers V)

def powers (o : 0 < ord V v) : Powers v := ⟨N.toFun, N.ne_zero, N.mul_le o, N.le_mul o, fun {s} p => .of_le fun u w m =>
  (mem_bot.1 ((rk_eq_zero.1 (((rk_val_le_rkAt ..).trans_eq ((N.order o le_rfl).trans (by simp [p]))).antisymm (rk_nonneg _))).le (mem_map_snd.2 ⟨u, m⟩))).symm⟩

include N in
theorem hasOrder (o : 0 < ord V v) : HasOrder v V (ord V v) := hasOrder_toReal N.nonneg (ENNReal.toReal_pos_iff.1 o).2.ne

variable [HasCopies L]

theorem exists_probability (f : Mat ι Unit) (b : Bdl A) (s) : ∃ R : L.Place → ℝ, Continuous R ∧ (∀ v (o : 0 < ord V v), (N.powers o).rOn s A (.ofMat f) = R v) ∧
    ∀ᵐ v, R v = ((law ((sheaf A).map f) v).prod (law ((sheaf (Scalars.val (N.toFun s)).graph).map .snd) v)).real {e | e.1 < e.2} := by
  let G := A.comap .fst ⊓ ((N.toFun s)⁻¹ • Lin.Map.ofMat f).graph
  have z := N.bdl s
  have e : G = A.comap .fst ⊓ (Scalars.val (N.toFun s)).graph.comap (.pair .snd (f.comp .fst)) := by
    unfold G; congr 1; ext x; simp only [Lin.Sub.mem_comap, Lin.Map.mem_graph, smul_def, diag_unit, Lin.Map.comp_apply]
    rw [← (Lin.Map.isUnit_iff.1 ((N.ne_zero s).isUnit.map Scalars.val)).1.eq_iff, ← Lin.Map.mul_apply, ← map_mul, mul_inv_cancel₀ (N.ne_zero s)]; simp [eq_comm]
  have g : Bdl G := by rw [e]; in_class
  refine ⟨fun v => rk A - rk ((val v G).map .fst), by fun_prop, fun v o => by rw [Powers.rOn_eq_poles, rk_poles, PSpec.rk_comap_fst_inf]; simp; rfl, ?_⟩
  filter_upwards [tail_inf_comap f b ⟨∅, Class.map _ (f := .snd) (lies_sheaf (N.toFun s).on_val), lies_sheaf (by simp)⟩, ae_tail_zero ((sheaf G).map .fst)] with v h k
  rw [share_map _ _ g, show (sheaf G).map .fst = sheaf A ⊓ ((sheaf (Scalars.val (N.toFun s)).graph).map .snd).comap f by
    rw [e, sheaf_inf (Bdl.comap b) (Bdl.comap z), sheaf_comap _ b, sheaf_comap _ z]
    ext; rw [mem_map_fst, mem_inf, Lin.Sub.mem_comap, mem_map_snd]; simp [Lin.Sub.Rel]] at k
  linarith

theorem scalesPos_unit (o : 0 < ord V v) (f : Mat ι Unit) (b : Bdl A) : ScalesPos (ord V v) ((N.powers o).rOn · A (.ofMat f)) (rkAt v · f A) := fun s t p l => by
  have ae (s) (p : 0 < s) : ∃ R : L.Place → ℝ, Continuous R ∧ (N.powers o).rOn s A (.ofMat f) = R v ∧ ∀ᵐ w, 0 < ord V w → ∀ a ≥ 0,
      (ord V w * s < a → R w ≤ 1 - tail ((sheaf A).map f) w a) ∧ (a < ord V w * s → 1 - tail ((sheaf A).map f) w a ≤ R w) := by
    obtain ⟨R, c, e, h⟩ := N.exists_probability f b s
    refine ⟨R, c, e v o, h.mono fun w e o a p => ?_⟩
    have k := N.order (s := s) o (div_nonneg p o.le)
    simp only [mul_div_cancel₀ _ o.ne', rkAt_eq _ _ _ (N.bdl s), div_lt_iff₀' o, tail] at k
    rw [e, tail, ← probReal_compl_eq_one_sub measurableSet_Ioi]; constructor <;> intro l
    · refine (measureReal_mono (s₂ := (Ioi (.ofReal a))ᶜ ×ˢ univ ∪ univ ×ˢ Ioi (.ofReal a)) fun e => by simp; grind).trans ((measureReal_union_le ..).trans ?_)
      simp only [l.not_gt] at k; simp_all
    · refine le_trans ?_ (measureReal_mono (s₁ := (Ioi (.ofReal a))ᶜ ×ˢ Ioi (.ofReal a)) fun e => by simp; grind)
      simp [l, sub_eq_zero] at k; simp [← k]
  obtain ⟨a, lo, hi⟩ := exists_between (mul_lt_mul_of_pos_left l o)
  have lim := (N.hasOrder o).tendsto; have q := mul_pos o p
  simp only [rkAt_eq _ _ _ b, Nat.card_unique, Nat.cast_one]; constructor
  · obtain ⟨R, c, e, h⟩ := ae s p; obtain ⟨u, d, k⟩ := Valuation.exists_continuous_between ((sheaf A).map f) (q.trans lo).le hi
    grw [e, (k v).1]
    exact le_of_ae_near (g := (1 - u ·)) ((lim.eventually_const_lt o).and ((lim.mul_const s).eventually_lt_const lo))
      (h.mono fun w h m => by linarith [(h m.1 a (q.trans lo).le).1 m.2, k w]) c (by fun_prop)
  · obtain ⟨R, c, e, h⟩ := ae t (p.trans l); obtain ⟨u, d, k⟩ := Valuation.exists_continuous_between ((sheaf A).map f) q.le lo
    grw [e, ← (k v).2]
    exact le_of_ae_near (f := (1 - u ·)) ((lim.eventually_const_lt o).and ((lim.mul_const t).eventually_const_lt hi))
      (h.mono fun w h m => by linarith [(h m.1 a (q.trans lo).le).2 m.2, k w]) (by fun_prop) c

theorem scalesPos (o : 0 < ord V v) (f : Mat ι κ) (A) : ScalesPos (ord V v) ((N.powers o).rOn · A (.ofMat f)) (rkAt v · f A) := fun s t p l => by
  have c (s) := ((N.powers o).lipschitz_rOn s (.ofMat f)).continuous
  refine Degrees.dense.induction (fun A (b : Bdl A) => ?_) ((isClosed_le (c s) (continuous_rkAt ..)).and (isClosed_le (continuous_rkAt ..) (c t))) A
  cases isEmpty_or_nonempty κ
  · exact ⟨(Powers.r_le_card ..).trans (by simp), (rkAt_le_card ..).trans (by simp [Powers.rOn])⟩
  obtain ⟨B, b, e, h⟩ := exists_rescaled (N.powers o) f b; obtain ⟨u, lo, hi⟩ := exists_between l
  have x := (h s u lo).2.trans (N.scalesPos_unit o .snd b (p.trans lo) hi).1
  have y := (N.scalesPos_unit o .snd b p l).2.trans (h t _ (lt_add_one t)).1
  simpa only [e, div_le_div_iff_of_pos_right (Nat.cast_pos (α := ℝ).2 Nat.card_pos)] using And.intro x y

theorem ae_general (f : Mat ι κ) (A : L.Sub ι) : ∀ᵐ v, ∀ o : 0 < ord V v, (N.powers o).General f A := by
  obtain ⟨B, b, t⟩ := exists_subbundle_seq_tendsto A
  filter_upwards [ae_all_iff.2 fun n => (ae_rkAt_zero f (B n)).and (Places.ae_tendsto_tail ((sheaf (B n)).map f))] with v h o
  refine ((N.powers o).isClosed_general f).mem_of_tendsto t (.of_forall fun n => ⟨(N.scalesPos o ..).tendsto o (.inl rfl) ?_, (N.scalesPos o ..).tendsto o (.inr rfl) ?_⟩)
  · exact (h n).1 ▸ (((continuousWithinAt_tailOf f (B n) v 0).mono Set.Ioi_subset_Ici_self).tendsto).const_sub _
  · simpa [rkAt_eq _ _ _ (b n), sheafCorank, b n] using (h n).2.const_sub (Nat.card κ : ℝ)

theorem rk_redAt [Locals L] (o : 0 < ord V v) (f : Mat ι κ) (A) {Δ} (p : 0 < Δ) :
    Δ * rk ((redAt v (ord V v * Δ) A).map f) = ∫ s in Ioc 0 Δ, (N.powers o).rOn s A (.ofMat f) := by
  refine Degrees.dense.induction (P := fun A => Δ * rk ((redAt v (ord V v * Δ) A).map f) = ∫ s in Ioc 0 Δ, (N.powers o).rOn s A (.ofMat f))
    (fun A (b : Bdl A) => ?_) (isClosed_eq (by fun_prop) (continuous_of_dominated (bound := fun _ => Nat.card κ)
      (fun _ => (Powers.monotone_rOn ..).measurable.aestronglyMeasurable) (fun _ => .of_forall fun _ => (abs_of_nonneg (Powers.r_nonneg ..)).trans_le (Powers.r_le_card ..))
      (by simp) (.of_forall fun s => ((N.powers o).lipschitz_rOn s _).continuous))) A
  rw [setIntegral_congr_ae measurableSet_Ioc (((N.scalesPos o f A).ae_eq (Powers.monotone_rOn _ _ _)).mono fun _ h m => h m.1), ← intervalIntegral.integral_of_le p.le,
    intervalIntegral.integral_comp_mul_left (rkAt v · f A) o.ne', eq_inv_smul_iff₀ o.ne', smul_eq_mul, ← mul_assoc, ← imAt_sheaf _ _ b, ← imAt_map,
    ((N.hasOrder o).regular o).rk_imAt (mul_pos o p), mul_zero, intervalIntegral.integral_of_le (mul_pos o p).le]
  simp only [rkAt_eq _ _ _ b, lenTo]

end Numbers
end
end Maass.Reduction.ValuationRanks.Valuations
