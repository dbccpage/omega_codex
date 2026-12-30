import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Ideals.IdealSequences
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Ideals.LeastElementaryDivisors
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Ideals.Comparison

noncomputable section
namespace SteinbergRankThree.Gauss.Term
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Fibre Marked
open scoped ENNReal NNReal

theorem exists_add_gt {a b : ℝ≥0∞} {c : ℝ} (l : a + b < .ofReal c) : ∃ x, a < .ofReal x ∧ b < .ofReal (c - x) := by
  lift a to ℝ≥0 using (le_self_add.trans_lt l).ne_top
  lift b to ℝ≥0 using (le_add_self.trans_lt l).ne_top
  simp only [← ENNReal.coe_add, ENNReal.coe_lt_ofReal, NNReal.coe_add] at l ⊢
  exact ⟨(c + a - b) / 2, by linarith, by linarith⟩

theorem exists_add_lt {a b : ℝ≥0∞} {c : ℝ} (l : .ofReal c < a + b) : ∃ x, (x < 0 ∨ .ofReal x < a) ∧ (c - x < 0 ∨ .ofReal (c - x) < b) := by
  cases a with | top => exact ⟨c + 1, by simp⟩ | coe a => ?_
  cases b with | top => exact ⟨-1, by simp⟩ | coe b => ?_
  have h {x : ℝ} {a : ℝ≥0} (l : x < a) : x < 0 ∨ ENNReal.ofReal x < a := (lt_or_ge _ _).imp_right fun z => (ENNReal.ofReal_lt_coe_iff z).2 l
  have : c < a + b := (ENNReal.ofReal_lt_ofReal_iff'.1 (by simpa [ENNReal.ofReal_add] using l)).1
  exact ⟨(c + a - b) / 2, h (by linarith), h (by linarith)⟩

theorem tendsto_scale {c : ℝ≥0} (p : 0 < c) (d : ℝ) : Tendsto (fun s : ℝ => s * c - d) atTop atTop :=
  tendsto_atTop_add_const_right _ _ (tendsto_id.atTop_mul_const p)

variable {F : Lin} [Tensor F] {k : SubField F} {P : Type} {S : P → Set Site} {t : Term F P}

theorem excess_inf_self₆ (N A : F.Sub Unit) : exc N (N ⊓ A) = exc N A := by simp [GaussianFoundations.excess_eq_rank_sub_rank_inf₂]

theorem cdf_inf {B : Fibre k} {N A p} (q : WordSiteData k S N A p) (w : B.Arc) (m) :
    w.cdf (q.l.source m N) (q.l.kernel m (N ⊓ A)) = w.cdf (q.l.source m N) (q.l.kernel m A) := by
  have a := congrArg Sys.rank (layout_spec q.l q.on_N q.on_A m).2.2
  have b := congrArg Sys.rank (layout_spec q.l q.on_N (Class.inf _ q.on_N q.on_A) m).2.2
  simp only [Sys.rank_mul, Sys.rank_pow, Sys.rank_sys, excess_inf_self₆] at a b
  rw [GaussianFoundations.excess_eq_rank_sub_rank_inf₂] at a b
  have : q.l.source m N ⊓ q.l.kernel m (N ⊓ A) = q.l.source m N ⊓ q.l.kernel m A :=
    eq_of_le_of_rk_le (inf_le_inf_left _ (sup_le_sup_left (Finset.sup_mono_fun fun _ _ => (perm _).mono inf_le_right) _)) (by linarith)
  unfold Arc.cdf; rw [this]

section
variable {B : Fibre k} {y : P → B.κ.Sub Unit} (v : t.Valid B y) (cS : ∀ p, (S p).Countable) (o : ∀ p, On (S p) (y p))
include v cS o

theorem Valid.under {δ} (d : 0 < δ) : Under (fun s w => (t.ideal k S δ s).law y w) (t.order B y) := by
  intro w c l
  have unit {c : ℝ} {a} (l : a < ENNReal.ofReal c) : Tendsto (fun p : ℝ × B.Arc => (whole 1 : Marked k S).law y p.2 (p.1 * c)) (atTop ×ˢ w.near) (𝓝 1) :=
    tendsto_nhds_of_eventually_eq <| ((eventually_ge_atTop 0).prod_inl _).mono fun p z =>
      p.2.cdf_top (1 : systems k).2.1 (1 : systems k).2.3 (mul_nonneg z (ENNReal.ofReal_pos.1 (pos_of_gt l)).le)
  induction t generalizing c with
  | zero => exact unit l
  | piece N A p r =>
    simp only [ideal]; split_ifs with q
    · simpa only [law, q.some.words_I (o _) v.2.1, excess_inf_self₆, cdf_inf] using! w.tendsto_cdf_words_one (A := N ⊓ A) q.some.l v.1 inf_le_left v.2.1
        (by simpa [excess_inf_self₆] using q.some.over.pos) q.some.on_N (Class.inf _ q.some.on_N q.some.on_A) (On.mono (o p) q.some.subset)
        (sub_lt_self r d) (v.2.2.trans (excess_inf_self₆ N A).ge) l
    · exact unit l
  | add t u a b =>
    obtain ⟨x, i, j⟩ := exists_add_gt l
    refine Tendsto.squeeze (by simpa using ((a v.1 _ i).add (b v.2 _ j)).sub_const 1) tendsto_const_nhds (fun p => ?_) fun p => p.2.cdf_le_one
    exact (law_mul o (v.1.inside o ..) (v.2.inside o ..)).1.trans (p.2.cdf_mono le_rfl (by linarith))
  | inf _ t u a b =>
    obtain l | l := min_lt_iff.1 l
    · exact (a v.1 c l).squeeze tendsto_const_nhds (fun p => le_of_max_le_left (law_join o (v.1.inside o ..) (v.2.inside o ..)).1) (·.2.cdf_le_one)
    · exact (b v.2 c l).squeeze tendsto_const_nhds (fun p => le_of_max_le_right (law_join o (v.1.inside o ..) (v.2.inside o ..)).1) (·.2.cdf_le_one)
  | scale e p d t a =>
    obtain ⟨x, -, i, j⟩ := ENNReal.lt_iff_exists_real_btwn.1 l
    have z : (0 : ℝ) < e := p
    refine ((a v (x / e) ?_).comp ((tendsto_scale p d).prodMap tendsto_id)).squeeze' tendsto_const_nhds ?_ (.of_forall (·.2.cdf_le_one))
    · rw [ENNReal.ofReal_div_of_pos z, ENNReal.ofReal_coe_nnreal, ENNReal.lt_div_iff_mul_lt (by simp [p.ne']) (by simp), mul_comm]; exact i
    filter_upwards [((tendsto_id.atTop_mul_const (sub_pos.2 (ENNReal.ofReal_lt_ofReal_iff'.1 j).1)).eventually_ge_atTop (-d * (x / e))).prod_inl _] with q l
    exact q.2.cdf_mono le_rfl (by dsimp at l ⊢; rw [sub_mul, mul_assoc, mul_div_cancel₀ _ z.ne']; linarith)

theorem Valid.above (w : B.Arc) {c : ℝ} (l : c < 0 ∨ .ofReal c < t.order B y w) :
    Tendsto (fun p : ℝ × ℝ × B.Arc => (t.ideal k S p.1 p.2.1).law y p.2.2 (p.2.1 * c)) (𝓝[>] 0 ×ˢ atTop ×ˢ w.near) (𝓝 0) := by
  have neg {t : Term F P} {c : ℝ} (v : t.Valid B y) (l : c < 0) :
      Tendsto (fun p : ℝ × ℝ × B.Arc => (t.ideal k S p.1 p.2.1).law y p.2.2 (p.2.1 * c)) (𝓝[>] 0 ×ˢ atTop ×ˢ w.near) (𝓝 0) :=
    tendsto_nhds_of_eventually_eq <| (((eventually_gt_atTop 0).prod_inl _).prod_inr _).mono fun p z =>
      p.2.2.cdf_neg (Marked.const _) (v.inside o ..) (mul_neg_of_pos_of_neg z l)
  induction t generalizing c <;> refine l.elim (neg v) fun l => ?_
  case zero => simp [order] at l
  case piece N A p r _ =>
    obtain ⟨θ, z, l⟩ := lt_biSup_iff (s := Set.Ioi 0).1 l
    have q := nonempty_parameterData (k := k) (A := A) (cS p) v.1 <| by
      linarith [pos_of_mul_pos_right (ENNReal.ofReal_pos.1 (pos_of_gt l)) (le_of_lt z), v.2.2,
        RankTwoForms.ValuedField.excMod_nonneg (w.j (y p)) (w.x (N ⊓ A)) (le_of_lt z)]
    obtain ⟨r', lt, l⟩ := (((ENNReal.continuous_ofReal.comp (f := fun r => θ * (r - _)) (by fun_prop)).tendsto r).eventually_const_lt l).exists_lt
    have := w.tendsto_cdf_words_zero (A := N ⊓ A) q.some.l v.1 inf_le_left v.2.1 (by simpa [excess_inf_self₆] using q.some.over.pos) q.some.on_N
      (Class.inf _ q.some.on_N q.some.on_A) (On.mono (o p) q.some.subset) (lt.le.trans (v.2.2.trans (excess_inf_self₆ N A).ge))
      (l.trans_le (le_iSup₂_of_le θ z le_rfl))
    simp only [excess_inf_self₆, cdf_inf] at this
    refine squeeze_zero' (.of_forall (·.2.2.cdf_nonneg)) ?_ (this.comp tendsto_snd)
    filter_upwards [Eventually.prod_mk (Ioo_mem_nhdsGT (sub_pos.2 lt)) ((eventually_ge_atTop 0).prod_inl _)] with x ⟨⟨_, i⟩, j⟩
    simp only [ideal, dite_eq_left q, law, q.some.words_I (o _) v.2.1]
    exact x.2.2.cdf_mono (inf_le_inf_left _ (atLeast_antitone _ _ (by gcongr; linarith))) le_rfl
  case add t u a b _ =>
    obtain ⟨x, i, j⟩ := exists_add_lt l
    refine squeeze_zero (·.2.2.cdf_nonneg) (fun p => ?_) (by simpa using (a v.1 i).add (b v.2 j))
    exact (p.2.2.cdf_mono le_rfl (by linarith)).trans (law_mul (s := p.2.1 * x) (t := p.2.1 * (c - x)) o (v.1.inside o ..) (v.2.inside o ..)).2
  case inf t u a b _ =>
    exact squeeze_zero (·.2.2.cdf_nonneg) (fun p => (law_join o (v.1.inside o ..) (v.2.inside o ..)).2)
      (by simpa using (a v.1 (.inr (lt_min_iff.1 l).1)).add (b v.2 (.inr (lt_min_iff.1 l).2)))
  case scale e p d t a _ =>
    obtain ⟨x, -, j, i⟩ := ENNReal.lt_iff_exists_real_btwn.1 l
    have z : (0 : ℝ) < e := p
    refine squeeze_zero' (.of_forall (·.2.2.cdf_nonneg)) ?_ ((a (c := x / e) v (.inr ?_)).comp (tendsto_id.prodMap ((tendsto_scale p d).prodMap tendsto_id)))
    · filter_upwards [(((tendsto_id.atTop_mul_const (sub_pos.2 (ENNReal.ofReal_lt_ofReal_iff'.1 j).1)).eventually_ge_atTop (d * (x / e))).prod_inl
        _).prod_inr _] with q l
      exact q.2.2.cdf_mono le_rfl (by dsimp at l ⊢; rw [sub_mul, mul_assoc, mul_div_cancel₀ _ z.ne']; linarith)
    · rw [ENNReal.ofReal_div_of_pos z, ENNReal.ofReal_coe_nnreal]; exact ENNReal.div_lt_of_lt_mul' i

end

theorem Valid.approach {V : Hodge.Variety F} {B : Fibre V.const} {y : P → B.κ.Sub Unit} {a} (v : t.Valid B y) (u : t.Uses V.const a)
    (cS : ∀ p, (S p).Countable) (o : ∀ p, On (S p) (y p)) :
    B.Approach a (t.order B y) fun δ s => ((t.ideal V.const S δ s).adaptedMarked (a.power V.const s)).I B y :=
  ⟨⟨fun δ _ s => (v.inside o δ s).le _, fun w c l => by simpa only [cdf_fit_eq_law o (v.inside o ..) (u ..)] using v.above cS o w (.inr l)⟩,
    fun δ d => ⟨fun s => (v.inside o δ s).le _, by simpa only [cdf_fit_eq_law o (v.inside o ..) (u ..)] using v.under cS o d⟩⟩

end SteinbergRankThree.Gauss.Term
