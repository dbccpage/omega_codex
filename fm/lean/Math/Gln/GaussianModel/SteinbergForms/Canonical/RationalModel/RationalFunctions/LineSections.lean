import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.RationalFunctions.LeftFractions
import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.RationalFunctions.FractionLimits
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Lengths.ConstantSections

noncomputable section

namespace SteinbergForms.Canonical.Model.Const
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Filling
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep deep_iff)
open Filling.Divisor (std)
open PairedFactors (dep)
open Cover (Frac Rand Mapped Framed both)
open Cover.Frac (Tiny IsGauss)
open scoped SteinbergForms.Cover
open Cover.Rational (Ratio)
open Cover.Lengths (IsChart IsSection section')
open Lin.Sub

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {k k₀ : SubField K} {Γ P J : Type} [Fintype J] [Group Γ] {ε η : ℝ}
  {G : DimGroup} [MulAction G P] {V : Variety K G P} {T : Y.Toric Γ} {v : V.Var} {φ : Mapped T v} {X : Target Y} {w : Width} {A B : Y.Pt → K.Sub J}
  {𝒰 : Ultrafilter ℕ} [Unbounded (𝒰 : Filter ℕ)]
set_option linter.unusedSectionVars false

theorem isLine_near (h : X.IsLine w ε A) (l : ε + (Y.gauss.mean fun y => exc (A y) (B y)) ≤ η) : X.IsLine w η B :=
  have k : ε ≤ η := (le_add_of_nonneg_right (Y.gauss.mean.nonneg fun _ => exc_nonneg ..)).trans l
  let ⟨_, L, χ, κ, _, f, fit, d, w, r, s, m⟩ := h
  ⟨_, L, χ, κ, ‹_›, f, fit, d, fun i => ⟨by grw [(w i).1, k], (w i).2.trans k⟩, by grw [r, k], s,
    (Y.gauss.mean.mono fun y => excess_triangle₄ _ (A y) _).trans (by grw [Weight.map_add, m, l])⟩

theorem isLine_perm (h : X.IsLine w η A) (g) : X.IsLine w η (perm g <| A ·) :=
  let ⟨_, L, χ, κ, _, f, fit, d, w, r, s, m⟩ := h
  ⟨_, (L · |>.move g), χ, κ, ‹_›, (perm g).onMap f, fun j => X.move (fit j) g, fun _ _ e => (Set.disjoint_image_iff g.injective).2 (d e), w, r,
    by simpa [Hom.map_finsetInf] using (perm g).mono s, m.trans_eq' (Y.gauss.mean.congr fun y => by rw [← HodgeMetricFramesVote.excess_perm₃ g]; simp [Hom.map_finsetSup])⟩

theorem ker_row (f : J → Bop K) : (row f).ker = Cover.kerOf fun j => (Bop.val (f j)).graph := by ext; rw [Cover.mem_kerOf]; simp [row]

theorem dist_ker_le (f : J → Bop K) (A) : dist (row f).ker (Cover.kerOf A) ≤ ∑ j, dist (Bop.val (f j)).graph (A j) := ker_row f ▸ Cover.dist_kerOf ..

theorem formula_kerOf {A : J → _} (a : ∀ j, φ.Formula k (A j)) : φ.Formula k fun y => Cover.kerOf (A · y) := by
  have (s : Finset J) : φ.Formula k fun y => s.inf fun j => (A j y).comap (.pull (j, ·)) := by
    induction s using Finset.cons_induction with
    | empty => exact .const k.top
    | cons j _ _ ih => simpa only [Finset.inf_cons] using ((a j).comap _).inf ih
  exact ((this _).inf (.const (k.comap k.bot))).map _

variable (𝒰 X w) in
def Lines (a : J → ℕ → Y.Pt → Bop K) : Prop := ∀ η > 0, ∀ᶠ i in 𝒰, X.IsLine w η fun y => (row (a · i y)).ker

theorem Lines.of_rank {a b : J → ℕ → Y.Pt → Bop K} (h : Lines X w 𝒰 a) (k : ∀ j, ∀ ε > 0, ∀ᶠ i in 𝒰, Y.gauss.rank (b j i - a j i) < ε) : Lines X w 𝒰 b := fun η p => by
  obtain ⟨ε, p, l⟩ := exists_pos_mul_lt p (1 + 2 * Fintype.card J)
  refine ((h ε p).and (eventually_all.2 (k · ε p))).mono fun i h => isLine_near h.1 ?_
  have a := Y.gauss.mean.mono fun y => (excess_le_dist₂ ..).trans ((dist_comm ..).trans_le (dist_ker_le (b · i y) fun j => (Bop.val (a j i y)).graph))
  simp only [← ker_row, Bop.dist_graph, Weight.map_sum, Weight.const_mul] at a
  grw [a.trans (Finset.sum_le_card_nsmul _ _ (2 * ε) fun j _ => mul_le_mul_of_nonneg_left (h.2 j).le two_pos.le)]; simp; linarith

variable (c : φ.Contains k k₀) (Φ : Framed Y V φ.pt) (all : v.frames = V.frames) (dim : G.m + 1 = n)

variable (J) in include c Φ all in
theorem exists_line (p : 0 < ε) : ∃ η > 0, ∀ (κ : Type) [Fintype κ], ∃ e > 0, ∀ {M α} {m : ℕ} {s : κ → K.Map Unit (Fin m)} {F z : J → Option κ → Y.Pt → Bop K} {A : J → Option κ → _}
    {E : Y.Pt → K.Map (Fin m) Unit}, V.Fits M α → (∀ i, V.bound * α.peak i ≤ ε) → m * (M.unit * α.area) ≤ 1 + ε → (∀ l, (s l).range ≤ M.space.pow _) →
      (∀ y, (M.K (φ.pt y) α).pow _ ≤ (E y).ker) → (∀ j l, φ.Formula k (A j l)) → (∀ j l, z j l ∈ Y.forms (std n fun _ => η)) →
      (∀ j, letI d := ∑ l, Y.gauss.mean fun y => dist (Bop.val (F j l y)).graph (A j l y); 1 - η ≤ Y.gauss.rank (z j none) ∧ Y.gauss.rank (F j ⬝ᵥ z j) + d < e ∧
        d + ∑ l, (Y.gauss.mean fun y => rk ((E y).comp (s l) - Bop.val (F j l y)).range) ≤ ε) →
      ∃ R : Ratio k φ, (∃ U, IsBasis R U ε) ∧ (∀ i, R.Q.width i ≤ ε) ∧ ∀ u : Y.Pt → Bop K, (Framed.target Y V φ.pt dim).IsLine M.width
        (2 * ε + Fintype.card J * (3 * ε + Y.gauss.mean fun y => dist (Bop.val (u y)).graph (R.graph y))) fun y => (row (F · none y * u y)).ker := by
  refine (exists_lifts J c Φ all p).imp fun η => And.imp_right fun H κ _ => (H (none : Option κ)).imp fun e => And.imp_right
    fun H M α m s F z A E fits peak card range kill a mem near => ?_
  have formula j : φ.Formula k fun y => Cover.kerOf (A j · y) := formula_kerOf (a j)
  choose S cS oA using fun j => (PiecewiseExpression.of (𝒮 := ∅) (formula j)).mem c
  obtain ⟨W, cW, os⟩ := exists_on_family (s · |>.graph)
  obtain ⟨U, u, l₁, l₂, l₃, l₄⟩ := Site.exists_large ((Site.eventually_subset Y.countable).and ((Site.eventually_subset M.countable).and ((Site.eventually_subset cW).and
    (eventually_all.2 fun j => Site.eventually_subset (cS j)))))
  replace oA j y := On.mono (oA j y).2 (l₄ j)
  replace os l := On.mono (os l) l₃
  obtain ⟨R, basis, narrow, H⟩ := H u l₁ formula oA mem (near · |>.1) fun j => (near j).2.1.trans_le' <| by
    rw [← Weight.map_sum, Frames.List.rank, ← Weight.map_add]
    refine Y.gauss.mean.mono fun y => (excess_triangle₄ _ (row (F j · y)).ker _).trans (add_le_add (le_of_eq ?_) ((excess_le_dist₂ ..).trans (dist_ker_le ..)))
    rw [← Lin.Map.rk_image, Lin.Map.range, ← Lin.Map.image_comp, Bop.rank]; congr 2; ext; simp [row, dotProduct]
  choose a inside first close using H
  refine ⟨R, ⟨U, basis⟩, narrow, fun w => ?_⟩
  have off := basis.off.subset_compl_left
  have fit {M α} (f : V.Fits M α) : (Framed.stalks Y V φ.pt).Fits (Framed.stalk M) α := ⟨⟨M, ⟨V.subset_full f.mem, Φ.algebraic f.mem⟩, rfl⟩, f.small, f.wide⟩
  have pos : 0 ≤ Fintype.card J * (3 * ε + Y.gauss.mean fun y => dist (Bop.val (w y)).graph (R.graph y)) := by
    have := Y.gauss.mean.nonneg fun y => dist_nonneg (x := (Bop.val (w y)).graph) (y := R.graph y); positivity
  refine ⟨2, ![Framed.stalk M, Framed.stalk R.Q], ![α, R.β], _, inferInstance, products s a, Fin.forall_fin_two.2 ⟨fit fits, fit R.fits⟩,
    by simpa [Pairwise, Fin.forall_fin_two, disjoint_comm] using basis.off.mono_left l₂, fun i => ?_, ?_,
    by simpa [Finset.univ_fin2] using products_le os (On.mono R.Q.on_space off) range inside, ?_⟩
  · have : V.bound * R.β.peak i ≤ _ := R.fits.wide i
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; constructor <;> linarith [narrow i, peak i]
  · have := mul_le_mul card R.card (mul_nonneg (by simp) (mul_nonneg R.Q.unit_pos.le R.β.area_nonneg)) (by positivity)
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]; linarith
  simp only [Finset.univ_fin2, Finset.sup_insert, Finset.sup_singleton, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine (Y.gauss.mean.mono fun y => excess_products_le_add_sum_rk (F · · y) (w y) u (On.mono (R.Q.on_K ..) off) basis.fresh os (On.mono (M.on_K ..) l₂) (oA · y) (kill y) first).trans ?_
  rw [Weight.map_sum, ← nsmul_eq_mul]
  refine le_add_of_nonneg_of_le (by positivity) (Finset.sum_le_card_nsmul _ _ _ fun j _ => ?_)
  have := basis.loss
  simp only [Weight.map_add, Weight.map_sum, Ratio.graph, Ratio.loss, Ratio.kernel] at this ⊢
  linear_combination this + close j + (near j).2.2 +
    (Y.gauss.mean.mono fun y => (excess_le_dist₂ ..).trans ((dist_comm ..).trans_le (dist_ker_le (F j · y) (A j · y)))).trans_eq (Weight.map_sum ..)

variable [V.Generating] {𝒜 : SteinbergForms.Forms (FieldUltrapower 𝒰 K) (Unit × Fin 2) G.m} (h : v.IsForms 𝒰 𝒜) (erg : T.Ergodic) {L : 𝒜.Line} {t x : J → Frac Y 𝒰}
  (hom : ∀ j, t j ∈ φ.Hom 1 L) (narrow : ∀ j, x j ∈ Frac.S Y 𝒰 0) (unit : ∀ j, IsUnit (x j))
include h erg hom narrow unit

theorem exists_expansion {M α} {m : ℕ → ℕ} {e : ∀ i, K.Map (Fin (m i)) Unit} (chart : IsChart v 𝒜 M α L e) (p : 0 < η) : ∃ (κ : Type) (_ : Fintype κ) (s : κ → _)
    (z : J → Option κ → ℕ → Y.ring), (∀ l, IsSection v M (s l)) ∧ (∀ j l i, (z j l i).1 ∈ Y.forms (std n fun _ => η)) ∧ ∀ j, IsUnit (Frac.of 𝒰 (z j none)) ∧
      t j * x j * Frac.of 𝒰 (z j none) + ∑ l, φ.pull (section' 𝒰 e (s l)) * Frac.of 𝒰 (z j l) = 0 := by
  classical
  obtain ⟨Λ, l, neg, y, my, spare⟩ := Cover.Lengths.exists_spare (φ.host h erg) (half_pos p)
  choose f mf eq using fun j => (φ.mem_hom h).1 ((φ.data h).comp (hom j) my)
  choose r s sec b mb sum using fun j => chart.spans l (neg ·.2) (mf j)
  choose ι u form forms using fun j => spare _ fun l => (φ.mem_hom h).2 ⟨_, mb j l, rfl⟩
  obtain ⟨d, -, ud, H⟩ := Frac.exists_common (s := .univ) (D := fun _ => Divisor.poles n (both (η / 2))) (E := (std n fun _ => η) - Divisor.poles n (both (η / 2)))
    (a := fun q : J × Option (Σ j, Fin (r j)) => q.2.elim ((x q.1)⁻¹ * (y * ι q.1)) fun l => if l.1 = q.1 then -(φ.pull (b l.1 l.2) * ι l.1) else 0)
    (fun ⟨j, l⟩ _ => l.rec (Frac.mul_S (Frac.inv_S (narrow j) (unit j) (by simp)) (form j) (by simp)) fun l => Frac.mem_S.1 (by dsimp; split; exacts [neg_mem (forms l.1 l.2), zero_mem _]))
    fun _ => by simpa [both]
  choose z mem same using fun j l => H (j, l) (by simp)
  refine ⟨Σ j, Fin (r j), inferInstance, fun l => s l.1 l.2, z, fun l => sec l.1 l.2, by simpa using mem, fun j => ⟨same j none ▸ ((Cover.isUnit_inv (unit j)).mul (u j)).mul ud, ?_⟩⟩
  have : t j * y = ∑ l, φ.pull (section' 𝒰 e (s j l)) * φ.pull (b j l) := by
    rw [← eq, sum, Mapped.pull, φ.dominant.pull_sum fun l => mul_mem (h.field (chart.mem (sec j l))) (h.field (mb j l))]
    exact Finset.sum_congr rfl fun l _ => φ.dominant.pull_mul (h.field (chart.mem (sec j l))) (h.field (mb j l))
  simp only [same, Option.elim, mul_assoc, Cover.mul_inv_left (unit j)]
  rw [← mul_assoc, this]; simp [Fintype.sum_sigma, Finset.sum_mul, mul_assoc]

include c Φ all

theorem eventually_line {q} {a : J → _} (line : 𝒜.IsLine L) (pos : ((φ.data h).width L).Pos) (mq : q ∈ φ.rationalOver 𝒰 k) (mx : ∀ j, x j ∈ φ.rationalOver 𝒰 k)
    (seq : ∀ j, IsSeq (q * (t j * x j)) (a j)) (p : 0 < ε) : ∀ᶠ i in 𝒰, ∃ R : Ratio k φ, (∃ U, IsBasis R U ε) ∧ (∀ i, R.Q.width i ≤ ε) ∧ ∀ u : Y.Pt → Bop K,
      (Framed.target Y V φ.pt dim).IsLine ((φ.data h).width L) (2 * ε + Fintype.card J * (3 * ε + Y.gauss.mean fun y => dist (Bop.val (u y)).graph (R.graph y)))
        fun y => (row (a · i y * u y)).ker := by
  have rat := φ.isRationals 𝒰 k
  obtain ⟨M, mem, width⟩ := V.exists_frame pos
  obtain ⟨S, thin, H⟩ := Cover.Lengths.exists_isChart h (all ▸ mem)
  choose α mα fits peak using fun i => ((eventually_mem_set.2 (thin i)).and ((V.thin_fits mem).and
    (PairedFactors.thin_peak (Framed.target Y V φ.pt dim) (a := 0) (c := fun _ => ε) fun _ => p))).exists
  obtain ⟨N, m, e, lim, chart⟩ := H α mα
  obtain ⟨γ, mγ, uγ⟩ := (φ.host h erg).exists_unit' line chart.line fun i => ((congrFun chart.width ((), i)).trans (congrFun width i)).ge
  obtain ⟨η, η₀, H⟩ := exists_line J c Φ all dim p
  obtain ⟨κ, _, s, z, sec, forms, eq⟩ := exists_expansion h erg (fun j => (φ.data h).comp mγ (hom j)) narrow unit chart η₀
  obtain ⟨δ, δ₀, H⟩ := H κ
  obtain ⟨b, sb⟩ := exists_seq (q * γ⁻¹)
  choose f sf using fun l => exists_seq (q * γ⁻¹ * φ.pull (section' 𝒰 e (s l)))
  have all' j (l : Option κ) : IsSeq (l.elim (q * (t j * x j)) fun l => q * γ⁻¹ * φ.pull (section' 𝒰 e (s l))) (l.elim (a j) f) := l.rec (seq j) sf
  choose A formula graph using fun j (l : Option κ) => show l.elim (q * (t j * x j)) (fun l => q * γ⁻¹ * φ.pull (section' 𝒰 e (s l))) ∈ φ.rationalOver 𝒰 k from
    l.rec (mul_mem mq (mul_mem (rat.le (φ.hom_rational (hom j))) (mx j))) fun l =>
      mul_mem (mul_mem mq (rat.inv _ (rat.le (φ.hom_rational mγ)) uγ)) (rat.le (φ.hom_rational ((φ.mem_hom h).2 ⟨_, chart.mem (sec l), rfl⟩)))
  have near j := tendsto_finsetSum .univ fun l _ => (all' j l).tendsto_dist (graph j l)
  have zero j : IsSeq (0 : Frac Y 𝒰) (∑ l, l.elim (a j) f * fun i => (z j l i).1) := by
    rw [IsSeq, _root_.map_sum, ← Finset.sum_congr rfl fun l _ => (all' j l).mul (isSeq_of (z j l)), ← _root_.map_sum, ← mul_zero (q * γ⁻¹), ← (eq j).2]
    simp only [Fintype.sum_option, Option.elim, mul_add, Finset.mul_sum, mul_assoc, Cover.inv_mul_left uγ]
  have field l i : v.field.HasMap (s l i) := v.const_le (sec l i).1
  have value l := ((sf l).tendsto_dist (map_mul Frac.val (q * γ⁻¹) _ ▸ (Rand.HasGraph.mul_add (sb ▸ Rand.hasGraph_mk.2 .rfl)
    (φ.dominant.hasGraph (fun i => Class.HasMap.comp (chart.jet i).field (field l i)) (Cover.Lengths.graph_section ..).symm)).1)).div_const 2
  filter_upwards [lim.eventually_le_const (lt_add_of_pos_right 1 p),
    eventually_all.2 fun j => (isSeq_of (z j none)).tendsto_rank.eventually_const_le ((sub_lt_self 1 η₀).trans_eq (Cover.norm_unit (eq j).1).symm),
    eventually_all.2 fun j => ((zero j).tendsto_rank.add (near j)).eventually_lt_const (u := δ) (by simpa),
    eventually_all.2 fun j => ((near j).add (tendsto_finsetSum .univ fun l _ => value l)).eventually_le_const (u := ε) (by simpa)] with i card rank small close
  rw [← show M.width = fun k => 𝒜.width L ((), k) from width]
  refine H (F := fun j l => l.elim (a j) f i) (E := fun y => (Bop.val (b i y)).comp ((φ.emb y).onMap (e i))) (fits i) (by simpa using peak i) card (sec · i |>.2) (fun y => ?_)
    (formula · · i) (forms · · i) fun j => ⟨rank j, by simpa only [Finset.sum_apply] using! small j, (close j).trans_eq' ?_⟩
  · have := (φ.emb y).mono (v.field.pow (v.field_K (all ▸ mem) (α i))) (Class.HasMap.preimage (chart.jet i).field v.field.bot) ((chart.jet i).ker.ge.trans inf_le_right)
    rw [(φ.emb y).map_pow (v.field_K (all ▸ mem) _), φ.emb_K (φ.generic _) (all ▸ mem), (φ.emb y).map_preimage (chart.jet i).field v.field.bot] at this
    exact fun x m => by simp [show (φ.emb y).onMap (e i) x = 0 by simpa using this m]
  refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
  rw [div_eq_iff two_ne_zero, ← Weight.mul_const]
  refine Y.gauss.mean.congr fun y => ?_
  rw [show φ.dominant.emb y = φ.emb y from rfl, ← (φ.emb y).graph_onMap (Class.HasMap.comp (chart.jet i).field (field l i)), (φ.emb y).onMap_comp (chart.jet i).field (field l i),
    (φ.emb y).onMap_eq_self (field l i) (φ.emb_const y (sec l i).1), ← Lin.Map.graph_comp, dist_comm, Lin.Map.dist_graph, mul_comm]; rfl

theorem exists_lines {q} (line : 𝒜.IsLine L) (pos : ((φ.data h).width L).Pos) (mq : q ∈ φ.rationalOver 𝒰 k) (mx : ∀ j, x j ∈ φ.rationalOver 𝒰 k) :
    ∃ u ∈ φ.rationalOver 𝒰 k, u ∈ Frac.S Y 𝒰 0 ∧ IsGauss u ∧ ∀ a : J → _, (∀ j, IsSeq (q * (t j * x j) * u) (a j)) → Lines (Framed.target Y V φ.pt dim) ((φ.data h).width L) 𝒰 a := by
  choose a seq using fun j => exists_seq (q * (t j * x j))
  obtain ⟨ε, zero, bound, H⟩ := exists_slow (of_pos fun _ => eventually_line c Φ all dim h erg hom narrow unit line pos mq mx seq)
  obtain ⟨R, H⟩ := H.choice
  have loss := H.mono fun _ h => h.1.choose_spec.loss
  obtain ⟨u, graph⟩ := Frac.exists_hasGraph (𝒰 := 𝒰) (ε := ε) (fun i => (R i).formula.approx.mono φ.ae_le) (bound · |>.1)
    (.of_abs_le (g := fun _ => 1) fun i => (abs_of_pos (bound i).1).trans_le (bound i).2) (ultrafilterLimitMean_eq zero) (loss.mono fun i r => (R i).rk_graph.imp (·.trans r) (·.trans r))
  obtain ⟨b, s⟩ := exists_seq u
  have near c := (zero.const_mul c).add (s.tendsto_dist graph)
  simp only [mul_zero, add_zero] at near
  refine ⟨u, ⟨_, (R · |>.formula), graph⟩, Frac.mem_of_near fun δ p => ?_, .of_meanGaussValuationCount (fun t l => ?_) fun t l => ?_, fun f k => Lines.of_rank (a := (a · * b)) (fun η p => ?_)
    fun j _ p => ((k j).sub ((seq j).mul s)).tendsto_rank.eventually_lt_const (by simpa)⟩
  · obtain ⟨κ, κ₀, main⟩ := Cover.Rational.IsRatio.fraction (𝒰 := 𝒰) k φ p
    obtain ⟨c, mc, rank, m⟩ := main (D := std n fun _ => δ) ⟨R, (H.and (zero.eventually_le_const (mul_pos κ₀ p))).mono fun _ h i => (h.1.2.1 i).trans h.2,
      squeeze_zero' (.of_forall fun _ => Weight.nonneg _ fun _ => rk_nonneg _) loss zero, graph⟩ p le_rfl (by simp)
    exact ⟨std n fun _ => δ, by simp, c, Frac.exact_le mc, u * c, by simpa using Frac.exact_le m, rank, by simp [p.le]⟩
  · exact le_of_tendsto_of_tendsto (s.tendsto_tally t) (near 6) ((H.and (zero.eventually_le_const (neg_pos.2 l))).mono fun i h =>
      (tally_mono _ (le_neg.1 h.2)).trans (h.1.1.choose_spec.unit (b i)).1)
  · exact sub_nonpos.1 (le_of_tendsto_of_tendsto ((s.tendsto_tally t).const_sub 1) (near 6) ((H.and (zero.eventually_le_const l)).mono fun i h =>
      (sub_le_sub_left (tally_mono _ h.2) 1).trans (h.1.1.choose_spec.unit (b i)).2))
  exact (H.and (((zero.const_mul 2).add ((near 3).const_mul (Fintype.card J : ℝ))).eventually_le_const (u := η) (by simpa))).mono fun i h =>
    isLine_near (h.1.2.2 (b i)) (by simpa using h.2)

end SteinbergForms.Canonical.Model.Const
