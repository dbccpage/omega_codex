import Gln.GaussianModel.SteinbergForms.FilledFibre.Irreducible.Level
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.SequenceSections
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ergodic.RandomWalkMean

noncomputable section
namespace SteinbergForms.Filling.Limit
open GaussianFoundations hiding deg
open Maass RankTwoForms ValuedField Filter Topology MeasureTheory Set
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Setting Pt)
open SteinbergForms.Leaf.Potential (fine around)
open Cells (apart)
open Chow (HasFlatMinorants analyticOn)
open scoped Pointwise NNReal MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} {C : Common L} {I O : Type} {𝒰 : Ultrafilter I} {out : I → O}
  {D : Divisor (m + 1)} {W : Finset (Wall (m + 1))} {x : I → G × Pt (m + 1)} {a : I → G × Pt (m + 1) → Bop K}

namespace Levels
variable (Z : Levels C 𝒰 out) (v : Norm m)

theorem based_area : Based 𝒰 (Z.plan · |>.area.set 0) Z.slope := ⟨Z.slope_pos, .of_forall fun _ _ h => Stokes.log_ne_of_mem h le_rfl,
  fun h => Z.tendsto_size.congr' (h.mono fun i h => by simp only [Leaf.Roots.size, (Z.plan i).norm_eq h])⟩

theorem tendsto_area_metric (h : x ∈ points 𝒰 (Z.plan · |>.area.set 0) W) (k) (l : ∀ j : Fin (m + 1), v.1 • Wall.coord k j ∈ (W ∪ range (Function.uncurry Wall.coord) : Set _)) :
    Tendsto (fun i => Real.logb ℓ (((Z.plan i).vertex v).metric k (x i).2)) 𝒰 (𝓝 (limMetric 𝒰 v k x)) := by
  rw [limMetric, ← Finset.sup'_univ_eq_ciSup]
  refine (Tendsto.finset_sup'_nhds_apply _ fun j _ => (Z.tendsto_round _).sub (Z.based_area.tendsto_ord h.1 h.2 (l j))).congr' ?_
  filter_upwards [eventually_all.2 fun j => h.2.pos (l j), Z.based_area.off h.1] with i p o
  refine eq_of_forall_ge_iff fun c => ?_
  rw [← neg_le_neg_iff (b := Real.logb ..), ← Leaf.negPower_le_negPower (v := -c), pw_neg_logb_of_pos (Leaf.Grids.metric_pos _ o k), Leaf.Vertex.metric, Finset.sup_le_iff, Finset.sup'_le_iff]
  refine forall₂_congr fun j _ => ?_
  rw [Outline.wall_basis, ← pw_neg_logb_of_pos (NNReal.coe_pos.1 (p j)), div_le_iff₀ (by simp), ← Leaf.pw_add, Leaf.negPower_le_negPower, neg_add_le_iff_le_add, sub_le_iff_le_add]; rfl

theorem zone_points {𝔸 n c} (k : IsCompact c) (h : ∀ᶠ i in 𝒰, (x i).1 ∈ c ∧ (x i).2 ∈ (Z.plan i).zone W n ∧ (x i).2.base ∈ (𝔸 : I → Set _) i) : x ∈ points 𝒰 𝔸 W :=
  ⟨⟨⟨c, k, h.mono fun _ => And.left⟩, ⟨_, sub_lt_self _ Nat.one_div_pos_of_nat, h.mono fun _ h => h.2.1.2⟩, h.mono fun _ h => h.2.2⟩,
    fun l k => ⟨_, Nat.one_div_pos_of_nat, h.mono fun _ h => (Outline.mem_zone.1 h.2.1).2.1 l k⟩⟩

theorem exists_size (W) : ∃ n, ∀ᶠ i in 𝒰, ∀ z ∈ Z.pieces v i, z ∈ (Z.plan i).zone W n ∧ z.base ∈ Z.disc i := by
  have := Stokes.Grows.mk ⟨_, Z.tendsto_quality⟩
  by_contra h
  obtain ⟨N, t, h⟩ := Stokes.exists_slow fun t => Ultrafilter.eventually_not.2 (not_exists.1 h t)
  exact Ultrafilter.eventually_not.1 h ((Z.tight_pieces v W).subset t)

variable {Z v} {R : Z.Orders}

open Chow in
theorem Orders.Frac.psh (h : R.Frac v W D a) : ∀ᶠ W in atTop, ∀ n t, ∃ H, ∀ ε > 0, ∀ᶠ i in 𝒰, n ≤ ⌈(Z.plan i).slack⁻¹⌉₊ ∧ ∀ V ∈ (Z.plan i).charts R.back ⌈(Z.plan i).slack⁻¹⌉₊,
    Leaf.Affinoid V → (∀ z ∈ V, z ∈ (Z.plan i).zone W n ∧ z.base ∈ (Z.plan i).disc ((Z.level i).depth - 1)) →
      ∀ U ⊆ V, ∀ τ, HasFlatMinorants (analyticOn U) (weak (analyticOn U)) τ → (∀ z, |τ z| ≤ t) → ∀ g, ∃ ψ : U → ℝ,
        HasFlatMinorants (analyticOn U) (weak (analyticOn U)) ψ ∧ ∀ z, ψ z ≤ H ∧ (z.1.base ∈ Z.disc i → |(a i (g, z)).len (τ z) - ψ z| ≤ ε) := by
  classical
  obtain ⟨E, _, near, -, works⟩ := h.works
  have := R.slight
  filter_upwards [eventually_ge_atTop W, eventually_all.2 fun k => eventually_all.2 fun j => eventually_ge_atTop ({v.1 • Wall.coord k j} : Finset _)] with W' le basis n t
  have := Stokes.Grows.mk ⟨_, Z.tendsto_quality⟩
  obtain ⟨H, bd⟩ : ∃ H : ℕ, ∀ᶠ i in 𝒰, ∀ z ∈ (Z.plan i).zone W' n, (Z.plan i).weight v z (E (out i)) ≤ H := by
    by_contra h
    obtain ⟨N, t, h⟩ := Stokes.exists_slow fun t => Ultrafilter.eventually_not.2 (not_exists.1 h t)
    refine Ultrafilter.eventually_not.1 h (uniform fun z k => ?_)
    have p := Z.zone_points (x := fun i => (1, z i)) (𝔸 := (Z.plan · |>.area.set 0)) isCompact_singleton (k.mono fun _ h => ⟨rfl, h, Outline.base_mem h⟩)
    have lin {f : I → Divisor (m + 1) →ₗ[ℝ] ℝ} {c : _ → ℝ} (h : ∀ l ∈ W, Tendsto (f · (.single l 1)) 𝒰 (𝓝 (c l))) :
        Tendsto (fun i => f i (E (out i))) 𝒰 (𝓝 (∑ l ∈ W, D l * c l)) := (tendsto_finsetSum _ fun l m => (near.tendsto l).mul (h l m)).congr fun i => by
      simp only [← smul_eq_mul, ← map_smul, ← map_sum, Finsupp.smul_single_one]
      rw [← Finsupp.sum_of_support_subset _ (near.subset _) Finsupp.single (by simp), Finsupp.sum_single]
    have := (lin (f := (ordAt <| z ·)) fun l m => by simpa [ordAt] using Z.based_area.tendsto_ord p.1 p.2 (.inl (le m))).add (tendsto_finsetSum .univ fun k _ =>
      (lin (f := fun _ => LinearMap.proj k ∘ₗ Divisor.deg) fun _ _ => tendsto_const_nhds).mul (Z.tendsto_area_metric v p k fun j => .inl (by simpa using basis k j)))
    exact (this.eventually_le_const (lt_add_one _)).mp (((tendsto_natCast_atTop_atTop.comp t).eventually_ge_atTop _).mono fun _ => ge_trans)
  obtain ⟨B, b₁, b₂, b₃⟩ := ((eventually_ge_atTop (1 : ℝ)).and ((eventually_ge_atTop (H : ℝ)).and (eventually_ge_atTop t))).exists
  refine ⟨12 * B, fun ε e => ?_⟩
  have inv := (tendsto_nhdsWithin_iff.2 ⟨Z.slack_arbitrarily_small, .of_forall fun _ => Outline.slack_pos _⟩ : Tendsto _ _ (𝓝[>] (0 : ℝ))).inv_tendsto_nhdsGT_zero
  filter_upwards [works, bd, inv.eventually_ge_atTop B, (tendsto_nat_ceil_atTop.comp inv).eventually_ge_atTop n,
    ((Z.slack_arbitrarily_small.const_mul (4 * (m + 1) : ℝ)).const_mul (6 * B)).eventually_le_const (u := ε) (by simpa)] with i w bd big size err
  exact ⟨size, fun V c aff sub U l τ p b g => (w.psh.mono le V c aff B ⟨b₁, big⟩ (fun z m => ⟨zone_le size (sub z m).1, (sub z m).2, (bd z (sub z m).1).trans b₂⟩)
    U l τ p (b · |>.trans b₃) g).imp fun _ => .imp_right fun h z => (h z).imp_right fun h d => (h d).trans err⟩

theorem Orders.Frac.nearPsh (h : R.Frac v W D a) : ∀ᶠ W in atTop, ∀ n t, ∃ (H : _) (𝒱 : O → _), (∀ o, 𝒱 o ∈ Leaf.Potential.fine ((Z.outline o).zone ∅ n)) ∧
    ∀ ε > 0, ∀ᶠ i in 𝒰, NearPsh (Z.plan i) W n (Z.level i).depth (𝒱 (out i)) H ε fun x => (a i x).len t := h.psh.mono fun _ h n t => (h n |t|).imp fun _ h =>
  ⟨fun o => {V | n ≤ ⌈(Z.outline o).slack⁻¹⌉₊ → V ∈ (Z.outline o).charts R.back ⌈(Z.outline o).slack⁻¹⌉₊},
    fun _ => eventually_imp_distrib_left.2 fun l => Leaf.Potential.fine_mono (zone_le l) (Outline.charts_mem ..),
    fun ε e => (h ε e).mono fun _ h V c a s => h.2 V (c h.1) a s V le_rfl _ (.const t) fun _ => le_rfl⟩

variable [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G] [SigmaCompactSpace G]

theorem eventually_near (h : a ∈ Z.stages.regular D) (V : ValuedPow 𝒰 1 K) [IsScaled V] : ∃ r : O → ℝ, (∀ o, 0 < r o) ∧ ∀ᶠ W in atTop, ∀ c, IsCompact c → ∀ n t, ∀ ε > 0,
    ∀ᶠ i in 𝒰, let Y := c ×ˢ {z ∈ (Z.plan i).zone W n | z.base ∈ Z.disc i}
      ∀ γ, ∀ x ∈ Y, ∀ y ∈ Y, L.toG γ * x.1 = y.1 → apart y.2 (L.toSL γ • x.2) ≤ r (out i) → (a i y).len t ≤ (a i x).len t + ε := by
  replace h := Scene.plain h
  obtain ⟨N, ⟨U, r, p, k⟩, near⟩ := h.near
  refine ⟨fun o => min (r o / 2) 2⁻¹, fun o => by simp [p], ?_⟩
  filter_upwards [near, h.limited] with W near lim c cpt n t ε e
  obtain ⟨d, d0, off⟩ := Z.off
  have b : Leaf.Bounded {z : Pt (m + 1) | ‖z.entry‖ ≤ max 2⁻¹ (1 - 1 / (n + 1) : ℝ) ∧ d ≤ ‖Leaf.Roots.log z.base‖} :=
    ⟨_, max_lt two_inv_lt_one (sub_lt_self _ Nat.one_div_pos_of_nat), d, d0, fun _ => id⟩
  obtain ⟨F, cF, hF⟩ := b.exists_isCompact b
  have H (γ) : ∀ᶠ i in 𝒰, ∀ x : (G × Pt (m + 1)) × G × Pt (m + 1), let Y := c ×ˢ {z ∈ (Z.plan i).zone W n | z.base ∈ Z.disc i}
      x.1 ∈ Y ∧ x.2 ∈ Y ∧ L.toG γ * x.1.1 = x.2.1 ∧ apart x.2.2 (L.toSL γ • x.1.2) < r (out i) → (a i x.2).len t - (a i x.1).len t ≤ ε := by
    refine Weight.eventually_forall fun x => Ultrafilter.eventually_imp.2 fun h => ?_
    have u := Z.zone_points cpt (h.mono fun _ h => h.1); have v := Z.zone_points cpt (h.mono fun _ h => h.2.1)
    have := sub_eq_zero.1 <| (limitBoundedOperator_sub V (lim _ v) (lim _ u)).symm.trans <| limitBoundedOperator_of_null V <| near _ u _ v _ ⟨γ, rfl⟩ <| by
      filter_upwards [k, h] with i k ⟨_, _, e, l⟩ using k _ _ ⟨by simpa [e] using mem_of_mem_nhds (p _).1, (dist_eq_norm ..).trans_lt l⟩
    exact ((tendsto_len_limitBoundedOperator V t (lim _ v)).sub (tendsto_len_limitBoundedOperator V t (lim _ u))).eventually_le_const (by rwa [this, sub_self])
  filter_upwards [off, (L.proper (cpt.mul cpt.inv) cF).eventually_all.2 fun γ _ => H γ] with i off H _ γ x u y v e l
  have o := off _ (Outline.base_mem u.2.1)
  exact sub_le_iff_le_add'.1 <| H γ ⟨⟨_, v.1, _, inv_mem_inv.2 u.1, by simp [← e]⟩, hF _ x.2 ⟨le_sup_of_le_right u.2.1.2, o⟩
    ⟨by simpa only [sub_add_cancel] using (IsUltrametricDist.norm_add_le_max ..).trans (max_le_max (l.trans inf_le_right) v.2.1.2), by simpa using o⟩⟩ (x, y)
      ⟨u, v, e, (l.trans inf_le_left).trans_lt (half_lt_self (p _).2)⟩

section
variable (Z v) (w : Walk O (L.toG.prod L.toSL).range) (g h : I → G) (j : ∀ i, ((Z.level i).list v).J)

theorem step_mem (W) : (fun i => w.step (h i) (g i, (Z.point v j i).2)) ∈ points 𝒰 Z.disc W := by
  obtain ⟨⟨c, k, b⟩, n, l⟩ := And.intro w.compact (Z.exists_size v W)
  obtain ⟨_, e⟩ := (exists_zone (k.image continuous_snd) n).exists
  refine Z.zone_points (k.image continuous_fst) ((l.and (Z.point_pieces v j)).mono fun i h =>
    ⟨⟨_, b _, rfl⟩, e _ _ _ ⟨_, b _, mul_one _⟩ _ (h.1 _ h.2).1, by simpa [Walk.step] using (h.1 _ h.2).2⟩)

theorem weight_step (D) : Z.stages.weight v (fun i => w.step (h i) (g i, (Z.point v j i).2)) D = Z.stages.height v D := by
  have : limOrd 𝒰 (fun i => w.step (h i) (g i, (Z.point v j i).2)) = limOrd 𝒰 (Z.point v j) := funext fun l =>
    let ⟨a, b⟩ := Z.step_mem v w g h j {l}; let ⟨c, d⟩ := Z.point_mem v j {l}
    tendsto_nhds_unique_of_eventuallyEq (Z.based.tendsto_ord a b (by simp)) (Z.based.tendsto_ord c d (by simp)) <|
      (Z.based.off c).mono fun _ o => by simp only [Wall.ord, Walk.step, Wall.abs_sl_smul o]
  simpa only [RegularFormGerms.weight, limMetric, this] using Z.stages.height_eq v j D
end

omit [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G] [SigmaCompactSpace G] in
theorem exists_elem (dense : DenseRange L.toSL) (u : SL(m + 1, ℚ_[ℓ])) (x : Pt (m + 1)) {δ} (p : 0 < δ) : ∃ γ, apart (u • x) (L.toSL γ • x) ≤ δ := by
  obtain ⟨γ, o⟩ := dense.mem_nhds (((by fun_prop : Continuous fun g => u * g⁻¹).tendsto' u 1 (mul_inv_cancel u)).eventually
    (Filling.Ergodic.eventually_dist (isCompact_singleton (x := 1)) (show ‖(u • x).entry‖ < 1 from
      (pi_norm_lt_iff one_pos).2 fun _ => (pi_norm_lt_iff one_pos).2 fun _ => Leaf.Roots.norm_lt_one _) p))
  have := o 1 rfl (u • x) le_rfl
  rw [one_mul, mul_inv_rev, inv_inv, smul_smul, inv_mul_cancel_right, one_smul, dist_eq_norm] at this
  exact ⟨γ, this.le⟩

open Classical in
theorem Orders.Frac.irreducible (V : ValuedPow 𝒰 1 K) [IsScaled V] (dense : DenseRange L.toSL) (frac : R.Frac v W D a) (w : Walk O (L.toG.prod L.toSL).range)
    {t b b' ρ : ℝ} (lt : b < b') (ρ0 : 0 < ρ) :
    let F (i j g) := ∑ h ∈ w.steps (out i), w.prob (out i) h * (a i (w.step h (g, (((Z.level i).list v).point j).2))).len t
    ∀ᶠ i in 𝒰, ρ ≤ ∑ j with ∀ g, F i j g ≤ b, (Z.level i).share v j → ∀ j g, F i j g ≤ b' := by
  intro F
  obtain ⟨r, r0, near⟩ := eventually_near frac.mem V
  obtain ⟨W, near, psh⟩ := (near.and frac.nearPsh).exists
  obtain ⟨⟨c, cpt, back⟩, n, size⟩ := And.intro w.compact (Z.exists_size v W)
  have c₂ := cpt.image continuous_snd
  have mem (g) : (w.back g).2 ∈ Prod.snd '' c := ⟨_, back g, mul_one _⟩
  obtain ⟨k, zone⟩ := (exists_zone c₂ (n + 1)).exists
  obtain ⟨H, 𝒱, charts, psh⟩ := psh k t
  obtain ⟨ε, e, small⟩ := (((by fun_prop : Continuous fun ε : ℝ => b + ε + ε * (2 + |H - (b + ε)|)).tendsto 0).eventually_le_const (u := b') (by simpa)).exists_gt
  choose δ move δ0 using fun o => ((Stage.Making.moves_near c₂ (r0 o)).and self_mem_nhdsWithin).exists
  filter_upwards [Z.fine fun o => eventually_irreducible (C := C) v c₂ (zone (Z.outline o) W) (charts o) ρ0 e (δ0 o), size, psh ε e,
    near _ (cpt.image continuous_fst) k t ε e] with i irr size psh near share j g
  replace size (j z) (m : z ∈ ((Z.level i).list v).piece j) := size z (mem_iUnion.2 ⟨j, m⟩)
  have := irr size H _ psh _ _ (fun g h => (w.back (g * h)).1 * (g * h)) (fun g h => (w.back (g * h)).2) (w.nonneg (out i)) (w.sum _) (fun _ _ => mem _) _ (b + ε) share
  refine le_trans (this (fun j low z zz d u l g => ?_) j g) small
  clear this irr share psh
  replace low := (Finset.mem_filter.1 low).2; dsimp only [F] at low; replace size := size j _ (Setting.Listing.point_mem _ j).2
  generalize (((Z.level i).list v).point j).2 = x at low l size
  obtain ⟨γ, o⟩ := exists_elem dense u x (δ0 (out i))
  replace l := Cells.apart_trans l o
  grw [← low ((L.toG γ)⁻¹ * g), ← one_mul ε, ← w.sum (out i), Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun h m' => le_of_le_of_eq (mul_le_mul_of_nonneg_left ?_ (w.nonneg _ h m')) (mul_add ..)
  obtain ⟨⟨α, p⟩, β, q⟩ := And.intro (w.back_mem (g * h)) (w.back_mem ((L.toG γ)⁻¹ * g * h))
  have inside (g) {z : Pt (m + 1)} (a : z ∈ (Z.plan i).zone W (n + 1)) (b : z.base ∈ Z.disc i) :
      w.step h (g, z) ∈ (Prod.fst '' c) ×ˢ {z ∈ (Z.plan i).zone W k | z.base ∈ Z.disc i} :=
    ⟨⟨_, back (g * h), rfl⟩, zone _ _ _ (mem (g * h)) z a, by simpa [Walk.step] using b⟩
  refine near (α * γ * β⁻¹) _ (inside _ (zone_le n.le_succ size.1) size.2) (w.step h (g, z)) (inside g zz d) ?_ ?_ <;> simp only [Walk.step, ← p, ← q]
  · simp [mul_assoc]
  · have := move _ _ (mem (g * h)) _ _ l
    simpa only [← p, map_mul, map_inv, MonoidHom.prod_apply, mul_smul, inv_smul_smul] using this

theorem Orders.irreducible (R : Z.Orders) {y : O → Leaf.Roots SteinbergRankThree.Half.Cl} (centre : ∀ o, (Z.outline o).area.centre = Leaf.Roots.up (y o)) (V : ValuedPow 𝒰 1 K) [IsScaled V] [(m + 1).AtLeastTwo]
    (dense : DenseRange L.toSL) : ((R.twigs centre).filled V).Irreducible := by
  classical
  rintro w b r D _ ⟨τ, a, reg, rfl⟩ t l _ int pos
  let T : Z.stages.Twigs := (R.twigs centre).toTwigs
  obtain ⟨_, sub, -, on⟩ := Z.stages.exists_on reg
  have deep : Deep (-Z.stages.height (b, r) D) (Z.stages.value V (b, r) a) := by
    obtain ⟨_, k, -, e, d⟩ := T.exists_rep V (v := (b, r)) ⟨Z.stages.isForm V reg, int.le.mono fun _ h => le_of_eq_of_le (by simp [limFun_perm]; rfl) h⟩
      Z.stages.countable le_rfl (Stages.Twigs.off V fun i x => (on i x).mono sub)
    rwa [← Z.stages.val_eq V k e, Z.stages.val_eq V reg .rfl] at d
  obtain ⟨p, unit, s⟩ := T.exists_unit V (A := Unit) (fun _ => reg) fun _ => deep
  obtain ⟨s, frac, eq⟩ := s ()
  let c := -Z.stages.height (b, r) D
  have key (g h j) {ε : ℝ} (e : 0 < ε) : ∀ᶠ i in 𝒰, let x := w.step ((h : I → G) i) ((g : I → G) i, (Z.point (b, r) j i).2); (s i x).len t - lenIn c t (a i x) ≤ ε := by
    have P := Z.step_mem (b, r) w g h j
    obtain ⟨_, -, Q⟩ := (Z.tower centre).mem_proper.1 (eq.and (unit.2.1.and (T.deep_limFun V frac)))
    obtain ⟨x, y, z⟩ := Q _ (P ∅).1 fun l _ => (P {l}).2 l (by simp)
    obtain ⟨⟨_, u⟩, _, v⟩ := And.intro (Z.stages.fine (T.mem frac)).limited (Z.stages.fine reg).limited
    rw [Z.weight_step] at z
    refine ((tendsto_len_limitBoundedOperator V t (u _ (P _))).sub (Limit.tendsto_lenIn V (v _ (P _)) c t)).eventually_le_const ((sub_nonpos.2 ?_).trans_lt e)
    exact len_mono_left (le_inf (le_of_eq_of_le (congrArg _ x.symm) (Bop.lattice_mul_le _ (Bop.deep_zero_iff.1 y))) (Bop.deep_iff.1 z)) _
  have lim (a : I → _ → Bop K) (x) : Tendsto (fun i => ∑ g ∈ w.steps (out i), w.prob (out i) g * lenIn c t (a i (w.step g (x i)))) 𝒰 (𝓝 (w.length 𝒰 out c t a x)) ∧
      |w.length 𝒰 out c t a x| ≤ (FilledFibreForms.bdd_lenIn (K := K) id c t).choose := by
    have B (i) := (w.law (out i)).abs_le_const fun g => (FilledFibreForms.bdd_lenIn (K := K) id c t).choose_spec (a i (w.step g (x i)))
    simp only [Walk.law, Weight.ofFinset_apply] at B
    have := tendsto_nhds_limUnder ⟨_, tendsto_ultrafilterLimitMean_of_le (𝒰 := 𝒰) (.of_forall B)⟩
    exact ⟨this, le_of_tendsto' this.abs B⟩
  refine le_of_eq_of_le (b := Z.stages.mean (b, r) (w.length 𝒰 out c t s)) (.trans ?_
    (((R.twigs centre).stationary V).length w b r c t ⟨1, s, T.mem frac, one_smul ..⟩).symm) (le_of_forall_pos_le_add fun ε e => ?_)
  · refine ((T.all V).list (b, r)).length_eq_of_lattice (a := limFun V (τ • a)) (b := τ • limFun V s) ?_ _ _ |>.trans (Frames.List.length_perm ..)
    exact ((T.unital V unit).lattice_eq (eq.filter_mono inf_le_left)).mono fun _ e => by simp [limFun_perm, e]
  let Λ (i j) := ∀ g, ∑ h ∈ w.steps (out i), w.prob (out i) h * (s i (w.step h (g, (((Z.level i).list (b, r)).point j).2))).len t ≤ l + ε / 2
  have bd : Bdd fun j : ∀ i, _ => if ∀ᶠ i in 𝒰, Λ i (j i) then (1 : ℝ) else 0 := ⟨1, fun _ => by dsimp only; split <;> simp⟩
  have share := Weight.tendsto_ultralimit₃ (𝒰 := 𝒰) (Z.stages.mass (b, r)) (f := fun i j => if Λ i j then 1 else 0) (fun j => tendsto_nhds_of_eventually_eq <| by
    split_ifs with h; exacts [h.mono (by simp), (Ultrafilter.eventually_not.2 h).mono (by simp)]) bd
  obtain ⟨ρ, ρ0, lt⟩ := exists_between <| pos.trans_le <| show Weight.ulim 𝒰 (Z.stages.mass (b, r)) _ ≤ _ from Weight.mono _ (fun j => by
    change indicator _ (fun _ => (1 : ℝ)) (Z.point (b, r) j) ≤ _
    refine indicator_apply_le' (fun low => ?_) fun _ => by positivity
    refine (ite_eq_left ?_).ge
    refine Weight.eventually_forall (P := fun _ => G) fun g => ?_
    filter_upwards [(lim a fun i => (g i, (Z.point (b, r) j i).2)).1.eventually_le_const (u := l + ε / 4)
      (lt_of_le_of_lt (by simpa [Walk.length] using! low g) (show l < _ by linarith)),
      Weight.eventually_forall (P := fun _ => G) (p := fun i h => let x := w.step h (g i, (Z.point (b, r) j i).2); (s i x).len t - lenIn c t (a i x) ≤ ε / 4)
        fun h => key g h j (by positivity)] with i x y
    have := Finset.sum_le_sum fun h m => mul_le_mul_of_nonneg_left (y h) (w.nonneg (out i) h m)
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, w.sum] at this; linarith) ⟨1, fun j => (norm_indicator_le_norm_self (fun _ => (1 : ℝ)) (Z.point (b, r) j)).trans norm_one.le⟩ bd
  refine ((Z.stages.mean _).mono_ae (g := fun _ => l + ε) (Z.stages.ae_mean _ fun j => le_of_tendsto (lim s _).1 ?_) ⟨_, (lim s · |>.2)⟩).trans (by simp)
  filter_upwards [Frac.irreducible V dense frac w (t := t) (show l + ε / 2 < l + ε by linarith) ρ0, share.eventually_const_le lt] with i h k
  exact (Finset.sum_le_sum fun g m => mul_le_mul_of_nonneg_left (len_mono_left inf_le_left _ (Bop.lattice_within_ball ..)) (w.nonneg _ g m)).trans
    (h (by simpa [Level.mass, Finset.sum_filter] using k) (j i) _)

end Levels
end SteinbergForms.Filling.Limit
