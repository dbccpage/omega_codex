import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.LowerBound.MainTerms
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.Theta.Main
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.ThinJets.Main

namespace SteinbergRankThree.Coordinates.Theta
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half Lam MeasureTheory
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} (K : Lin) [Tensor K] [ValuedField K] [AdicField σ K] {J : Type} [Finite J] {A : J → Addr → ℝ} {w ε : ℝ}

theorem length_le_conditions (J : Type) [Finite J] (ρ : ℕ) : ∃ V ∈ 𝓝 (1 : G), ∃ η₀ > 0, ∀ s > 0, ∀ (g : G), ∀ z ∈ region Hs ρ,
    ∀ η ∈ Set.Ioc 0 (s * η₀), ∀ {v w δ : ℝ}, 0 < v → v < w → 0 < δ → ∀ Z ⊆ g • V, MeasurableSet Z → ∀ W ∈ 𝓝 (0 : Addr),
    ∀ {A A' : J → Addr → ℝ}, (∀ a, IsThickness (A a)) → (∀ a, IsThickness (A' a)) → ∀ L : Lam.Label K AffineLeaf Aff AffineTransversal, ∀ Y : J → K.Sub Unit,
    (∀ a, On (L.sites ∪ L.chart.sites)ᶜ (Y a)) → tileOver Z W ⊆ L.window → (∀ a, Z ×ˢ {u | 0 < A a (-u)} ⊆ L.window) →
    (∀ a u, 0 < A' a u → ∀ h ∈ Z, ∀ x ∈ W, A' a u + δ ≤ A a ((u - x) * h.1.1)) → ∃ C, ∀ M ≥ 0, ∀ᶠ m in atTop,
      cellUnit L.toCuts Z η * (v ^ 3 * Many.length Y M (thinJetTests σ z η m v A')) ≤ (M + C) * conditions L.toCuts Z z η (thetas L s w) A Y := by
  classical
  obtain ⟨V₀, nV₀, η₀, pη₀, ex⟩ := Lower.exists_functions σ J ρ
  obtain ⟨V, nV, div⟩ := exists_nhds_split_inv nV₀
  refine ⟨V, nV, η₀, pη₀, fun s ps g z reg η thin v w δ pv lt pδ Z sub mZ W nW A A' t t' L Y off win win' gap => ?_⟩
  obtain ⟨C, pC, most⟩ := exists_atMost_thinJetTests σ ρ
  obtain ⟨H, high⟩ := (eventually_all.2 fun a => let ⟨c, _, h⟩ := (t' a).exists_le; (eventually_ge_atTop c).mono fun _ l u => (h u).trans l).exists
  have pη := thin.1
  refine ⟨C * (v + η), fun M pM => ?_⟩
  filter_upwards [ex s ps g z reg η thin pv lt H (M + 1), eventually_exists_tile nW]
    with m ⟨𝕜, F, Θ, Θ', has, ⟨_, low⟩, ⟨_, low'⟩, proper, control, bound, far⟩ ⟨T, small, tile⟩
  choose p av idem np ker using fun a => exists_avoids (off a)
  choose S cS out using fun a => (t' a).compact
  have mT := measurableSet_tileOver mZ tile.measurable
  replace win := (tileOver_mono subset_rfl small).trans win
  have : Nonempty AffineLeaf := ⟨z, 0⟩
  replace control := control (A := A') (S := (finite_sites (isCompact_iUnion cS) m).toFinset) (fun a j => if 0 < A' a (addr j) then A' a (addr j) + δ else 0)
    fun a j c k => ⟨by simpa [c] using ⟨a, by_contra fun n => (out a _ n).not_gt k⟩, high .., by simpa [k]⟩
  refine le_of_eq_of_le ?_ <| Lower.length_le_mul_realDim mT (Lower.isWeight_reducedWeight low) (Lower.isWeight_reducedWeight low') bound (Lower.tendsto_card pη pv m)
    (over_thinJetTests has pη pv m A') (most z reg η pη v pv m A') (by positivity) av np (fun a => ⟨idem a, ker a⟩)
    (fun _ _ => (isOper_boxPoly ..).comp (isOper_slide _)) control (dim_conditions_ne_top mZ (fun a => (t a).isRough) _ Y)
    (Lower.exists_theta mT low proper fun a n x b c => far a (fun e k => n (Aff.ext e ?_)) ?_) fun f theta sol a ⟨j, _⟩ => ?_
  · have : (0 : ℝ) < ℓ := RowVol.pos
    rw [Set.inter_eq_left.2 win, tile.real_tileOver mZ, cellUnit]; field_simp; ring
  · exact (tile.cover ((a • x).2 * (x.1.1⁻¹ : Addrˣ))).unique ⟨k, by simpa [Aff.smul_affineTransversal, add_mul] using b.2⟩
      ⟨by simp, by simpa [Aff.smul_affineTransversal, e] using c.2⟩
  · convert div _ (Set.mem_smul_set_iff_inv_smul_mem.1 (sub c.1)) _ (Set.mem_smul_set_iff_inv_smul_mem.1 (sub b.1)) using 1
    simp [Aff.smul_affineTransversal, Γ.smul_G, div_eq_mul_inv, mul_assoc]
  rw [← Cuts.only_app _ ((isOper_boxPoly ..).comp (isOper_slide _)), ← box_substitutionOp]
  split; swap; rw [box_of_nonpos (.inr le_rfl)]; rfl
  have k (x) (h : x ∈ Aff.ofShift (-j) • tileOver Z T) : x.1 ∈ Z ∧ A' a (addr j) + δ ≤ A a (-x.2) := by
    obtain ⟨h, u, i, e⟩ := mem_smul_tileOver.1 h
    refine ⟨h, (gap a _ ‹_› _ h u (small i)).trans_eq ?_⟩
    rw [e, map_neg]; congr 1; noncomm_ring
  have l : Aff.ofShift (-j) • tileOver Z T ⊆ L.window := fun x h => win' a ⟨(k x h).1, (add_pos ‹_› pδ).trans_le (k x h).2⟩
  replace sol := (Submodule.mem_iInf _).1 sol a
  rw [← ker, (av a).cell_sup_valued (idem a)] at sol
  exact (box_substitutionOp_eq_zero_iff ((av a).left_mem_sections (thetas_le theta)) mT win l).2
    ((mem_cell_iff mZ (t a).continuous.measurable).1 sol _ (add_pos ‹_› pδ) _ (L.measurable_smul mT _) l k)

theorem steep_lower {A₁ : J → Addr → ℝ} (t₁ : ∀ a, IsThickness (A₁ a)) (p : 0 < w) {C} (cC : IsCompact C) (ρ) : ∀ᶠ r in steep,
    ∀ A : J → Addr → ℝ, (∀ a, IsThickness (A a)) → A ≤ A₁ → OnCells (K := K) C ρ r.1 fun s g z Z η L => ∀ Y : J → K.Sub Unit,
      (∀ a, On (L.sites ∪ L.chart.sites)ᶜ (Y a)) →
        cellUnit L.toCuts Z η * (conditionsAt g z (s * w) (s • A) Y - r.2 * s ^ 3) ≤ conditions L.toCuts Z z η (thetas L s (s * w)) (s • A) Y := by
  have := Fintype.ofFinite J
  obtain ⟨V₀, nV₀, η₂, p₂, main⟩ := length_le_conditions K J ρ
  filter_upwards [steep_pos, steep_small p₂, (steep_div two_pos).eventually (steep_abs_length_le K t₁ (half_pos p) w)] with ⟨η₁, ε⟩ e ⟨_, l₂⟩ thin A t top
  dsimp only at e l₂ thin ⊢
  obtain ⟨B, rfl, fam, gap⟩ : ∃ B : ℝ → J → Addr → ℝ, B 0 = A ∧ (∀ a, IsFamily (B · a)) ∧ ∀ δ > 0, ∀ a u, B δ a u + δ = A a u :=
    ⟨fun δ a u => A a u - |δ|, by simp, fun a => (t a).family.sub continuous_abs abs_nonneg, fun δ p a u => by simp [abs_of_pos p]⟩
  have small : ∀ᶠ δ in 𝓝 0, w ^ 3 - (w - δ) ^ 3 + |(w - δ) ^ 3 - w ^ 3| + ∑ a, massDist (B δ a) (B 0 a) < ε / 2 :=
    (Continuous.add (by fun_prop) (continuous_finsetSum _ fun a _ => (fam a).continuous_massDist (t a).family)).continuousAt.eventually_lt
      continuousAt_const (by simpa)
  obtain ⟨δ, pδ, half, small⟩ := ((eventually_lt_nhds (half_pos p)).and small).exists_gt
  have lt : δ < w := by linarith
  have t' (a) := (fam a).isThickness δ
  replace thin := thin _ t' (fun a u => by linarith [gap δ pδ a u, top a u]) (w - δ) ⟨by linarith, by linarith⟩
  obtain ⟨⟨V, W⟩, ⟨⟨nV, cV⟩, nW, cW⟩, near⟩ := ((compact_basis_nhds (1 : G)).prod_nhds (compact_basis_nhds (0 : Addr))).eventually_iff.1 <|
    eventually_all.2 fun a => ((t a).family.pull (g := fun x : G × Addr => x.1.1) (v := fun x => -(x.2 * x.1.1.1)) (by fun_prop) (by fun_prop)).eventually_le
      (1, 0) (half_pos pδ)
  choose S cS out using fun a => (t a).compact
  refine ⟨V₀ ∩ V, inter_mem nV₀ nV, _,
    (cC.mul cV).prod (((cV.prod cW).image (f := fun x => x.2 * x.1.1.1) (by fun_prop)).union (isCompact_iUnion cS).neg),
    fun s ps g mg z reg Z sub mZ η ⟨pη, le⟩ L win Y off => ?_⟩
  have mem (h) (k : h ∈ Z) : h ∈ C * V := let ⟨v, k, e⟩ := sub k; ⟨g, mg, v, k.2, e⟩
  obtain ⟨c, main⟩ := main s ps g z reg η ⟨pη, by grw [le, l₂]⟩ (mul_pos ps (sub_pos.2 lt)) (mul_lt_mul_of_pos_left (sub_lt_self w pδ) ps) (mul_pos ps (half_pos pδ)) Z
    (sub.trans (Set.smul_set_mono Set.inter_subset_left)) mZ _ ((continuous_mul_const g.1.1).tendsto' 0 0 (zero_mul _) nW) (A := s • B 0)
    (fun a => (t a).const_mul ps.le) (Thin.isThickness_seen t' ps g) L Y off
    (fun x k => by
      obtain ⟨k, u, i, e⟩ := mem_tileOver.1 k
      obtain ⟨v, l, f⟩ := sub k
      exact win ⟨mem _ k, .inl ⟨(v, _), ⟨l.2, i⟩, by simp [e, ← f, mul_assoc]⟩⟩)
    (fun a x k => win ⟨mem _ k.1, .inr (Set.mem_iUnion.2 ⟨a, by_contra fun n => (out a _ n).not_gt (pos_of_mul_pos_right k.2 ps.le)⟩)⟩)
    fun a u pos h k x i => by
      obtain ⟨v, l, rfl⟩ := sub k
      replace pos := pos_of_mul_pos_right pos ps.le
      have gap := gap δ pδ a (u * g.1.1)
      have := (near (x := (v, x * g.1.1)) ⟨l.2, i⟩ a (u * g.1.1)).1
      simp only [OneMemClass.coe_one, Units.val_one, mul_one, neg_zero, add_zero, ← sub_eq_add_neg, sub_zero, mul_assoc, ← sub_mul, le_max_iff] at this
      exact (mul_add ..).ge.trans (mul_le_mul_of_nonneg_left (le_trans (by linarith) (this.resolve_right (by linarith))) ps.le)
  have close := (abs_le.1 (Thin.abs_solutions_sub_le Y z t' t (sub_pos.2 lt) p ps g)).2
  have eq (w A) : conditionsAt g z w A Y = w ^ 3 - Thin.solutions Y z w (Many.seen g A) := rfl
  refine le_of_le_of_eq (ge_of_tendsto (((tendsto_id.const_div_atTop c).const_add 1).mul_const _) ?_) (by rw [add_zero, one_mul])
  filter_upwards [eventually_gt_atTop 0, thin s ps g z η ⟨pη, le⟩ Y] with M pM thin
  obtain ⟨m, thin, main⟩ := (thin.and (main M pM.le)).exists
  grw [id, one_add_div pM.ne', div_mul_eq_mul_div, ← main, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ cellUnit_nonneg
  rw [eq] at thin ⊢
  linear_combination (abs_le.1 thin).1 + close + s ^ 3 * small.le

theorem lower (t : ∀ a, IsThickness (A a)) (p : 0 < w) (e : 0 < ε) : OnThinCells (K := K) fun s g z Z η L => ∀ Y : J → K.Sub Unit,
    (∀ a, On (L.sites ∪ L.chart.sites)ᶜ (Y a)) →
      cellUnit L.toCuts Z η * (conditionsAt g z (s * w) (s • A) Y - ε * s ^ 3) ≤ conditions L.toCuts Z z η (thetas L s (s * w)) (s • A) Y :=
  onThinCells_of_eventually fun _ c ρ => ((steep_const e).eventually (steep_lower K t p c ρ)).mono fun _ h => h A t le_rfl

end SteinbergRankThree.Coordinates.Theta
