import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.Graph.DeepForms
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Points.LabelHaarMeasure
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Points.DeepListPositions

noncomputable section
namespace SteinbergForms.Canonical.Graph
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology MeasureTheory
open Filling hiding pw
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Leaf (Roots Shtuka pw pw_add ell_gt ell_gt_zero)
open Leaf.Roots (log up unity height_le_iff height_smul)
open Cover.Points (Tubular OfLabels label step Core At)
open scoped NNReal MatrixGroups
variable [SteinbergRankThree.Datum] {n q r s j : ℕ} [n.AtLeastTwo] {I : Type} {𝒰 : Ultrafilter I} {M : ℝ}

instance instLocallyCompactSpaceSpecialLinearGroupFinPadicℓ : LocallyCompactSpace SL(n, ℚ_[ℓ]) :=
  IsClosed.locallyCompactSpace (X := Fin n → Fin n → ℚ_[ℓ]) (isClosed_eq (Continuous.matrix_det continuous_id) continuous_const)

variable (𝒰) in
structure Circle (y : I → Roots Cl) (M : ℝ) : Prop where
  near : ∀ᶠ i in 𝒰, ‖y i - unity‖ ≤ Sheets.radius M
  spread (x) : ∀ᶠ i in 𝒰, Sheets.radius M ≤ ‖y i - x‖

theorem _root_.SteinbergForms.Sheets.Fibre.OnCircle.circle {K : Lin} [Tensor K] [ValuedField K] {𝒦} {P : Sheets.Power K 𝒦} {F : Sheets.Fibre P} (h : F.OnCircle M) {J : Type}
    {inner : ℕ → Ultrafilter J} {out} (t : ∀ k, Tendsto out (inner k) (P.inner k)) : Circle (uiter 𝒦 inner) (fun i => F.pt (i.1, out i.2)) M :=
  ⟨.of_forall fun _ => h.near _, fun x => eventually_uiter.2 (.of_forall fun k => (t k).eventually (h.spread k x))⟩

theorem Circle.bounds {y : I → Roots Cl} (h : Circle 𝒰 y M) {m : ℕ} (l : M ∈ Set.Icc (m + 1 : ℝ) (m + 2)) :
    ∀ᶠ i in 𝒰, (y i - unity).height ≤ pw m ∧ pw (m + 4) ≤ ‖log (y i)‖₊ := by
  have two : (2 : ℝ) ≤ ℓ := mod_cast Leaf.ell_prime.two_le
  have H (m : ℕ) : ∃ x : Roots Cl, x.height = pw m * base ∧ ‖x‖ ∈ Set.Icc (Sheets.radius (m + 1)) (Sheets.radius m) := by
    refine ⟨(ℓ : ℚ_[ℓ]) ^ m • unity, by rw [height_smul, height_unity, nnnorm_pow, nnnorm_ell, power_natCast₂], ?_⟩
    rw [← coe_nnnorm, Roots.nnnorm_eq (by simp), Roots.size_smul, pw, NNReal.coe_rpow, NNReal.coe_inv, ← Real.rpow_neg_eq_inv_rpow]
    constructor <;> refine Real.rpow_le_rpow_of_exponent_le ell_gt.le (neg_le_neg ?_)
    · simpa [Real.rpow_add_one] using div_le_self (by positivity) (by linarith)
    · simpa [mul_div_assoc] using le_mul_of_one_le_right (a := (ℓ : ℝ) ^ m) (by positivity) ((one_le_div (a := (ℓ : ℝ)) (b := ℓ - 1) (by linarith)).2 (by linarith))
  have anti : Antitone Sheets.radius := fun _ _ l => Real.rpow_le_rpow_of_exponent_le ell_gt.le (neg_le_neg (Real.rpow_le_rpow_of_exponent_le ell_gt.le l))
  obtain ⟨⟨u, eu, lo, -⟩, v, ev, -, hi⟩ := And.intro (H m) (H (m + 2))
  have one := base_mem.2.trans (Leaf.negPower_le_one.2 zero_le_one)
  have near := h.near.mono fun i k => (height_le_iff.2 (k.trans ((anti l.1).trans lo))).trans eu.le
  choose c dist bound using fun i => exists_dist Roots.size_unity (up (y i))
  obtain ⟨z, -, t⟩ := (isCompact_closedBall (0 : ℚ_[ℓ]) 1).ultrafilter_le_nhds' (𝒰.map c) (near.mono fun i l => mem_closedBall_zero_iff.2 <|
    (mul_le_iff_le_one_left base_pos).1 ((bound i).trans (by simpa using Roots.height_add_le (l.trans (mul_le_of_le_one_left' (by simp))) height_unity.le)))
  filter_upwards [near, h.spread (z • unity), (Tendsto.sub_const (f := c) t z).nnnorm.eventually_lt_const (u := pw (m + 2 : ℕ)) (by simp)] with i a b d
  have tri := Roots.height_add_le (x := y i - c i • unity) (y := (c i - z) • unity) le_sup_left le_sup_right
  nth_rw 1 [sub_smul, sub_add_sub_cancel] at tri
  have := (le_max_iff.1 ((height_le_iff.2 (hi.trans ((anti (mod_cast l.2)).trans b))).trans tri)).resolve_right (by
    rw [ev, height_smul, height_unity]; exact (mul_lt_mul_of_pos_right d base_pos).not_ge)
  rw [ev, ← Roots.height_up, map_sub, map_smul, Roots.up_unity, dist, Roots.fn_up, Roots.leg_unity] at this
  exact ⟨a.trans (mul_le_of_le_one_right' one), by grw [← this, ← base_mem.1, ← pw_add, Leaf.negPower_le_negPower]; push_cast; linarith⟩

def rung (M : ℝ) : ℕ := ⌊M⌋₊ - ⌊M⌋₊ / 4 - 3

theorem exists_isNearGraph [NeZero q] (big : (10 * n) ^ 6 ≤ ℓ) {a : Matrix (Fin n) (Fin n) ℚ_[ℓ]} (det : ‖a.det‖ = q) {N : Set SL(n, ℚ_[ℓ])} (nhd : N ∈ 𝓝 1) :
    ∃ t, ∀ r s : ℕ, t < s → 2 * s + 8 < r → ∃ U : OpenSubgroup SL(n, ℚ_[ℓ]), ↑U ⊆ N ∧ IsCompact (U : Set SL(n, ℚ_[ℓ])) ∧ ∀ M ∈ Set.Icc ((r + s + 2 : ℕ) + 1 : ℝ) ((r + s + 2 : ℕ) + 2),
      ∀ {G I O : Type} [Group G] [TopologicalSpace G] {𝒰 : Ultrafilter I} {K : Lin} [Tensor K] [ValuedField K] {Γ : Subgroup (G × _)} {V : ValuedPow 𝒰 1 K} {out : I → O} {y}
        {Y : Filled Γ V out y}, Y.Bumps → Circle 𝒰 (fun i => a.det • y (out i)) M → IsNearGraph q r s Y a U := by
  obtain ⟨C, loc⟩ := locate n big
  obtain ⟨D, cD, mD⟩ := exists_compact_mem_nhds (1 : SL(n, ℚ_[ℓ]))
  refine (eventually_atTop.1 ((eventually_level (det_ne det) (inter_mem nhd mD)).and ((eventually_size n).and
    ((tendsto_power_zero.const_mul C).eventually_le_const (u := pw 1) (by simp))))).imp fun t H r s ls lo => ?_
  obtain ⟨⟨U, sub, level⟩, size, -⟩ := H r (by omega)
  refine ⟨U, fun _ m => (sub m).1, cD.of_isClosed_subset U.isClosed fun _ m => (sub m).2, fun M m G I O _ _ 𝒰 K _ _ Γ V out y Y bumps circle => ?_⟩
  have B := circle.bounds m; rify at lo
  refine ⟨bumps, det, pos_of_gt ls, by rify; linarith [s.cast_nonneg (α := ℝ)], level, B.mono fun i h => ⟨?_, ?_, size⟩, B.mono fun i h => ?_⟩
  · have := (Roots.nnnorm_log_le _).trans h.1
    rw [LinearMap.map_sub, Roots.log_unity, sub_zero] at this
    grw [this, ← pw_add, ← pw_add, Leaf.negPower_le_negPower]; push_cast; linarith
  · grw [div_mul_eq_mul_div, div_lt_iff₀ base_pos, ← h.2, ← base_mem.1]; simp only [← pw_add, Leaf.powNeg_lt_powNeg_iff]; push_cast; linarith
  have e : ‖log (a.det • up (y (out i)))‖₊ = ‖log (a.det • y (out i))‖₊ := by rw [← up.map_smul, Roots.log_up]; exact NNReal.eq (Leaf.norm_toC _)
  filter_upwards [eventually_height _ a.det (Leaf.negPower_pos ((r + s + 2 : ℕ) + 4))] with b near
  have same := (log_of_height (near.trans_le (h.2.trans e.ge))).trans e
  refine ⟨same, ?_⟩
  rintro z k rfl c
  have o : log (a • z).base ≠ 0 := nnnorm_pos.1 (by rw [Shtuka.base_smul, same]; exact (Leaf.negPower_pos _).trans_le h.2)
  obtain ⟨γ, l⟩ := loc (ρ := pw (r + 3 : ℕ)) (c.smul det fun e => o (by rw [log_base_smul, e, smul_zero])) o (base_mem.1.trans_lt' (by simp; linarith)) (by
    have := Roots.height_add_le (near.le.trans (Leaf.negPower_anti (by simp))) (Roots.height_up.trans_le h.1)
    rw [map_sub, map_smul, Roots.up_unity, sub_add_sub_cancel] at this
    grw [Shtuka.base_smul, this, show ((r + s + 2 : ℕ) : ℝ) = s + (r + 2) by push_cast; ring, pw_add, ← mul_assoc, (H s ls.le).2.2, ← pw_add, Leaf.negPower_le_negPower]; push_cast; linarith)
  have u := (det_ne det).isUnit
  refine ⟨⟨a⁻¹ * γ.1 * a, by simp [det_ne det]⟩, fun i j => .of_height (le_trans (le_of_eq ?_) (l i j))⟩
  change (gap (a • (a⁻¹ * γ.1 * a) • z) i j).height = (gap (γ.1 • a • z) i j).height
  rw [← mul_smul, ← mul_smul, mul_assoc, a.mul_nonsing_inv_cancel_left _ u]

theorem eventually_isNearGraph [NeZero q] (big : (10 * n) ^ 6 ≤ ℓ) {a : Matrix (Fin n) (Fin n) ℚ_[ℓ]} (det : ‖a.det‖ = q) {N : Set SL(n, ℚ_[ℓ])} (nhd : N ∈ 𝓝 1) :
    ∀ᶠ M : ℝ in atTop, ∃ (s : ℕ) (U : OpenSubgroup SL(n, ℚ_[ℓ])), ↑U ⊆ N ∧ IsCompact (U : Set SL(n, ℚ_[ℓ])) ∧ M / 5 ≤ s ∧
      ∀ {G I O : Type} [Group G] [TopologicalSpace G] {𝒰 : Ultrafilter I} {K : Lin} [Tensor K] [ValuedField K] {Γ : Subgroup (G × _)} {V : ValuedPow 𝒰 1 K} {out : I → O} {y}
        {Y : Filled Γ V out y}, Y.Bumps → Circle 𝒰 (fun i => a.det • y (out i)) M → IsNearGraph q (rung M) s Y a U := by
  obtain ⟨t, H⟩ := exists_isNearGraph big det nhd
  filter_upwards [tendsto_nat_floor_atTop.eventually_ge_atTop (4 * t + 100), eventually_ge_atTop 0] with M large pM
  generalize hr : rung M = r
  obtain ⟨s, e, ls, lo, hi⟩ : ∃ s, ⌊M⌋₊ = r + s + 2 + 1 ∧ t < s ∧ 2 * s + 8 < r ∧ r + 4 ≤ 4 * s := ⟨⌊M⌋₊ / 4, by unfold rung at hr; omega⟩
  obtain ⟨U, sub, c, H⟩ := H r s ls lo
  rw [Nat.floor_eq_iff pM] at e; rify at hi; push_cast at e
  exact ⟨s, U, sub, c, by linarith, H M (by constructor <;> push_cast <;> linarith)⟩

theorem det_step : ‖(Matrix.diagonal (step (n := n) j)).det‖ = (ℓ ^ j : ℕ) := by simp [Cover.Points.step]

variable {G O : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] {K : Lin} [Tensor K] [ValuedField K]
  {Γ : Subgroup (G × SL(n, ℚ_[ℓ]))} {V : ValuedPow 𝒰 1 K} {out : I → O} {y : O → Roots Cl} {Y : Filled Γ V out y} {U : OpenSubgroup SL(n, ℚ_[ℓ])}

theorem Spot.toAt {x w} (h : Spot r Y (.diagonal (step j)) x w) (t : Tubular Y {j}) (c : Core Y {j} x) (big : 2 ≤ r) : At Y {j} x w := ⟨h.leaf, by
  filter_upwards [h.close, t.mem_tube c] with i h t k m
  obtain rfl := Finset.mem_singleton.1 m
  refine ⟨t _ _ m, fun a b => le_sup_of_le_left ((pow_le_of_le_one (a := ‖_‖₊) zero_le (Roots.norm_lt_one _).le two_ne_zero).trans ?_)⟩
  rw [← Roots.up_unity (K := Cl), Roots.nnnorm_up]
  simpa [entry_smul, Matrix.diagonal_apply] using h.entry_le big a b⟩

variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure] {A : Set (G × SL(n, ℚ_[ℓ]))}

omit [n.AtLeastTwo] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [BorelSpace G] [μ.IsHaarMeasure] in
theorem Stable.partition (s : Stable Γ U A) (null : ∀ k, ∀ᵐ g ∂μ, (g, k) ∉ frontier A) : Partition Γ U μ fun p => (closure (cond p A Aᶜ))ᶜ where
  isOpen _ := isClosed_closure.isOpen_compl
  stable p := by cases p; exacts [s.compl.closure.compl, s.closure.compl]
  disjoint := by intro p q; cases p <;> cases q <;> first | exact (· rfl |>.elim) | exact fun _ => Set.disjoint_left.2 fun x a b => by grind [subset_closure]
  ae k := (null k).mono fun _ h => (not_and_or.1 (mt ((frontier_eq_closure_inter_closure (s := A)).ge ·) h)).elim (⟨true, ·⟩) (⟨false, ·⟩)

variable (j) in
theorem eventually_separated (big : (10 * n) ^ 6 ≤ ℓ) : ∀ᶠ M : ℝ in atTop, ∀ {I O : Type} {𝒰 : Ultrafilter I} {K : Lin} [Tensor K] [ValuedField K] {V : ValuedPow 𝒰 1 K}
    {out : I → O} {y} {Y : Filled Γ V out y} {A} {Z : Y.Pt → Bool}, Tubular Y {j} → Circle 𝒰 (fun i => (ℓ : ℚ_[ℓ])⁻¹ ^ j • y (out i)) M → OfLabels Γ {j} (· ∈ A) →
      (∀ k, ∀ᵐ g ∂μ, (g, k) ∉ frontier A) → (∀ᶠ x in Y.gauss.mean.ae, label Y {j} x ∉ frontier A ∧ (Z x ↔ label Y {j} x ∈ A)) → Y.toric.Separated Z (ℓ ^ j) (M / 20) := by
  filter_upwards [eventually_isNearGraph big (det_step (j := j)) ((Cover.Points.isOpen_level (J := {j})).mem_nhds (one_mem _))]
    with M ⟨s, U, sub, cU, le, nigh⟩ I O 𝒰 K _ _ V out y Y A Z t circle inv null side δ p k
  have st : Stable Γ U A := fun γ a u b w => (inv γ a u (sub b) w).mpr
  replace nigh := nigh t.bumps (by simpa [Cover.Points.step] using circle)
  obtain ⟨e, peaks, H⟩ := nigh.exists_forms (.of t.lattice t.faithful) cU (st.partition null) k p
  rw [Fintype.sum_bool] at peaks
  refine ⟨e, fun b => ⟨(H b).1, _, rfl, ?_⟩, fun b => peaks.deep fun j i => (b j i).trans (by linarith), fun l => peaks.unit ⟨l.1, by linarith [l.2]⟩⟩
  have core := t.core (r := 0) (.inl rfl)
  simp only [Cover.Points.deep, Pi.zero_apply, ite_self] at core; erw [Y.toric.vertex_zero] at core
  filter_upwards [side, core, Y.gauss.ae_le (H b).2, Y.gauss.ae_le (H b).1.lattice_le, Y.toric.vertex_zero ▸ ord_vertex (Y := Y) 0] with x side core far int o
  choose _ _ o using o
  simp only [weight_term, o, Pi.zero_apply, sub_zero, mul_zero, add_zero, neg_zero] at far int
  split_ifs with z; swap; · exact Bop.deep_iff.2 int
  refine (far fun w spot m => ?_).mono (by gcongr; exact le_trans (by linarith [s.cast_nonneg (α := ℝ)]) (le_mul_of_one_le_right s.cast_nonneg (Nat.one_le_cast.2 NeZero.one_le)))
  rw [t.apply_eq inv (t.at_label core) (spot.toAt t core nigh.big), t.apply_eq inv.frontier (t.at_label core) (spot.toAt t core nigh.big), z] at side
  rw [closure_compl] at m
  cases b <;> exact m (interior_mono subset_closure ((self_sdiff_frontier _).le ⟨by simpa using side.2, by simpa using side.1⟩))

end SteinbergForms.Canonical.Graph
