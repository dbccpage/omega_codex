import Gln.GaussianModel.SteinbergForms.HodgeMetric.Points.LabelHaarMeasure
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ergodic.RandomWalkMean

noncomputable section

namespace SteinbergForms.Cover.Points

open GaussianFoundations Maass RankTwoForms Filter Topology Set
open Filling hiding pw
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Leaf (Roots Shtuka pw)
open Matrix.SpecialLinearGroup (transvection)
open scoped MatrixGroups

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {G I O : Type} [Group G] [TopologicalSpace G] {𝒰 : Ultrafilter I} {K : Lin} [Tensor K] [ValuedField K]
  {Γ : Subgroup (G × SL(n, ℚ_[ℓ]))} {V : ValuedPow 𝒰 1 K} {out : I → O} {y : O → Roots Cl} (Y : Filled Γ V out y) {J : Finset ℕ} {ε δ : ℝ}

set_option linter.unusedSectionVars false

def gap (z : Shtuka Cl n) : Fin n → Fin n → Roots ℂ_[ℓ] := z.up.entry - (Shtuka.diag 0 z.base).entry

theorem eventually_gap {p : (Fin n → Fin n → Roots ℂ_[ℓ]) → Prop} (h : ∀ᶠ e in 𝓝 0, p e) : ∀ᶠ ε in 𝓝[>] 0, ∀ e, ‖e‖ < ε → p e := by
  simpa [subset_def] using (eventually_ball_subset h).filter_mono nhdsWithin_le_nhds

variable (n J) in
theorem eventually_placed : ∀ᶠ ε in 𝓝[>] 0, ∀ z : Shtuka Cl n, ‖gap z‖ < ε → (∀ j ∈ J, z ∈ Shtuka.tube Cl n j) → Placed J z := by
  filter_upwards [eventually_gap (n := n) ((eventually_all_finset J).2 fun j _ => eventually_all.2 fun i => eventually_all.2 fun l =>
    (tendsto_smul (step j i) ((continuous_apply_apply i l).tendsto 0)).nnnorm.eventually_le_const (u := ‖(Roots.unity : Roots ℂ_[ℓ])‖₊) (by simp))] with ε h z l t j m
  refine ⟨t j m, fun a b => (pow_le_of_le_one (a := ‖step j a • z.entry a b‖₊) zero_le (NNReal.coe_le_one.1 (Roots.norm_lt_one (step j a • z.entry a b)).le) two_ne_zero).trans ?_⟩
  rw [← Roots.nnnorm_up, map_smul, ← Shtuka.entry_up, ← sub_add_cancel (z.up.entry a b) ((Shtuka.diag 0 z.base).entry a b), smul_add]
  refine (IsUltrametricDist.nnnorm_add_le_max ..).trans (max_le (le_max_of_le_left (h _ l j m a b)) ?_)
  simp only [Shtuka.diag, step, edge]; split_ifs <;> simp

theorem exists_gap (j) (p : 0 < ε) : ∃ η > (0 : ℝ), ∀ z : Shtuka Cl n, HasKind j z.base → (∀ k, ∀ i : {i : Fin n // i ≠ 0}, coords z k i < η) →
    ∃ s : SL(n, ℚ_[ℓ]), ‖gap (s • z)‖ < ε := by
  by_contra! h
  choose z k l h using fun i : ℕ => h _ (Nat.one_div_pos_of_nat (n := i))
  obtain ⟨i, s, e⟩ := (exists_position (z := z) (l := atTop) (div_pos (pow_pos Leaf.ell_gt_zero j) Leaf.ell_gt_zero) (fun i => (k i).1)
    (fun i => Ioc_subset_Icc_self (k i).size) (fun k t o => NNReal.tendsto_coe.1 (squeeze_zero (fun _ => NNReal.zero_le_coe) (fun i => (l i k ⟨t, o⟩).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)) p).exists
  refine (h i s).not_gt ?_
  rw [gap, base_sl_smul]; exact e

theorem eventually_gap_smul (p : 0 < ε) : ∀ᶠ u : SL(n, ℚ_[ℓ]) in 𝓝 1, ∀ z : Shtuka Cl n, ‖z.entry‖ ≤ radius → ‖gap z‖ < ε → ‖gap (u⁻¹ • z)‖ < ε := by
  filter_upwards [Ergodic.eventually_dist (isCompact_singleton (x := 1)) radius_lt p] with u d z r P
  replace d := d 1 rfl _ r
  simp only [dist_eq_norm, pi_norm_lt_iff p] at d P ⊢
  intro k l
  rw [← sub_add_cancel (gap _ k l) (gap z k l)]
  refine (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt ?_ (P k l))
  simpa only [gap, one_mul, one_smul, Pi.sub_apply, base_sl_smul, sub_sub_sub_cancel_right, Shtuka.entry_up, ← map_sub Roots.up, Roots.norm_up] using d k l

structure Near (ε : ℝ) (x : Y.Pt) (w : G × SL(n, ℚ_[ℓ])) : Prop where
  leaf : Tendsto (fun i => (Y.pt x i).1) 𝒰 (𝓝 w.1)
  base : ∀ᶠ i in 𝒰, (Y.pt x i).2.base ∈ Y.disc i
  gap : ∀ᶠ i in 𝒰, ‖gap (w.2⁻¹ • (Y.pt x i).2)‖ < ε

def around (z : G × SL(n, ℚ_[ℓ])) : Filter Y.Pt := (𝓝[>] 0 ×ˢ 𝓝 z).bind fun p => 𝓟 {x | Near Y p.1 x p.2}

def shift (γ : G × SL(n, ℚ_[ℓ])) (x : Y.Pt) : Y.Pt := Y.pt.symm fun i => (γ.1 * (Y.pt x i).1, γ.2 • (Y.pt x i).2)

variable {Y} {x : Y.Pt} {z w : G × SL(n, ℚ_[ℓ])} {U : Set Y.Pt}

theorem Near.mono (h : Near Y ε x w) (l : ε ≤ δ) : Near Y δ x w := ⟨h.1, h.2, h.3.mono fun _ h => h.trans_le l⟩

theorem mem_around' : U ∈ around Y z ↔ ∀ᶠ p in 𝓝[>] 0 ×ˢ 𝓝 z, ∀ x, Near Y p.1 x p.2 → x ∈ U := Iff.rfl

theorem mem_around : U ∈ around Y z ↔ ∃ ε > 0, ∀ᶠ w in 𝓝 z, ∀ x, Near Y ε x w → x ∈ U :=
  ⟨fun h => (eventually_mem_nhdsWithin.and (mem_around'.1 h).curry).exists, fun ⟨_, p, h⟩ =>
    mem_around'.2 ((Eventually.prod_mk (Ioc_mem_nhdsGT p) h).mono fun _ h x k => h.2 x (k.mono h.1.2))⟩

theorem eventually_around (h : U ∈ around Y z) : ∀ᶠ w in 𝓝 z, U ∈ around Y w :=
  let ⟨ε, p, h⟩ := mem_around.1 h; h.eventually_nhds.mono fun _ h => mem_around.2 ⟨ε, p, h⟩

variable [IsTopologicalGroup G]

theorem Near.shift (h : Near Y ε x w) (γ) : Near Y ε (shift Y γ x) (γ * w) :=
  ⟨by simpa [Points.shift] using h.1.const_mul γ.1, by simpa [Points.shift] using h.2, by simpa [Points.shift, mul_smul] using h.3⟩

theorem tendsto_shift (γ z) : Tendsto (shift Y γ) (around Y z) (around Y (γ * z)) := fun _ h =>
  let ⟨ε, p, h⟩ := mem_around.1 h; mem_around.2 ⟨ε, p, (((continuous_const_mul γ).tendsto z).eventually h).mono fun _ h _ k => h _ (k.shift γ)⟩

theorem tendsto_move {a : G × SL(n, ℚ_[ℓ])} (c : ∀ y : Roots ℂ_[ℓ], (Shtuka.diag 0 y).translate a.2.1 = a.2 • Shtuka.diag 0 y) (z) :
    Tendsto (Y.toric.move a) (around Y z) (around Y (z * a)) := fun _ h => by
  obtain ⟨ε, p, h⟩ := mem_around.1 h
  have : Tendsto (fun (e : Fin n → Fin n → Roots ℂ_[ℓ]) i j => ∑ l, a.2⁻¹.1 i l • ∑ k, a.2.1 k j • e l k) (𝓝 0) (𝓝 0) := tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => by
    simpa only [Finset.sum_const_zero] using! tendsto_finsetSum .univ fun l _ => tendsto_smul (a.2⁻¹.1 i l) ((tendsto_finsetSum .univ fun k _ =>
      tendsto_smul (K := ℂ_[ℓ]) (a.2.1 k j) ((continuous_apply_apply l k).tendsto (0 : Fin n → Fin n → _))).trans_eq (by simp))
  obtain ⟨δ, q, e⟩ := (eventually_mem_nhdsWithin.and (eventually_gap (NormedAddGroup.tendsto_nhds_zero.1 this ε p))).exists
  refine mem_around.2 ⟨δ, q, (((continuous_mul_const a).tendsto z).eventually h).mono fun w h x k => h _
    ⟨by simpa [Y.pt_move] using k.1.mul_const a.1, by simpa [Y.pt_move, Shtuka.base_translate] using k.2, k.3.mono fun i l => lt_of_eq_of_lt (congrArg _ ?_) (e _ l)⟩⟩
  rw [Y.pt_move, Prod.snd_mul, mul_inv_rev, mul_smul, Shtuka.sl_smul _ w.2⁻¹, ← Shtuka.translate_smul, ← Shtuka.sl_smul]
  generalize w.2⁻¹ • (Y.pt x i).2 = z
  rw [gap, base_sl_smul, Shtuka.base_translate, a.2.2, one_smul, ← inv_smul_smul a.2 (Shtuka.diag ..), ← c]
  ext : 2
  simp only [gap, Pi.sub_apply, Shtuka.entry_up, Shtuka.sl_smul, Shtuka.entry_smul, Shtuka.site_apply, Shtuka.entry_translate, map_sum, map_smul, smul_sub,
    Finset.sum_sub_distrib]

theorem diag_translate {a : Matrix (Fin n) (Fin n) ℚ_[ℓ]} (h : ∀ i j, a i j ≠ 0 → (i = 0 ↔ j = 0)) (y : Roots ℂ_[ℓ]) :
    (Shtuka.diag 0 y).translate a = a • Shtuka.diag 0 y := by
  ext i j : 3
  by_cases o : a i j = 0 <;> simp [Shtuka.entry_translate, Shtuka.entry_smul, Shtuka.site_apply, Shtuka.diag, o, h i j]

namespace Tubular

variable [T2Space G] [LocallyCompactSpace G] (h : Tubular Y J)
include h

theorem mem_tube (c : Core Y J x) : ∀ᶠ i in 𝒰, ∀ s : SL(n, ℚ_[ℓ]), ∀ j ∈ J, s • (Y.pt x i).2 ∈ Shtuka.tube Cl n j :=
  (h.at_label c).2.mono fun _ P _ j m => by simpa using (P j m).1

theorem eventually_at : ∀ᶠ ε in 𝓝[>] 0, ∀ {x w}, Core Y J x → Near Y ε x w → At Y J x w :=
  (eventually_placed n J).mono fun _ e _ _ c k => ⟨k.1, (k.3.and (h.mem_tube c)).mono fun _ a => e _ a.1 (a.2 _)⟩

theorem eventually_near (p : 0 < ε) : ∀ᶠ r in atTop, ∀ᶠ x in (deep Y.toric r).mean.ae, Core Y J x ∧ ∃ w, Near Y ε x w := by
  obtain ⟨δ, placed, δ0, δε⟩ := ((eventually_placed n J).and (Ioc_mem_nhdsGT p)).exists
  obtain ⟨j, m⟩ := h.nonempty
  obtain ⟨η, η0, pos⟩ := exists_gap (n := n) j δ0
  filter_upwards [eventually_all.2 fun k => (Monotone.tendsto_atTop_atTop (Function.monotone_eval (α := fun _ : Fin 2 => ℝ) k) fun b => ⟨fun _ => b, le_rfl⟩).eventually
    ((eventually_gt_atTop 0).and ((tendsto_rpow_atTop_of_base_lt_one _ (neg_one_lt_zero.trans (inv_pos.2 Leaf.ell_gt_zero)) Leaf.ell_inv_lt).eventually_lt_const η0))] with r big
  filter_upwards [h.core (.inr (big · |>.1)), (deep Y.toric r).ae_le (tendsto_coords Y), ord_deep Y (big · |>.1.le)] with x c t o
  have co := eventually_all.2 fun k => eventually_all.2 fun i : {i : Fin n // i ≠ 0} =>
    (NNReal.tendsto_coe.2 (t.2 k i)).eventually_lt_const (u := η) (by simpa [o, i.2, pw] using (big k).2)
  obtain ⟨s, P⟩ := (((h.kind_base c.1).and co).mono fun i a => pos _ (a.1 j m) a.2).choice
  obtain ⟨⟨C, k, i⟩, ⟨R, R1, b⟩, -⟩ := c.proper
  obtain ⟨g, -, t⟩ := k.ultrafilter_le_nhds' (𝒰.map fun i => (Y.pt x i).1) i
  obtain ⟨d, d0, l⟩ := exists_le_kind j
  obtain ⟨S, k, e⟩ := exists_proper (n := n) (max_lt R1 radius_lt) d0
  have rad := (P.and (h.mem_tube c)).mono fun _ a => (placed _ a.1 (a.2 _)).entry_le h.nonempty
  obtain ⟨a, -, u⟩ := k.ultrafilter_le_nhds' (𝒰.map s) ((rad.and (b.and (h.kind_base c.1))).mono fun i a =>
    e (s i) _ (l _ (a.2.2 j m)) (le_max_of_le_left a.2.1) (le_max_of_le_right a.1))
  refine ⟨c, (g, a⁻¹), t, c.1.3, ?_⟩
  filter_upwards [P, rad, (show Tendsto (s · * a⁻¹) 𝒰 (𝓝 1) from mul_inv_cancel a ▸ Tendsto.mul_const a⁻¹ u).eventually
    (eventually_gap_smul p)] with i P rad d
  simpa [mul_smul] using d _ rad (P.trans_le δε)

end Tubular

theorem near_compact {C} (c : IsCompact C) (u : ∀ z ∈ C, U ∈ around Y z) : ∀ᶠ ε in 𝓝[>] 0, ∀ᶠ w in 𝓝ˢ C, ∀ x, Near Y ε x w → x ∈ U :=
  Eventually.curry (p := fun p => ∀ x, Near Y p.1 x p.2 → x ∈ U) (c.mem_prod_nhdsSet_of_forall u)

end SteinbergForms.Cover.Points
