import Gln.GaussianModel.SteinbergForms.FilledFibre.Discs.Comparison.Basic

noncomputable section
namespace SteinbergForms.Filling.Stokes.DiscJoinLifting
open GaussianFoundations hiding deg
open Maass RankTwoForms ValuedField MeasureTheory MulOpposite Filter Topology Set
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep IsProj power)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Setting Pt Roots Rim)
open SteinbergForms.Leaf.Potential (lg Slow)
open Stage (Back SectionFractionData Blocks Swap mix)
open Cells (apart CellParameters Shape)
open Limit (Common Outline Level)
open scoped Pointwise NNReal MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} {A : Leaf.Annulus} {W : Walls m} {D : Divisor (m + 1)} {Y : Set (Pt (m + 1))}
  {T Z : Set Site} {e u : Bop K} {φ : L.Fun} {c : Rim} {z : Pt (m + 1)} {x r t δ ε μ : ℝ} {Q : ℕ}

theorem std_poles [Fence W] (w) : .std _ w ∈ poles W := by simpa [Divisor.std_apply] using add_mem (single_mem (W := W) 0 0 (w 0)) (single_mem 1 0 (w 1))

def rise (c : Rim) (z : Pt (m + 1)) : ℝ := lg (c.size z.base) + c.depth

theorem size_eq (c : Rim) (z : Pt (m + 1)) : c.size z.base = Leaf.pw (c.depth - rise c z) := by
  simpa [rise, lg] using (Limit.pw_neg_logb_of_pos (c := c.size z.base) (by simp [Rim.size])).symm

theorem rise_iff (l : t ≤ c.depth) : ‖z.base - c.centre‖ ≤ Leaf.pw t ↔ rise c z ≤ c.depth - t := by
  rw [le_sub_comm, ← Leaf.negPower_le_negPower (v := t), ← size_eq, Rim.size, max_le_iff, and_iff_left (Leaf.negPower_anti l)]; rfl

theorem rise_nonneg (c : Rim) (z : Pt (m + 1)) : 0 ≤ rise c z := by simpa using (le_max_right ..).trans_eq (size_eq c z)
theorem rise_eq (h : ‖z.base - c.centre‖ ≤ Leaf.pw c.depth) : rise c z = 0 := (((rise_iff le_rfl).1 h).trans (by simp)).antisymm (rise_nonneg c z)

theorem logb_power_div (s t : ℝ) : Real.logb ℓ (Leaf.pw s / Leaf.pw t) = t - s := by
  rw [Limit.coe_power₂, Limit.coe_power₂, ← Real.rpow_sub Leaf.ell_gt_zero, Real.logb_rpow Leaf.ell_gt_zero Leaf.ell_gt.ne', neg_sub_neg]

theorem thin_wide {p : ℝ → Prop} (h : ∀ᶠ r in 𝓝[>] 0, p r) : ∀ᶠ S : Shape in Cells.thin, p S.wide := Cells.eventually_thin (.of_forall fun _ => .of_forall fun _ => h)

theorem thin_depth : ∀ᶠ S : Shape in Cells.thin, ∃ a : ℚ, 0 < a ∧ S.wide = Leaf.pw a :=
  Cells.thin_iff.2 <| .of_forall fun _ => .of_forall fun _ => (eventually_gt_atTop 0).mono fun M p => ⟨M, mod_cast p, by simp [Limit.coe_power₂]⟩

variable (A W T e) in
structure CircleMassSection (r : ℝ) (Q : ℕ) (D : Divisor (m + 1)) (c : Rim) (x δ : ℝ) (φ : L.Fun) : Prop where
  cut : L.left e φ = φ
  «on» : φ.On T
  isSection : φ.IsSection {z ∈ region A W Q | ‖z.base - c.centre‖ ≤ r} Q
  le : φ.IsBoundedByPow univ {z ∈ region A W Q | ‖z.base - c.centre‖ ≤ r} fun z => Leaf.pw (low z D - x * rise c z - δ)

theorem CircleMassSection.mono (h : CircleMassSection A W T e r Q D c x δ φ) (s : T ⊆ Z) (l : δ ≤ ε) : CircleMassSection A W Z e r Q D c x ε φ :=
  ⟨h.cut, h.on.mono (s.trans subset_union_left), h.isSection, h.le.weaken fun _ _ => Leaf.negPower_anti (by linarith)⟩

theorem CircleMassSection.smul (h : CircleMassSection A W T e r Q D c x δ φ) (o : u.On T) (d : Deep 0 u) : CircleMassSection A W T e r Q D c x δ (op u • φ) :=
  ⟨by rw [_root_.map_smul, h.cut], h.on.smul (o.mono subset_union_left), h.isSection.smul (deep_iff_nnnorm_le_power.1 d.mono), h.le.shift d (by simp)⟩

theorem CircleMassSection.weighted {κ : Type} {φ : κ → L.Fun} {D : κ → Divisor (m + 1)} {V} {C n : ℝ} (h : ∀ k, CircleMassSection A W T e r Q (D k) c x δ (φ k)) (w : ∀ k, D k ∈ poles W)
    (t : L.sites ⊆ T) (i : Interior A W V) (s : V ⊆ {z ∈ region A W Q | ‖z.base - c.centre‖ ≤ r}) (l : -n ≤ C) (b : ∀ k, ∀ z ∈ V, -C ≤ low z (D k) - x * rise c z - δ + n) :
    Cells.Weighted T V C (Q - C) (fun k => op (power K n).1 • φ k) fun k z => Leaf.pw (low z (D k) - x * rise c z - δ + n) :=
  have r := slow_log ((Leaf.Potential.slow_dist i.bounded c.centre).map (Φ := (max · (Leaf.pw c.depth))) (by fun_prop)) ⟨Leaf.pw c.depth, by simp, fun _ _ => le_max_right ..⟩
  ⟨t, fun k => (h k).on.smul (Bop.on_power ..), fun k => ((h k).isSection.mono s le_rfl).smul (deep_iff_nnnorm_le_power.1 (Deep.power n).mono),
    fun k => ((h k).le.onto s).shift (.power n) fun _ _ => (add_comm ..).le,
    fun k => (i.slow_low (w k)).map₂ r (Φ := fun p => Leaf.pw (p.1 - x * (p.2 + c.depth) - δ + n)) (Limit.continuous_power₂.comp (by fun_prop)),
    fun k z i => Leaf.negPower_anti (b k z i)⟩

structure Sits {S : Shape} (E : Cells.Discs S) (c : Rim) (x : ℝ) : Prop where
  outer : E.outer = E.inner
  inner : E.inner = Leaf.pw c.depth
  rise : E.rise = x * Real.logb ℓ (S.wide / E.inner)

set_option maxHeartbeats 800000 in
theorem eventually_twin [Fence W] (two : 2 ≤ m) (b : Back L) {s Θ : ℝ} (pμ : 0 < μ) (iY : Interior A W Y) (a : D.Ample) (d : D ∈ poles W) (ps : 0 < s) (pδ : 0 < δ)
    (pΘ : 0 < Θ) : ∀ᶠ w : ℝ in 𝓝[>] 0, ∀ᶠ r in 𝓝[>] 0, ∀ P : CellParameters G, P.radius = r → P.depth = Θ → ∀ᶠ S : Shape in Cells.thin, ∀ (c) (E : Cells.Discs S) (x), 0 ≤ x →
      c.centre ∈ A.set μ → Sits E c x → ∀ᶠ n : ℝ in atTop, ∀ c' : Rim, c'.depth = n → c'.centre = c.centre → ∀ v, v = gauss m → ∀ᶠ X in Limit.lists L v {c'},
        (∀ j, ∀ z ∈ X.piece j, z ∈ Y ∧ ‖z.base - c.centre‖ ≤ Leaf.pw c.depth) → ∀ᶠ Q in atTop, ∀ᶠ f in fine G,
          ∀ {T Z g e e' π Y' ρ η ε} (M : SectionFractionData b P E T Z g e' Y' ρ η ε) (mem : ∀ j, (X.point j).2 ∈ Y') (R : X.Jets ((1 + s) • Sum.elim D.deg 1) T e π) {φ χ ψ τ : L.Fun} {u y},
            CircleMassSection A W T e S.wide Q (.std _ fun _ => w) c' 1 δ φ → CircleMassSection A W T e S.wide Q D c' 1 δ χ → CircleMassSection A W T e' S.wide Q D c x δ ψ →
            CircleMassSection A W T e' S.wide Q (.std _ fun _ => w) c x δ τ → Deep (-δ) u → Deep (-δ) y →
            (∀ j, g • (M.cell ((X.point j).1, ⟨_, mem j⟩)).read ψ * ((R j).read φ * u) = g • (M.cell ((X.point j).1, ⟨_, mem j⟩)).read τ * ((R j).read χ * y)) →
            ∀ (p q : G × Pt (m + 1)) {E' : Cells.Discs S} {Z' ν} (k : Cells.Cell L P E' Z' ν q), p.1 ∈ b.home → q.1 = p.1 → q.2 ∈ Y → apart q.2 p.2 ≤ S.wide →
              ‖p.2.base - c.centre‖ ≤ Leaf.pw c.depth → ‖q.2.base - c'.centre‖ ≤ Leaf.pw c'.depth → (∀ z, apart q.2 z ≤ r → z ∈ Y ∧ -δ ≤ low z (D + .std _ fun _ => w)) →
              Z' ⊆ T → k.Reads P.depth (Leaf.pw c'.depth) P.err k.core →
              Cells.Low (op (g • (k.core * k.read φ * u)) • ψ - op (g • (k.core * k.read χ * y)) • τ) (p.1 • f.1)
                {z ∈ blob p.2 f.2 | ‖z.base - c.centre‖₊ ≤ Leaf.pw c.depth} (P.err * Θ - 5 * P.loss - 6 * δ) := by
  classical
  filter_upwards [self_mem_nhdsWithin, eventually_all.2 fun k => nhdsWithin_le_nhds (((continuous_const_mul 4).tendsto' (0 : ℝ) 0 (mul_zero _)).eventually_le_const
    (mul_pos ps (show 0 < Sum.elim D.deg (1 : Unit → ℝ) k from k.rec a fun _ => one_pos)))] with w (pw : 0 < w) lw
  let F (k : Bool) := cond k (Divisor.std (m + 1) fun _ => w) D
  have pF : ∀ k, F k ∈ poles W := Bool.rec d (std_poles _)
  have sum : ∀ k, F k + F (!k) = D + .std _ fun _ => w := Bool.rec rfl (add_comm ..)
  have pΔ : (D + .std _ fun _ => w) ∈ poles W := add_mem d (pF true)
  have dg (k) : (D + .std _ fun _ => w).deg k = D.deg k + w := by simp
  generalize (D + .std _ fun _ => w) = Δ at sum pΔ dg
  obtain ⟨Φ, mat⟩ := Limit.Spec.exists_matches b b rfl rfl
  obtain ⟨B, -, clear, r₀, pr, diag⟩ := Cells.diagonal two L (gauss m) A (Finset.singleton_nonempty ⟨0, 1, one_pos⟩) (Y := Y)
    ⟨iY.bounded, iY.choose_spec.2.2.imp fun _ h => ⟨h.1, fun _ i => (h.2 i).2⟩⟩ (insert 1 Φ) (hasPoles pΔ) (fun k => dg k ▸ (add_pos (a k) pw).le)
    (l := (1 + s / 2) / (1 + s)) one_pos pw ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩ pΘ pδ
  have iB : Interior A W {z ∈ B | z.base ∈ A.set μ} := ⟨μ, pμ, clear.1.subset (sep_subset ..), clear.2.imp fun _ h => ⟨h.1, fun z i => ⟨i.2, h.2 z i.1⟩⟩⟩
  obtain ⟨H, hΔ, hF⟩ := ((Outline.eventually_le (iB.slow_low pΔ)).and (eventually_all.2 fun k => Outline.eventually_le (iB.slow_low (pF k)))).exists
  filter_upwards [Ioc_mem_nhdsGT pr, eventually_all.2 fun k => Chow.slow_tight (iB.slow_low (pF k)) pδ]
  rintro _ hr tight P rfl rfl
  obtain ⟨U, nU, diag⟩ := diag P hr.2 ⟨P.loss_le, le_rfl⟩
  filter_upwards [diag, thin_depth, thin_wide (eventually_inside A μ)] with S diag ⟨_, p, wide⟩ inside c E x px cen sits
  have pS : 0 < S.wide := E.wide_pos
  obtain ⟨A', sA, eA, rfl, holes⟩ := Stage.Making.exists_inside A c.centre ∅ p (fun y l _ => inside _ cen y (wide ▸ l)) pμ
  have mem {y ν} : y ∈ A'.set ν ↔ ‖y - c.centre‖ ≤ Leaf.pw (A'.depth + ν) := by simp [Leaf.Annulus.set, holes, eA]; rfl
  have mem₀ {y} : y ∈ A'.set 0 ↔ ‖y - c.centre‖ ≤ S.wide := by rw [mem, add_zero, wide]
  have sub : Cells.above A' B ⊆ {z ∈ B | z.base ∈ A.set μ} := fun _ i => ⟨i.1, sA i.2⟩
  have lc : Leaf.pw c.depth ≤ S.wide := sits.inner ▸ E.inner_lt.le
  have up {z : Pt (m + 1)} (l : ‖z.base - c.centre‖ ≤ S.wide) : x * rise c z ≤ E.rise := by
    rw [sits.rise, sits.inner, wide, logb_power_div]; exact mul_le_mul_of_nonneg_left ((rise_iff (Leaf.negPower_le_negPower.1 (lc.trans_eq wide))).1 (wide ▸ l)) px
  have t := tendsto_atTop_add_const_right atTop (-(A'.depth + 1 : ℝ)) tendsto_id
  filter_upwards [t.eventually_gt_atTop 0, (t.const_mul_atTop pw).eventually_ge_atTop P.depth, eventually_ge_atTop (c.depth : ℝ)]
  rintro _ lq edge le c' rfl ec _ rfl
  dsimp only [id] at lq edge
  replace le : (Leaf.pw c'.depth : ℝ) ≤ S.wide := le_trans (Leaf.negPower_anti le) lc
  obtain ⟨ρ', pρ, diag⟩ := diag A' {c'} (.single c' (1 + w)) ((1 + s) • Sum.elim D.deg 1) ⟨.inr ⟨sA.trans (set_anti A pμ.le), holes, rfl⟩, by simp, by
    simp only [Finset.mem_singleton, forall_eq, Finsupp.single_eq_same]
    exact ⟨⟨max_le (by simp [eA, ec]) (Leaf.negPower_anti (by linarith)), by simp [holes]⟩, by positivity⟩, fun _ i => .inl (Finsupp.support_single_subset i)⟩
    (fun k => mul_pos (add_pos one_pos ps) (Outline.thick_pos a k)) (by
      rintro (k | c) i <;> simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ (add_pos one_pos ps).ne']
      · have := lw (.inl k); simp only [Sum.elim_inl, dg] at this ⊢; linarith
      · obtain rfl : c = c' := by simpa [Leaf.sides] using i
        have := lw (.inr ()); simp at this ⊢; linarith) E _ ⟨E.inner_pos, E.inner_le⟩
  filter_upwards [diag.filter_mono (inf_le_left.trans inf_le_left), Limit.eventually_fine nU pρ] with X diag fine on
  replace diag := @diag fun j => ⟨(fine j).1, fun z i => ⟨⟨(on j z i).1, mem₀.2 ((on j z i).2.trans lc)⟩, (fine j).2 z i⟩⟩
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = c'.depth * (1 + w) + 3 * δ := exists_eq
  obtain ⟨J, j₁, j₂, j₃, j₄⟩ := ((eventually_ge_atTop (-0)).and <| (eventually_ge_atTop (-n)).and <|
    (eventually_ge_atTop (δ + H + E.rise)).and (eventually_ge_atTop (δ - n + H + c'.depth - A'.depth))).exists
  filter_upwards [iB.eventually, tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * J + P.depth + 2 + c'.depth * (1 + w) + H)] with Q reg big
  filter_upwards [(eventually_smallSets_subset.2 nU).prod_mk (Ioc_mem_nhdsGT pS)] with f ⟨f₁, _, f₂⟩ T Z g e e' π Y' ρ η ε M pt R φ χ ψ τ u y hφ hχ hψ hτ du dy rel
    p q E' Z' ν k home leaf qY near bp bq calm sZ reads
  have bound {V z} (h : Interior A W V) (i : z ∈ V) : (gauss m).bound Δ (.single c' (1 + w)) z = Leaf.pw (low z Δ + (c'.depth - rise c' z) * (1 + w)) := by
    rw [bound_eq (h.log_ne i) (fun l k => (h.above k).elim fun _ a => a.1.trans_le (a.2 z i)) pΔ, Finsupp.prod_single_index (by simp), size_eq, Leaf.negPower_rpow, ← Leaf.pw_add]
  have sT := M.subset.1.trans M.subset.2
  have window {g} (i : g ∈ b.home) : g • P.leaves.supp ⊆ L.window := (smul_set_subset_mul i).trans ((mul_subset_mul_left M.supp).trans b.window)
  have h₁ : ∀ k, CircleMassSection A W T e S.wide Q (F k) c' 1 δ (cond k φ χ) := Bool.rec hχ hφ
  have h₂ : ∀ k, CircleMassSection A W T e' S.wide Q (F !k) c x δ (cond k ψ τ) := Bool.rec hτ hψ
  have cm := commute_power (K := K)
  have coef (k) : Deep 0 (cond k u (-y) * (power K δ).1) := by cases k; exacts [dy.neg.mul (.power δ), du.mul (.power δ)]
  have low := (diag (y := fun _ => c.centre) ⟨Bool, _, _, fun k => cond k u (-y) * (power K δ).1, _, _, J, Q - J, A', rfl, rfl, ⟨.inr ⟨_, rfl⟩, mem₀.1, fun _ => mem₀.2⟩,
    CircleMassSection.weighted h₁ pF sT (iB.subset sub) (fun z i => ⟨reg (sub i), ec ▸ mem₀.1 i.2⟩) j₂ fun k z i => by
      linarith [(rise_iff (c := c') (t := A'.depth) (by linarith)).1 (ec ▸ wide ▸ mem₀.1 i.2), neg_le_of_abs_le (hF k z (sub i))],
    CircleMassSection.weighted h₂ (pF !·) sT (iB.subset sub) (fun z i => ⟨reg (sub i), mem₀.1 i.2⟩) j₁ fun k z i => by
      linarith [up (mem₀.1 i.2), neg_le_of_abs_le (hF (!k) z (sub i))], coef, by simp, fun z i => by
      rw [bound iB (sub i), ← Leaf.pw_add]
      exact Leaf.negPower_anti (by linarith [le_of_abs_le (hΔ z (sub i)), mul_nonneg (rise_nonneg c' z) (add_pos one_pos pw).le]),
    fun k γ z i z' i' near => by
      have := low_smul (iB.log_ne (sub i)) γ ▸ tight (!k) z' (sub i') _ ((Cells.apart_comm ..).trans_le near)
      have := mul_nonneg pw.le (rise_nonneg c' z); have := sum k ▸ (low z).map_add (F k) (F !k)
      simp only [bound iB (sub i), ← Leaf.pw_add, Leaf.negPower_le_negPower]
      refine ⟨fun l => by linarith [up l], fun l => ?_⟩
      rw [rise_eq (l.trans_eq (sits.outer.trans sits.inner)), mem, ← ec, rise_iff (by linarith)]
      exact ⟨by linarith, fun l => by linarith [mul_lt_mul_of_pos_left (not_le.1 l) pw]⟩⟩ R M.fractionConstruction.toSwap
    ⟨fun k => (_root_.map_smul ..).trans (congrArg _ (h₁ k).cut), fun j =>
      ⟨_, ((mat S pS.le _).2 (X.leaves_subset j (X.point_mem j).1)).imp fun _ => .imp_left Finset.mem_insert_of_mem, window (b.mem_baseRegion _),
        by rw [Back.rep, Limit.base_move, sits.inner]; exact (on j _ (X.point_mem j).2).2, _, M.subset.2, _, _, _, _,
        (M.cell ((X.point j).1, ⟨_, pt j⟩)).reads M.fits (b.rep_mem (pt j)), by
          simpa [mul_assoc, add_neg_eq_zero, (cm n u).left_comm, (cm n y).left_comm, (cm 0 (g • _)).symm.left_comm] using congr($(rel j) * (power K n).1 * (power K δ).1)⟩⟩
    q p qY (window (leaf ▸ home)) ⟨1, by simp, by simp [leaf], by simpa⟩ (Leaf.pw c'.depth) ⟨by simp, le⟩ (c'.depth * (1 + w) - δ) fun z i => by
      have j : ‖z.base - c'.centre‖ ≤ Leaf.pw c'.depth := by simpa using Local.add_le i.2 bq
      refine ⟨mem₀.2 (ec ▸ j.trans le), sits.inner ▸ bp, ?_⟩
      rw [bound iY (calm z i.1).1, rise_eq j]; exact Leaf.negPower_anti (by linarith [(calm z i.1).2])).right k sZ reads
    fun _ l => mem₀.2 (by simpa [ec] using Local.add_le l (bq.trans le))
  refine Limit.low_unscale (c := δ) (Limit.low_unscale (c := n) (Limit.low_unscale (c := 0) (t := P.err * P.depth - 5 * P.loss - 5 * δ + n) ?_ le_rfl) le_rfl) (by linarith)
  convert low.of_le (V := {z ∈ blob p.2 f.2 | ‖z.base - c.centre‖₊ ≤ Leaf.pw c.depth}) (t := P.err * P.depth - 5 * P.loss - 5 * δ + n) (smul_set_mono f₁)
    (fun z i => ⟨le_trans i.1 f₂, le_of_le_of_eq (show ‖z.base - p.2.base‖₊ ≤ Leaf.pw c.depth by simpa using Leaf.nn_sub_le i.2 bp) sits.inner.symm⟩) (by linarith) using 1
  simp [smul_smul, ← op_mul, mul_assoc, sub_eq_add_neg, (cm n _).eq, (cm 0 (_ * _)).eq, fun r => (Bop.on_power ∅ r).fixed (K := K) (g := g) nofun]

end SteinbergForms.Filling.Stokes.DiscJoinLifting
