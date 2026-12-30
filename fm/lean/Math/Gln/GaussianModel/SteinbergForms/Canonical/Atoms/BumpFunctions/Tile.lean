import Gln.GaussianModel.SteinbergForms.Canonical.Atoms.BumpFunctions.Lelong
import Gln.GaussianModel.SteinbergForms.Canonical.Atoms.Defs

noncomputable section
namespace SteinbergForms.Canonical.Share
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Filling Lin.Sub FilledFibreForms Cover.Lengths SteinbergForms.Atom
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep)
open SteinbergRankThree.Datum (ℓ)
open Tame (wt)
open scoped MatrixGroups

variable {K : Lin} [Tensor K] [ValuedField K] [SteinbergRankThree.Datum] {n j : ℕ} [n.AtLeastTwo] {G I O : Type} [Group G] [TopologicalSpace G] {𝒰 : Ultrafilter I} {Γ : Subgroup (G × SL(n, ℚ_[ℓ]))} {V : ValuedPow 𝒰 1 K} {out : I → O}
  {b : O → Leaf.Roots SteinbergRankThree.Half.Cl} {Y : Filled Γ V out b} {W : Set (G × SL(n, ℚ_[ℓ]))} {t w δ η κ σ C M : ℝ} {D : ℚ}

set_option maxHeartbeats 400000 in
theorem prob_le (T : Graph.Tubes j Y M W σ C) (lv : Level Y) (int : W ⊆ integral n G) {Z X : _ → _} {u}
    (con : Controls Y κ (η / 12) t Z) (frame : ∀ y, X y ≤ Y.frame (wt n t)) (le : ∀ g ∈ W, ∀ᶠ y in Y.gauss.mean.ae, X y ≤ Z (Y.toric.move g y))
    (hu : Y.gauss.Integral (wt n w) u) (unit : D / 2 * (1 - η) ≤ Y.gauss.length 0 (D / 2) u)
    (pσ : 0 < σ) (pC : 0 < C) (pδ : 0 < δ) (pη : 0 < η) (lη : η ≤ 1) (narrow : 16 * C ^ 2 * δ ≤ κ) (big : κ ≤ C * D) :
    Y.gauss.mean.prob {y | ∃ a, Y.gauss.Integral (wt n t - wt n δ) a ∧ Off Y.sites a ∧ (∀ᶠ x in Y.large, x ∈ T.T y 1 → (u x).len D ≤ (a x).len D) ∧
      len ((Y.act _ (wt n t) a).act (lat (Y.frame (wt n δ)))) (ball (2 * D) ⊔ sub (X y)) < σ / (32 * C) * rk (Y.frame (wt n δ)) * D} ≤ 64 * C * η := by
  obtain ⟨ξ, pξ, small⟩ : ∃ ξ > 0, 64 * C * ξ ≤ σ := ⟨σ / (64 * C), by positivity, (le_div_iff₀' (by positivity)).1 le_rfl⟩
  have pκ : 0 < κ := narrow.trans_lt' (by positivity)
  have pD : (0 : ℝ) < D := pos_of_mul_pos_right (pκ.trans_le big) pC.le
  obtain ⟨θ, pθ, eθ⟩ : ∃ θ > 0, κ = 2 * C * θ := ⟨κ / (2 * C), by positivity, by field_simp⟩
  obtain ⟨U, hU, make⟩ := eventually_smallSets.1 (exists_form con (γ := σ / (32 * C)) pκ (by positivity) pξ pD).curry
  obtain ⟨l, make, ord⟩ := ((make U le_rfl).and lv.ord).exists
  obtain ⟨v, hv, mv, S, hS, make⟩ := make θ pθ
  obtain ⟨s, sub, deep⟩ := T.deep U hU l
  obtain ⟨_, a', ia, tight, long⟩ := exists_saturated hu (half_pos pD) pθ.le (mul_pos pθ pη)
  obtain ⟨m, bm, m₀, mm, ber⟩ := T.bernstein _ (add_mem hv (mem_lengthDefects_of_integral_for_cost ia)) θ pθ
  replace mm : Y.gauss.mean m ≤ 4 * θ * η := by
    grw [← unit, ← mul_assoc, div_mul_cancel₀ _ (half_pos pD).ne'] at long
    simp only [Pi.add_def, Weight.map_add, cost_mean_lengthDefect_eq_sub_length] at mm; linarith [mul_pos pθ pη]
  refine le_trans (Weight.prob_mono_ae _ (t := {y | θ / (16 * C) ≤ m y}) ?_) 
    (le_of_mul_le_mul_right ((Y.gauss.mean.markov (c := θ / (16 * C)) m₀ fun _ => id).trans (mm.trans_eq (by field_simp; ring))) (by positivity))
  filter_upwards [ber, deep, T.circles, T.tidy, s.eventually_all.2 fun g m => eventually_map.1 (ord g (int (sub m))),
    s.eventually_all.2 fun g m => eventually_map.1 (eventually_centres.1 hS g (int (sub m))), s.eventually_all.2 fun g m => le g (sub m)]
    with y ber deep cir tidy ord good le ⟨a, ha, off, dom, trapped⟩
  obtain ⟨f, hf, lf, d, hd, md, H⟩ := make (X := fun _ : Unit => X y) (s.finite_toSet.image (Y.toric.move · y)) (Set.image_subset_iff.2 good) (fun _ => frame y) ha off pδ
    (by rwa [Fintype.sum_unique])
  replace md : Y.gauss.mean d ≤ 5 * (ξ * 12⁻¹) := by grw [md, lη, one_div]
  obtain ⟨z, hz, rel, H⟩ := H ()
  replace H := s.eventually_all.2 fun g m => eventually_curry_iff.1 (eventually_inf_principal.1 (H _ ⟨g, m, rfl⟩ (le g m)))
  have one : 1 ≤ C * D / κ := (one_le_div pκ).2 big
  obtain ⟨c, ⟨H, deep⟩, hc⟩ := (((tendsto_natCast_atTop_atTop.atTop_div_const pC).eventually (H.and deep)).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (C * D / κ))).exists
  rw [mul_div_cancel₀ _ pC.ne'] at deep
  have inner := cir _ (add_mem hv (mem_lengthDefects_of_integral_for_cost hz)) d hd (α := 3 / 4) (Θ := κ * (c / C)) pD ⟨one, hc⟩ (by apply le_of_eq; field_simp) <| by
    filter_upwards [s.eventually_all.2 H, s.eventually_all.2 fun g m => (ord g m).2, deep_of_flat hz.vanishes] with x H ord int mem
    obtain ⟨g, m, meets⟩ := deep x mem
    have flat := ord g m _ _ meets
    simp only [Pi.add_apply, cost, lenIn_deep (int (flat · 0))]; linarith [H g m ⟨meets, flat⟩, mul_le_mul_of_nonneg_left lη (show 0 ≤ κ * (c / C) by positivity)]
  have outer := cir _ (add_mem (add_mem hv (mem_lengthDefects_of_integral_for_cost ia)) (mem_lengthDefects_of_integral_for_cost hf)) d hd (α := 4⁻¹) (Θ := D) (s := 1) (c := ⌈C * D / κ⌉₊) pθ ⟨le_rfl, one.trans (Nat.le_ceil _)⟩
    (by grw [Nat.ceil_le_two_mul (by linarith), eθ]; apply le_of_eq; field_simp) <| by
      filter_upwards [inner, tight, deep_of_flat rel, deep_of_flat hf.vanishes, deep_of_flat ia.vanishes, deep_of_flat (map_sub (wt n) .. ▸ ha).vanishes, deep_of_flat hz.vanishes, dom]
        with x H tight rel hf ia ha hz dom mem
      have low := T.anti y (one.trans (Nat.le_ceil _)) mem
      have flat : Flat x := fun _ => ((tidy x low).ord _).trans (by simp [Y.gauss_height])
      replace H := H (T.anti y (Nat.le_ceil _) mem)
      have x₁ := (ha flat).len_le_mul D (f x); have x₂ := Bop.len_le_add D (a x * f x) (-z x)
      have x₃ : (a' x).len D ≤ (u x).len D + D / 2 := len_le_of_twist (tight flat) (half_pos pD).le _ (u x).lattice_within
      rw [(hf flat).colen pD.le] at x₁; rw [Bop.len_neg, sub_neg_eq_add, show (a x * f x + z x).len D = 0 from (rel flat).len] at x₂
      simp only [Pi.add_apply, cost, lenIn_deep (hf flat), lenIn_deep (ia flat), lenIn_deep (hz flat)] at H ⊢; linarith [dom low]
  have k := ber δ pδ f (Fibre.integral_iff.1 (wt_eq (n := n) ▸ hf)) _ (Submodule.smul_mem _ θ.toNNReal hd) (θ / 4) <| outer.mono fun x h mem => by
    have := h mem; simp only [Pi.add_apply, Pi.smul_apply, NNReal.smul_def, Real.coe_toNNReal _ pθ.le, smul_eq_mul] at this ⊢; linarith
  simp only [Pi.smul_apply, NNReal.smul_def, Real.coe_toNNReal _ pθ.le, smul_eq_mul] at k
  have := (bdd_and_nonneg_of_mem_defects hd).1
  grw [Weight.map_add, Weight.const_mul, cost_mean_lengthDefect_eq_sub_length, ← lf, md] at k
  have w : 8 * C * δ ≤ θ := le_of_mul_le_mul_left (by linarith) pC
  rw [show C * (θ - θ * (1 - σ / (32 * C)) + θ * (5 * (ξ * 12⁻¹))) = θ * (σ / 32 + 5 / 12 * C * ξ) by field_simp; ring] at k
  exact (div_le_iff₀ (by positivity)).2 (le_of_mul_le_mul_left (by linear_combination 16 * k + 2 * σ * w + θ / 2 * small + 76 / 3 * θ * C * pξ.le) pσ)

end SteinbergForms.Canonical.Share
