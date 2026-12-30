import Gln.GaussianModel.SteinbergForms.Lamination.Cells.CellKernels
import Gln.GaussianModel.SteinbergForms.Lamination.Cells.LagrangeInterpolation

noncomputable section
namespace SteinbergForms.Lam
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Filter Topology MeasureTheory Function Set
open SteinbergRankThree (AdicField)
open scoped NNReal Pointwise
variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {z : Hs₂}
open SteinbergForms.Lam.Lists

theorem Cells.exists_small_of_order {R} (r : z ∈ region Hs₂ R) (A t : ℝ) : ∃ C : ℕ, ∀ (i : σ) 𝕜, ∀ f ∈ Sec 𝕜 (region Hs₂ (R + 1)) fun _ => size A i,
    taylorPoly (C * σ.N i) z f = 0 → ∀ y ∈ region Hs₂ R, ‖f y‖₊ ≤ size t i := by
  have p := ell_pos
  obtain ⟨C, h⟩ := small_of_taylor r
  obtain ⟨a, u⟩ := exists_nat_ge A
  obtain ⟨c, v⟩ := exists_nat_ge (-t)
  refine ⟨C * (a + c), fun i 𝕜 f b e y o => ?_⟩
  have k := isFn_natCast (P := Hs₂) (𝕜 := 𝕜) (ℓ ^ (a * σ.N i))
  have h := h 𝕜 ((a + c) * σ.N i) ((fun _ => ((ℓ ^ (a * σ.N i) : ℕ) : Cl)) * f) ⟨k.mul b.1, fun y o => by
    grw [Pi.mul_apply, nnnorm_mul, show _ ≤ size A i from b.2 y o, u, size_natCast]; simp [inv_mul_le_one]⟩
    (fun d l => by rw [k.taylor_mul b.1, taylor_const, MvPowerSeries.coeff_C_mul, taylorPoly_eq_zero.1 e d (by rwa [mul_assoc])]; simp) y o
  grw [← neg_le.1 v, size_neg, size_natCast]
  refine le_of_mul_le_mul_left (a := ((ℓ : ℝ≥0) ^ (a * σ.N i))⁻¹) ?_ (by positivity)
  simpa [add_mul, pow_add] using h

theorem eq_zero_of_jetsOn {L : Cuts K Hs₂ LeafGroup} {Z s} (o : MeasurableSet Z) (h : ∀ t, jetsOn L Z z {fun _ => t} s = 0) : L.only Z s = 0 := by
  classical
  obtain ⟨R, r⟩ := exists_region z
  obtain ⟨b, l⟩ := exists_le (only_univ_cut o s)
  have w := (isMetric_stair (σ := σ) (H := LeafGroup) (P := Hs₂) b).1
  obtain ⟨A, up⟩ := w.le (R + 1) 1
  refine Jets.eq_zero_of_bdd r fun t => ?_
  obtain ⟨C, small⟩ := Cells.exists_small_of_order (σ := σ) r A t
  have op := isOper_taylorPoly (σ := σ) (.const_mul .N C) z
  have e : L.app (fun i => taylorPoly (C * σ.N i) z) (L.only Z s) = 0 := by
    have k := Cells.isOper_stair (σ := σ) {fun _ => (C + 1 : ℝ)} z
    rw [← Jets.app_congr (op.comp k) op, Jets.app_comp op k, Module.End.mul_apply, ← only_app _ k, ← jetsOn_apply, h, map_zero]
    filter_upwards [eventually_mul_lt_exponent (σ := σ) (lt_add_one (C : ℝ))] with i l f _
    rw [← expand_low, Cells.expand_expand, Finset.inter_eq_left.2 fun d h => mem_staircaseJets.2 ⟨_, Finset.mem_singleton_self _, fun j => ?_⟩]
    exact (Finset.single_le_sum (by simp) (Finset.mem_univ j)).trans_lt ((Cells.sum_orders d).trans_lt ((mem_lowJets.1 h).trans (mod_cast l)))
  refine Le.bdd (ρ := fun i g y => if y ∈ region Hs₂ R then size t i else stair b i g y) ?_ (.of_forall fun _ _ _ _ k => (ite_eq_left k).le)
  refine (Models.var (L := L) ()).le (s := fun _ => L.only Z s) (fun _ => w) (fun _ => l) ?_
  filter_upwards [((Models.var (L := L) ()).app op).null (s := fun _ => L.only Z s) e fun _ => stair b, Coef.eventually_has z] with 𝕜 null has
  filter_upwards [null, shadow_obeys ..] with x null ⟨_, _, bound⟩ R' ε q
  filter_upwards [null (R + 1) A, null R t, up, bound () R', bound () (R + 1)] with i a c up b' b y k
  refine le_mul_of_one_le_of_le (one_le_size.2 q.le) ?_
  split_ifs with g
  swap; exact b'.2 y k
  have lin := isLinear_taylorPoly has (C * σ.N i)
  have := small i 𝕜 _ (sub_mem (Sec_mono le_rfl up b) ⟨lin.isFn b.1, a⟩) (by simp [lin.sub b.1 (lin.isFn b.1)]) y g
  simpa using (IsUltrametricDist.nnnorm_add_le_max ..).trans (max_le (c y g) this)

theorem exists_place_mem {W : Set LeafGroup} (o : IsOpen W) (n : W.Nonempty) (x : Point) : ∃ g ∈ W, ∃ z, place g z = x := by
  obtain ⟨g, z, rfl⟩ := exists_place x
  obtain ⟨γ, i, -⟩ := (IsLamination.cocompact (P := Hs₂) (Γ := Γ) o n).choose_spec g z
  exact ⟨_, i, _, place_smul γ g z⟩

theorem iInf_cellKer_eq_bot (L : Label K Hs₂ Γ LeafGroup) {ψ : Cell 𝔾} (ne : ψ ≠ 0) (j x) : L.sections j ⊓ ⨅ c : ℝ, cellKer L.toCuts x (c • ψ : Cell 𝔾) = ⊥ := by
  obtain ⟨u, a, p⟩ : ∃ (u : Gd) (a : Width), (u, a) ∈ ψ := Cell.ne_zero.1 ne
  obtain ⟨g, w, z, e⟩ := exists_place_mem L.isOpen_window L.nonempty (u • x)
  have o : IsOpen {k | (onLeaf (LeafGroup.toTranslationGroup g * u) k, a) ∈ ψ} := ψ.isOpen.preimage ((continuous_onLeaf _).prodMk continuous_const)
  refine (Submodule.eq_bot_iff _).2 fun s h => Label.eq_zero_of_only h.1 o ⟨g, by simpa [onLeaf], w⟩ (eq_zero_of_jetsOn (z := z) o.measurableSet fun t => ?_)
  obtain ⟨c, q, l⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun j => eventually_ge_atTop (t / a j))).exists
  refine (only_mem_pointIdeal o.measurableSet).1 (boxIdeal_anti (t := c • a) (fun _ _ => gap_le_one ..) (fun j => (div_le_iff₀ (Cell.pos p j)).1 (l j)) ?_)
  exact mem_cellKer.1 ((Submodule.mem_iInf _).1 h.2 c) (LeafGroup.toTranslationGroup g * u) z (by rw [mul_smul, ← e, place, smul_inv_smul]) _ _ o.measurableSet
    fun _ k => (Cell.mul_mem_scale (t := fun _ => c) fun _ => q).2 k

end SteinbergForms.Lam
