import Gln.GaussianModel.SteinbergForms.Frames.Wronskians.StarDimension.SpanningCount
import Gln.GaussianModel.SteinbergForms.Frames.Wronskians.StarDimension.Dimension
import Gln.GaussianModel.SteinbergForms.Frames.Wronskians.DecayingTerm
import Gln.GaussianModel.SteinbergForms.Frames.Wronskians.DimensionCount
import Gln.GaussianModel.SteinbergForms.Frames.Wronskians.PlateauBoxes
import Gln.GaussianModel.SteinbergForms.Variety.Stars.ThinCellJets

noncomputable section
namespace SteinbergForms.Lam.Wronskian
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Function Filter Topology MeasureTheory SteinbergForms.Lam.Lists
open SteinbergRankThree (AdicField Bop Jet monomialAt)
open SteinbergRankThree.Lam.Wronskian (Fills decays_only)
open MvPowerSeries (coeff)
open scoped NNReal
open Finset Lin.Sub
open scoped Pointwise
variable [Datum] {h : ℝ}

theorem eventually_spanning (z : 0 < h) : ∀ᶠ n : ℕ in atTop, ∀ σ {w : Option (Fin n) → Width} {p : Width}, (∀ b, (w b).Pos) → p.Pos → ∀ᶠ ε in 𝓝[>] 0,
    ∀ t : Option (Fin n) → _, (∀ b ≠ none, t b = {p}) → Sharp.Spanning σ w (∑ b, w b + (n * (1 / (m + 1) + h)) • p) none t ε := by
  classical
  obtain ⟨C, c, R, H⟩ := exists_span_sharp (𝔪 := m) 𝔾.m_pos.ne' chi_pos spans_chi
  obtain ⟨k, pos, small⟩ := exists_pos_mul_lt z (C * 3)
  obtain ⟨⟨M, H⟩, Δ, v⟩ := And.intro (H k pos) (exists_finset_units R)
  filter_upwards [eventually_ge_atTop M, eventually_ge_atTop 1] with n many one σ w p W P
  replace one : (1 : ℝ) ≤ n := mod_cast one
  have Q (e) : 0 < 3 * k * n * p e := mul_pos (by positivity) (P e)
  filter_upwards [self_mem_nhdsWithin, eventually_all.2 fun e => eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (Q e))] with ε (u : 0 < ε) deep t T
  refine ⟨Δ⁻¹, (H ε u).mono fun 𝕜 ⟨n₀, H⟩ => ?_⟩
  have χ := chi_pos
  have lim := ((tendsto_finsetProd univ fun e _ => ((((tendsto_finsetSum univ fun b _ => tendsto_exponent_div (σ := σ) (W b e).le).add
    (((tendsto_exponent_div (P e).le).const_mul (n : ℝ)).div_const (m + 1))).add ((tendsto_exponent_div (Q e).le).const_mul C)).pow m).const_mul (chi + ε)).mul
      (Lists.tendsto_card none t)).eventually_le_const (u := Sharp.sharpRank (∑ b, w b + (n * (1 / (m + 1) + h)) • p) none t ε) (lt_add_of_le_of_pos (by
    refine mul_le_mul_of_nonneg_right (prod_le_prod₀ (fun e _ => ?_) fun e _ => ?_) (prod_nonneg fun _ _ => div_nonneg (mass_nonneg ..) (sq_nonneg _)) <;>
      have := sum_nonneg fun b (_ : b ∈ univ) => (W b e).le <;> have := P e
    · positivity
    gcongr _ * ?_ ^ _
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; grw [← small]; exact le_of_eq (by ring)) u)
  filter_upwards [lim, eventually_all.2 fun e => (tendsto_exponent_atTop (σ := σ) (W none e)).eventually_ge_atTop n₀, eventually_all.2 fun e => scaledExponent_pos (P e),
    eventually_all.2 fun e => scaledExponent_mono (deep e), eventually_all.2 fun e => (((tendsto_exponent_div (σ := σ) (P e).le).const_mul (k * (n + 1))).add
      ((tendsto_const_div_atTop_nhds_zero_nat (m + 1 : ℝ)).comp σ.tendsto_N)).eventually_lt (tendsto_exponent_div (Q e).le)
        (by nlinarith [mul_pos pos (P e)])] with i lim big thick deep slack
  have N := σ.N_pos i
  have E : boxJets m (fun e => Option.elim' 0 fun _ => expo (p e) i - 1) = ord none t i := congrArg piJets <| funext fun b => by
    cases b
    · ext d; simp [mem_lowJets (P := Hs m), Finsupp.degree_eq_zero_iff, Finsupp.ext_iff, Finsupp.split_apply, Sigma.forall, -Fin.forall_fin_two]
    · simp [T, staircaseJets, Nat.sub_add_cancel (thick _)]
  obtain ⟨S, f, few, H⟩ := H _ (by simp; omega) (widthExponents w i) none _ (fun e => expo (p e) i) _ _ (E ▸ isRooted_ord none t i)
    (fun e => (big e).trans (single_le_sum_of_canonicallyOrdered (f := (widthExponents w i · e)) (mem_univ none))) deep (fun e => Option.rec (by simp) (by simp)) fun e => by
      have := (slack e).le
      rwa [comp_apply, ← mul_div_assoc, ← add_div, div_le_div_iff_of_pos_right (by positivity), ← Nat.cast_succ, ← Fintype.card_fin n, Nat.succ_eq_add_one,
        ← Fintype.card_option, Fintype.card_fin] at this
  rw [E] at few H
  refine ⟨S, ⟨f, few.trans ?_⟩, fun δ f k b => H _ (isFn_pull k _ _) fun x r y => ?_⟩
  · grw [← lim, mul_assoc (∏ _, _), div_mul_cancel₀ _ (by positivity), mul_comm (#(ord none t i) : ℝ), ← mul_assoc (∏ _, _), pow_card_pi, ← prod_mul_distrib]
    refine mul_le_mul_of_nonneg_right (prod_le_prod₀ (fun _ _ => by positivity) fun e _ => ?_) (by positivity)
    rw [Fintype.card_fin, mul_assoc (chi + ε), ← mul_pow]; gcongr _ * ?_ ^ _
    grw [show ∑ b, Option.elim' 0 (fun _ : Fin n => expo (p e) i - 1) b ≤ n * expo (p e) i by simpa using Nat.mul_le_mul_left n (Nat.sub_le ..)]
    apply le_of_eq; push_cast [← sum_div, widthExponents]; field_simp
  · obtain ⟨η, k, y⟩ := v x r y
    exact ⟨_, y, fun z r => by
      simpa only [pull_pull, Lists.jets, comp_def, Pi.mul_def (M := fun _ : Option (Fin n) => LocalGL₂), map_mul, map_inv] using b η⁻¹ (inv_mem_inv k) z r⟩

theorem jointKer_le {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {J : Type} [Fintype J] {L : Cuts K (Option J → Hs₂) (Option J → LeafGroup)}
    {A : Option J → Cell 𝔾} {E : J → Set Gd} {p : Width} (z : p.Pos) (l : ∀ (a : J) j, (A none).peak j + (A a).peak j < p j)
    (s : ∀ a : J, ∀ u ∈ (A a).supp, ∀ v ∈ (A none).supp, u / v ∈ E a) (x) : (jointKer L ray fun a => E a ×ˢ {p}) ≤ cellsKer L (fun _ => x) A :=
  fun f k => mem_cellsKer.2 fun δ τ Z y c => by
    obtain rfl | ⟨g, u⟩ := Z.eq_empty_or_nonempty
    · simp
    simp only [jointKer, Submodule.mem_iInf] at k
    refine ray_le (δ := fun a : J => δ a / δ none) z (fun a => by simp [← mul_smul])
      (fun a j => (add_le_add (Cell.le_peak (c g u _) j) (Cell.le_peak (c g u _) j)).trans_lt (l a j)) (k _ _ Z y fun g u a => ⟨?_, rfl⟩)
    refine Set.mem_of_eq_of_mem (y := shift x.1 (g a) (δ a) / shift x.1 (g none) (δ none)) ?_ (s a _ (Cell.mem_supp (c g u _)) _ (Cell.mem_supp (c g u _)))
    simp [Edge.addr, ray, shift, div_eq_mul_inv, mul_assoc]

theorem eventually_sharp (z : 0 < h) : ∀ᶠ n : ℕ in atTop, ∀ {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] (T : DisjointFramings K (Option (Fin n)))
    {A : Option (Fin n) → Cell 𝔾} {E : Set Gd} {p q : Width}, IsCompact E → p.Pos → (∀ (a : Fin n) j, (A none).peak j + (A a).peak j < p j) → (∀ j, p j < q j) →
      (∀ a : Fin n, ∀ u ∈ (A a).supp, ∀ v ∈ (A none).supp, u / v ∈ E) → exc (⨅ a, (T a).frame.space) (⨅ x, ⨆ a, (T a).frame.K x (A a)) ≤
        (∏ a, (T a).frame.unit) * 𝔾.vol (∑ a, (T a).frame.width + (n * (rate / (m + 1) + h)) • q) * (volume.real E * 𝔾.vol q) ^ n := by
  have r := rate_pos
  filter_upwards [eventually_spanning (div_pos z r)] with n H σ K _ _ _ T A E p q c P thin l sub
  have Q : q.Pos := fun j => (P j).trans (l j)
  have X : 0 ≤ ∑ b, (T b).w + (n * (1 / (m + 1) + h / rate)) • q := add_nonneg (sum_nonneg fun b _ => (T b).pos.le) (smul_nonneg (by positivity) Q.le)
  have d := Sharp.dim_star_le T.label (o := none) (ψ := fun _ => Lists.plateau (G := 𝔾) E q) (.pi fun b => keeps_metric (T b).w) X
    (fun _ => .plateau c.measurableSet c le_rfl q) ((H σ (fun b => (T b).pos) Q).mono fun ε H u k => H _ fun b n =>
      (k b n).subset_singleton_iff.1 fun _ k => mem_singleton.2 (mem_plateau.1 k).2)
  replace d := ENNReal.toReal_le_of_le_ofReal (mul_nonneg (mul_nonneg (mul_nonneg T.label.unit_pos.le (by have := haarRatio_pos; positivity))
    (𝔾.vol_nonneg (smul_nonneg r.le X))) (prod_nonneg fun _ _ => staircaseArea_nonneg _)) d
  rw [← inf_top_eq (T.label.sections _)] at d
  refine le_trans (excess_mono₃ (T.source.sub_top.trans T.space_eq).ge (le_iInf fun x => ?_)) (((T.source.excess_sub_eq_realModuleDim ..).trans_le d).trans_eq ?_)
  · obtain ⟨g, y, rfl⟩ := exists_place x
    refine (T.source.sub_mono ((Lists.starKer_le _ ?_).trans (jointKer_le (E := fun _ => E) P thin sub (g, y)))).trans ((sub_cellsKer ..).trans_le inf_le_right)
    rintro _ u _ ⟨k, rfl⟩; exact mem_staircaseSet.2 ⟨P, q, mem_plateau.2 ⟨k, rfl⟩, l⟩
  congr 2
  · rw [show T.label.unit = ∏ b, (T b).label.unit from rfl]
    simp only [Framing.frame_unit, Lam.cellUnit, mul_div_assoc, prod_mul_distrib, prod_const, card_univ]
  · rw [smul_add, smul_sum, smul_smul]; congr 3; field_simp
  · simp [staircaseArea_plateau (G := 𝔾) c.measurableSet Q.le]

open SteinbergForms.Stars in
theorem eventually_upper (z : 0 < h) : ∀ᶠ n : ℕ in atTop, ∀ {t : Width} {s s' : ℝ}, t.Pos → 0 < s → 0 < s' → ∀ᶠ ψ in 𝔾.plateau t, ∀ᶠ α : Cell 𝔾 in 𝔾.thin,
    ∀ {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] (T : DisjointFramings K (Option (Fin n))) {u : Width}, u.Pos →
      (∀ a, (T a).frame.width = u * Option.elim' (s' • t) (fun _ => s • t) a) → letI A (a) := u • Option.elim' α (fun _ => ψ) a
        exc (spaces (T · |>.frame)) (⨅ x, kernels (T · |>.frame) A x) ≤
          𝔾.vol ((n * (s + rate / (m + 1) + h) + s') • t) / α.area * Stars.jets (T · |>.frame) A := by
  filter_upwards [eventually_sharp (half_pos z), eventually_gt_atTop 0] with n H n0 t s s' p a b
  have r := rate_pos; have v := 𝔾.vol_pos p
  obtain ⟨c, one, close⟩ := ((show Continuous fun c : ℝ => 𝔾.vol ((n * (s + (rate / (m + 1) + h / 2) * c) + s') • t) * (c ^ (2 * 𝔾.m) * c) ^ n by fun_prop).tendsto 1
    |>.eventually_le_const (u := 𝔾.vol ((n * (s + rate / (m + 1) + h) + s') • t)) (by
      simp only [one_pow, mul_one, 𝔾.vol_smul, ← add_assoc]; have := 𝔾.m_pos; gcongr; linarith)).exists_gt
  filter_upwards [SteinbergForms.Wronskian.plateau_outer p one, plateau_peak p] with ψ ⟨E, k, area, near⟩ peak
  filter_upwards [near, Cell.thin_ne_zero, Cell.thin_peak_le (p.smul (div_pos (sub_pos.2 one) three_pos))] with α near ne thin σ K _ _ _ T u q w
  have := 𝔾.vol_pos q; have := Cell.area_pos.2 ne; have := prod_pos (s := univ) fun a _ => (T a).frame.unit_pos
  simp only [spaces, kernels, inf_univ_eq_iInf, sup_univ_eq_iSup]
  refine (H T (q := u * c • t) k (q.mul (p.smul (show 0 < (1 + c) / 2 by positivity))) (fun _ j => ?_) (fun j => ?_)
    fun _ => by simpa only [Cell.supp_scale q, Option.elim'] using near).trans ?_
  · simp only [Cell.peak_scale q, Option.elim', peak, Pi.mul_apply, ← mul_add]
    exact mul_lt_mul_of_pos_left (by have := thin j; dsimp at this ⊢; nlinarith [p j]) (q j)
  · exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right (by linarith) (p j)) (q j)
  rw [show ∑ a, (T a).frame.width + (n * (rate / (m + 1) + h / 2)) • (u * c • t) = u * (n * (s + (rate / (m + 1) + h / 2) * c) + s') • t by
    simp only [w]; ext; simp; ring, 𝔾.vol_mul, 𝔾.vol_mul, 𝔾.vol_smul c, mul_left_comm (volume.real E), mul_left_comm (volume.real E)]
  have := 𝔾.vol_pos (p.smul (c := n * (s + (rate / (m + 1) + h / 2) * c) + s') (by positivity)); have := ψ.area_nonneg
  simp only [Stars.jets, prod_mul_distrib]
  generalize ∏ a, (T a).frame.unit = x at *
  simp only [Cell.area_scale q, Fintype.prod_option, Option.elim', Fin.prod_const]
  grw [area, ← close]; apply le_of_eq; field_simp; ring

end SteinbergForms.Lam.Wronskian
