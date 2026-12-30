import Gln.GaussianModel.SteinbergRankThree.Lamination.Cells.Kernel
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.CanonicalBundle
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.ThreeCircles

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Filter Topology Function Set Cuts MulOpposite
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {Z W : Set G}

theorem exists_small_of_order (R : ℕ) : ∃ C : ℕ, ∀ z ∈ region Hs R, ∀ 𝕜 (n : ℕ), ∀ f ∈ Sec 𝕜 (region Hs (R + 1)) (canon · ^ n),
    taylorPoly (C * n) z f = 0 → ∀ y ∈ region Hs R, ‖f y‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ n * canon y ^ n := by
  have p := ell_pos
  obtain ⟨C, h⟩ := small_of_taylor_uniform Hs R
  obtain ⟨A, a⟩ : ∃ A : ℕ, ∀ y ∈ region Hs (R + 1), height y ^ 3 ≤ ℓ ^ A := ⟨(R + 1) * 3, fun y m => by grw [mem_region_iff_height.1 m, pow_mul]⟩
  refine ⟨C * (A + (1 + A)), fun z m 𝕜 n f b e y o => ?_⟩
  have k := isFn_natCast (P := Hs) (𝕜 := 𝕜) ((ℓ ^ A) ^ n)
  have h := h z m 𝕜 ((A + (1 + A)) * n) ((fun _ => (((ℓ ^ A) ^ n : ℕ) : Cl)) * f) ⟨k.mul b.1, fun y m => by
    grw [Pi.mul_apply, nnnorm_mul, show _ ≤ canon y ^ n from b.2 y m, canon_le, a y m]; simp [inv_mul_le_one]⟩
    (fun d l => by rw [k.taylor_mul b.1, taylor_const, MvPowerSeries.coeff_C_mul, taylorPoly_eq_zero.1 e d (by rwa [mul_assoc])]; simp) y o
  have c := inv_le_of_inv_le₀ (canon_pos y) ((inv_canon_le y).trans (a y (region_mono R.le_succ o)))
  grw [← c]
  refine le_of_mul_le_mul_left (a := ((ℓ ^ A : ℝ≥0) ^ n)⁻¹) ?_ (by positivity)
  simpa [pow_mul, pow_add, mul_pow] using h

variable (K) in
theorem exists_jetsOn_injective (o : IsOpen Z) (n : Z.Nonempty) : ∀ᶠ R in atTop, ∃ C : ℕ, ∀ L : Label K Hs Γ G, Z ⊆ L.window → ∀ w > 0,
    ∀ z ∈ region Hs R, ∀ s ∈ L.sections (canonical w), L.jetsOn Z z (C * w) s = 0 → s = 0 := by
  classical
  obtain ⟨R₀, cover⟩ := IsLamination.cocompact (P := Hs) (Γ := Γ) o n
  filter_upwards [eventually_ge_atTop R₀] with R big
  obtain ⟨C, small⟩ := exists_small_of_order R
  refine ⟨C, fun L sub w p z r => ?_⟩
  have step (s) (m : s ∈ L.sections (canonical w)) (e : L.jetsOn Z z (C * w) s = 0) (b : L.Le s (metric w)) :
      L.Le s fun i g z => size (-(w / 2)) i * metric w i g z := by
    let c (y) := if y ∈ region Hs R then (ℓ : ℝ≥0)⁻¹ else 1
    have : IsWeight fun (_ : σ) (_ : G) => c := .of_bounded fun _ => ⟨_, fun _ _ => ite_le_sup ..⟩
    refine L.le_of_fundamental (τ := fun i g y => (if g ∈ Z then c y ^ expo w i else 1) * metric w i g y) m
      ((IsMetric.size _).mul (isMetric_metric w)) ((keeps_metric w).mul_left (.const _))
      (((this.power (.expo w)).ite o.measurableSet (.const 1)).mul (isMetric_metric w).1) ?_ (F := Z ×ˢ region Hs R) (prod_mono_left sub)
      (fun g z => (cover g z).imp fun _ h => ⟨h.1, region_mono big h.2⟩) ?_
    swap
    · filter_upwards [inv_pow_exponent_le_size (σ := σ) (s := w) (t := -(w / 2)) (by linarith)] with i l q m
      simp only [c, m.1, m.2, ite_true]; gcongr
    refine (Models.var (L := L.toCuts) ()).le (s := fun _ => s) (fun _ => (isMetric_metric w).1) (fun _ => b) ?_
    filter_upwards [(((Models.var ()).app (isOper_taylorPoly (.expo (C * w)) z)).only o.measurableSet).null (s := fun _ => s) e fun _ => metric w,
      Coef.eventually_has z] with 𝕜 null has
    filter_upwards [null, shadow_obeys ..] with x null ⟨_, _, bound⟩ R' ε q
    have l := inv_le_one_of_one_le₀ one_lt_ell.le
    obtain ⟨t, low⟩ := (((IsMetric.const (inv_pos.2 ell_pos)).power (.expo w)).mul (isMetric_metric (σ := σ) w)).ge (R + 1) 1
    filter_upwards [null (R + 1) t, low, bound () R', bound () (R + 1), eventually_exponent_nat_mul C w] with i null low b' b e y m
    refine le_mul_of_one_le_of_le (one_le_size.2 q.le) ?_
    unfold c; split_ifs with g k
    rotate_left; iterate 2 simpa using b'.2 y m
    simp only [g, ite_true, e] at null
    have lin := isLinear_taylorPoly has (C * expo w i)
    have a (y m) := (null y m).trans (low y m)
    have := small z r 𝕜 _ _ (sub_mem b ⟨lin.isFn b.1, fun y m => (a y m).trans (mul_le_of_le_one_left' (pow_le_one' l _))⟩)
      (by simp [lin.sub b.1 (lin.isFn b.1)]) y k
    simpa [metric] using (IsUltrametricDist.nnnorm_add_le_max ..).trans (max_le (a y (region_mono R.le_succ k)) this)
  intro s m e
  obtain ⟨t, b⟩ := L.exists_le_of_mem m (isMetric_metric w) (keeps_metric w)
  have (n : ℕ) : L.Le s fun i g z => size (t - n * (w / 2)) i * metric w i g z := by
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [Nat.cast_succ, add_one_mul, ← sub_sub]; generalize t - n * (w / 2) = t at ih ⊢
      have := step (op (dilate K (-t)) • s) (Submodule.smul_mem _ _ m) (by rw [map_smul, e, smul_zero])
        (by simpa [size_neg] using (le_dilate (t := -t)).2 ih)
      exact (le_dilate (t := -t)).1 (by simpa [sub_eq_add_neg, size_add, size_neg, mul_assoc] using this)
  refine eq_zero_of_le (isMetric_metric w).1 fun t' => ?_
  obtain ⟨n, l⟩ := exists_nat_ge ((t - t') / (w / 2))
  exact (this n).trans fun i g z => by dsimp only; gcongr; linarith [(div_le_iff₀ (half_pos p)).1 l]

variable (K) in
theorem exists_cellKer_eq_bot (o : IsOpen W) (n : W.Nonempty) {ψ : Profile 𝔾} (ne : ψ ≠ 0) : ∃ s : ℝ, ∀ L : Label K Hs Γ G, L.window = W → ∀ w > 0, ∀ x,
    L.sections (canonical w) ⊓ L.cellKer x ⇑((s * w) • ψ) = ⊥ := by
  obtain ⟨u, p⟩ := DFunLike.ne_iff.1 ne
  have p : 0 < ψ u := Divisor.apply_pos.2 p
  obtain ⟨g, m⟩ := n
  have c := G.isOpenEmbedding_toGt.continuous
  have := (Continuous.tendsto' (f := fun q : G × G => ψ (onLeaf (G.toGt q.1 * u) q.2)) (ψ.continuous.comp (by unfold onLeaf; fun_prop)) (g, g) (ψ u)
    (by simp [onLeaf])).eventually_const_le (half_lt_self p)
  obtain ⟨Z, ⟨a, b⟩, h⟩ := ((nhds_basis_opens g).prod_self).eventually_iff.1 (nhds_prod_eq (x := g) (y := g) ▸ this)
  obtain ⟨R₀, cover⟩ := IsLamination.cocompact (P := Hs) (Γ := Γ) (b.inter o) ⟨g, a, m⟩
  obtain ⟨R, ⟨C, inj⟩, l⟩ := ((exists_jetsOn_injective K (b.inter o) ⟨g, a, m⟩).and (eventually_ge_atTop R₀)).exists
  refine ⟨C / (ψ u / 2), fun L e w q x => (Submodule.eq_bot_iff _).2 fun s m => ?_⟩
  obtain ⟨g, z, f⟩ := exists_place (u • x)
  obtain ⟨γ, i, j⟩ := cover g z
  refine inj L (e ▸ inter_subset_right) w q _ (region_mono l j) s m.1 (mem_cellKer.1 m.2 (G.toGt (γ • g) * u) _ ?_ _ _ (b.inter o).measurableSet fun g' k => ?_)
  · rw [mul_smul, ← f, ← place_smul γ, place, smul_inv_smul]
  · rw [Divisor.smul_apply, max_eq_left (by positivity)]
    exact le_of_eq_of_le (by field_simp) (mul_le_mul_of_nonneg_left (h (mk_mem_prod i.1 k.1)) (by positivity))

end SteinbergRankThree.Lam
