import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.Nodes.Functionals
import Gln.GaussianModel.SteinbergRankThree.Labels.Leaves.HermiteGrid

noncomputable section

namespace SteinbergRankThree.Rotations
open Maass Half Lam Filter Set IsUltrametricDist
open scoped NNReal

variable [Datum] {σ : Scale} {𝕜 : Coef} {p : Hs} {ρ n : ℕ} {η t : ℝ}

theorem inv_ell_pow_le {a b : ℕ} (h : a ≤ b) : (ℓ : ℝ≥0)⁻¹ ^ b ≤ (ℓ : ℝ≥0)⁻¹ ^ a := pow_le_pow_of_le_one zero_le (inv_le_one_of_one_le₀ one_lt_ell.le) h

theorem exists_depth {c : σ → ℕ} (h : IsCount c) (pos : 0 < η) (M) :
    ∃ m > 0, ∀ᶠ i in σ.𝒰, (ℓ : ℝ≥0) ^ c i * (ℓ : ℝ≥0)⁻¹ ^ (m * expo η i) ≤ size M i := by
  obtain ⟨t, h⟩ := h.pow_le_size ℓ
  obtain ⟨m, l⟩ := exists_nat_gt ((t - M) / η)
  rw [div_lt_iff₀ pos] at l
  refine ⟨m + 1, m.succ_pos, ?_⟩
  filter_upwards [h, eventually_exponent_nat_mul (m + 1) η, inv_pow_exponent_le_size (s := (m + 1 : ℕ) * η) (t := M - t) (by push_cast; linarith)] with i a b c
  grw [a, ← b, c, ← size_add, add_sub_cancel]

theorem coeff_monomial_quad (x y : Quad) (a e) : (taylor y (monomialAt x a)).coeff e = monomialAt x (a - e) y * (∏ j, (a j).choose (e j) : ℕ) := by
  rw [Hermite.coeff_monomialAt, Finset.prod_mul_distrib, Nat.cast_prod]; rfl

theorem Trial.expand (X : Trial p ρ) {x y : Quad} {m} (pos : 0 < m) (hx : x ∈ disc 0 ((ℓ : ℝ≥0)⁻¹ ^ (ρ + 1)))
    (hy : y ∈ disc x ((ℓ : ℝ≥0)⁻¹ ^ (2 * (ρ + 1 + m)))) {e : Var Quad →₀ ℕ} (l : 2 * e.degree ≤ n) :
    ‖(taylor y X.F).coeff e - ∑ a : Jet Quad n, (taylor y (monomialAt x a.1)).coeff e * jetOf n x X.F a‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ (m * n) := by
  have mem : x ∈ region Quad 0 := Quad.mem_region.2 fun j => by simpa using (hx j).trans (inv_ell_pow_le (Nat.zero_le _))
  obtain ⟨B, b⟩ := X.isFn.exists_bound
  have s := Hermite.hasSum_coeff X.isFn (fun z k => NNReal.coe_le_coe.2 (b 0 z k)) mem (disc_mono (inv_ell_pow_le (by omega)) hy) e
  have c := (X.isFn.cauchy (inv_pow_mul_height_lt mem ρ.succ_pos)).1 fun z k => X.le z (disc_trans k hx)
  replace s := (Finset.univ.map ⟨Jet.exp (P := Quad) (n := n), Jet.exp_injective⟩).hasSum_iff_compl.1 s
  simp only [Finset.sum_map, mul_comm (MvPowerSeries.coeff _ (taylor x X.F))] at s
  refine nnnorm_le_of_hasSum s fun ⟨a, k⟩ => ?_
  have k : n ≤ a.degree := not_lt.1 fun h => k (Finset.mem_map.2 ⟨⟨a, h⟩, Finset.mem_univ _, rfl⟩)
  have d : a.degree ≤ (a - e).degree + e.degree := map_add Finsupp.degree (a - e) e ▸ Finsupp.degree_mono le_tsub_add
  grw [coeff_monomial_quad, mul_right_comm, nnnorm_mul, nnnorm_natCast_le_one, mul_one, mul_comm]
  refine (nnnorm_monomial_le hy _ _).trans ?_
  grw [← pow_mul, inv_ell_pow_le (show (ρ + 1) * a.degree + m * n ≤ 2 * (ρ + 1 + m) * (a - e).degree by nlinarith), pow_add, pow_mul, ← mul_assoc, c, one_mul]

namespace Reach

theorem limit (hp : 𝕜.Has p) (pos : 0 < η) {y : Hs → Quad} (hy : IsFn 𝕜 y)
    (h : ∀ ε > 0, ∃ δ, Stays p ρ δ ∧ ∀ x : Trial p ρ, y x.w ∈ disc (.chart p (unitMat δ • p, unitMat δ • x.w)) ε) :
    Reach η 1 (jets (σ := σ) (p := p) (ρ := ρ) (expo (η / 2)) y Trial.F) := fun M => by
  obtain ⟨m, m0, hm⟩ := exists_depth (σ := σ) (.const 0) pos M
  obtain ⟨δ, s, h⟩ := h ((ℓ : ℝ≥0)⁻¹ ^ (2 * (ρ + 1 + m))) (pow_pos (inv_pos.2 ell_pos) _)
  let x (w : Hs) := Quad.chart p (unitMat δ • p, unitMat δ • w)
  have f (j) := ((isFn_coord j).comp (Hs.isFn_smul isFn_id (unitMat δ))).sub (isFn_const (hp j))
  have hx : IsFn 𝕜 x := Quad.isFn (Sum.rec (fun j => (f j).comp (isFn_point hp)) f)
  obtain ⟨c, g⟩ := exists_grows_monomialAt hx hy
  refine ⟨{δ}, le_rfl, 𝕜, _, (IsCount.expo η).const_mul c, ?_⟩
  filter_upwards [hm, scaledExponent_add (half_pos pos).le (half_pos pos).le] with i hm e
  rw [add_halves] at e
  refine forall_mem_range.2 fun d => ⟨Jet Quad (expo η i), inferInstance, fun a w => (taylor (y w) (monomialAt (x w) a.1)).coeff d.1, _, fun a => ?_,
    fun a => ⟨δ, by simp, s, a, rfl⟩, fun X => ?_⟩
  · simp only [coeff_monomial_quad]
    exact ((g _).mul (.natCast _)).mono le_rfl (Nat.mul_le_mul_left c ((Finsupp.degree_mono tsub_le_self).trans a.2.le))
  · exact (X.expand m0 (disc_mono (inv_ell_pow_le (by omega)) (Quad.chart_mem (s _ mem_disc_self) (s _ X.near))) (h X)
      (by have := d.2; omega)).trans (by simpa using hm)

theorem grid (hp : p ∈ region Hs ρ) (pos : 0 < η) (l : t ≤ n * (η / 10)) {G : Trial p ρ → Quad → Cl} (hG : ∀ x, ∃ 𝕜, G x ∈ Sec 𝕜 (region Quad 0) 1)
    (h : ∀ b : _ → ℕ, Reach η 1 (jets (σ := σ) (expo (η / 2)) (fun _ => ⟨(b ·)⟩) G)) :
    Reach η ((n + 1) ^ 4) (jets (σ := σ) (expo t) (fun _ => 0) G) := of_nearly hp fun M => by
  have pos' : 0 < η / 10 := by positivity
  obtain ⟨m, m0, hm⟩ := exists_depth (σ := σ) (.expo t) pos' M
  let y (b : Box Quad (n + 1)) : Quad := ⟨fun j => (ℓ ^ (0 + 1 + m) * Box.equiv b j : ℕ)⟩
  have g : IsGrid y := ⟨fun _ b => (ℓ ^ (0 + 1 + m) * b : ℕ), fun _ => Nat.cast_injective.comp
    ((mul_right_injective₀ (pow_ne_zero _ (Fact.out : Nat.Prime ℓ).ne_zero)).comp Fin.val_injective), fun _ _ => rfl⟩
  obtain ⟨𝕜, C, H⟩ := g.exists_weights Quad.zero_mem m0 fun b j => by
    simp only [y, Quad.coord_eq, Quad.val_zero, Pi.zero_apply, sub_zero]
    grw [Nat.cast_mul, nnnorm_mul, Nat.cast_pow, nnnorm_pow, nnnorm_ell, nnnorm_natCast_le_one, mul_one]
  obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt |C| (NNReal.coe_lt_coe.2 one_lt_ell)
  have r := Reach.iUnion fun b : Box Quad (n + 1) => h fun j => ℓ ^ (0 + 1 + m) * Box.equiv b j
  rw [Box.card_eq, mul_one] at r
  refine ⟨_, r, 𝕜, _, (IsCount.expo (η / 10)).const_mul c, ?_⟩
  filter_upwards [hm, scaledExponent_pos pos', scaledExponent_mono l, eventually_exponent_nat_mul n (η / 10), eventually_exponent_nat_mul 5 (η / 10)] with i hm k0 l e five
  rw [show (5 : ℕ) * (η / 10) = η / 2 by push_cast; ring] at five
  refine forall_mem_range.2 fun d => ?_
  obtain ⟨u, hu, -, H⟩ := H (Box.equiv.symm fun _ => .last n) (expo (η / 10) i) _ d.1 k0 fun j => by
    have := d.1.le_degree j; have := d.2
    change _ ≤ (n + 1) * _; linarith
  refine ⟨Box Quad _ × Box Quad _, inferInstance, fun a _ => u a.1 a.2, fun a x => (taylor (y a.1) (G x)).coeff a.2.exp, fun a => .const (hu _ _).1 ?_,
    fun a => ⟨a.1, ⟨a.2.exp, by have : _ ≤ 4 * _ := a.2.degree_le; omega⟩, rfl⟩, fun x => ?_⟩
  · refine NNReal.coe_le_coe.1 ((hu _ _).2.trans ((le_abs_self _).trans ?_))
    grw [abs_pow, hc, ← pow_mul]; simp
  · obtain ⟨𝕜', a, b⟩ := hG x
    rw [Fintype.sum_prod_type]
    refine le_trans (NNReal.coe_le_coe.1 ((H 𝕜' _ 1 a b).trans ?_)) hm
    push_cast
    rw [one_mul, one_mul]; gcongr; exacts [Jet.one_le_ell, d.2.le]

end Reach

end SteinbergRankThree.Rotations
