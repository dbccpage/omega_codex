import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.UpperBound.LengthBound
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.UpperBound.DegreePerturbation

namespace SteinbergRankThree.Coordinates.Theta
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half Lam MeasureTheory
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} (K : Lin) [Tensor K] [ValuedField K] [AdicField σ K] {J : Type} [Finite J] {A : J → Addr → ℝ} {w ε : ℝ}

theorem steep_upper (t : ∀ a, IsThickness (A a)) (p : 0 < w) {C} (c : IsCompact C) (ρ) : ∀ᶠ r in steep, OnCells (K := K) C ρ r.1 fun s g z Z η L =>
    ∀ Y : J → K.Sub Unit, (∀ a, On (L.sites ∪ L.chart.sites)ᶜ (Y a)) →
      conditions L.toCuts Z z η (thetas L s (s * w)) (s • A) Y ≤ cellUnit L.toCuts Z η * (conditionsAt g z (s * w) (s • A) Y + r.2 * s ^ 3) := by
  have := Fintype.ofFinite J
  choose A₁ t₁ le₁ _ near₁ using fun a => Upper.exists_margin (t a) one_pos
  filter_upwards [steep_pos, (steep_div (c := 3 + Fintype.card J) (by positivity)).eventually (steep_abs_length_le K t₁ p (w + 1))] with ⟨η₀, ε⟩ e thin
  dsimp only at e thin ⊢
  have pδ : 0 < ε / (3 + Fintype.card J) := by positivity
  have lt : (2 + Fintype.card J) * (ε / (3 + Fintype.card J)) < ε := by field_simp; linarith
  generalize ε / _ = δ at pδ lt thin
  have margin (a) : ∃ A', IsThickness A' ∧ A a ≤ A' ∧ A' ≤ A₁ a ∧ mass A' - mass (A a) ≤ δ ∧
      ∀ᶠ p : G × Addr in 𝓝 (1, 0), ∀ u, 0 < A a ((u - p.2) * p.1.1.1) → A a ((u - p.2) * p.1.1.1) < A' u :=
    let ⟨A', t', le, less, near⟩ := Upper.exists_margin (t a) pδ
    ⟨_, t'.inf (t₁ a), le_inf le (le₁ a), inf_le_right, (sub_le_sub_right (mass_mono t' inf_le_left) _).trans less,
      (near.and (near₁ a)).mono fun _ h u k => lt_min (h.1 u k) (h.2 u k)⟩
  choose A' t' le top less near using margin
  obtain ⟨w', l, cube, hi⟩ := ((((continuous_pow 3).tendsto w).eventually_le_const (lt_add_of_pos_right _ pδ)).and (eventually_le_nhds (lt_add_one w))).exists_gt
  obtain ⟨⟨V, W⟩, ⟨⟨nV, cV⟩, nW⟩, near⟩ := ((compact_basis_nhds _).prod_nhds (basis_sets _)).eventually_iff.1 (eventually_all.2 near)
  obtain ⟨B, cB, nB⟩ := exists_compact_mem_nhds (0 : Addr)
  refine ⟨V, nV, _, isCompact_tileOver (c.mul cV) cB, fun s ps g hg z hz Z sub mZ η hη L win Y o => ?_⟩
  have nonneg : 0 ≤ conditionsAt g z (s * w) (s • A) Y := sub_nonneg.2 (count_le _ (mul_pos ps p))
  refine Upper.conditions_le (c := conditionsAt g z (s * w') (s • A') Y + δ * s ^ 3) (V := B ∩ (· * g.1.1) ⁻¹' W) (A' := Many.seen g (s • A')) mZ
    (fun a => (t a).continuous.measurable.const_smul s) hη.1 (mul_pos ps p).le (mul_lt_mul_of_pos_left l ps) ?_ (by positivity) o
    (inter_mem nB ((continuous_mul_const _).tendsto' 0 0 (zero_mul _) nW))
    ((tileOver_mono (sub.trans (Set.smul_set_subset_mul hg)) Set.inter_subset_left).trans win) (fun _ m v hv a u => ?_)
    ((thin A' t' top w' ⟨l.le, hi⟩ s ps g z η hη Y).mono fun M h => h.mono fun m h => sub_le_iff_le_add'.1 (abs_le.1 h).2)
  · grw [Upper.conditionsAt_le_add t t' le p l.le ps, cube, Finset.sum_le_sum fun a _ => less a, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    linarith [mul_lt_mul_of_pos_right lt (pow_pos ps 3)]
  obtain ⟨h, k, rfl⟩ := sub m
  simpa [Many.seen, ps, sub_mul, mul_assoc] using @near (h, v * g.1.1) ⟨k, hv.2⟩ a (u * g.1.1)

theorem upper (t : ∀ a, IsThickness (A a)) (p : 0 < w) (e : 0 < ε) : OnThinCells (K := K) fun s g z Z η L => ∀ Y : J → K.Sub Unit,
    (∀ a, On (L.sites ∪ L.chart.sites)ᶜ (Y a)) →
      conditions L.toCuts Z z η (thetas L s (s * w)) (s • A) Y ≤ cellUnit L.toCuts Z η * (conditionsAt g z (s * w) (s • A) Y + ε * s ^ 3) :=
  onThinCells_of_eventually fun _ c ρ => ((steep_const e).eventually (steep_upper K t p c ρ) :)

end SteinbergRankThree.Coordinates.Theta
