import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FineSheaves.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FineSheaves.HodgeBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.InteriorAlongRays.PolytopeHypotheses

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Fine
open RamanujanBound RamanujanBound.Axes Transport Filter Topology Hodge Robustness.Inner InteriorAlongRays Polytopes
open Grand.Limit (Divisors IsConvex)
open Fibres.Polytope (smallRankExponent)

variable {P P₀ ι : Type} [Divisors P] {n d d₀ : ℕ} {X : Summit.Model P d} {𝒰 : Ultrafilter ι} {C : ι → Inner.Cover X} {𝒵 : ι → Set (P → ℝ)} {t : Tests C} {a Δ : ℝ}

theorem normed_of_deep {h : Degs C} {c b : ℝ} (k : Deep X 𝒰 t 𝒵 h a) (nef : ∀ i, IsConvex (h i).1) (a0 : 0 ≤ a) (c0 : 0 < c) (le : c * cost d 1 * a ≤ b) :
    Normed 𝒰 C 𝒵 (c • t) h b := fun h' more ω lim ε ε0 => by
  have c₁ := cost_twist_constant_pos d 1
  obtain ⟨δ, δ0, l₁, l₂, l₃⟩ := ((eventually_le_nhds ε0).and ((eventually_le_nhds one_half_pos).and
    (((continuous_const_mul (c * (cost d 1 * (1 + cost d 1 + 1⁻¹)))).tendsto' 0 0 (by simp)).eventually_le_const ε0))).exists_gt
  obtain ⟨J, _, u, θ, w, sum, k⟩ := k lim δ δ0
  refine ⟨J, inferInstance, (c * (cost d 1 * (1 + cost d 1 + 1⁻¹)) * u ·), θ, ⟨fun j => mul_nonneg (by positivity) (w.1 j), w.2, fun j => (w.3 j).trans l₁⟩,
    by simp only [mul_assoc _ (u _), ← Finset.mul_sum]; grw [sum, l₃], k.mono fun i k Y E f => ?_⟩
  have dom : Dom (Y.all.rich (C i).H) ((1 : ℝ) • h' i) (h i) := (Dom.of_nef (A := Y.all.rich _) (nef i) (more i)).congr
  have n : h' i ∈ (Y.all.rich (C i).H).nef := one_smul ℝ (h' i) ▸ dom.nef
  have last : gauges (h i) u θ E ≤ cost d 1 * (1 + cost d 1 + 1⁻¹) * gauges (h' i) u θ E := by
    rw [gauges, gauges, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => (mul_le_mul_of_nonneg_left (gauge_change n one_pos dom (w.2 j) (by linarith only [w.3 j, l₂])) (w.1 j)).trans_eq (by rw [one_mul]; ring)
  replace k := k (f.of_subset fun _ e => e.mono (more i))
  have s := size_nonneg (h' i) E
  change |c * value (t i) E| ≤ _
  dsimp only at k ⊢
  grw [abs_mul, abs_of_pos c0, k, last, size_le n dom]
  simp only [gauges, mul_assoc _ (u _), ← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_right (add_le_add le l₃) s, show 0 ≤ c * cost d 1 * (1 + cost d 1) * δ * size (h' i) E by positivity]

variable [Grand.HasField n] [NeZero n] [Graph.Meets d₀ P₀] {X₀ : Summit.Model P₀ (d₀ + 1)} {χ : P₀ → Grand.Chain n} (h : IsShtukas X₀ χ) (Θ : Thetas n)
  {π : (P₀ → ℝ) → P → ℝ} (f : X₀.Hom X π)
include h f

theorem ignores {j u W term idx K} {V : ℕ → Degs C} (s : IsPolar χ Θ π 𝒰 C j u W term idx) (edge : Slight 𝒰 C fun i => -(C i).e.1)
    (val : ∀ k i, (V k i).1 = π (Θ.div χ j k) ⊔ 0) (dom : ∀ k, ∃ c : ℝ, ∀ᶠ i in 𝒰, Dom (C i).A (c • (C i).p) (V k i))
    (norm : ∀ k, ∀ a > (0 : ℝ), (K : ℕ) * a ≤ 1 → Deep X 𝒰 t (fun i => insert (a • V k i).1 (𝒵 i)) (fun i => (C i).p + V k i) Δ) : Ignores 𝒰 C 𝒵 t K Δ := fun θ pos => by
  obtain ⟨U, z, base, big, grows⟩ := s.grows
  obtain ⟨k, tail⟩ := (eventually_comap.1 (((h.cauchy Θ (one_mem _)).pull f).base base
    ((map_zero f.isPull.linear).ge.trans (f.isPull.monotone (legs_nonneg χ))) z (big.smul (half_pos pos)))).exists
  choose N eff using fun a => (tail (k, a) rfl).exists
  obtain ⟨c, dom⟩ := dom k
  refine ⟨V k, fun i => ⟨show IsConvex (V k i).1 from val k i ▸ Divisors.sup_mem (f.isPull.convex (Θ.isHull h.units j).convex) (Summit.convex P).Convex.zero_mem,
    val k i ▸ le_sup_right⟩, norm k, c, ?_⟩
  filter_upwards [dom, grows fun a _ => (θ / 2)⁻¹ * N a, edge _ (half_pos pos), s.runs.eventually_ge_atTop k] with i dom le edge late
  replace le := smul_le_smul_of_nonneg_left le (half_pos pos).le
  rw [smul_add, smul_smul, mul_inv_cancel_left₀ (half_pos pos).ne'] at le
  refine ⟨dom, (((eff (term i)).mono (sub_le_sub_right le _)).add edge).mono fun p => ?_⟩
  obtain ⟨_, e⟩ | e := f.isPull.apply p <;>
    simp only [val, s.e, e, max_eq_right late, one_smul, map_sub, Polytopes.hull, posPart_def, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.sup_apply,
      Pi.abs_apply, Pi.zero_apply, smul_eq_mul] <;> clear * - <;> grind

theorem exists_deep [NeZero d] {M b G : ℝ} (M0 : 0 < M) (b0 : 0 < b) (wide : smallRankExponent d + 1 ≤ G) :
    ∃ B > 0, ∃ y > (0 : ℝ), ∃ B' : ℝ → ℝ, ∀ᶠ j in atTop, ∀ ⦃Z⦄, 0 ≤ Z → X.Negligible Z (π (legs χ)) →
    ∀ ⦃Q'⦄, IsConvex Q' → (∀ k ≥ 1, X₀.AtMost (legs χ) |Q' - Θ.Q χ j| ((1 / 2 : ℝ) • Θ.div χ j k)) →
    letI W k := y • π (Θ.div χ j (k + 1) + (Q' - Θ.Q χ j))
    ∀ ⦃A U⦄, IsConvex A → 0 ≤ A → Low χ M A → IsConvex U → 0 ≤ U → X.AtMost Z U (π A) → ∀ c > (0 : ℝ),
    ∀ {ι : Type} {l : Filter ι} {H : ι → _} {q Ω : ∀ i, Deg (H i)} {t} {D : ι → Set (P → ℝ)} {a₀ Δ₀ a Δ : ℝ}, IsScale (fun _ => X.self) l q Z →
    (∀ k, ∃ K ≥ (0 : ℝ), ∀ᶠ i in l, IsConvex (K • (q i).1 - (W k ⊔ 0))) → (∀ᶠ i in l, X.IsBig (H i) ∧ (Ω i).1 = U ∧ IsConvex ((q i).1 - c • U) ∧
      IsConvex ((q i).1 - b • π Q') ∧ (D i).Finite ∧ AreSmall X.self (D i) ((Hecke.supportFrameCostConst d)⁻¹ • q i)) →
    0 ≤ a → 0 ≤ Δ → a₀ < a → Δ₀ < Δ → Deep X l t D (q + Ω) a₀ →
    (∀ k (V : ∀ i, Deg (H i)), (∀ᶠ i in l, (V i).1 = W k ⊔ 0) → Deep X l t (fun i => insert (V i).1 (D i)) (q + Ω + G • V) Δ₀) → Deep X l t D q (B * (a + B' c * Δ)) := by
  obtain ⟨A₀, z, late⟩ := h.low_le Θ
  obtain ⟨y, e⟩ : ∃ y, (reach d + 1) * M * A₀ = y / 2 := ⟨_, (mul_div_cancel_right₀ _ two_ne_zero).symm⟩
  have y0 : 0 < y := (div_pos_iff_of_pos_right two_pos).1 (by rw [← e]; positivity)
  obtain ⟨B, B0, key⟩ := exists_fine_le X (div_pos y0 b0).le wide
  refine ⟨B, B0, y, y0, fun c => cost d (G * (y / b) + 1 + c⁻¹), late.mono ?_⟩
  intro j late Z Z0 base Q' cQ near A U cA A0 low cU U0 below c c0 ι l H q Ω t D a₀ Δ₀ a Δ s dom good
  have smul (x : ℝ) (u) : π (x • u) = x • π u := map_smul f.isPull.linear ..
  have zero : π 0 = 0 := map_zero f.isPull.linear
  have legs := zero.ge.trans (f.isPull.monotone (legs_nonneg χ))
  have unit (k) := h.units.unit (Θ.γ (k + 1) - Θ.γ 0)
  replace near (k) := (near (k + 1) (by simp)).smul y0.le
  refine key (W := fun k => y • π (Θ.div χ j (k + 1) + (Q' - Θ.Q χ j))) s cU U0 (inv_pos.2 c0).le
    (good.mono fun i k => ⟨k.1, k.2.1, .of_nef (show IsConvex (Ω i).1 from k.2.1 ▸ cU) ((k.2.2.1.const_mul (inv_pos.2 c0).le).congr fun x => by
      change _ = c⁻¹ * (q i).1 x - (Ω i).1 x; rw [k.2.1]; dsimp; field_simp), k.2.2.2.2⟩) ?_ fun k =>
    ⟨(f.isPull.convex ((cQ.add (.of_unit (unit k))).congr fun _ => by rw [Θ.div_eq χ j (k + 1)]; dsimp; ring)).const_mul y0.le, ?_,
      (dom k).imp fun _ => .imp_right fun dom => (good.and dom).mono fun i => .imp_left fun k' => ?_⟩
  · replace late := e ▸ late ((reach d + 1) * M) (by positivity) ((reach d : ℝ) • A) (cA.const_mul (by simp)).isDivisor (low.mono fun x l =>
      (mul_le_mul (lt_add_one _).le l (A0 x) (by positivity)).trans (mul_assoc ..).ge)
    have k : X₀.ExcessTendstoZero _ atTop (fun _ => (reach d : ℝ) • A) fun k => y • (Θ.div χ j (k + 1) + (Q' - Θ.Q χ j)) :=
      ((late.comp (tendsto_add_atTop_nat 1)).add (.of_eventually (.of_forall near))).mono (.of_forall fun k x => le_max_of_le_left (by
        dsimp; linarith only [mul_le_mul_of_nonneg_left (neg_abs_le (Q' x - Θ.Q χ j x)) y0.le]))
    exact .trans (B := fun _ => (reach d : ℝ) • π A) (.of_eventually (.of_forall fun _ => below.smul (by simp))) (by simpa only [smul] using (k.pull f).base base legs Z0)
  · have k : X₀.AtMost _ 0 (y • (Θ.div χ j (k + 1) + (Q' - Θ.Q χ j))) := fun U big => (((near k).add (near k)) big).mono fun _ e => e.mono (sub_le_sub_left (posPart_mono fun x => by
      dsimp; linarith only [mul_le_mul_of_nonneg_left (neg_abs_le (Q' x - Θ.Q χ j x)) y0.le, mul_nonneg y0.le (abs_nonneg (Q' x - Θ.Q χ j x))]) _)
    simpa only [smul, zero] using (k.pull f).base base legs Z0
  · refine ((k'.2.2.2.1.const_mul (div_pos y0 b0).le).add (f.isPull.convex (.of_unit (Submodule.smul_mem _ (-y) (unit k))))).congr fun x => ?_
    rw [Θ.div_eq χ j (k + 1)]
    obtain ⟨_, e⟩ | e := f.isPull.apply x <;> simp only [e, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;> field_simp <;> ring

end FormsAsCovers.Summit.Robustness.Fine
