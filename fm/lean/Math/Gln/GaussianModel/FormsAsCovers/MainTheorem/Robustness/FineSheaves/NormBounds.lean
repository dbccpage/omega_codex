import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FineSheaves.PolytopeNormBounds
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Statement

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Fine
open RamanujanBound Transport Filter Topology Hodge Polytopes
open Grand.Limit (Divisors IsConvex)

variable {P P₀ I : Type} [Divisors P] {n d d₀ : ℕ} {X : Summit.Model P d}

theorem deep_comp {ι : Type} {l : Filter I} {l' : Filter ι} {s} {H : I → _} {p : ∀ i, Deg (H i)} {t D D' a} (k : Transport.Deep X l t D p a) (lim : Tendsto s l' l)
    (sub : ∀ i, D (s i) ⊆ D' i) : Transport.Deep X l' (t <| s ·) D' (p <| s ·) a := fun _ w ε z =>
  let ⟨J, _, b, θ, x, y, k⟩ := k w ε z
  ⟨J, _, b, θ, x, y, (lim.eventually k).mono fun i k _ _ f => k ⟨f.1, f.2, f.3.1, fun _ m => f.3.2 _ (sub i m)⟩⟩

theorem deep_more {l : Filter I} {H : I → _} {h h' : ∀ i, Deg (H i)} {t : ∀ i, Test (H i)} {D} {a b c : ℝ} (k : Transport.Deep X l t D h a)
    (nef : ∀ᶠ i in l, IsConvex (h i).1 ∧ IsConvex (h' i - h i).1) (a0 : 0 ≤ a) (c0 : 0 < c) (le : c * cost d 1 * a ≤ b) : Transport.Deep X l (c • t) D h' b := fun ω lim ε ε0 => by
  have c₁ := cost_twist_constant_pos d 1
  obtain ⟨δ, δ0, l₁, l₂, l₃⟩ := ((eventually_le_nhds ε0).and ((eventually_le_nhds one_half_pos).and
    (((continuous_const_mul (c * (cost d 1 * (1 + cost d 1 + 1⁻¹)))).tendsto' 0 0 (by simp)).eventually_le_const ε0))).exists_gt
  obtain ⟨J, _, u, θ, w, sum, k⟩ := k lim δ δ0
  refine ⟨J, inferInstance, (c * (cost d 1 * (1 + cost d 1 + 1⁻¹)) * u ·), θ, ⟨fun j => mul_nonneg (by positivity) (w.1 j), w.2, fun j => (w.3 j).trans l₁⟩,
    by simp only [mul_assoc _ (u _), ← Finset.mul_sum]; grw [sum, l₃], (k.and nef).mono fun i ⟨k, nef, more⟩ Y E f => ?_⟩
  have dom : Dom (Y.all.rich (H i)) ((1 : ℝ) • h' i) (h i) := (Dom.of_nef (A := Y.all.rich _) nef more).congr
  have n : h' i ∈ (Y.all.rich (H i)).nef := one_smul ℝ (h' i) ▸ dom.nef
  have last : gauges (h i) u θ E ≤ cost d 1 * (1 + cost d 1 + 1⁻¹) * gauges (h' i) u θ E := by
    rw [gauges, gauges, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => (mul_le_mul_of_nonneg_left (gauge_change n one_pos dom (w.2 j) (by linarith only [w.3 j, l₂])) (w.1 j)).trans_eq (by rw [one_mul]; ring)
  replace k := k (f.of_subset fun _ e => e.mono more)
  have s := size_nonneg (h' i) E
  change |c * value (t i) E| ≤ _
  dsimp only at k ⊢
  grw [abs_mul, abs_of_pos c0, k, last, size_le n dom]
  simp only [gauges, mul_assoc _ (u _), ← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_right (add_le_add le l₃) s, show 0 ≤ c * cost d 1 * (1 + cost d 1) * δ * size (h' i) E by positivity]

variable [Grand.HasField n] [NeZero n] [NeZero d] [Graph.Meets d₀ P₀] {X₀ : Summit.Model P₀ (d₀ + 1)} {χ : P₀ → Grand.Chain n} {π : (P₀ → ℝ) → P → ℝ} {M b : ℝ}

theorem exists_bounded (k : IsShtukas X₀ χ) (Θ : Thetas n) (f : X₀.Hom X π) (F : Robustness.Factor X) (M0 : 0 < M) (b0 : 0 < b) :
    ∃ B > 0, ∃ B' : ℝ → ℝ, ∀ᶠ j in atTop, ∀ ⦃Z₀⦄, 0 ≤ Z₀ → X.Negligible Z₀ (π (legs χ)) →
    ∀ ⦃Q'⦄, IsConvex Q' → (∀ k ≥ 1, X₀.AtMost (legs χ) |Q' - Θ.Q χ j| ((1 / 2 : ℝ) • Θ.div χ j k)) →
    ∀ ⦃A⦄, IsConvex A → 0 ≤ A → Low χ M A → ∀ c > (0 : ℝ), ∀ {I : Type} {H} {S : Robustness.Scale I H} {h Z u : Deg H} {t} {a Δ : ℝ}, F.IsBounded S h Z t a Δ → 0 < a → 0 < Δ →
    letI q i := u + S.N i • Z
    (∀ k, letI W := π (Θ.div χ j (k + 1) + (Q' - Θ.Q χ j)) ⊔ 0; W ∈ F.𝓦 ∧ ∃ K ≥ (0 : ℝ), IsConvex (K • u.1 - W)) → X.IsBig H →
    IsConvex h.1 ∧ 0 ≤ h.1 ∧ X.AtMost Z₀ h (π A) → IsConvex Z.1 →
    IsConvex (u.1 - c • h.1) → IsConvex (u.1 - b • π Q') → IsScale (fun _ => X.self) S.l q Z₀ →
    (∀ᶠ i in S.l, (S.𝒵 i).Finite ∧ AreSmall X.self (S.𝒵 i) ((Hecke.supportFrameCostConst d)⁻¹ • q i)) → Transport.Deep X S.l t S.𝒵 q (B * (2 * (cost d 1 * a) + B' c * (2 * Δ))) ∧
      ∀ W ∈ F.𝓦, ∀ y > (0 : ℝ), IsConvex (u.1 - F.slack • y • W) → (∀ᶠ i in S.l, AreSmall X.self {y • W} ((Hecke.supportFrameCostConst d)⁻¹ • q i)) →
        Transport.Deep X S.l t (fun i => insert (y • W) (S.𝒵 i)) q (B * (2 * Δ + B' c * (2 * Δ))) := by
  obtain ⟨G, wide, slack⟩ := exists_ge_ge (Fibres.Polytope.smallRankExponent d + 1 : ℝ) F.slack
  obtain ⟨B, B0, y, y0, B', key⟩ := exists_deep k Θ f M0 b0 wide
  refine ⟨B, B0, B', key.mono fun j key Z₀ Z0 base Q' cQ near A cA A0 low c c0 I H S h Z u t a Δ good a0 Δ0 zeros big val cZ x₁ x₂ scale small => ?_⟩
  have cu : IsConvex u.1 := (x₁.add (val.1.const_mul c0.le)).congr (by simp)
  have more := (S.top.eventually_ge_atTop 0).mono fun _ z => cZ.const_mul z
  have pos (W : P → ℝ) : y • W ⊔ 0 = y • (W ⊔ 0) := funext fun _ => by simp [mul_max_of_nonneg _ _ y0.le]
  have main {D a} (z : 0 < a) (sub : ∀ i, S.𝒵 i ⊆ D i) (small : ∀ᶠ i in S.l, (D i).Finite ∧ AreSmall X.self (D i) ((Hecke.supportFrameCostConst d)⁻¹ • (u + S.N i • Z)))
      (deep : Transport.Deep X S.l t D (fun i => h + u + S.N i • Z) a) : Transport.Deep X S.l t D (fun i => u + S.N i • Z) (B * (2 * a + B' c * (2 * Δ))) := by
    refine key Z0 base cQ near cA A0 low val.1 val.2.1 val.2.2 c c0 (Ω := fun _ => h) scale (fun k => (zeros k).2.elim fun K e => ⟨y * K, mul_nonneg y0.le e.1, more.mono fun i m =>
      ((e.2.add (m.const_mul e.1)).const_mul y0.le).congr fun _ => by rw [pos]; dsimp; ring⟩)
      ((more.and small).mono fun i m => ⟨big, rfl, (x₁.add m.1).congr fun _ => by dsimp; ring, (x₂.add m.1).congr fun _ => by dsimp; ring, m.2⟩)
      (by positivity) (by positivity) (lt_two_mul_self z) (lt_two_mul_self Δ0) (by convert deep using 2; rw [Pi.add_apply]; abel) fun n V e ω lim ε ε0 => ?_
    obtain ⟨mem, K, -, dom⟩ := zeros n
    have cW : IsConvex (π (Θ.div χ j (n + 1) + (Q' - Θ.Q χ j)) ⊔ 0) := Divisors.sup_mem (f.isPull.convex
      ((cQ.add (.of_unit (k.units.unit (Θ.γ (n + 1) - Θ.γ 0)))).congr fun _ => by rw [Θ.div_eq χ j (n + 1)]; dsimp; ring)) (Summit.convex P).Convex.zero_mem
    obtain ⟨W, eq, -⟩ := exists_deg X.self (q := K • u) cW dom
    simp only [pos, ← eq] at e mem cW
    obtain ⟨J, _, w, θ, x, z, k⟩ := good.boundary _ mem y y0 (u + G • y • W) (cu.add ((cW.const_mul y0.le).const_mul (le_trans (by positivity) wide)))
      ((cu.add ((cW.const_mul y0.le).const_mul (sub_nonneg.2 slack))).congr fun _ => by dsimp; ring) lim ε ε0
    refine ⟨J, _, w, θ, x, z, (k.and e).mono fun i ⟨k, e⟩ => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, show V i = y • W from Subtype.ext e, show u + S.N i • Z + h + G • y • W = h + (u + G • y • W) + S.N i • Z by abel]
    exact fun _ _ f => k ⟨f.1, f.2, f.3.1, fun _ m => f.3.2 _ (Set.insert_subset_insert (sub i) m)⟩
  exact ⟨main (mul_pos (cost_twist_constant_pos d 1) a0) (fun _ => subset_rfl) small (by
      simpa only [one_smul] using deep_more (c := 1) good.deep (more.mono fun i m => ⟨IsConvex.add val.1 m, by simpa using cu⟩) a0.le one_pos (by rw [one_mul])),
    fun W m x z dom tiny => main Δ0 (fun _ => Set.subset_insert ..) ((small.and tiny).mono fun _ k => ⟨k.1.1.insert _, Set.forall_mem_insert.2 ⟨k.2 _ rfl, k.1.2⟩⟩)
      (good.boundary W m x z u cu dom)⟩

end FormsAsCovers.Summit.Robustness.Fine
