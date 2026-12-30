import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Interior.ImageLengths

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Inner
open CategoryTheory RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Filter Topology QuaternionForms Hodge Set
open Grand.Limit (Divisors IsConvex)
open Language.Thick (coh)
open scoped ENNReal

variable {P : Type} [Divisors P] {d : ℕ} (X : Summit.Model P d)

theorem exists_step (K : ℕ) {δ : ℝ} (pos : 0 < δ) : ∃ n, ∀ᶠ η in 𝓝[>] 0, ∀ {ι : Type} {𝒰 : Ultrafilter ι} (C : Bool → ι → Cover X), (∀ j, IsCover 𝒰 (C j) K η) →
    ∀ z : ℕ → ℚ, (∀ k ≤ n, z k ∈ Icc 0 1) → ∃ k < n, ∀ j, ∀ᶠ i in 𝒰, (C j i).IsFlat K (z k) (z (k + 1)) δ := by
  obtain ⟨ε, ε0, small⟩ := exists_pos_mul_lt pos ((d + 1) * 33)
  obtain ⟨n, big⟩ := exists_nat_gt (2 * (cost d (K + 4) + 8 * ε) / ε)
  rw [div_lt_iff₀ ε0] at big
  refine ⟨n, mem_of_superset (Ioo_mem_nhdsGT ε0) fun η ⟨_, _⟩ ι 𝒰 C h z m => ?_⟩
  replace m k (l : k ≤ n) : (z k : ℝ) ∈ Icc 0 1 := ⟨mod_cast (m k l).1, mod_cast (m k l).2⟩
  choose θ _ late using fun j => (h j).exists_eventually_bounding_degree (h j).edge one_pos
  simp only [← eventually_all]
  refine (𝒰.eventually_exists_mem_iff (finite_Iio n)).1 ((eventually_all.2 late).mono fun i late => ?_)
  choose E _ late using late
  let f j k := (C j i).image ((K + 1 : ℝ) • (C j i).p) (z k)
  have top j : f j 0 ≤ _ := (late j).image_le (Cover.IsSteadyLevel.mem_interval_smul_p ..) (m 0 zero_le)
  have bot j : 0 ≤ f j n := dim_nonneg
  obtain ⟨k, l, drop⟩ := Finset.exists_lt_of_sum_lt (s := .range n) (g := fun _ => ε) ((Finset.sum_range_sub' (fun k => f true k + f false k) n).trans_lt
    (by simp; linarith [top true, top false, bot true, bot false]))
  rw [Finset.mem_range] at l
  refine ⟨k, l, fun j D w u a => (((late j).flat (m k l.le).1 (m _ l).2).mono le_rfl le_rfl (le_trans ?_ small.le)) w u a⟩
  have anti j : f j (k + 1) ≤ f j k + _ := (late j).anti (Cover.IsSteadyLevel.mem_interval_smul_p ..) (m k l.le).1 (a.1.trans a.2) (m _ l).2
  rw [mul_assoc]; gcongr
  change f j k - f j (k + 1) + _ ≤ _
  cases j <;> linarith [anti true, anti false]

theorem exists_flat (K A : ℕ) {δ : ℝ} (pos : 0 < δ) {V : Set ℚ} (mem : V ∈ 𝓝[>] 0) : ∃ 𝓥 : Finset ℚ, (∀ v ∈ 𝓥, 0 < v ∧ v ∈ V) ∧ ∀ δ' > 0, ∃ 𝓐 : Finset ℚ, ∃ x > (0 : ℝ),
    ∀ᶠ η in 𝓝[>] 0, ∀ {ι : Type} {𝒰 : Ultrafilter ι} (C : Bool → ι → Cover X), (∀ j, IsCover 𝒰 (C j) K η) → ∃ v ∈ 𝓥, ∃ a ∈ 𝓐, a ∈ Icc (v / 2) v ∧
      ∀ j, ∀ᶠ i in 𝒰, (C j i).IsFlat K (v / 4) ((A + 3) * v) δ ∧ (C j i).IsFlat K (a - x) (a + x) δ' := by
  obtain ⟨n, first⟩ := exists_step X K pos
  have lim (k : ℕ) : Tendsto (fun v : ℚ => (4 * (A + 3)) ^ k * v) (𝓝[>] 0) (𝓝[>] 0) := by
    simpa using TendstoNhdsWithinIoi.const_mul (b := (4 * (A + 3) : ℚ) ^ k) (by positivity) (tendsto_id (x := 𝓝[>] 0))
  obtain ⟨u, good⟩ := ((Finset.range (n + 1)).eventually_all.2 fun k _ => (lim k).eventually (Eventually.and (Ioo_mem_nhdsGT one_pos) mem)).exists
  simp only [Finset.mem_range_succ_iff] at good
  have u0 : 0 < u := by simpa using (good 0 zero_le).1.1
  refine ⟨(Finset.range n).image ((4 * (A + 3)) ^ · * u), by simpa using! fun k (l : k < n) => (good k l.le).imp_left And.left, fun δ' pos' => ?_⟩
  obtain ⟨m, second⟩ := exists_step X K pos'
  refine ⟨(Finset.range n ×ˢ Finset.range m).image fun k => (4 * (A + 3)) ^ k.1 * u / 2 + (2 * k.2 + 1) * (u / (4 * (m + 1))), (u / (4 * (m + 1)) : ℚ), by positivity, ?_⟩
  have x0 : 0 < u / (4 * (m + 1)) := by positivity
  have e : 4 * (m + 1) * (u / (4 * (m + 1))) = u := by field_simp
  generalize u / (4 * (m + 1)) = x at x0 e
  filter_upwards [first, second] with η first second ι 𝒰 C h
  obtain ⟨k, l, one⟩ := first C h (fun k => (4 * (A + 3)) ^ k * u / 4) fun k l => by constructor <;> linarith [(good k l).1.1, (good k l).1.2]
  have big : u ≤ (4 * (A + 3)) ^ k * u := le_mul_of_one_le_left u0.le (one_le_pow₀ (by linarith [A.cast_nonneg (α := ℚ)]))
  have small := (good k l.le).1.2
  obtain ⟨j, i, two⟩ := second C h (fun j => (4 * (A + 3)) ^ k * u / 2 + 2 * j * x) fun j i => ⟨by positivity, by grw [i]; linarith⟩
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.2 l), _, Finset.mem_image_of_mem (a := (k, j)) _ (by simp [l, i]),
    ⟨le_add_of_nonneg_right (by positivity), by dsimp only; grw [i.le]; linarith⟩, fun b => ((one b).and (two b)).mono fun _ => .imp ?_ ?_⟩
  all_goals exact fun f => f.mono (le_of_eq (by push_cast; ring)) (le_of_eq (by push_cast; ring)) le_rfl

theorem exists_nested (K : ℕ) : ∃ Λ > 0, ∀ {ι : Type} {𝒰 : Ultrafilter ι} {C : ι → Cover X} {η w : ℝ} {B D D' : ∀ i, Deg (C i).H}, IsCover 𝒰 C K η → 0 < w →
    (∀ᶠ i in 𝒰, (C i).InNefDegreeRange w K (B i) ∧ IsConvex (D i).1 ∧ IsConvex (D' i).1) → Slight 𝒰 C (fun i => (D i).1 - (B i).1) → Slight 𝒰 C (fun i => (B i).1 - (D' i).1) →
    ∀ᶠ i in 𝒰, Rk ((C i).Γ.row (D i)) ((C i).Γ.row (D' i)) ≤ .ofReal (Λ * η) ∧ Rk ((C i).Rel.row (D i)) ((C i).Rel.row (D' i)) ≤ .ofReal (Λ * η) := by
  refine ⟨8, by simp, fun {_ _ C η _ _ _ _} h p m a b => ?_⟩
  obtain ⟨θ, ⟨_, _⟩, late⟩ := h.exists_eventually_bounding_degree (a.sup b) p
  filter_upwards [late, m] with i ⟨E, l, late⟩ ⟨m, c, c'⟩
  have k {A} (s : (C i).IsSteady K (4 * η) θ E A) :=
    (((s.upper m.mono c (sub_le_iff_le_add'.1 (sup_le_iff.1 l).1)).trans (s.lower m.mono c' (sub_le_iff_le_add'.1 (sup_le_iff.1 l).2))).mono (b := 8 * η)).2
  exact ⟨k late.top, k late.bot⟩

variable {X} in
theorem IsCover.cell {ι : Type} {𝒰 : Ultrafilter ι} {C : ι → Cover X} {K} {η w x a y : ℝ} {B S T} (h : IsCover 𝒰 C K η) (x0 : 0 ≤ x) (a0 : 0 ≤ a) (y0 : 0 ≤ y) (lt : x < w)
    (one : x + a + y ≤ 1) (m : ∀ᶠ i in 𝒰, (C i).InNefDegreeRange w K (B i)) (s : Within 𝒰 C B (-x) 0 S) (t : Within 𝒰 C B a (a + y) T) :
    ∀ᶠ i in 𝒰, (C i).Cell (4 * η) (B i) x a y ((C i).Γ.row (S i)) ((C i).Rel.row (T i)) := by
  obtain ⟨θ, ⟨_, _⟩, late⟩ := h.exists_eventually_bounding_degree ((s.2.sup s.3).sup (t.2.sup t.3)) (sub_pos.2 lt)
  filter_upwards [late, m, s.1, t.1] with i ⟨E, l, late⟩ m s t
  simp only [Pi.sup_apply, sup_le_iff, sub_le_iff_le_add', neg_smul, ← sub_eq_add_neg, zero_smul, add_zero] at l
  exact ⟨⟨late.top.lower (m.back x0).mono s (sub_le_iff_le_add'.2 l.1.1), late.top.upper m.mono s l.1.2⟩,
    late.bot.lower (m.shift a0).mono t l.2.1, late.bot.upper (m.shift (add_nonneg a0 y0)).mono t l.2.2⟩

theorem exists_lengths (K : ℕ) : ∃ Λ > 0, ∀ {ι : Type} {𝒰 : Ultrafilter ι} {C : ι → Cover X} {η w x a y δ ξ : ℝ} {B₁ B₂ S₁ S₂ T₁ T₂ : ∀ i, Deg (C i).H},
    IsCover 𝒰 C K η → 0 ≤ x → 0 ≤ a → 0 ≤ y → 0 ≤ ξ → x < w → x + a + y ≤ 1 →
    (∀ᶠ i in 𝒰, (C i).IsFlat K a (x + a + y) δ ∧ (C i).InNefDegreeRange w K (B₁ i) ∧ (C i).InNefDegreeRange w K (B₂ i) ∧ Dom (C i).A (ξ • (C i).p) (B₂ i - B₁ i)) →
    Within 𝒰 C B₁ (-x) 0 S₁ → Within 𝒰 C B₁ a (a + y) T₁ → Within 𝒰 C B₂ (-x) 0 S₂ → Within 𝒰 C B₂ a (a + y) T₂ → ∀ᶠ i in 𝒰,
    letI ε := ENNReal.ofReal (δ + Λ * (ξ + x + η)); letI Γ := (C i).Γ.row; letI Rel := (C i).Rel.row
    Rk (Γ (S₁ i)) (Rel (T₁ i)) ≤ .ofReal (Λ * (1 + η)) ∧ Rk (Γ (S₁ i)) (Rel (T₁ i)) ≤ Rk (Γ (S₂ i)) (Rel (T₂ i)) + ε ∧
      (B₁ = B₂ → Rk (Γ (S₁ i)) (Γ (S₂ i) ⊔ Rel (T₁ i)) ≤ ε ∧ Rk (Γ (S₁ i) ⊓ Rel (T₂ i)) (Rel (T₁ i)) ≤ ε) := by
  have L0 := lipschitzCostConstant_pos d K; have m0 := cost_twist_constant_pos d (K + 4)
  refine ⟨8 * lipschitzCostConstant d K + cost d (K + 4) + 32, by positivity, fun {_ _ C η w x a y δ ξ B₁ B₂ S₁ S₂ T₁ T₂} h x0 a0 y0 ξ0 lt one m s₁ t₁ s₂ t₂ => ?_⟩
  have η0 := h.pos
  obtain ⟨θ, _, late⟩ := h.exists_eventually_bounding_degree h.edge one_pos
  filter_upwards [late, m, h.cell x0 a0 y0 lt one (m.mono fun _ m => m.2.1) s₁ t₁, h.cell x0 a0 y0 lt one (m.mono fun _ m => m.2.2.1) s₂ t₂]
    with i ⟨E, _, late⟩ ⟨flat, m₁, m₂, dom⟩ c₁ c₂
  have cell {c B U W} (m : (C i).InNefDegreeRange w K B) (k : (C i).Cell c B x a y U W) := late.cell k m.mono x0 ⟨by positivity, one⟩
    (flat m.mono a ⟨le_rfl, by linarith⟩ _ ⟨by linarith, le_rfl⟩)
  have fin := (C i).finite
  have _ := mul_nonneg L0.le x0; have _ := mul_nonneg L0.le ξ0; have _ := mul_pos L0 η0
  have _ := mul_nonneg m0.le x0; have _ := mul_nonneg m0.le ξ0; have _ := mul_pos m0 η0
  rw [← ofReal_dim (fin (S₂ i))]
  refine ⟨((lies_dim (fin _) _).mono ?_).2, ((lies_dim (fin _) _).mono ?_).2.trans ENNReal.ofReal_add_le, ?_⟩
  · linarith [cell m₁ c₁, late.image_le m₁.mono ⟨a0, by linarith⟩]
  · linarith [cell m₁ c₁, cell m₂ c₂, late.lip ⟨a0, by linarith⟩ m₁.mono m₂.mono ξ0 dom]
  rintro rfl
  refine ⟨((lies_dim (fin _) _).mono ?_).2, ((lies_dim (fin_of_le (fin _) inf_le_left) _).mono ?_).2⟩
  · linarith [dim_sup (fin (S₂ i)) (fin (S₁ i)) ((C i).Rel.row (T₁ i)), cell m₁ ⟨c₂.1, c₁.2⟩, cell m₁ ⟨lies_sup c₂.1 c₁.1, lies_double c₁.2⟩]
  linarith [dim_inf (fin (S₁ i)) ((C i).Rel.row (T₂ i)) ((C i).Rel.row (T₁ i)), cell m₁ ⟨c₁.1, c₂.2⟩, cell m₁ ⟨lies_double c₁.1, lies_inf c₂.2 c₁.2⟩]

end FormsAsCovers.Summit.Robustness.Inner
