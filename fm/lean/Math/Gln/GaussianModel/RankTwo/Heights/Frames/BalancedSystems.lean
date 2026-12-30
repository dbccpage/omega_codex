import Gln.GaussianModel.RankTwo.Heights.Frames.SmallFrames
import Gln.GaussianModel.RankTwo.Heights.Frames.ProductExistence
import Gln.GaussianModel.RankTwo.Heights.Frames.PolynomialRates
import Gln.GaussianModel.RankTwo.Heights.Frames.Cuts.Defs

namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology ValuedField Points Set Real
variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E}
  {𝓛 : Legs S j} {y z δ d A θ θ' η η' ξ ζ μ μ' c c' r σ τ : ℝ} {X Z : Sys (Fun E)} {s : Multiset Member}

theorem eventually_small (c : ℝ) (p : 0 < c := by positivity) : ∀ᶠ z in 𝓝[>] 0, 0 < z ∧ z ≤ c := Ioc_mem_nhdsGT p

theorem skew_small (l : ζ⁻¹ ≤ r) (k : 4 * ζ ≤ ξ ^ 2) (o : ξ ≤ 1) (z : 0 < ζ := by positivity) (x : 0 < ξ := by positivity) :
    1 ≤ r ∧ 1 ≤ log r ∧ (1 + log r) / r ≤ ξ := by
  have p := (inv_pos.2 z).trans_le l
  have h : 4 ≤ ξ ^ 2 * r := by nlinarith [(inv_le_iff_one_le_mul₀ z).1 l]
  have f : 4 ≤ r := h.trans (mul_le_of_le_one_left p.le (pow_le_one₀ x.le o))
  refine ⟨by linarith, (le_log_iff_exp_le p).2 (by linarith [exp_one_lt_three]), (div_le_iff₀ p).2 ?_⟩
  obtain ⟨t, q, rfl⟩ : ∃ t > 0, t ^ 2 = r := ⟨√r, by positivity, sq_sqrt p.le⟩
  have : 2 ≤ ξ * t := le_of_sq_le_sq (by linarith) (by positivity)
  rw [log_pow]; push_cast; nlinarith [log_le_sub_one_of_pos q]

theorem plain_square {n : ℕ} (p : d ∈ Ioc 0 δ) (o : 1 ≤ r) (h : (1 + log r) / r ≤ ξ) (k : 2 * (n * d) * ξ ≤ ζ) :
    Plain ζ δ (fun _ => n * d) (blocks d r n n) := by
  have := p.1
  refine ((plain_blocks p.1 o n n).mono le_rfl p.2).near fun i => ?_
  fin_cases i <;> simp <;> linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ n * d by positivity)]

theorem HasSeed.exists_le (h : HasSeed r σ s) (l : ∀ m ∈ s, ∀ i, m.scale i ≤ δ) (p : 0 < σ := by positivity) :
    ∃ d ∈ Ioc 0 δ, ∃ n : ℕ, σ ≤ n * d ∧ blocks d r n n ≤ s := by
  obtain ⟨d, q, n, a, b⟩ := h
  have : n ≠ 0 := by rintro rfl; simp at a; linarith
  exact ⟨d, ⟨q, by simpa [q] using l (skew d r) (Multiset.mem_of_le b (by simp [blocks, Multiset.mem_replicate, this])) 0⟩, n, a, b⟩

theorem exists_seed {n : ℕ} (b : blocks d r n n ≤ s) (a : σ ≤ n * d) (q : 0 < d) (k : d ≤ σ) : ∃ n : ℕ, n * d ∈ Icc σ (2 * σ) ∧ ∃ t, s = blocks d r n n + t := by
  refine ⟨⌈σ / d⌉₊, ⟨(div_le_iff₀ q).1 (Nat.le_ceil _), ?_⟩, Multiset.le_iff_exists_add.1 (le_trans ?_ b)⟩
  · have := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_pos (q.trans_le k) q).le).le q.le
    rw [add_mul, div_mul_cancel₀ _ q.ne'] at this; linarith
  · apply add_le_add <;> simpa [Multiset.replicate_le_replicate, div_le_iff₀ q]

namespace Legs

theorem eventually_isUpperBaseAt_legs (𝓛 : Legs S j) (t) : ∀ᶠ p in 𝓛.late y z z, IsUpperBaseAt S j t z p.1 p.2 := 𝓛.sizeFilter_le_bases (Heights.eventually_isUpperBaseAt t)

namespace Balances
variable (h : 𝓛.Balances y z θ η μ X)
include h

theorem mono (o : θ ≤ θ') (e : η ≤ η') (p : 0 < θ := by positivity) (q : 0 ≤ μ := by positivity) : 𝓛.Balances y z θ' η' μ X := by
  filter_upwards [h, 𝓛.eventually_isUpperBaseAt_legs ∅] with _ h l
  have := l.pos
  exact (h.of_le e).mono fun _ h Y y => (h Y y).mono o e

theorem raise (k : (1 - τ) * μ' ≤ μ) (t : 0 ≤ τ := by positivity) (p : 0 < θ := by positivity) (q : 0 ≤ μ := by positivity) (q' : 0 < μ' := by positivity) :
    𝓛.Balances y z θ (η + τ) μ' X := by
  filter_upwards [h, 𝓛.eventually_isUpperBaseAt_legs ∅] with _ h l
  have := l.pos; have := h.nonneg
  exact (h.of_le (by linarith)).mono fun _ h Y y => (h Y y).raise (by rw [← mul_assoc]; gcongr)

theorem mul (x : X.Over (surface S j).const (surface S j).field) (o : Z.Over (surface S j).const (surface S j).field) (p : 0 < θ := by positivity)
    (q : 0 ≤ μ := by positivity) : 𝓛.Balances y z θ η μ (X * Z) := by
  filter_upwards [h, 𝓛.eventually_isUpperBaseAt_legs ∅] with _ h l
  refine h.mono fun u h Y y => ?_
  obtain ⟨⟨M, m⟩, N, n⟩ := And.intro (𝓛.exists_reduces u (l.over.mul x)) (𝓛.exists_reduces u o)
  have := l.pos
  exact ((m.mul n).close (by rwa [mul_assoc])).balancedAt (n.isLattice.balancedAt (h M m))

end Balances

variable (𝓛) in
def Wide (δ A θ η μ c : ℝ) (X : Sys (Fun E)) : Prop := ∀ V : Fin 2 → _, (∀ i, Plain δ δ (Pi.single i A) (V i)) → ∃ D, Degrees S j (fun _ => c) D ∧
  𝓛.Likely η fun u => ∀ Y, 𝓛.Reduces u (D * X) Y → ∀ O M, ∀ κ > 0, 𝓛.IsLattice u O M → (M * 𝓛.plain u (V 0 + V 1)).BalancedAt 𝓛.Q.w δ δ (A ^ 2 * κ) →
    (M * Y).BalancedAt 𝓛.Q.w θ η (μ * κ)

theorem Wide.mono (h : 𝓛.Wide δ A θ η μ c X) (o : θ ≤ θ') (e : η ≤ η') (l : c ≤ c') (p : 0 < θ := by positivity) (q : 0 ≤ μ := by positivity) :
    𝓛.Wide δ A θ' η' μ c' X := fun V v =>
  (h V v).imp fun _ h => ⟨h.1.mono fun _ => l, (h.2.of_le e).mono fun _ h Y y O M κ k m b => (h Y y O M κ k m b).mono o e⟩

theorem Wide.of_le {δ'} (h : 𝓛.Wide δ A θ η μ c X) (l : δ' ≤ δ) (p : 0 < δ' := by positivity) : 𝓛.Wide δ' A θ η μ c X := fun V v =>
  (h V fun i => (v i).mono l l).imp fun _ h => ⟨h.1, h.2.mono fun _ h Y y O M κ k m b => h Y y O M κ k m (b.mono l l)⟩

theorem wide_of_widens {a b : ℝ} (i : Fin 2) (h : ∀ V, Plain δ δ (Pi.single i A) V → ∃ D, Degrees S j (fun _ => c) D ∧ 𝓛.Widens θ η (a / A) V (D * X))
    (k : ∀ V, Plain δ δ (Pi.single i.rev A) V → ∃ D, Degrees S j (fun _ => c') D ∧ 𝓛.Widens θ η (b / A) V (D * Z))
    (x : X.Over (surface S j).const (surface S j).field) (z : Z.Over (surface S j).const (surface S j).field) (l : δ ≤ θ) (l' : δ ≤ η) (a0 : 0 ≤ a) (b0 : 0 ≤ b)
    (p : 0 < δ := by positivity) (q : 0 < A := by positivity) : 𝓛.Wide δ A θ (3 * η) (a * b) (c + c') (X * Z) := by
  intro V v
  obtain ⟨⟨D, d, h⟩, D', d', k⟩ := And.intro (h _ (v i)) (k _ (v i.rev))
  refine ⟨_, d.mul d', ((Likely.and h k).of_le (by linarith)).mono fun u ⟨h, k⟩ Y y O M κ _ m B => ?_⟩
  obtain ⟨⟨N, n⟩, N', n'⟩ := And.intro (𝓛.exists_reduces u (d.over.mul x)) (𝓛.exists_reduces u (d'.over.mul z))
  rw [show V 0 + V 1 = V i.rev + V i by fin_cases i; exacts [add_comm .., rfl], Huge.plain_add, ← mul_assoc] at B
  have B := h N n _ _ _ _ (by positivity) ((m.mul (𝓛.isLattice_plain u _)).hasRank Huge.w_mem) (B.mono l l')
  have B := k N' n' _ _ _ _ (by positivity) ((m.mul n.isLattice).hasRank Huge.w_mem) (mul_right_comm M .. ▸ B)
  have := p.trans_le l
  refine ((n.mul n').close (by rwa [mul_mul_mul_comm])).mul_left M |>.balancedAt ?_
  convert B using 1; exacts [(mul_assoc ..).symm, by ring, by field_simp]

theorem HasWidths.wide (W : 𝓛.HasWidths) : Moderate fun η ζ => ∀ H, ∀ σ ∈ Ioc 0 H, ∀ᶠ A in atTop, ∀ᶠ δ in 𝓝[>] 0, ∀ a s, (∀ i, a i ∈ Icc (η * H) H) →
    Plain (ζ * σ) δ a s → 𝓛.Wide δ A (η * H) η (a 0 * a 1) (η * σ) (prod S j s) := by
  refine (W.plain.slack 2 1).step 3 1 fun η ξ ζ _ _ _ _ _ _ _ ⟨ζ', _, _, _, l, h⟩ H σ o => ?_
  have := o.1; have := o.1.trans_le o.2
  filter_upwards [eventually_ge_atTop (H / ζ'), eventually_gt_atTop 0] with A a _
  filter_upwards [h H σ o A a, eventually_small (ξ * H), eventually_small ξ] with δ h ⟨_, d⟩ d' a s m P
  obtain ⟨t, rfl, Q⟩ := P.split
  have h (i V) := h i (a i) ⟨le_trans (by gcongr) (m i).1, (m i).2⟩ _ V ((Q i).mono (by nlinarith))
  have n (i) : 0 ≤ a i := le_trans (by positivity) (m i).1
  have := mul_nonneg (n 0) (n 1)
  rw [prod_add]
  exact (wide_of_widens 0 (h 0) (h 1) (over_prod ..) (over_prod ..) d d'.2 (n 0) (n 1)).mono (by gcongr) (by linarith) (by nlinarith)

variable (𝓛) in
theorem balances_small (F : PlainFlat S j) : Moderate fun η ζ => ∀ θ > 0, ∀ r ≥ ζ⁻¹, ∀ σ > 0, σ * log r ≤ ζ * θ → ∀ᶠ z in 𝓝[>] 0, ∀ y > 0, ∀ᶠ δ : ℝ in 𝓝[>] 0,
    ∀ d ∈ Ioc 0 δ, ∀ n : ℕ, n * d ∈ Icc σ (2 * σ) → 𝓛.Balances y z θ η ((n * d) ^ 2) (prod S j (blocks d r n n)) := by
  obtain ⟨⟨C, _, L⟩, C', c, size⟩ := And.intro 𝓛.likely_balanced (𝓛.exists_hasSize_prod {1})
  have : 0 < C' := by linarith
  refine ((F.seeded.slack 64 2).and (moderate_le (16 * C * C') 2)).step 3 1 fun η ξ ζ _ _ x _ _ _ _ ⟨⟨ζ', _, _, _, _, h⟩, k⟩ θ p r l σ q o => ?_
  obtain ⟨r₁, r₂, r₃⟩ := skew_small (ξ := ζ' / 4) l (by linarith) (by linarith)
  filter_upwards [eventually_small ξ, eventually_small (ξ ^ 2 * θ / 2 / C)] with z ⟨_, z₁⟩ ⟨_, z₂⟩ y y0
  filter_upwards [h (2 * σ) σ q r (le_trans (by gcongr) l) y y0] with δ h d D n m
  have d0 := D.1; have := q.trans_le m.1
  have P := plain_square (n := n) (ζ := ζ' * σ) D r₁ r₃ (by nlinarith [m.2])
  have h := h _ _ (fun _ => m) P ⟨d, D.1, n, m.1, le_rfl⟩
  have b : ((blocks d r n n).map (·.sizeIn 0)).sum ≤ 8 * (ζ * θ) := by
    rw [Multiset.map_congr rfl (g := fun m => m.scale 0 * (1 + log r)) fun m x => by rw [Member.sizeIn, skew_blocks d0 r₁ m x], Multiset.sum_map_mul_right]
    calc _ ≤ 4 * σ * (log r + log r) := by gcongr ?_ * (?_ + _); nlinarith [P.sum_le 0, m.2]
      _ ≤ _ := by linarith
  filter_upwards [𝓛.eventually_isBaseAt ∅, 𝓛.eventually_hasSize] with O B s
  have := B.pos
  refine ((L (η := ξ) (η' := 2 * ξ) (μ := (n * d) ^ 2 * O.2) ((s 0).mul (size 0 _ (by simpa using P.main))) ?_ ?_ p (by positivity) x).of_le ‹_›).mono
    fun _ h Y y => (h Y y).mono le_rfl (by linarith)
  · have f := h.trans (B.lower (over_prod ..) (fun _ => ⟨y0, le_rfl⟩) (by positivity))
    rw [← sq] at f
    rw [← mul_assoc, ← le_div_iff₀ this]
    linarith [mul_le_mul_of_nonneg_right z₁ (sq_nonneg (n * d))]
  · rw [le_div_iff₀ ‹_›] at z₂
    linarith [mul_le_mul_of_nonneg_left b (show 0 ≤ C * C' by positivity), mul_le_mul_of_nonneg_right k p.le]

theorem HasWidths.small (W : 𝓛.HasWidths) : Moderate fun η ζ => ∀ r ≥ ζ⁻¹, 1 ≤ log r ∧ ∀ σ > 0, ∀ᶠ A in atTop, ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ d ∈ Ioc 0 δ, ∀ n : ℕ,
    n * d ∈ Icc σ (2 * σ) → Degrees S j (fun _ => (1 + η) * (n * d)) (prod S j (blocks d r n n)) ∧
      𝓛.Wide δ A σ η ((n * d) ^ 2) (η * σ) (prod S j (blocks d r n n)) := by
  refine (W.wide.slack 64 2).mono fun η ζ _ _ _ _ ⟨ζ', _, _, _, _, h⟩ r l => ?_
  obtain ⟨r₁, r₂, r₃⟩ := skew_small (ξ := ζ' / 4) l (by linarith) (by linarith)
  refine ⟨r₂, fun σ q => (h (2 * σ) σ ⟨q, by linarith⟩).mono fun A h => h.mono fun δ h d D n m => ?_⟩
  have P := plain_square (n := n) (ζ := ζ' * σ) D r₁ r₃ (by nlinarith [m.2])
  have := q.trans_le m.1
  exact ⟨P.degrees.mono fun _ => by nlinarith [m.1], sq (n * d) ▸ (h _ _ (fun _ => ⟨by nlinarith [m.1], m.2⟩) P).mono (by nlinarith) le_rfl le_rfl⟩

end RankTwoForms.Heights.Legs
