import Gln.GaussianModel.RankTwo.Heights.Frames.BalancedFrames

namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology ValuedField Points Set Real
variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E}
  {𝓛 : Legs S j} {σ ε ζ θ τ : ℝ}

theorem exists_scale {p : ℝ → Prop} (h : ∀ᶠ d in 𝓝[>] 0, p d) (q : 0 < σ) : ∃ d > 0, ∃ n : ℕ, n * d = σ ∧ p d := by
  obtain ⟨n, o, h⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat σ).eventually (eventually_nhdsWithin_iff.1 h))).exists
  have : 0 < σ / n := by positivity
  exact ⟨_, this, n, by field_simp, h this⟩

theorem Plain.nsmul_const {δ s} (h : Plain ζ δ (fun _ => σ) s) (n : ℕ) : Plain (n * ζ) δ (fun _ => n * σ) (n • s) := (h.nsmul n).near (by simp)

namespace Legs

theorem HasBlocks.base_frames (B : 𝓛.HasBlocks) (W : 𝓛.HasWidths) : Moderate fun η ζ => ∀ H ≥ 1, ∀ σ ∈ Ioc 0 ζ, ∀ᶠ z in 𝓝[>] 0, ∀ᶠ δ in 𝓝[>] 0, ∀ a s s₀,
    (∀ i, a i ∈ Icc (η * H) H) → Plain (ζ * σ) δ a s → Plain δ δ (fun _ => σ) s₀ → ∀ᶠ p in bases S j z, 𝓛.Likely η fun u =>
      ∀ M, 𝓛.IsBaseOn u σ δ s₀ p M → (M.toSample₂ * 𝓛.plain u (s₀ + s)).BalancedAt 𝓛.Q.w H η (a 0 * a 1 * p.2) := by
  refine W.wide.step (2 * (720 * 13 ^ 8) ^ 2) 16 fun η ξ ζ p o x0 _ x _ _ w H l σ ⟨q, _⟩ => ?_
  obtain ⟨τ, e, N, rfl, t, e0, he, e1, lo, hi, N1, xe⟩ := exists_errors p o x0 x
  clear x
  have s₁ : σ ≤ N * σ := le_mul_of_one_le_left q.le N1
  have s₂ : N * σ ≤ 1 := by nlinarith
  have q' := q.trans_le s₁
  have : 0 < H := by linarith
  obtain ⟨A, _, w₁, w₂, w₃⟩ := ((eventually_gt_atTop 0).and ((w σ σ ⟨q, le_rfl⟩).and ((w _ σ ⟨q, s₁⟩).and (w H σ ⟨q, by linarith⟩)))).exists
  filter_upwards [eventually_small (min e (e * σ))] with z ⟨_, z₁⟩
  filter_upwards [w₁, w₂, w₃, eventually_small (min e (e * σ)), eventually_small (ζ * σ / N), eventually_small (ζ * σ)]
    with δ w₁ w₂ w₃ ⟨_, δ₁⟩ δ₂ δ₃ a s s₀ m P P₀
  have P₁ := P₀.mono δ₃.2
  have P₂ := (P₀.nsmul_const N).mono ((le_div_iff₀' (by positivity)).1 δ₂.2)
  have le {a : ℝ} (p : 0 < a) : ξ * a ≤ a := mul_le_of_le_one_left p.le (by linarith)
  have : 0 ≤ a 0 * a 1 := mul_nonneg (le_trans (by positivity) (m 0).1) (le_trans (by positivity) (m 1).1)
  have k : ζ * σ ≤ e * σ := by gcongr; linarith
  filter_upwards [B.of_base (θ := H) (z := z) (σ := σ) (σ' := N * σ)
    (sq σ ▸ (w₁ _ _ (fun _ => ⟨le q, le_rfl⟩) P₁).mono (by linarith [le q]) xe (by gcongr))
    (sq (N * σ) ▸ (w₂ _ _ (fun _ => ⟨le q', le_rfl⟩) P₂).mono (by linarith [le q']) xe (by gcongr))
    ((w₃ a s (fun i => ⟨le_trans (by gcongr) (m i).1, (m i).2⟩) P).mono (le ‹_›) xe (by gcongr))
    (P₁.degrees.mono fun _ => by linarith) (P₂.degrees.mono fun _ => by nlinarith) (over_prod ..) (max_le z₁ δ₁) (by nlinarith) he.le (by linarith),
    Heights.eventually_isUpperBaseAt ∅] with p h late
  have := late.pos
  refine (h.of_le (by linarith)).mono fun u h M b => ?_
  rw [Huge.plain_add, ← mul_assoc]
  exact h _ _ _ _ b.lattice (𝓛.reduces_plain ..) (𝓛.reduces_plain ..) (𝓛.reduces_plain ..)
    (by simpa using (b.balanced one_pos (by simp; linarith)).mono (θ' := H) (by linarith) (le_min_iff.1 δ₁).1)
    ((b.balanced (n := N) (mod_cast N1) s₂).mono (by linarith) (le_min_iff.1 δ₁).1)

variable (𝓛) in
def Stable (y z : ℝ) (v : Weight 𝓛.Q.P) (θ η μ : ℝ) (C : MainLog → Samp 𝓛.K 𝓛.Q.P) : Prop :=
  ∀ᶠ p in 𝓛.late y z z, 𝓛.Likely η fun u => ∀ Y, 𝓛.Reduces u p.1 Y → (Y * C u).BalancedAt v θ η (μ * p.2)

namespace HasFrames
variable (F : 𝓛.HasFrames)
include F

theorem exact (q : 0 < σ) (e : 0 < ε) : ∀ᶠ ζ in 𝓝[>] 0, ∀ᶠ z in 𝓝[>] 0, ∀ y > 0, ∃ D, Degrees S j (fun _ => ε) (prod S j D) ∧
    ∀ s, Plain ζ ζ (fun _ => σ) s → 𝓛.Balances y z ε ε (σ ^ 2) (prod S j D * prod S j s) := by
  obtain ⟨η, ⟨p, o⟩, ⟨-, e₁⟩, -, e₂⟩ := ((eventually_small (1 / 2)).and ((eventually_small ε).and (eventually_small (ε / (2 * σ))))).exists
  obtain ⟨ξ, x, _, h⟩ := F.coarse.exists p o
  obtain ⟨r, l, l'⟩ := exists_ge_ge ξ⁻¹ (ξ ^ 2 / 64)⁻¹
  obtain ⟨r₁, r₂, r₃⟩ := skew_small (ξ := ξ / 4) l' (by linarith) (by linarith)
  obtain ⟨τ, ⟨t, t₁⟩, ⟨-, t₂⟩, -, t₃⟩ := ((eventually_small σ).and ((eventually_small (ε / 2)).and (eventually_small (ξ * (2 * σ) / log r)))).exists
  filter_upwards [h (2 * σ) (by positivity) r l τ t ((le_div_iff₀ (by positivity)).1 t₃), eventually_small (ξ * τ / 2)] with ζ h k
  filter_upwards [h] with z h y y0
  obtain ⟨d, -, n, rfl, h, D⟩ := exists_scale ((h y y0).and (eventually_small ζ k.1)) t
  have P := plain_square (n := n) (ζ := ξ * (n * d) / 2) D r₁ r₃ (by linarith)
  refine ⟨_, P.degrees.mono fun _ => by nlinarith, fun s Q => ?_⟩
  have h := h (fun _ => n * d + σ) _ n (fun _ => ⟨by nlinarith, by linarith⟩) ((P.add Q).mono (by linarith [k.2])) le_rfl (by simp)
  rw [← prod_add]
  exact (h.raise (τ := 0) (μ' := σ ^ 2) (by nlinarith)).mono ((le_div_iff₀ (by positivity)).1 e₂) (by linarith)

theorem exists_frame (q : 0 < σ) (e : 0 < ε) : ∀ᶠ z in 𝓝[>] 0, ∀ y > 0, ∃ s, Degrees S j (fun _ => (1 + ε) * σ) (prod S j s) ∧
    𝓛.Balances y z ε ε (σ ^ 2) (prod S j s) := by
  obtain ⟨η, ⟨p, e₁⟩, -, e₂⟩ := ((eventually_small ε).and (eventually_small (ε * σ / 2))).exists
  obtain ⟨ζ, h, z, _⟩ := ((F.exact q p).and (eventually_small η)).exists
  obtain ⟨L, l, k⟩ := exists_plain (div_pos z q)
  obtain ⟨s, P, -⟩ := k σ q ζ z (fun _ => σ) fun _ => ⟨q.le, le_rfl⟩
  have P := P.mono (ζ' := ζ) (by rw [div_mul_cancel₀ _ q.ne']; exact div_le_self z.le l)
  filter_upwards [h] with z h y y0
  obtain ⟨D, d, h⟩ := h y y0
  use D + s; rw [prod_add]
  exact ⟨(d.mul P.degrees).mono fun _ => by linarith, (h s P).mono e₁ e₁⟩

theorem isBaseOn (q : 0 < σ) (e : 0 < ζ) : ∀ᶠ z in 𝓝[>] 0, ∀ y > 0, ∀ δ > 0, ∃ s, Plain ζ δ (fun _ => σ) s ∧
    ∀ᶠ p in 𝓛.late y z z, 𝓛.Likely ζ fun u => ∀ M : Space 𝓛.K 𝓛.Q.P, M.Valid → 𝓛.Reduces u p.1 M.toSample₂ → 𝓛.IsBaseOn u σ ζ s p M := by
  obtain ⟨η, ⟨p, o⟩, ⟨-, e₁⟩, -, e₂⟩ := ((eventually_small (1 / 2)).and ((eventually_small σ).and (eventually_small (ζ / (⌊1 / σ⌋₊ + 1))))).exists
  rw [le_div_iff₀ (by positivity)] at e₂
  obtain ⟨ξ, -, -, h⟩ := F.blocks.exists p o
  obtain ⟨τ, ⟨t, t₁⟩, -, t₂⟩ := ((eventually_small 1).and (eventually_small (ζ / (2 * σ)))).exists
  obtain ⟨r, l, l'⟩ := exists_ge_ge ξ⁻¹ (τ ^ 2 / 4)⁻¹
  obtain ⟨r₁, -, r₃⟩ := skew_small l' (by linarith) t₁
  filter_upwards [h 1 one_pos r l] with z h y y0 δ δ0
  obtain ⟨d, -, n, N, h, D⟩ := exists_scale ((h y y0).and (eventually_small δ)) q
  refine ⟨_, N ▸ plain_square (n := n) D r₁ r₃ (N ▸ (le_div_iff₀' (by positivity)).1 t₂), ?_⟩
  have mem {k : ℕ} : k ∈ Finset.Icc 1 ⌊1 / σ⌋₊ ↔ 1 ≤ k ∧ k * σ ≤ 1 := by rw [Finset.mem_Icc, Nat.le_floor_iff (by positivity), le_div_iff₀ q]
  have key (k : ℕ) (m : k ∈ Finset.Icc 1 ⌊1 / σ⌋₊) : 𝓛.Balances y z η η ((k * σ) ^ 2) (prod S j (k • Points.blocks d r n n)) := by
    have m : k * σ ∈ Icc η 1 := ⟨e₁.trans (le_mul_of_one_le_left q.le (mod_cast (mem.1 m).1)), (mem.1 m).2⟩
    have := h (k * n) (k * n)
    rw [Nat.cast_mul, mul_assoc, N, mul_one, ← sq] at this
    simpa only [Points.blocks, smul_add, Multiset.nsmul_replicate] using this m m
  filter_upwards [(eventually_all_finset _).2 key, 𝓛.eventually_isUpperBaseAt_legs ∅] with O h late
  have := late.pos
  exact ((Likely.finset h).of_le (by simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; linarith)).mono fun u h M v m =>
    ⟨⟨v, m.isLattice⟩, fun a b => (h _ (mem.2 ⟨a, b⟩) _ (m.mul (𝓛.reduces_plain ..))).mono e₁ (le_trans (le_mul_of_one_le_right p.le (by simp)) e₂)⟩

theorem of_stable (sees : 𝓛.SeesPoints) (p : 0 < θ) (t : 0 < τ) (o : τ ≤ 1) : ∀ᶠ σ in 𝓝[>] 0, ∀ᶠ ζ in 𝓝[>] 0, ∀ᶠ z in 𝓝[>] 0, ∀ y > 0, (𝓛.late y z z).NeBot →
    ∀ s, Plain ζ ζ (fun _ => σ) s → ∀ v ∈ 𝓛.means, ∀ X C, ∀ μ ≥ 0, X.Over (surface S j).const (surface S j).field → (∀ u, 𝓛.IsLattice u X (C u)) →
      𝓛.Stable y z v θ τ μ C → ∀ᶠ p in bases S j ζ, 𝓛.Likely (2 * τ) fun u => ∀ M, 𝓛.IsBaseOn u σ ζ s p M →
        (M.toSample₂ * 𝓛.plain u s * C u).BalancedAt v θ (13 * τ) (μ * p.2) := by
  obtain ⟨e, e0, he⟩ : ∃ e > 0, 720 * e = τ ^ 8 := ⟨τ ^ 8 / 720, by positivity, by ring⟩
  have le := he.trans_le (pow_le_of_le_one t.le o (by simp))
  obtain ⟨N, lo⟩ := exists_nat_ge e⁻¹
  rw [inv_le_iff_one_le_mul₀' e0] at lo
  have N1 : (1 : ℝ) ≤ N := lo.trans (mul_le_of_le_one_left N.cast_nonneg (by linarith))
  obtain ⟨ξ, x, _, sees⟩ := sees.balancedAt.exists (half_pos e0) (by linarith)
  filter_upwards [eventually_small (min 1 (ξ * θ / 4) / N)] with σ ⟨q, k⟩
  rw [le_div_iff₀' (by positivity), le_min_iff] at k
  have s₁ : σ ≤ N * σ := le_mul_of_one_le_left q.le N1
  have s₂ : σ ≤ θ := by nlinarith
  have q' := q.trans_le s₁
  obtain ⟨ε, ⟨ε0, ε₁⟩, -, ε₂⟩ := ((eventually_small (e / 2)).and (eventually_small (e * σ))).exists
  have ε₃ : 4 * ε ≤ σ := by nlinarith
  obtain ⟨ζ', ⟨z0, z₁⟩, f, f'⟩ := ((eventually_small ε).and ((F.exact q ε0).and (F.exact q' ε0))).exists
  filter_upwards [eventually_small ζ', eventually_small (ζ' / N)] with ζ ⟨_, ζ₁⟩ ζ₂
  filter_upwards [f, f', eventually_small ε] with z f f' ⟨_, z₂⟩ y y0 _ s P v m X C μ _ ov c st
  obtain ⟨⟨D, d, f⟩, D', d', f'⟩ := And.intro (f y y0) (f' y y0)
  have P' := (P.nsmul_const N).mono ((le_div_iff₀' (by positivity)).1 ζ₂.2) ζ₁
  filter_upwards [Heights.eventually_isUpperBaseAt {prod S j s * prod S j (N • s)}] with O l
  obtain ⟨T, f, f', st, l'⟩ := ((f s (P.mono ζ₁ ζ₁)).and ((f' _ P').and (st.and (𝓛.eventually_isUpperBaseAt_legs {prod S j D * prod S j D' * (O.1 * prod S j s)})))).exists
  refine ((f.and (f'.and st)).mem.of_le (by linarith)).mono fun u ⟨i, f, f', st⟩ M b => ?_
  have r {X} := 𝓛.exists_reduces (X := X) u
  obtain ⟨Y, y⟩ := r l'.over; obtain ⟨E, e₁⟩ := r d.over; obtain ⟨E', e₂⟩ := r d'.over
  have := l.pos; have := l'.pos
  have pl := 𝓛.isLattice_plain u
  have lat := (y.mul (e₁.mul e₂)).isLattice
  have deg := l'.degrees.mul (d.mul d')
  have gauss {a X M θ' η μ} (d : Degrees S j a X) (l : 𝓛.IsLattice u X M) (b : M.BalancedAt 𝓛.Q.w θ' η μ) (h : a 0 ≤ ξ * θ ∧ θ' ≤ θ ∧ η ≤ e / 2 ∧ 0 < θ')
      (q : 0 ≤ μ) : M.BalancedAt v θ e μ := add_halves e ▸ sees i d l (b.mono h.2.1 h.2.2.1 h.2.2.2) h.1 p q v m
  have := l.precedes (ξ := (τ ^ 2) ^ 2) (σ := σ) (σ' := N * σ) (e := e) l' (by simp) (by simp) (P.degrees.mono fun _ => by linarith) (P'.degrees.mono fun _ => by nlinarith)
    ((d.mul d').mono fun _ => by linarith) m b.lattice lat (pl _) (pl _)
    (gauss (η := ζ) (θ' := σ) (l.degrees.mul P.degrees) (b.lattice.mul (pl _)) (by simpa using b.balanced one_pos (by simp; linarith)) (by and_intros <;> linarith) (by positivity))
    (gauss (l.degrees.mul P'.degrees) (b.lattice.mul (pl _)) (b.balanced (mod_cast N1) k.1) (by and_intros <;> linarith) (by positivity))
    (gauss (η := ε) (θ' := ε) (deg.mul P.degrees) (lat.mul (pl _)) (by convert e₂.isLattice.balancedAt (f _ (y.mul (e₁.mul (𝓛.reduces_plain ..)))) using 1; ac_rfl)
      (by and_intros <;> linarith) (by positivity))
    (gauss (η := ε) (θ' := ε) (deg.mul P'.degrees) (lat.mul (pl _)) (by convert e₁.isLattice.balancedAt (f' _ (y.mul (e₂.mul (𝓛.reduces_plain ..)))) using 1; ac_rfl)
      (by and_intros <;> linarith) (by positivity))
    (by simp only [max_le_iff, le_min_iff]; and_intros <;> linarith) (by nlinarith) (by linarith) (by bound)
  exact (this.balancedAt (η := τ) (Λ := μ * O.2) m (b.lattice.mul (pl _)) lat (c u) (by simp [ov, deg.over, l.over.mul (over_prod ..)])
    (by convert (e₁.mul e₂).isLattice.balancedAt (st Y y) m using 1; exacts [by ac_rfl, by field_simp]) o).mono le_rfl (by linarith)

end RankTwoForms.Heights.Legs.HasFrames
