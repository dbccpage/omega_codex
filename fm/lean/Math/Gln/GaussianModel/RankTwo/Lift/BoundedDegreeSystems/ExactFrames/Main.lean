import Gln.GaussianModel.RankTwo.Lift.BoundedDegreeSystems.ExactFrames.TermBounds
import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Defs
import Gln.GaussianModel.RankTwo.MainComponent.Frames.Main

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Component Lift Heights Points Set Filter Topology

namespace Lift.Exact
variable {K : Lin} [Tensor K] [ValuedField K] {P I : Type} {𝒰 : Ultrafilter I} {X Y : I → Samp K P} {w γ : Weight P} [w.IsMean] [γ.IsMean]
  {𝒱 : Set (Set P)} {κ a' b' A' : I → ℝ} {a b A H s ε : ℝ}

theorem eventually_close (h : Tendsto a' 𝒰 (𝓝 a)) (p : 0 < a) (q : a < H) (e : 0 < s) : ∀ᶠ i in 𝒰, Close H s a (a' i) := by
  filter_upwards [h (Icc_mem_nhds p q), h (Metric.closedBall_mem_nhds a e)] with i m d
  exact .of_mem ⟨p.le, q.le⟩ m (Metric.mem_closedBall'.1 d)

theorem hulls_of_tendsto (h : ∀ ε > 0, ∀ᶠ i in 𝒰, (X i).Hulls w γ 𝒱 (κ i) a b H ε) (p : Tendsto a' 𝒰 (𝓝 a)) (q : Tendsto b' 𝒰 (𝓝 b))
    (a₀ : 0 < a) (b₀ : 0 < b) (e : 0 < ε) : ∀ᶠ i in 𝒰, (X i).Hulls w γ 𝒱 (κ i) (a' i) (b' i) H ε := by
  obtain ⟨M, o, a₁, b₁⟩ : ∃ M, 1 ≤ M ∧ a < M ∧ b < M := ⟨1 + a + b, by grind⟩
  have s : 0 < ε / 2 / (34 * max M H ^ 2) := by positivity
  filter_upwards [h _ (half_pos e), eventually_close p a₀ a₁ s, eventually_close q b₀ b₁ s] with i h p q
  exact (h.near p q a₀.le b₀.le o).mono le_rfl (by rw [mul_div_cancel₀ _ (by positivity), add_halves])

theorem matches_of_tendsto (h : ∀ ε > 0, ∀ᶠ i in 𝒰, (X i).Matches (Y i) γ (κ i) a b A H ε) (p : Tendsto a' 𝒰 (𝓝 a)) (q : Tendsto b' 𝒰 (𝓝 b))
    (r : Tendsto A' 𝒰 (𝓝 A)) (a₀ : 0 < a) (b₀ : 0 < b) (A₀ : 0 < A) (u : ∀ i, 0 < κ i) (e : 0 < ε) :
    ∀ᶠ i in 𝒰, (X i).Matches (Y i) γ (κ i) (a' i) (b' i) (A' i) H ε := by
  obtain ⟨M, o, a₁, b₁, A₁⟩ : ∃ M, 1 ≤ M ∧ a < M ∧ b < M ∧ A < M := ⟨1 + a + b + A, by grind⟩
  have s : 0 < ε / 2 / (40 * M ^ 3) := by positivity
  filter_upwards [h _ (half_pos e), eventually_close p a₀ a₁ s, eventually_close q b₀ b₁ s, eventually_close r A₀ A₁ s, r.eventually_const_le A₀] with i h p q r A₀
  exact (h.near (u i).le (by positivity) p q r a₀.le b₀.le A₀ o).mono le_rfl (by rw [mul_div_cancel₀ _ (by positivity), add_halves])

theorem exists_pos_limit (𝒰 : Ultrafilter I) (h : ∀ i, a' i ∈ Icc a b) (p : 0 < a) : ∃ x > 0, Tendsto a' 𝒰 (𝓝 x) :=
  (isCompact_Icc.ultrafilter_le_nhds' (𝒰.map a') (Ultrafilter.mem_map.2 (univ_mem' h))).imp fun _ h => ⟨p.trans_le h.1.1, h.2⟩

end Lift.Exact

open Lift.Exact

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E}

theorem Heights.Legs.HasExactFrames.hasExact {𝓛 : Legs S j} {𝓢 : Surface 𝓛.K 𝓛.Q.P} (h : 𝓛.HasExactFrames 𝓢) (F : 𝓛.Fits 𝓢)
    (C : ∀ (I : Type) (𝒰 : Ultrafilter I) [Unbounded (𝒰 : Filter I)], OppositeSectionBounds 𝓢 𝒰 ∧ Maximum 𝓢 𝒰 ∧ Lines 𝓢 𝒰 ∧ Component.Exact 𝓢 𝒰) : 𝓛.HasExact := by
  intro H o ε e z p 𝒱 f v
  refine ((h (𝓛.IsExact 𝒱 H ε) (fun I 𝒰 _ δ r κ u M x _ B => ?_) z p).mono fun _ => Eventually.frequently).frequently
  obtain ⟨_, _, _, _⟩ := C I 𝒰
  have worst {p : I → ℕ → Prop} {q r : I → ℕ → ℕ → Prop} {s : I → ℕ → ℕ → ℕ → Prop} (h : ∀ m k n : I → ℕ, (∀ i, p i (m i)) → (∀ i, p i (k i)) →
      (∀ i, p i (n i)) → ∃ i, q i (m i) (k i) ∧ r i (m i) (k i) ∧ s i (m i) (k i) (n i)) :
      ∃ i, ∀ m k, p i m → p i k → q i m k ∧ r i m k ∧ ∀ n, p i n → s i m k n := by
    by_contra c
    have this (i) : ∃ m k n, p i m ∧ p i k ∧ p i n ∧ ¬(q i m k ∧ r i m k ∧ s i m k n) := by
      by_contra! h
      exact c ⟨i, fun m k x y => ⟨(h m k k x y y).1, (h m k k x y y).2.1, fun n z => (h m k n x y z).2.2⟩⟩
    choose m k n x y z c using this
    exact (h m k n x y z).elim c
  refine worst fun m k n m₁ k₁ n₁ => ?_
  obtain ⟨a, a₀, a₁⟩ := exists_pos_limit 𝒰 k₁ (by positivity)
  obtain ⟨b, b₀, b₁⟩ := exists_pos_limit 𝒰 m₁ (by positivity)
  obtain ⟨A, A₀, A₁⟩ := exists_pos_limit 𝒰 n₁ (by positivity)
  obtain ⟨c, c₀, c₁⟩ := exists_pos_limit 𝒰 (fun i => Real.exp_monotone.mapsTo_Icc (fst_mem_of_legBox (x i).2.2)) (Real.exp_pos _)
  have s (i) : (pairAt (δ i) (r i) (u i)).2.scale 1 = δ i ∧ (pairAt (δ i) (r i) (u i)).1.scale 0 = (u i).1.exp * δ i := by
    simp [pairAt, (x i).1, mul_comm]
  have t (i m k) : 𝓛.plain (u i) (blocks (δ i) (r i) m k) = 𝓛.Q.plain (pair (pairAt (δ i) (r i) (u i)) m k) := by
    simp [Sample.plain, blocks, pair, pairAt]; rfl
  have d : Component.Degrees 𝒰 a (c * b) (fun i => pairAt (δ i) (r i) (u i)) m k := ⟨by simpa only [s], (c₁.mul b₁).congr fun i => by rw [(s i).2]; ring⟩
  have d' : Component.Degrees 𝒰 A 0 (fun i => pairAt (δ i) (r i) (u i)) 0 n := ⟨by simpa only [s], by simpa using tendsto_const_nhds⟩
  have N := B.isFrame F.fits d
  simp only [t, ← F.w_eq, ← F.g_eq, ← F.plane_eq]
  refine ((hulls_of_tendsto (fun _ => N.hulls f v H) a₁ (c₁.mul b₁) a₀ (by positivity) e).and ((N.flat.maximum f v H e).and
    (matches_of_tendsto (fun _ => N.matches (B.rect_blocks d' F.fits) ?_ H) a₁ (c₁.mul b₁) A₁ a₀ (by positivity) A₀ B.pos e))).exists
  convert B.isFrame F.fits (d.add d') using 1
  · funext i; simp [pair, Multiset.replicate_add, Sample.plain, mul_assoc]
  · simp

end RankTwoForms
