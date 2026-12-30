import Gln.GaussianModel.SteinbergRankThree.Surface.RationalFrames.Grids
import Gln.GaussianModel.SteinbergRankThree.Surface.GenericRank

namespace SteinbergRankThree.Surface
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset

variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {G : HaarGroup} {P P' I J : Type} [MulAction G P] [MulAction G P']
  [MulAction G I] [MulAction G J] {S : Surface Ω G P} {S' : Surface Ω' G P'} {c : I →[G] P} {c' : I →[G] P'} {s : Set P} {H : Set G}

variable (S c) in
def HasSubquadraticCells (B : Set I) : Prop := ∃ᶠ α in thin G, ∀ δ > 0, ∀ᶠ w in atTop, ∃ T ∈ S.frames, T.width = w ∧ ∀ (n : ℕ) (x : Fin n → I), (∀ j, x j ∈ B) →
  T.unit * (n * α.area) ≤ exc T.space (univ.inf fun j => T.K (c (x j)) α) → n ≤ δ * w ^ 2

variable (S c H) in
def Spreads : Prop := ∀ B, S.HasSubquadraticCells c B → ∀ V ∈ 𝓝 (1 : G), ∀ ε > (0 : ℝ),
  ∃ n > 0, ∃ u : Fin n → G, (∀ j, u j ∈ H) ∧ ∀ i, {j | ∀ v ∈ V, v • u j • i ∈ B}.ncard ≤ ε * n

theorem tendsto_smul_generic_prod : Tendsto (fun p : G × P => p.1 • p.2) (𝓝 1 ×ˢ S.generic) S.generic := fun s h => by
  obtain ⟨f, m, ε, p, h⟩ := S.exists_isMeet h
  have near : ∀ᶠ g : G in 𝓝 1, ∀ x, f (g • x) ≤ f x + ε / 2 := by
    obtain ⟨n, T, ψ, X, -, rfl⟩ := m
    filter_upwards [eventually_all.2 fun i => (T i).eventually_K_smul (ψ i) (ε := ε / 2 / (n + 1)) (by positivity)] with g l x
    have a : dist (Frame.block T ψ (g • x)) (Frame.block T ψ x) ≤ ε / 2 := by
      grw [Frame.block, Frame.block, dist_pi, sum_le_sum fun i _ => (l i x).le]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith
    linarith [(abs_le.1 (abs_rk_sub_le (Frame.block T ψ (g • x) ⊓ X) (Frame.block T ψ x ⊓ X))).2,
      Copying.dist_inf_right_le (Frame.block T ψ (g • x)) (Frame.block T ψ x) X]
  exact (near.prod_mk (m.tendsto.eventually_lt_const (lt_add_of_pos_right _ (half_pos p)))).mono fun q k => h _ (by linarith [k.1 q.2, k.2])

namespace Spreads

theorem most (h : S.Spreads c H) (m : s ∈ S.generic) {ε : ℝ} (p : 0 < ε) :
    ∃ n > 0, ∃ u : Fin n → G, (∀ j, u j ∈ H) ∧ ∀ i, {j | u j • c i ∉ s}.ncard ≤ ε * n := by
  obtain ⟨V, v, t, m, k⟩ := mem_prod_iff.1 (tendsto_smul_generic_prod m)
  have few : S.HasSubquadraticCells c {i | c i ∉ t} := (S.ncard_special_le₂ m).frequently.mono fun α h δ p => by
    obtain ⟨w₀, h⟩ := h δ p
    filter_upwards [eventually_ge_atTop w₀, eventually_gt_atTop 0] with w l p
    obtain ⟨T, m, rfl⟩ := S.exists_frame p
    exact ⟨T, m, rfl, fun n x (b : ∀ j, c (x j) ∉ t) i => by simpa [b] using h T m l n _ i⟩
  obtain ⟨n, q, u, m, h⟩ := h _ few _ (inv_mem_nhds_one G v) ε p
  refine ⟨n, q, u, m, fun i => (h i).trans' (Nat.cast_le.2 (Set.ncard_le_ncard fun j b v m a => b ?_))⟩
  simpa using k (Set.mk_mem_prod m a)

theorem cover (h : S.Spreads c H) (m : s ∈ S.generic) : ∃ F : Finset G, ↑F ⊆ H ∧ ∀ i, ∃ g ∈ F, g • c i ∈ s := by
  classical
  obtain ⟨n, p, u, m, h⟩ := h.most m one_half_pos
  refine ⟨univ.image u, by simpa [Set.range_subset_iff], fun i => ?_⟩
  by_contra! k
  have a : (n : ℝ) ≤ 2⁻¹ * n := by simpa [fun j => k (u j) (by simp)] using h i
  linarith [Nat.cast_pos (α := ℝ).2 p]

theorem dense (h : S.Spreads c H) (i) : ∃ᶠ x in S.generic, ∃ g ∈ H, x = g • c i :=
  frequently_iff.2 fun m => let ⟨_, l, k⟩ := h.cover m; let ⟨g, a, b⟩ := k i; ⟨_, b, g, l a, rfl⟩

theorem comp (h : S.Spreads c H) (f : J →[G] I) : S.Spreads (c.comp f) H := fun B few V v ε p => by
  obtain ⟨n, q, u, m, h⟩ := h (f '' B) (few.mono fun α h δ p => (h δ p).mono fun w ⟨T, m, e, h⟩ => ⟨T, m, e, fun n x b => by
    choose y b e using b
    simpa [e] using h n y b⟩) V v ε p
  exact ⟨n, q, u, m, fun i => (h (f i)).trans' (Nat.cast_le.2 (Set.ncard_le_ncard fun j b v m => ⟨_, b v m, by simp⟩))⟩

theorem transport (h : S.Spreads c H) (k : ∀ U ∈ S'.frames, ∃ T ∈ S.frames, T.width = U.width ∧ ∀ (n : ℕ) (x : Fin n → I) α,
    exc U.space (univ.inf fun j => U.K (c' (x j)) α) / U.unit = exc T.space (univ.inf fun j => T.K (c (x j)) α) / T.unit) : S'.Spreads c' H :=
  fun B few => h B <| few.mono fun α h δ p => (h δ p).mono fun w ⟨U, m, e, h⟩ =>
    have ⟨T, m, a, k⟩ := k U m
    ⟨T, m, a.trans e, fun n x b l => h n x b (by rwa [← le_div_iff₀' U.unit_pos, k, le_div_iff₀' T.unit_pos])⟩

theorem full [IsRich Ω] (h : S.Spreads c H) : S.full.Spreads c H :=
  h.transport fun _ ⟨T, m, h⟩ => ⟨T, m, h.width.symm, fun _ x α => h.excess_div_unit_eq_of_isCopy₂ (.finsetInf fun j _ => .K ⟨(), rfl, rfl⟩ (c (x j)) α)⟩

end Spreads

theorem Ext.spreads (e : S.Ext S') (f : S'.frames = e.frame '' S.frames) (h : S.Spreads c H) : S'.Spreads (e.pt.comp c) H :=
  h.transport <| f ▸ Set.forall_mem_image.2 fun T m => ⟨T, m, (e.width_eq m).symm, fun _ _ _ => by
    simp only [MulActionHom.comp_apply, e.unit_eq m, e.space_eq m, e.K_eq m, ← Hom.map_finsetInf, Emb.excess_hom_eq]⟩

end SteinbergRankThree.Surface
