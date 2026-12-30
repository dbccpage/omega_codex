import Gln.GaussianModel.RankTwo.Algebraicity.Gauss.ProductReading

noncomputable section
namespace RankTwoForms.Algebraicity₂.Gauss
open GaussianFoundations GaussianFoundations.Galois Maass Surf BlindNearClassOrthogonality Filter Topology
open scoped RealInnerProductSpace

variable {K N L M : Ground} (j : K.Hom N) {ε : ℝ}

theorem exists_tests_approx_product (f : K.Hom M) (V W) (e : 0 < ε) : ∃ (n : ℕ) (b : N.k.Sub (Fin n)) (Z Z' : _) (c C : ℝ), 0 ≤ C ∧ ∀ p : Pair j f,
    |p.inner V W - (c + C * (rk (p.left.emb b ⊓ p.right.emb Z) - rk (p.left.emb b ⊓ p.right.emb Z')))| ≤ ε := by
  obtain ⟨m, n, b, Z, Z', c, C, c0, h, -⟩ := (show Splits M.id W from IsChange.prim_id M.id.change W ▸ splits_prim M.id W).exists_tests_of_splits j f V e
  refine ⟨_, (b.right (Fin m)).reindex finProdFinEquiv, Z.reindex finProdFinEquiv, Z'.reindex finProdFinEquiv, c, C, c0, fun p => ?_⟩
  simp only [Lax.map_reindex, ← Lin.Sub.reindex_inf, rk_reindex, Lax.map_right]
  exact h p

instance : Products where
  tendsto {K N M j f I 𝒰 p q} V W t := Metric.tendsto_nhds.2 fun ε e => by
    obtain ⟨n, b, Z, Z', c, C, -, h⟩ := exists_tests_approx_product j f V W (ε := ε / 3) (by positivity)
    have k (Z : M.k.Sub (Fin n)) : Tendsto (fun i => rk ((p i).left.emb b ⊓ (p i).right.emb Z)) 𝒰 (𝓝 (rk (q.left.emb b ⊓ q.right.emb Z))) :=
      tendsto_pi_nhds.1 t ⟨n, .inf (.var (.inr b)) (.var (.inl Z))⟩
    filter_upwards [Metric.tendsto_nhds.1 ((((k Z).sub (k Z')).const_mul C).const_add c) (ε / 3) (by positivity)] with i k
    have a := abs_le.1 (h (p i))
    have b := abs_le.1 (h q)
    rw [Real.dist_eq, abs_lt] at k ⊢
    constructor <;> linarith [a.1, a.2, b.1, b.2, k.1, k.2]

variable (d : K.Hom L) {g : L.Hom M} {Δ : M.S.Prim} {D : L.S.Prim}

theorem exists_separating (t : IsTrue (Δ + g.prim D)) (V) (e : 0 < ε) : ∃ (m n : ℕ) (b : N.k.Sub (Fin n)) (Z Z' : _) (c C : ℝ), 0 ≤ C ∧
    (∀ p : Pair j (g.comp d), p.inner V Δ ≤
      c + C * (rk (p.left.emb (b.right (Fin m)) ⊓ p.right.emb (g.emb Z)) - rk (p.left.emb (b.right (Fin m)) ⊓ p.right.emb Z'))) ∧
    ∃ S : Set Site, S.Countable ∧ On Sᶜ b ∧ ∀ {B : Ground} {i : L.Hom B} (q : Pair i g), (∀ V, q.inner V Δ = 0) → ∀ b' : B.k.Sub (Fin n), On Sᶜ b' →
      c + C * (rk (q.left.emb (b'.right (Fin m)) ⊓ q.right.emb (g.emb Z)) - rk (q.left.emb (b'.right (Fin m)) ⊓ q.right.emb Z')) ≤ ε := by
  obtain ⟨m, n, b, Z, Z', c, C, c0, h, k⟩ := (splits_of_true t).exists_tests_of_splits j d V (half_pos e)
  simp only [Lax.map_right]
  exact ⟨m, n, b, Z, Z', c + ε / 2, C, c0, fun p => by have := (abs_le.1 (h p)).2; unfold Spot.test at this; linarith,
    k.imp fun S => .imp_right <| .imp_right fun k _ _ q z b o => by have := k q z b o; unfold Spot.test at this; linarith⟩

variable {j d}

theorem blind_inner_eq_zero_of_approximations (t : IsTrue (Δ + g.prim D)) (p : Pair j (g.comp d))
    (h : ∀ (m n : ℕ) (b : N.k.Sub (Fin n)) Z Z' (S : Set Site), S.Countable → On Sᶜ b → ∀ ε > 0,
      ∃ (B : Ground) (i : L.Hom B) (q : Pair i g) (b' : B.k.Sub (Fin n)), On Sᶜ b' ∧ (∀ V, q.inner V Δ = 0) ∧
      rk (p.left.emb (b.right (Fin m)) ⊓ p.right.emb (g.emb Z)) - rk (p.left.emb (b.right (Fin m)) ⊓ p.right.emb Z') ≤
        rk (q.left.emb (b'.right (Fin m)) ⊓ q.right.emb (g.emb Z)) - rk (q.left.emb (b'.right (Fin m)) ⊓ q.right.emb Z') + ε) (V) : p.inner V Δ = 0 := by
  suffices ∀ V, p.inner V Δ ≤ 0 from (this V).antisymm (by simpa [Pair.inner] using this (-V))
  refine fun V => le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨m, n, b, Z, Z', c, C, c0, a, S, s, o, z⟩ := exists_separating j d t V (half_pos e)
  obtain ⟨δ, d0, small⟩ := exists_pos_mul_lt (half_pos e) C
  obtain ⟨B, i, q, b', o, blind, l⟩ := h m n b Z Z' S s o δ d0
  linear_combination a p + z q blind b' o + C * l + small.le

theorem blind_inner_eq_zero_ultraproduct (t : IsTrue (Δ + g.prim D)) {I : Type} (𝒰 : Ultrafilter I) {B : I → Ground} {i : ∀ a, L.Hom (B a)} (q : ∀ a, Pair (i a) g)
    (h : ∀ a V, (q a).inner V Δ = 0) {U W} (u : L.S.IsChange U (.ulim 𝒰 fun a => (i a).emb)) (v : U.IsChange W (.uprod 𝒰 fun a => (q a).left.emb))
    (w : M.S.IsChange W (.ulim 𝒰 fun a => (q a).right.emb)) (V) : ⟪v.prim V, w.prim Δ⟫ = 0 := by
  refine blind_inner_eq_zero_of_approximations (N := ⟨_, U⟩) (j := ⟨_, u⟩) (d := L.id) t ⟨⟨_, W⟩, ⟨_, v⟩, ⟨_, w⟩, Ground.Hom.ext (SitedFieldEmbedding.ext fun _ _ X => ?_)⟩ (fun m n b Z Z' S _ o ε e => ?_) V
  · have comm a : (q a).left.emb ((i a).emb X) = (q a).right.emb (g.emb X) := congrArg (·.emb X) (q a).comm
    simp [comm]
  obtain ⟨b, _, off, rfl⟩ := exists_ultralimit_on o
  have k (Z) := tendsto_rk_ultralimit 𝒰 fun a => (q a).left.emb ((b a).right (Fin m)) ⊓ (q a).right.emb Z
  obtain ⟨a, l⟩ := (((k (g.emb Z)).sub (k Z')).eventually_const_le (sub_lt_self _ e)).exists
  exact ⟨_, _, q a, b a, off a, h a, by simpa using sub_le_iff_le_add.1 l⟩

end RankTwoForms.Algebraicity₂.Gauss
