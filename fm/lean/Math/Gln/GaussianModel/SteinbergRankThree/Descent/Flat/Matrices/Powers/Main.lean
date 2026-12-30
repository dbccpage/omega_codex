import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Matrices.Limit
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Matrices.Powers.RankSemiring

namespace SteinbergRankThree.Descent.Matrices

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv Filter

variable {κ : Type} [Finite κ] {K F : Lin} [Tensor K] [Tensor F] {S P : Set Site}

theorem Powers.exists_control {Ω α : Type*} {R : Subsemiring (Ω → ℝ)} (nonneg : ∀ f ∈ R, 0 ≤ f) {f : α → Ω → ℝ} (mem : ∀ a, f a ∈ R) (s : Finset α)
    (z : Ω) {δ : ℝ} (pos : 0 < δ) : ∃ u ∈ R, ∀ x, u x ≤ u z + 1 → ∀ a ∈ s, f a x ≤ f a z + δ := by
  obtain ⟨k, large⟩ := exists_lt_nsmul pos 2
  obtain ⟨n, one, le⟩ := ((eventually_ge_atTop 1).and (s.eventually_all.2 fun a _ => eventually_ge_atTop ⌈k * f a z⌉₊)).exists
  let v (a) : Ω → ℝ := k • f a + (n - ⌈k * f a z⌉₊ : ℕ)
  have r (a) : v a ∈ R := add_mem (nsmul_mem (mem a) k) (natCast_mem ..)
  have e {a} (m : a ∈ s) (x) : v a x = k * f a x + (n - ⌈k * f a z⌉₊) := by simp [v, le a m]
  have one : (1 : ℝ) ≤ n := mod_cast one
  obtain ⟨m, high⟩ := pow_unbounded_of_one_lt (s.card + 1 : ℝ) ((one_lt_div (by positivity)).2 (lt_add_one (n : ℝ)))
  rw [div_pow, lt_div_iff₀ (by positivity)] at high
  refine ⟨∑ a ∈ s, v a ^ m, sum_mem fun a _ => pow_mem (r a) m, fun x h a i => ?_⟩
  simp only [Finset.sum_apply, Pi.pow_apply] at h
  have lo := s.single_le_sum (f := (v · x ^ m)) (fun a _ => pow_nonneg (nonneg _ (r a) x) m) i
  have hi := s.sum_le_card_nsmul (v · z ^ m) (n ^ m) fun a i =>
    pow_le_pow_left₀ (nonneg _ (r a) z) (by linarith [e i z, Nat.le_ceil (k * f a z)]) m
  rw [nsmul_eq_mul] at hi large
  have lt : v a x < n + 1 := lt_of_pow_lt_pow_left₀ m (by positivity) (by linarith [one_le_pow₀ (n := m) one])
  exact (lt_of_mul_lt_mul_left (by linarith [e i x, Nat.ceil_lt_add_one (mul_nonneg k.cast_nonneg (nonneg _ (mem a) z))]) k.cast_nonneg).le

variable (F S P κ) in
theorem Test.exists_small : ∃ (C : Type) (τ : C → Test F S P κ), ∀ t : Test F S P κ, ∃ c, ∀ {E : Lin} [Tensor E] (σ : SitedFieldEmbedding F E) X,
    t.val σ X = (τ c).val σ X := by
  refine ⟨Σ' (m n : ℕ) (g : Fin m → Perm Site) (Y : F.Sub (Fin m × Fin n × κ)),
    (Pairwise fun a b => Disjoint (g a '' (S ∪ P)) (g b '' (S ∪ P))) ∧ On (⋃ a, g a '' S)ᶜ Y, fun ⟨_, _, g, Y, d, o⟩ => ⟨_, _, g, Y, d, o⟩, fun t => ?_⟩
  obtain ⟨m, ⟨u⟩⟩ := Finite.exists_equiv_fin t.α
  obtain ⟨n, ⟨v⟩⟩ := Finite.exists_equiv_fin t.ι
  let w := u.prodCongr (v.prodCongr (.refl κ))
  refine ⟨⟨m, n, t.g ∘ u.symm, t.Y.reindex w, t.disjoint.comp_of_injective u.symm.injective,
    Class.reindex _ (u.symm.surjective.iUnion_comp (t.g · '' S) ▸ t.off)⟩, fun σ X => (rk_reindex w _).symm.trans (congrArg rk ?_)⟩
  ext; simp [copies, w, u.surjective.forall, v.surjective.forall]

theorem exists_rises (e : SitedFieldEmbedding K F) {G : F.Sub κ} (s : S.Countable) (p : P.Countable) (o : On (S ∪ P) G)
    (h : ∀ t : Test F S P κ, ∀ δ > 0, ∃ (c : FlatAmalgam e) (X : c.N.Sub κ), On (S ∪ P) X ∧ rk X = rk G ∧ Stable P (rk X) 0 X ∧ Keeps S G X ∧
      t.val (.id F) G ≤ t.val c.right (c.left X) + δ) :
    ∃ (c : FlatAmalgam e) (X : c.N.Sub κ), On (S ∪ P) X ∧ rk X = rk G ∧ Stable P (rk X) 0 X ∧ Keeps S G X ∧
      ∀ t : Test F S P κ, t.val (.id F) G ≤ t.val c.right (c.left X) := by
  classical
  obtain ⟨C, τ, small⟩ := Test.exists_small κ F S P
  choose b mem using fun a => Powers.isRank_test (r := rk G) s p (τ a)
  have (i : Finset C × ℕ) : ∃ (c : FlatAmalgam e) (X : c.N.Sub κ), On (S ∪ P) X ∧ rk X = rk G ∧ Stable P (rk X) 0 X ∧ Keeps S G X ∧
      ∀ a ∈ i.1, (τ a).val (.id F) G ≤ (τ a).val c.right (c.left X) + 1 / (i.2 + 1) := by
    obtain ⟨u, m, control⟩ := Powers.exists_control (R := Powers.ranks F κ (rk G) s p)
      (fun f m x => (m ∅ Set.countable_empty).elim fun φ => (φ.eq x).2 ▸ exc_nonneg ..) mem i.1 ⟨.id F, G, o, rfl⟩ (Nat.one_div_pos_of_nat (n := i.2))
    obtain ⟨t, v, eq⟩ := Powers.IsRank.exists_test m
    obtain ⟨c, X, x, r, stable, keeps, l⟩ := h t 1 one_pos
    refine ⟨c, X, x, r, stable, keeps, fun a m => ?_⟩
    linarith [control ⟨c.right, c.left X, c.left.on x, by simpa⟩ (by simp only [eq]; linarith) a m]
  choose c X x r stable keeps l using this
  have := HasLim.of_on (s.union p) x
  obtain ⟨𝒰, u⟩ := Ultrafilter.exists_le (atTop ×ˢ atTop : Filter (Finset C × ℕ))
  refine ⟨.uprod 𝒰 c, ulim 𝒰 X, on_ultralimit (.of_forall x), rk_ultralimit_eq (by simp [r]), .ulim (.of_forall stable) (tendsto_rk_ultralimit 𝒰 X) tendsto_const_nhds,
    fun f g fix k => by simpa using ultralimit_mono₄ (𝒰 := 𝒰) (.of_forall fun i => keeps i fix k), fun t => ?_⟩
  obtain ⟨a, eq⟩ := small t
  rw [eq, eq, ← add_zero (Test.val _ (FlatAmalgam.right _) _)]
  refine ge_of_tendsto (.add ?_ (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_snd.mono_left u)))
    (((tendsto_fst.mono_left u).eventually_ge_atTop {a}).mono fun i m => l i a (m (by simp)))
  simpa [Test.val, copies] using FlatAmalgam.tendsto_test 𝒰 c (τ a).g (fun _ i => (X i).right (τ a).ι) (τ a).Y

end SteinbergRankThree.Descent.Matrices
