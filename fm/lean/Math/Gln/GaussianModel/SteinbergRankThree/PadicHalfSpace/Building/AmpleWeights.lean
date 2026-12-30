import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.NefWeights

noncomputable section
namespace SteinbergRankThree.Half
open scoped NNReal MatrixGroups Matrix
open Function Set Filter

variable [Datum] {P Q : Type} [Leaf P] [Leaf Q] {ι : Type} [Fintype ι] {A : ι → Type} [∀ i, Leaf (A i)]

theorem Ample.nef {ω : P → ℝ≥0} (h : Ample ω) (𝕜) : Nef 𝕜 ω := fun R =>
  let ⟨_, _, h⟩ := h; (h R).imp fun _ h => ⟨fun g m => (h.1 g m).isFn.mono bot_le, h.2⟩

theorem height_le_iff_walls {z : P} {C} : height z ≤ C ↔ 1 ≤ C ∧ (∀ i, ‖coord z i‖₊ ≤ C) ∧ ∀ a ∈ walls (P := P), ‖(a (coord z))⁻¹‖₊ ≤ C := by
  simp only [height_le, generators, mem_union, or_imp, forall_and, forall_mem_range, forall_mem_image]

theorem height_prod (z : P × Q) : height z = height z.1 ⊔ height z.2 := eq_of_forall_ge_iff fun C => by
  simp only [sup_le_iff, height_le_iff_walls, coord_inl, coord_inr, Sum.forall, walls, mem_union, or_imp, forall_and, forall_mem_image]; tauto

theorem height_pi_le {z : ∀ i, A i} {C} : height z ≤ C ↔ 1 ≤ C ∧ ∀ i, height (z i) ≤ C := by
  simp only [height_le_iff_walls]
  refine and_congr_right fun l => ⟨fun h i => ⟨l, fun j => h.1 ⟨i, j⟩, fun a m => h.2 (fun x => a fun j => x ⟨i, j⟩) (mem_iUnion.2 ⟨i, a, m, rfl⟩)⟩,
    fun h => ⟨fun v => (h v.1).2.1 v.2, fun a m => ?_⟩⟩
  obtain ⟨i, u, k, rfl⟩ := mem_iUnion.1 m
  exact (h i).2.2 u k

namespace IsPeak

variable {ω : P → ℝ≥0} {C : ℕ} {θ : P → Cl}

theorem div_le_one (h : IsPeak ω C θ) (z) : ‖θ z‖₊ / ω z ≤ 1 := div_le_one_of_le₀ (h.le z) zero_le

theorem mono (h : IsPeak ω C θ) {D} (l : C ≤ D) : IsPeak ω D θ :=
  { h with
    decay y z := by
      grw [pow_le_pow_right_of_le_one' (mul_le_one' (h.div_le_one y) (h.div_le_one z)) l, h.decay]
      exact pow_le_pow_right' (one_le_mul one_lt_ell.le (one_le_height y)) l }

theorem prod {ω' : Q → ℝ≥0} {η} (a : IsPeak ω C θ) (b : IsPeak ω' C η) : IsPeak (fun z : P × Q => ω z.1 * ω' z.2) C fun z => θ z.1 * η z.2 where
  isFn := (a.isFn.comp isFn_fst).mul (b.isFn.comp isFn_snd)
  inv := by simpa only [mul_inv] using (a.inv.comp isFn_fst).mul (b.inv.comp isFn_snd)
  ne_zero z := mul_ne_zero (a.ne_zero _) (b.ne_zero _)
  le z := by grw [nnnorm_mul, a.le, b.le]
  decay y z := by
    simp only [nnnorm_mul, mul_div_mul_comm]
    rw [height_prod z, mul_max, max_le_iff, height_prod]; constructor
    · grw [b.div_le_one y.2, b.div_le_one z.2, mul_one, mul_one, a.decay, ← le_max_left]
    · grw [a.div_le_one y.1, a.div_le_one z.1, one_mul, one_mul, b.decay, ← le_max_right]

theorem pi {ω : ∀ i, A i → ℝ≥0} {θ : ∀ i, A i → Cl} (h : ∀ i, IsPeak (ω i) C (θ i)) :
    IsPeak (fun z : ∀ i, A i => ∏ i, ω i (z i)) C fun z => ∏ i, θ i (z i) where
  isFn := .prod fun i _ => (h i).isFn.comp (isFn_apply i)
  inv := IsInv.prod fun i _ => (h i).inv.comp (isFn_apply i)
  ne_zero z := Finset.prod_ne_zero_iff.2 fun i _ => (h i).ne_zero _
  le z := by rw [nnnorm_prod]; exact Finset.prod_le_prod fun i _ => (h i).le _
  decay y z := by
    have l (z : ∀ i, A i) (s) : ∏ i, ‖θ i (z i)‖₊ / ω i (z i) ≤ ∏ i ∈ s, ‖θ i (z i)‖₊ / ω i (z i) :=
      Finset.prod_le_prod_of_subset_of_le_one s.subset_univ fun i _ _ => (h i).div_le_one _
    simp only [nnnorm_prod, ← Finset.prod_div_distrib]
    grw [(height_pi_le (z := z)).2 ⟨le_sup_left, fun i => le_sup_of_le_right (Finset.le_sup (f := fun i => height (z i)) (Finset.mem_univ i))⟩,
      mul_max, NNReal.mul_finset_sup]
    refine max_le ?_ (Finset.sup_le fun i _ => ?_)
    · grw [l y ∅, l z ∅, ← one_le_height, ← one_lt_ell.le]; simp
    · grw [l y {i}, l z {i}, Finset.prod_singleton, Finset.prod_singleton, (h i).decay, (height_pi_le.1 (le_refl (height y))).2]

end IsPeak

theorem ample_iff {ω : P → ℝ≥0} : Ample ω ↔
    ∀ᶠ C in atTop, ∀ R, ∃ s : Set (P → Cl), s.Finite ∧ (∀ θ ∈ s, IsPeak ω C θ) ∧ ∀ z ∈ region P R, ∃ θ ∈ s, ‖θ z‖₊ = ω z := by
  refine ⟨fun ⟨p, C, h⟩ => (eventually_ge_atTop C).mono fun D l R => ?_, fun h => ?_⟩
  · obtain ⟨s, a, e⟩ := h R
    refine ⟨s, s.finite_toSet, fun θ m => (a θ m).mono l, fun z m => ?_⟩
    exact ((Finset.le_sup_iff (p z)).1 (e m).ge).imp fun θ k => ⟨k.1, ((a θ k.1).le z).antisymm k.2⟩
  obtain ⟨C, h⟩ := h.exists
  choose s f p e using h
  refine ⟨fun z => ?_, C, fun R => ⟨(f R).toFinset, by simpa using p R, fun z m => ?_⟩⟩
  · obtain ⟨R, m⟩ := exists_region z
    obtain ⟨θ, m, e⟩ := e R z m
    exact e ▸ nnnorm_pos.2 ((p R θ m).ne_zero z)
  · obtain ⟨θ, m, e⟩ := e R z m
    exact (Finset.sup_le fun θ m => (p R θ (by simpa using m)).le z).antisymm (Finset.le_sup_of_le ((f R).mem_toFinset.2 m) e.ge)

theorem Ample.prod {ω : P → ℝ≥0} {ω' : Q → ℝ≥0} (a : Ample ω) (b : Ample ω') : Ample fun z : P × Q => ω z.1 * ω' z.2 := by
  rw [ample_iff] at a b ⊢
  filter_upwards [a, b] with C a b R
  obtain ⟨⟨s, f, p, a⟩, t, g, q, b⟩ := And.intro (a R) (b R)
  refine ⟨_, f.image2 (fun θ η (z : P × Q) => θ z.1 * η z.2) g, forall_mem_image2.2 fun θ m η n => (p θ m).prod (q η n), fun z m => ?_⟩
  obtain ⟨⟨θ, m, a⟩, η, n, b⟩ := (mem_region_prod.1 m).imp (a _) (b _)
  exact ⟨_, mem_image2_of_mem m n, by rw [nnnorm_mul, a, b]⟩

theorem Ample.pi {ω : ∀ i, A i → ℝ≥0} (h : ∀ i, Ample (ω i)) : Ample fun z : ∀ i, A i => ∏ i, ω i (z i) := by
  simp only [ample_iff] at h ⊢
  filter_upwards [eventually_all.2 h] with C h R
  choose s f p e using (h · R)
  refine ⟨_, (Finite.pi' f).image fun θ (z : ∀ i, A i) => ∏ i, θ i (z i), forall_mem_image.2 fun θ m => .pi fun i => p i _ (m i), fun z m => ?_⟩
  choose θ m e using fun i => e i _ (mem_region_pi.1 m i)
  exact ⟨_, ⟨θ, m, rfl⟩, by simp [e]⟩

end SteinbergRankThree.Half
