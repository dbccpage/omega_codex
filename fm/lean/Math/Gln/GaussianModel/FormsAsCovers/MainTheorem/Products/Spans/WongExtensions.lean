import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.Regular.WongNarrowSections

namespace FormsAsCovers.Summit.Products.Spans
open CategoryTheory Limits RamanujanBound ZeroObject FormsAsCovers.Hall FormsAsCovers.Hall.Angles FormsAsCovers.Hall.Angles.Regular

variable {𝒞 : Type 1} [Category.{0} 𝒞] [Preadditive 𝒞] [HasZeroObject 𝒞] [HasBinaryBiproducts 𝒞] {ι : Type*} {D : ι → Type 1} [∀ i, Category.{1} (D i)]
  [∀ i, Preadditive (D i)] [∀ i, HasZeroObject (D i)] [∀ i, HasShift (D i) ℤ] [∀ i (n : ℤ), (shiftFunctor (D i) n).Additive] [∀ i, Pretriangulated (D i)]
  (Φ : ∀ i, 𝒞 ⥤ D i) [∀ i, (Φ i).Additive] (F : ∀ i, RankFn (D i)) (μ : ∀ i, D i → ℝ) {A₀ B₀ X Y : 𝒞} (x₀ : A₀ ⟶ B₀) {N N' : ∀ i, D i} {K K' : ℕ} {e e' : ι → ℝ}

structure IsClosed (P : ℕ → MorphismProperty 𝒞) : Prop where
  zero : P 0 (0 : (0 : 𝒞) ⟶ 0)
  block {A B A' B' : 𝒞} {x : A ⟶ B} {x' : A' ⟶ B'} {m n : ℕ} (y : A ⟶ B') : P m x → P n x' → P (m + n) (block x y x')
  iso {A B A' B' : 𝒞} {x : A ⟶ B} {n : ℕ} (e : A ≅ A') (f : B ≅ B') : P n x → P n (e.inv ≫ x ≫ f.hom)

def Built (K : ℕ) (x : X ⟶ Y) : Prop := ∀ P, IsClosed P → ∀ n, P n x₀ → P (n * K) x

def ComesFromMatrixKernel (K : ℕ) (e : ι → ℝ) (v : ∀ i, N i ⟶ (Φ i).obj Y) : Prop := ∃ (A B : 𝒞) (x : A ⟶ B) (p : A ⟶ Y) (_ : A ≅ pow A₀ K) (_ : B ≅ pow B₀ K) (_ : Built x₀ K x), ∀ i,
  μ i (N i) ≤ K * (μ i ((Φ i).obj A₀) + μ i ((Φ i).obj B₀)) ∧ 0 ≤ e i ∧ K * (F i).r ((Φ i).map x₀) + e i ≤ (F i).r ((Φ i).map x) ∧
    ∃ k, k ≫ (Φ i).map x = 0 ∧ k ≫ (Φ i).map p = v i

variable {Φ F μ x₀}

namespace ComesFromMatrixKernel

variable {v : ∀ i, N i ⟶ (Φ i).obj Y} (norm : ∀ i, IsNorm (μ i))

theorem comp (h : ComesFromMatrixKernel Φ F μ x₀ K e v) (f : Y ⟶ X) : ComesFromMatrixKernel Φ F μ x₀ K e fun i => v i ≫ (Φ i).map f :=
  let ⟨_, _, x, p, a, b, t, h⟩ := h; ⟨_, _, x, p ≫ f, a, b, t, fun i => let ⟨l, n, r, k, z, c⟩ := h i; ⟨l, n, r, k, z, by simp [← c]⟩⟩

theorem forget (h : ComesFromMatrixKernel Φ F μ x₀ K e v) : ComesFromMatrixKernel Φ F μ x₀ K 0 v :=
  let ⟨_, _, x, p, a, b, t, h⟩ := h; ⟨_, _, x, p, a, b, t, fun i => let ⟨l, n, r, k⟩ := h i; ⟨l, le_rfl, le_trans (by simpa) r, k⟩⟩

theorem nonneg (h : ComesFromMatrixKernel Φ F μ x₀ K e v) (i) : 0 ≤ e i := let ⟨_, _, _, _, _, _, _, h⟩ := h; (h i).2.1

include norm

theorem zero : ComesFromMatrixKernel Φ F μ x₀ 0 0 fun i => (0 : 0 ⟶ (Φ i).obj Y) := ⟨0, 0, 0, 0, .refl _, .refl _, fun _ c _ _ => c.zero, fun i => by simp [(norm i).zero (isZero_zero _)]⟩

theorem desc {v' : ∀ i, N' i ⟶ (Φ i).obj Y} (h : ComesFromMatrixKernel Φ F μ x₀ K e v) (h' : ComesFromMatrixKernel Φ F μ x₀ K' e' v') :
    ComesFromMatrixKernel Φ F μ x₀ (K + K') e fun i => biprod.desc (v i) (v' i) := by
  obtain ⟨_, _, x, p, a, b, t, h⟩ := h
  obtain ⟨_, _, x', p', a', b', t', h'⟩ := h'
  refine ⟨_, _, biprod.map x x', biprod.desc p p', biprod.mapIso a a' ≪≫ powAdd .., biprod.mapIso b b' ≪≫ powAdd ..,
    fun P c n h => by convert c.block 0 (t P c n h) (t' P c n h) using 1; exacts [mul_add .., by ext <;> simp], fun i => ?_⟩
  obtain ⟨l, n, r, k, z, c⟩ := h i
  obtain ⟨l', n', r', k', z', c'⟩ := h' i
  have h₁ := (F i).frobenius ((Φ i).map biprod.inl) ((Φ i).map (biprod.map x x')) ((Φ i).map biprod.snd)
  have h₂ := (F i).left ((Φ i).map (biprod.inl ≫ biprod.map x x')) ((Φ i).map biprod.fst)
  have h₃ := (F i).right ((Φ i).map biprod.inr) ((Φ i).map (biprod.map x x' ≫ biprod.snd))
  simp [← Functor.map_comp] at h₁ h₂ h₃; push_cast
  refine ⟨by linarith [(norm i).le_add (.biprod (N i) (N' i))], n, by linarith, biprod.desc (k ≫ (Φ i).map biprod.inl) (k' ≫ (Φ i).map biprod.inr), ?_, ?_⟩
  · ext <;> simp [← Functor.map_comp] <;> simp [reassoc_of% z, reassoc_of% z']
  · ext <;> simpa [← Functor.map_comp]

theorem span (h : ComesFromMatrixKernel Φ F μ x₀ K e v) : ∀ k (y : Fin k → (Y ⟶ X)), ∃ (M : ∀ i, D i) (w : ∀ i, M i ⟶ _), ComesFromMatrixKernel Φ F μ x₀ (K * (k + 1)) e w ∧
    ∀ l i, ∃ u, u ≫ w i = v i ≫ (Φ i).map (y l)
  | 0, _ => ⟨_, _, show ComesFromMatrixKernel Φ F μ x₀ (K * 1) e _ from (mul_one K).symm ▸ h.comp 0, by simp⟩
  | k + 1, y => let ⟨_, _, c, e⟩ := span h k (y ·.succ)
    ⟨_, _, c.desc norm (h.comp (y 0)), Fin.cases (fun _ => ⟨biprod.inr, by simp⟩) fun l i => let ⟨u, e⟩ := e l i; ⟨u ≫ biprod.inl, by simpa⟩⟩

theorem power (h : ComesFromMatrixKernel Φ F μ x₀ K e v) : ∀ b, ∃ (M : ∀ i, D i) (w : ∀ i, M i ⟶ (Φ i).obj (pow Y b)), ComesFromMatrixKernel Φ F μ x₀ (K * (b + 1)) e w ∧
    ∀ i, b * (F i).r (v i) ≤ (F i).r (w i)
  | 0 => ⟨_, _, show ComesFromMatrixKernel Φ F μ x₀ (K * 1) e _ from (mul_one K).symm ▸ h.comp 0, by simp⟩
  | b + 1 => show ∃ (M : ∀ i, D i) (w : ∀ i, M i ⟶ (Φ i).obj (pow Y b ⊞ Y)), ComesFromMatrixKernel Φ F μ x₀ (K * (b + 1) + K) e w ∧ ∀ i, (b + 1 : ℕ) * (F i).r (v i) ≤ (F i).r (w i) by
    obtain ⟨_, w, c, l⟩ := power h b
    refine ⟨_, _, (c.comp biprod.inl).desc norm (h.comp biprod.inr), fun i => ?_⟩
    have h₁ := (F i).frobenius biprod.inl (biprod.desc (w i ≫ (Φ i).map biprod.inl) (v i ≫ (Φ i).map biprod.inr)) ((Φ i).map biprod.snd)
    have h₂ := (F i).left (w i ≫ (Φ i).map (biprod.inl : _ ⟶ _ ⊞ Y)) ((Φ i).map biprod.fst)
    have h₃ := (F i).right biprod.inr (biprod.desc (w i ≫ (Φ i).map biprod.inl) (v i ≫ (Φ i).map biprod.inr) ≫ (Φ i).map biprod.snd)
    simp [← Functor.map_comp] at h₁ h₂ h₃; push_cast; linarith [l i]

theorem pull {v : ∀ i, N i ⟶ (Φ i).obj B₀} (h : ComesFromMatrixKernel Φ F μ x₀ K e v) : ∃ (e' : _) (M : ∀ i, D i) (w : ∀ i, M i ⟶ (Φ i).obj A₀), ComesFromMatrixKernel Φ F μ x₀ (K + 1) e' w ∧
    ∀ i, (F i).dim ((Φ i).obj A₀) - (F i).r ((Φ i).map x₀) + (F i).r (v i) + e i ≤ (F i).r (w i) + e' i := by
  obtain ⟨A, B, y, p, a, b, t, h⟩ := h
  choose l n r k z c using h
  choose M m T using fun i => IsTri.cocone (biprod.desc (v i) ((Φ i).map x₀))
  have eq (i) : biprod.desc (k i ≫ (Φ i).map biprod.inl) ((Φ i).map biprod.inr) ≫ (Φ i).map (block y p x₀) =
      biprod.desc (v i) ((Φ i).map x₀) ≫ (Φ i).map biprod.inr := by
    ext <;> simp [← Functor.map_comp]
    simp [biprod.lift_eq, reassoc_of% z i, ← c]
  refine ⟨fun i => e i + ((F i).r (biprod.desc (v i) ((Φ i).map x₀)) - (F i).r ((Φ i).map x₀)), M, (m · ≫ biprod.snd),
    ⟨_, _, block y p x₀, biprod.snd, biprod.mapIso a (.refl _), biprod.mapIso b (.refl _), fun P c n h => c.block p (t P c n h) h, fun i => ⟨?_,
      add_nonneg (n i) (sub_nonneg.2 ((F i).le_of_right biprod.inr)), ?_, m i ≫ biprod.desc (k i ≫ (Φ i).map biprod.inl) ((Φ i).map biprod.inr),
      by rw [Category.assoc, eq, (T i).zero_assoc, zero_comp], Category.assoc .. |>.trans (_ ≫= by ext <;> simp [← Functor.map_comp])⟩⟩, fun i => ?_⟩
  · push_cast; linarith [(norm i).le₁ (T i).isExt, (norm i).le_add (.biprod (N i) ((Φ i).obj A₀)), l i]
  · have h₁ := (F i).frobenius (biprod.desc (k i ≫ (Φ i).map biprod.inl) ((Φ i).map biprod.inr)) ((Φ i).map (block y p x₀)) ((Φ i).map biprod.fst)
    rw [reassoc_of% eq, eq] at h₁
    have h₂ := (F i).right ((Φ i).map biprod.inl) ((Φ i).map (block y p x₀ ≫ biprod.fst))
    have h₃ := (F i).left (biprod.desc (v i) ((Φ i).map x₀) ≫ (Φ i).map (biprod.inr : _ ⟶ B ⊞ B₀)) ((Φ i).map biprod.snd)
    simp [← Functor.map_comp] at h₁ h₂ h₃; push_cast; linarith [r i]
  · have h₄ := (F i).frobenius biprod.inl (biprod.lift (biprod.desc (v i) ((Φ i).map x₀)) biprod.snd) biprod.snd
    have h₅ : (F i).r (v i) ≤ (F i).r (biprod.inl ≫ biprod.lift (biprod.desc (v i) ((Φ i).map x₀)) biprod.snd) := (F i).le_of_left biprod.fst
    have h₆ : (F i).r (𝟙 _) ≤ (F i).r (biprod.snd : N i ⊞ (Φ i).obj A₀ ⟶ _) := (F i).le_of_right biprod.inr
    rw [(F i).lift (T i)] at h₄; simp at h₄ h₆; dsimp only; linarith

end ComesFromMatrixKernel

variable (Φ F) in
theorem exists_components (X : 𝒞) : ∀ n, ∃ p : Fin n → (pow X n ⟶ X), ∀ i N (f : N ⟶ (Φ i).obj _), (F i).r f ≤ ∑ l, (F i).r (f ≫ (Φ i).map (p l))
  | 0 => ⟨0, fun i _ f => by simp [((Φ i).map_isZero (isZero_zero 𝒞)).eq_of_tgt f 0]; exact ((F i).zero ..).le⟩
  | n + 1 => show ∃ p : Fin (n + 1) → (pow X n ⊞ X ⟶ X), ∀ i N (f : N ⟶ (Φ i).obj (pow X n ⊞ X)), (F i).r f ≤ ∑ l, (F i).r (f ≫ (Φ i).map (p l)) by
    obtain ⟨p, h⟩ := exists_components X n
    refine ⟨Fin.cons biprod.snd (biprod.fst ≫ p ·), fun i N f => ?_⟩
    specialize h i N (f ≫ (Φ i).map biprod.fst)
    have l := ((F i).add_le ((f ≫ (Φ i).map biprod.fst) ≫ (Φ i).map biprod.inl) ((f ≫ (Φ i).map biprod.snd) ≫ (Φ i).map biprod.inr)).trans
      (add_le_add ((F i).left ..) ((F i).left ..))
    simp only [Category.assoc, ← Functor.map_comp, ← Preadditive.comp_add, ← Functor.map_add, biprod.total, CategoryTheory.Functor.map_id, Category.comp_id] at l h
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]; linarith

theorem exists_uniform (norm : ∀ i, IsNorm (μ i)) (a b : ℕ) {P : ℕ → MorphismProperty 𝒞} (closed : IsClosed P)
    (seed : ∃ n > 0, ∃ x : pow (pow X n) a ⟶ pow (pow Y n) b, P n x) {v s : ι → ℝ} (dim : ∀ i, (F i).dim ((Φ i).obj X) ≤ μ i ((Φ i).obj X))
    (size : ∀ i, a * μ i ((Φ i).obj X) + b * μ i ((Φ i).obj Y) ≤ s i) (v0 : ∀ i, 0 ≤ v i)
    (hall : ∀ δ > 0, ∃ k, ∀ n, ∃ y : Fin k → (pow X n ⟶ pow Y n), ∀ i N (g : N ⟶ _),
      a * (F i).r g ≤ b * (F i).r (biproduct.desc fun l => g ≫ (Φ i).map (y l)) + n * v i + δ * μ i N) {ε : ℝ} (pos : 0 < ε) :
    ∃ n > 0, ∃ x : pow (pow X n) a ⟶ pow (pow Y n) b, P n x ∧ ∀ i, n * (a * (F i).dim ((Φ i).obj X) - v i - ε * s i) ≤ (F i).r ((Φ i).map x) := by
  have dims (i X n) : (F i).dim ((Φ i).obj (pow X n)) = n * (F i).dim ((Φ i).obj X) := by rw [(F i).dim_iso (powMap (Φ i) X n), dim_pow]
  have norms (i X n) : μ i ((Φ i).obj (pow X n)) ≤ n * μ i ((Φ i).obj X) := ((norm i).iso (powMap (Φ i) X n)).trans_le (norm_pow (norm i) ..)
  have le (i) : a * (F i).dim ((Φ i).obj X) ≤ s i := by grw [dim, ← size]; exact le_add_of_nonneg_right (mul_nonneg (by simp) ((norm i).nonneg _))
  have s0 (i) : 0 ≤ s i := (mul_nonneg (by simp) (by simp)).trans (le i)
  have wong (j : ℕ) : ∃ K ≥ j, ∀ n (x : pow (pow X n) a ⟶ pow (pow Y n) b), ∃ (e : _) (N : ∀ i, D i) (g : ∀ i, N i ⟶ (Φ i).obj (pow X n)), ComesFromMatrixKernel Φ F μ x K e g ∧
      ∀ i, j * (n * (a * (F i).dim ((Φ i).obj X) - v i - ε / 3 * s i) - (F i).r ((Φ i).map x)) ≤ a * (F i).r (g i) + e i := by
    induction j with
    | zero => exact ⟨0, le_rfl, fun _ _ => ⟨_, _, _, .zero norm, by simp⟩⟩
    | succ j ih =>
      obtain ⟨K, big, ih⟩ := ih
      obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt (show 0 < ε / 3 by positivity) K
      obtain ⟨k, hall⟩ := hall δ δ0
      refine ⟨(K * (k + 1) * (b + 1) + 1) * (a + 1), by grw [big, ← k.zero_le, ← b.zero_le, ← a.zero_le]; simp, fun n x => ?_⟩
      obtain ⟨e, N, g, c₀, l₀⟩ := ih n x
      obtain ⟨y, l₁⟩ := hall n
      obtain ⟨_, w, c₁, f⟩ := c₀.span norm k y
      obtain ⟨_, _, c₂, l₂⟩ := c₁.power norm b
      obtain ⟨_, _, z, c₃, l₃⟩ := c₂.pull norm
      obtain ⟨p, l₄⟩ := exists_components Φ F (pow X n) a
      obtain ⟨_, g', c₄, f'⟩ := c₃.span norm a p
      choose u f using f
      obtain ⟨_, _, _, _, _, _, _, h⟩ := c₀
      refine ⟨_, _, _, c₄, fun i => ?_⟩
      specialize l₁ i _ (g i); specialize l₃ i
      replace l₄ := (l₄ i _ (z i)).trans (Finset.sum_le_sum fun l _ => (F i).le_of_right _ (f' l i).choose_spec)
      have m : μ i (N i) ≤ K * (n * s i) := by grw [(h i).1, norms i _ a, norms i _ b, norms, norms, ← size]; linarith
      grw [(F i).le_of_right (f := w i) (g := biproduct.desc fun l => g i ≫ (Φ i).map (y l)) (biproduct.desc (u · i)) (by ext; simp [f]), m] at l₁
      rw [dims, dims] at l₃; simp at l₄; push_cast
      linarith [l₀ i, l₂ i, mul_le_mul_of_nonneg_left small.le (mul_nonneg n.cast_nonneg (s0 i))]
  obtain ⟨j, big⟩ := exists_nat_gt (3 / ε)
  have j0 : (0 : ℝ) < j := lt_trans (by positivity) big
  obtain ⟨K, K0, wong⟩ := wong j
  replace K0 : 0 < K := lt_of_lt_of_le (mod_cast j0) K0
  have K1 : (1 : ℝ) ≤ K := mod_cast K0
  have rounds (p : ℕ) : ∃ n > 0, ∃ x : pow (pow X n) a ⟶ pow (pow Y n) b, P n x ∧
      ∀ i, n * (a * (F i).dim ((Φ i).obj X) - v i - (2 * ε / 3 + (1 - 1 / K) ^ p) * s i) ≤ (F i).r ((Φ i).map x) := by
    induction p with
    | zero => 
      obtain ⟨n, n0, x, h⟩ := seed
      exact ⟨n, n0, x, h, fun i => (mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg (by rw [pow_zero]; nlinarith [le i, s0 i, v0 i])).trans (by simp)⟩
    | succ p ih =>
      obtain ⟨n, n0, x, hx, ih⟩ := ih
      obtain ⟨e, N, g, ⟨A, B, y, _, u, w, t, h⟩, l⟩ := wong n x
      have i (X : 𝒞) (a) : pow (pow (pow X n) a) K ≅ pow (pow X (n * K)) a :=
        powMul (powMul (.refl _) a) K ≪≫ eqToIso (congrArg _ (mul_right_comm ..)) ≪≫ (powMul (.refl _) a).symm
      refine ⟨n * K, by positivity, (u ≪≫ i X a).inv ≫ y ≫ (w ≪≫ i Y b).hom, closed.iso _ _ (t P closed n hx), fun i => ?_⟩
      rw [Functor.map_comp, RankFn.iso_comp, Functor.map_comp, RankFn.comp_iso]
      obtain ⟨-, e0, r, -⟩ := h i
      have gain : n * (a * (F i).dim ((Φ i).obj X) - v i - 2 * ε / 3 * s i) - (F i).r ((Φ i).map x) ≤ e i := le_of_mul_le_mul_left (by
        have := l i; grw [(F i).le_tgt (g i), dims] at this
        linarith [mul_le_mul_of_nonneg_left (le i) n.cast_nonneg, le_mul_of_one_le_left e0 (show (1 : ℝ) ≤ j from mod_cast Nat.cast_pos.1 j0),
          mul_le_mul_of_nonneg_left ((div_lt_iff₀ pos).1 big).le (mul_nonneg n.cast_nonneg (s0 i))]) j0
      have eq : K * (1 - 1 / K : ℝ) ^ (p + 1) * (n * s i) = (K - 1) * (1 - 1 / K) ^ p * (n * s i) := by rw [pow_succ']; field_simp
      push_cast; linarith [mul_le_mul_of_nonneg_left (ih i) (sub_nonneg.2 K1)]
  obtain ⟨p, small⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 3 by positivity) (sub_lt_self 1 (show (0 : ℝ) < 1 / K by positivity))
  obtain ⟨n, n0, x, hx, h⟩ := rounds p
  exact ⟨n, n0, x, hx, fun i => le_trans (by have := s0 i; gcongr; linarith) (h i)⟩

end FormsAsCovers.Summit.Products.Spans
