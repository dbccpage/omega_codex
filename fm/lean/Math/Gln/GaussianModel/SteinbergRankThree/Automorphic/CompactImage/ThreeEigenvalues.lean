import Gln.GaussianModel.SteinbergRankThree.Automorphic.CompactImage.ExtremeEigenspaces

noncomputable section
namespace SteinbergRankThree.Analysis.Image.Rep
open Filter Topology Finset Module ComplexConjugate
open Submodule (finrank_sup_add_finrank_inf_eq finrank_lt_finrank_of_lt eq_of_le_of_finrank_le finrank_mono)
open scoped ComplexInnerProductSpace
variable {K V : Type} [Group K] [TopologicalSpace K] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {X : V →L[ℂ] V}
  {W : Submodule ℂ V} {τ : Rep K V}

theorem finrank_map (τ : Rep K V) (W : Submodule ℂ V) (k) : finrank ℂ (W.map (τ k).1) = finrank ℂ W :=
  (W.equivMapOfInjective (τ k).1 (Function.LeftInverse.injective (τ.inv_apply k))).finrank_eq.symm

theorem exists_mem (W : Submodule ℂ V) (h : 0 < finrank ℂ W) : ∃ v ∈ W, v ≠ 0 := W.ne_bot_iff.1 (Submodule.one_le_finrank_iff.1 h)

theorem Irreducible.exists_not_le (h : τ.Irreducible) (W U : Submodule ℂ V) (p : 0 < finrank ℂ W) (l : finrank ℂ U < finrank ℂ V) :
    ∃ k, ¬W.map (τ k).1 ≤ U := by
  obtain ⟨v, m, z⟩ := exists_mem W p
  contrapose! l
  rw [U.eq_top_iff'.2 (h.mem z fun k => l k ⟨v, m, rfl⟩), finrank_top]

theorem Flat.hyperplane (f : τ.Flat X W) (h : τ.Irreducible) (n : ∀ c : ℂ, X ≠ c • 1) (l : finrank ℂ V ≤ finrank ℂ W + 1) : finrank ℂ W ≤ 1 := by
  by_contra big
  choose c e using f
  have meet k := exists_mem (W ⊓ W.map (τ k).1) (by
    have := finrank_sup_add_finrank_inf_eq W (W.map (τ k).1); have := (W ⊔ W.map (τ k).1).finrank_le; have := τ.finrank_map W k; omega)
  have same k : c k = c 1 := by
    obtain ⟨_, ⟨i, v, j, rfl⟩, z⟩ := meet k
    simpa [e k v j v j, ContinuousLinearMap.norm_map_of_mem_unitary (τ.mem k), show v ≠ 0 by simpa using z] using e 1 _ i _ i
  obtain ⟨g, top⟩ : ∃ g, W ⊔ W.map (τ g).1 = ⊤ := by
    by_cases t : W = ⊤
    · simp [t]
    exact (h.exists_not_le W W (by omega) (Submodule.finrank_lt t)).imp fun g n => Submodule.eq_top_of_finrank_eq
      ((Submodule.finrank_le _).antisymm (l.trans (finrank_lt_finrank_of_lt (left_lt_sup.2 n))))
  obtain ⟨_, ⟨i, v, j, rfl⟩, z⟩ := meet g
  refine n (c 1) (ContinuousLinearMap.ext fun _ => mem_space.1 (h.mem z (fun k => mem_space.2 (ext_inner_left ℂ fun u => ?_)) _))
  obtain ⟨x, a, _, ⟨y, b, rfl⟩, s⟩ := Submodule.mem_sup.1 (top.ge (Submodule.mem_top (x := τ k⁻¹ u)))
  rw [← τ.apply_inv k u, ← s, map_add, inner_add_left, inner_add_left]
  simpa [same k, same (k * g)] using congr($(e k x a _ i) + $(e (k * g) y b v j))

theorem Irreducible.adjacent (h : τ.Irreducible) (two : 1 < finrank ℂ W) (a : ∀ k, finrank ℂ W ≤ finrank ℂ ↥(W.map (τ k).1 ⊓ W) + 1) :
    finrank ℂ V ≤ finrank ℂ W + 1 := by
  by_contra big
  have a k l : finrank ℂ W ≤ finrank ℂ ↥(W.map (τ k).1 ⊓ W.map (τ l).1) + 1 := by
    grw [a (l⁻¹ * k), ← τ.finrank_map _ l, add_le_add_iff_right]
    exact finrank_mono (by rintro _ ⟨_, ⟨⟨v, i, rfl⟩, j⟩, rfl⟩; exact ⟨⟨v, i, by simp⟩, _, j, rfl⟩)
  have up U := h.exists_not_le W U (by omega)
  have down U p : ∃ k, ¬U ≤ W.map (τ k).1 := (h.exists_not_le U W p (by omega)).elim fun k n => ⟨k⁻¹, fun le => n (by
    rintro _ ⟨_, m, rfl⟩; obtain ⟨v, m, rfl⟩ := le m; simpa)⟩
  have dim := τ.finrank_map W
  obtain ⟨U, e⟩ : ∃ U, U = fun k => W.map (τ k).1 := ⟨_, rfl⟩
  replace a : ∀ k l, finrank ℂ W ≤ finrank ℂ ↥(U k ⊓ U l) + 1 := e ▸ a
  replace dim : ∀ k, finrank ℂ (U k) = finrank ℂ W := e ▸ dim
  simp only [← funext_iff.1 e] at up down
  obtain ⟨g, n⟩ := up (U 1) (by rw [dim]; omega)
  have d := finrank_sup_add_finrank_inf_eq (U 1) (U g)
  have := finrank_lt_finrank_of_lt (left_lt_sup.2 n); have := a 1 g; have := dim 1; have := dim g
  have cases k (n : ¬U 1 ⊓ U g ≤ U k) : U k ≤ U 1 ⊔ U g := by
    have := finrank_sup_add_finrank_inf_eq (U 1 ⊓ U k) (U g ⊓ U k)
    rw [← inf_inf_distrib_right] at this
    have := finrank_lt_finrank_of_lt (inf_lt_left.2 n); have := a 1 k; have := a g k
    exact (eq_of_le_of_finrank_le (S₁ := U 1 ⊓ U k ⊔ U g ⊓ U k) (by simp) (by rw [dim]; omega)).ge.trans (sup_le_sup inf_le_left inf_le_left)
  obtain ⟨k, x⟩ := down (U 1 ⊓ U g) (by omega)
  obtain ⟨l, y⟩ := up (U 1 ⊔ U g) (by omega)
  have := finrank_lt_finrank_of_lt (inf_lt_left.2 y); have := a l k; have := dim l
  exact x ((le_inf (not_imp_comm.1 (cases l) y) inf_le_sup).trans
    ((eq_of_le_of_finrank_le (inf_le_inf_left (U l) (cases k x)) (by omega)).ge.trans inf_le_right))

theorem Flat.middle {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℂ V) {r : ι → ℝ} (e : ∀ i v, ⟪b i, X v⟫ = r i * ⟪b i, v⟫) {μ : ℝ} {p q}
    (up : ∀ i ≠ p, r i ≤ μ) (down : ∀ i ≠ q, μ ≤ r i) (f : τ.Flat X W) (two : 1 < finrank ℂ W) (k) :
    finrank ℂ W ≤ finrank ℂ ↥(W.map (τ k).1 ⊓ space X μ) + 1 := by
  obtain ⟨c, f⟩ := f k
  have form : ∀ v ∈ W.map (τ k).1, ∑ i, (r i - μ) * ‖⟪b i, v⟫‖ ^ 2 = (c.re - μ) * ‖v‖ ^ 2 := fun v m => by
    have : ⟪v, X v⟫ = c * ⟪v, v⟫ := by obtain ⟨v, m, rfl⟩ := m; exact (f v m v m).trans (congrArg _ (τ.inner_map ..).symm)
    simp only [sub_mul, sum_sub_distrib, ← mul_sum, b.sum_sq_norm_inner_right, sub_left_inj]
    rw [← b.sum_inner_mul_inner] at this
    simp only [e, ← inner_conj_symm v (b _), mul_left_comm (conj _), Complex.conj_mul'] at this
    simpa [sq] using congr(($this).re)
  have dim i : finrank ℂ W ≤ finrank ℂ ↥(W.map (τ k).1 ⊓ (ℂ ∙ b i)ᗮ) + 1 := by
    have := finrank_sup_add_finrank_inf_eq (W.map (τ k).1) (ℂ ∙ b i)ᗮ; have := (W.map (τ k).1 ⊔ (ℂ ∙ b i)ᗮ).finrank_le
    have := (ℂ ∙ b i).finrank_add_finrank_orthogonal; have := finrank_span_singleton (K := ℂ) (b.orthonormal.ne_zero i); have := τ.finrank_map W k
    omega
  have orth {i v} (m : v ∈ (ℂ ∙ b i)ᗮ) : ⟪b i, v⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 m
  obtain ⟨v, m, z⟩ := exists_mem (W.map (τ k).1 ⊓ (ℂ ∙ b q)ᗮ) (by have := dim q; omega)
  have pos : 0 ≤ c.re - μ := nonneg_of_mul_nonneg_left (form v m.1 ▸ sum_nonneg fun i _ => (em (i = q)).elim (fun e => by simp [e, orth m.2])
    fun n => mul_nonneg (sub_nonneg.2 (down i n)) (sq_nonneg _)) (by positivity)
  refine (dim p).trans (Nat.succ_le_succ (finrank_mono fun v m => ⟨m.1, mem_space.2 (InnerProductSpace.ext_inner_left_basis b.toBasis fun i => ?_)⟩))
  have neg i (_ : i ∈ univ) : (r i - μ) * ‖⟪b i, v⟫‖ ^ 2 ≤ 0 := (em (i = p)).elim (fun e => by simp [e, orth m.2])
    fun n => mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (up i n)) (sq_nonneg _)
  simpa [e, sub_eq_zero] using (sum_eq_zero_iff_of_nonpos neg).1 ((sum_nonpos neg).antisymm (by rw [form v m.1]; positivity)) i (mem_univ _)

theorem exists_most {α : Type} {p : α → Prop} (f : α → ℕ) {n a} (h : p a) (b : ∀ a, p a → f a ≤ n) : ∃ a, p a ∧ ∀ b, p b → f b ≤ f a :=
  let ⟨a, h, m⟩ := (measure (n - f ·)).wf.has_min {a | p a} ⟨a, h⟩
  ⟨a, h, fun c k => by have : ¬n - f c < n - f a := m c k; have := b c k; omega⟩

variable [CompactSpace K] [Nontrivial V] (h : τ.Cubic)
include h

theorem Cubic.weights (a : τ.Lie X) : #(eig X) ≤ 3 := by
  obtain ⟨t, l⟩ := (τ.card_joint (X := X) 1 ({1} ×ˢ eig X) fun p m => by
    rw [mem_product, mem_singleton, mem_eig] at m; simpa [m.1] using m.2).exists
  simpa using l.trans (h.card_le a ..)

theorem Cubic.simple (a : τ.Lie X) (n : ∀ c : ℂ, X ≠ c • 1) (f : ∀ {Y}, τ.Lie Y → ∀ x, τ.Flat Y (space X x)) (x) : finrank ℂ (space X x) ≤ 1 := by
  obtain ⟨b, r, k⟩ : ∃ (b : OrthonormalBasis (Fin (finrank ℂ V)) ℂ V) (r : _ → ℝ), ∀ i, X (b i) = (r i : ℂ) • b i :=
    ⟨_, _, a.1.isSymmetric.apply_eigenvectorBasis rfl⟩
  have e i := inner_of_eigen a.1.isStarNormal (k i)
  have ends (s : ℝ) (z : s ≠ 0) (p) (l : ∀ i, 0 ≤ s * (r i - r p)) : finrank ℂ (space X (r p)) ≤ 1 := by
    have lie := (a.add (h.scalars.lie.smul (-r p))).smul s
    refine (Face.finrank_le ⟨lie, ContinuousLinearMap.isPositive_def'.2 ⟨lie.1, fun v => ?_⟩, by simp [-smul_add, z, add_neg_eq_zero]⟩ h (f lie (r p))).elim id
      fun l => (f a _).hyperplane h.irreducible n (by have := (space X (r p)).finrank_add_finrank_orthogonal; omega)
    rw [ContinuousLinearMap.reApplyInnerSelf, inner_re_symm, ← b.sum_inner_mul_inner, map_sum]
    refine sum_nonneg fun i _ => (mul_nonneg (l i) (Complex.normSq_nonneg ⟪b i, v⟫)).trans_eq ?_
    rw [← inner_conj_symm v]; simp [inner_add_right, e, Complex.normSq_apply, -inner_conj_symm]; ring
  have : NeZero (finrank ℂ V) := ⟨finrank_pos.ne'⟩
  obtain ⟨p, max⟩ := Finite.exists_max r; obtain ⟨q, min⟩ := Finite.exists_min r
  have top := ends (-1) (by simp) p (by simpa); have bot := ends 1 (by simp) q (by simpa)
  have uniq {i j} (l : finrank ℂ (space X (r j)) ≤ 1) (n : i ≠ j) : r i ≠ r j := fun e => by
    obtain ⟨c, e⟩ := Submodule.mem_span_singleton.1 ((eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem ..).2 (mem_space.2 (k j)))
      (l.trans (finrank_span_singleton (b.orthonormal.ne_zero j)).ge)).ge (mem_space.2 (e ▸ k i)))
    simpa [n] using congr(⟪b i, $e⟫)
  by_contra! two
  obtain ⟨j, rfl⟩ : ∃ j, r j = x := by
    obtain ⟨v, m, z⟩ := exists_mem (space X x) (by omega)
    contrapose! z
    exact InnerProductSpace.ext_inner_left_basis b.toBasis fun i => by simpa [mem_space.1 m, z] using (e i v).symm
  have hi : r j < r p := (max j).lt_of_ne fun e => two.not_ge (e ▸ top)
  have lo : r q < r j := (min j).lt_of_ne fun e => two.not_ge (e ▸ bot)
  have three i : r i = r p ∨ r i = r j ∨ r i = r q := by
    have m i : (r i : ℂ) ∈ eig X := mem_eig.2 ⟨_, k i, b.orthonormal.ne_zero i⟩
    simpa using (eq_of_subset_of_card_le (s := {(r p : ℂ), (r j : ℂ), (r q : ℂ)}) (by simp [insert_subset_iff, m])
      ((h.weights a).trans (by simp [hi.ne', lo.ne', (lo.trans hi).ne']))).ge (m i)
  exact two.not_ge ((f a _).hyperplane h.irreducible n (h.irreducible.adjacent two ((f a _).middle b e (p := p) (q := q)
    (fun i n => ((three i).resolve_left (uniq top n)).elim le_of_eq (·.trans_le lo.le))
    (fun i n => (three i).elim (hi.le.trans ·.ge) fun e => (e.resolve_right (uniq bot n)).ge) two)))

theorem Cubic.small (big : ∃ᶠ k in 𝓝 1, ∀ c : ℂ, τ k ≠ c • 1) :
    finrank ℂ V ≤ 3 ∧ ∀ H : Subgroup K, (∀ k, finrank ℂ V ≤ #(eig (τ k)) → k ∈ H) → ∀ k, k ∈ H := by
  obtain ⟨Z, z, n⟩ := h.scalars.exists_lie big
  obtain ⟨X, a, max⟩ := exists_most (fun X => #(eig X)) z fun _ => h.weights
  have f {Y} (b : τ.Lie Y) x : τ.Flat Y (space X x) := fun k => by
    have lie (s : ℝ) := a.add ((b.conjugate k).smul s)
    exact (compress (((hasDerivAt_id' (0 : ℝ)).smul_const (τ k⁻¹ * Y * τ k)).const_add X) (fun s => (lie s).1.isStarNormal)
      (.of_forall fun s => by simpa using max _ (lie s)) x).imp fun c e u i v j => by
        simpa [inner_inv] using e u v (by simpa using i) (by simpa using j)
  replace n (c : ℂ) : X ≠ c • 1 := fun e => (f z c 1).elim fun d k => n d (ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun u => by
    simpa using k u (by simp [e]) v (by simp [e]))
  have dim := finrank_le_card a.1.isStarNormal (h.simple a n f)
  have three := dim.trans (h.weights a)
  refine ⟨three, fun H m g => by_contra fun out => ?_⟩
  obtain ⟨g, out, max⟩ := exists_most (p := (· ∉ H)) (fun k => #(eig (τ k))) out fun _ _ => h.three _
  refine out (m g (finrank_le_card (τ.normal g) fun x => by_contra fun two => two ((a.flat (fun k => ?_) le_rfl).hyperplane h.irreducible n (by omega))))
  refine ((τ.card_joint (X := τ k⁻¹ * X * τ k) 1 ({1} ×ˢ eig X) fun p m => ?_).mono fun s l => ?_).frequently
  · rw [mem_product, mem_singleton, mem_eig] at m; exact m.2.elim fun v e => ⟨τ k⁻¹ v, by simp [m.1, e]⟩
  obtain ⟨r, e⟩ := (a.conjugate k).2 s
  simpa [e] using max (r * g) (mt (H.mul_mem_cancel_left (m r (dim.trans (by simpa [e] using l)))).1 out)

end SteinbergRankThree.Analysis.Image.Rep
