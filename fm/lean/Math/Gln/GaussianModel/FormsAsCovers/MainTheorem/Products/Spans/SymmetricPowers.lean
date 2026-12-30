import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.BundleGenerators
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Sym.Card

namespace FormsAsCovers.Summit.Products.Spans
open MvPolynomial Matrix Fintype

variable {r t D E m n : ℕ} {α β : Type} [Fintype α] [Fintype β]

theorem exists_section {N : Type} [AddCommGroup N] [Module (Pol r) N] (v : Fin (r + 1) → N) (h : ∀ i j, (X j ^ D : Pol r) • v i = (X i ^ D : Pol r) • v j) :
    ∃ σ : Pol r →+ N, ∀ i f, σ (f * X i ^ D) = f • v i := by
  have (e : Fin (r + 1) →₀ ℕ) : ∃ w : N, ∀ i f, f + .single i D = e → (monomial f 1 : Pol r) • v i = w := by
    by_cases! k : ∀ i f, f + .single i D ≠ e; exact ⟨0, fun i f h => (k i f h).elim⟩
    obtain ⟨j, g, rfl⟩ := k
    refine ⟨(monomial g 1 : Pol r) • v j, fun i f e => ?_⟩
    obtain rfl | ne := eq_or_ne i j; rw [add_right_cancel e]
    obtain ⟨c, rfl⟩ := le_iff_exists_add'.1 (show .single j D ≤ f from Finsupp.single_le_iff.2 (by have := congr($e j); simp [ne] at this; omega))
    obtain rfl : c + .single i D = g := add_right_cancel ((add_right_comm ..).trans e)
    rw [monomial_add_single, monomial_add_single, mul_smul, mul_smul, h]
  choose w e using this
  refine ⟨((basisMonomials _ ℤ).constr ℤ w).toAddMonoidHom, fun i f => ?_⟩
  induction f using induction_on' with
  | add p q a b => rw [add_mul, map_add, a, b, add_smul]
  | monomial f c =>
    rw [← mul_one c, ← smul_eq_mul c, ← smul_monomial, smul_mul_assoc, map_zsmul, smul_assoc, ← monomial_add_single, e _ i f rfl]
    exact congrArg _ ((basisMonomials _ ℤ).constr_basis ℤ w _)

theorem exists_powers {f : Pol r} (h : f.IsHomogeneous n) (l : (r + 1) * D ≤ n) : ∃ g : Fin (r + 1) → Pol r, ∑ i, g i * X i ^ D = f := by
  rw [← Ideal.mem_span_range_iff_exists_fun, f.as_sum]
  refine sum_mem fun e m => ?_
  obtain ⟨i, -, le⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty (f := fun _ => D) (g := e) (by
    simpa [← h (mem_support_iff.1 m), Finsupp.weight_apply, Finsupp.sum_fintype] using l)
  obtain ⟨c, rfl⟩ := le_iff_exists_add'.1 (Finsupp.single_le_iff.2 le)
  rw [monomial_add_single]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

theorem component_mul {f : Pol r} (h : f.IsHomogeneous m) (g) : homogeneousComponent (m + n) (f * g) = f * homogeneousComponent n g := by
  let _ := gradedAlgebra (σ := Fin (r + 1)) (R := ℤ)
  simp only [← decomposition.decompose'_apply]
  exact DirectSum.coe_decompose_mul_add_of_left_mem (homogeneousSubmodule (Fin (r + 1)) ℤ) h

omit [Fintype β] in
theorem Forms.solve {κ : Type} {x : Matrix β α (Pol r)} {u : Matrix β κ (Pol r)} (h : Forms m x) (k : Forms (m + n) u) (mem : ∀ c, u.col c ∈ LinearMap.range x.mulVecLin) :
    ∃ v : Matrix α κ (Pol r), Forms n v ∧ x * v = u := by
  choose v e using mem
  refine ⟨.of fun a c => homogeneousComponent n (v c a), fun _ _ => homogeneousComponent_isHomogeneous .., Matrix.ext fun b c => ?_⟩
  have := congr(homogeneousComponent (m + n) ($(e c) b))
  simpa [mul_apply, mulVec, dotProduct, component_mul (h _ _), homogeneousComponent_of_mem (k b c)] using this

omit [Fintype α] in
theorem exists_vectors {v : α → Pol r} (h : ∀ a, (v a).IsHomogeneous n) (l : (r + 1) * D ≤ n) : ∃ g : Fin (r + 1) → α → Pol r, ∑ i, (X i ^ D : Pol r) • g i = v := by
  choose g e using fun a => exists_powers (h a) l
  exact ⟨fun i a => g a i, funext fun a => by simp [← e, mul_comm]⟩

theorem isBundle_of_minors [DecidableEq β] {x : Matrix β α (Pol r)} (h : Forms t x) (low : (r + 1) * (m + t) ≤ n + t) (l : r * (n + t) ≤ E)
    (minor : ∀ n ≥ m, ∀ i, ∃ (p : β ↪ α) (Γ : Matrix β β (Pol r)), Forms n Γ ∧
      x.submatrix id p * Γ = (X i ^ (n + t) : Pol r) • 1 ∧ Γ * x.submatrix id p = (X i ^ (n + t) : Pol r) • 1) : IsBundle t (n + t) E x := by
  classical
  have this (n) (le : m ≤ n) (i) : ∃ (p : β ↪ α) (γ : Matrix α β (Pol r)) (P : Matrix α α (Pol r)), Forms n γ ∧ x * γ = (X i ^ (n + t) : Pol r) • 1 ∧
      P = (X i ^ (n + t) : Pol r) • 1 - γ * x ∧ ∀ a b, P a (p b) = 0 := by
    obtain ⟨p, Γ, f, a, b⟩ := minor n le i
    obtain ⟨u, hu, e⟩ : ∃ u : Matrix α β (Pol r), Forms 0 u ∧ ∀ {κ : Type} (y : Matrix κ α (Pol r)), y * u = y.submatrix id p :=
      ⟨(1 : Matrix α α (Pol r)).submatrix id p, fun a _ => Forms.one a _, fun y => by ext : 1; simp [mul_apply, one_apply]⟩
    have : ((X i ^ (n + t) : Pol r) • 1 - u * Γ * x) * u = 0 := by rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, e x, b]; simp
    exact ⟨p, u * Γ, _, (hu.mul f).cast, by rw [← Matrix.mul_assoc, e, a], rfl, fun u v => congr($((e _).symm.trans this) u v)⟩
  refine ⟨h, fun k => h.solve k fun c => ?_, ?_⟩
  · obtain ⟨g, e⟩ := exists_vectors (k · c) (low.trans (Nat.le_add_left ..))
    refine Set.mem_of_eq_of_mem e.symm (Submodule.sum_mem _ fun i _ => ?_)
    obtain ⟨-, γ, -, -, e, -⟩ := this m le_rfl i
    exact ⟨γ *ᵥ g i, by simp [e, smul_mulVec]⟩
  choose p γ P hγ inv eq zero using this n (by nlinarith [Nat.zero_le (r * (m + t))])
  have hP (i) : Forms (n + t) (P i) := eq i ▸ (Forms.scalar i _).sub ((hγ i).mul h)
  have cycle (i) : x * P i = 0 := by simp [eq, Matrix.mul_sub, ← Matrix.mul_assoc, inv]
  let s : Matrix α (Σ i, {a // a ∉ Set.range (p i)}) (Pol r) := .of fun a m => P m.1 a m.2
  have hs : Forms (n + t) s := fun _ _ => hP _ _ _
  refine ⟨_, inferInstance, s, ?_, hs, Matrix.ext fun b m => congr($(cycle m.1) b m.2), fun {_ v} k z => hs.solve k fun c => ?_⟩
  · have this (i) : card {a // a ∉ Set.range (p i)} = card α - card β := by rw [card_subtype_compl]; exact congrArg _ (card_congr (Equiv.ofInjective _ (p i).injective).symm)
    simp only [card_sigma, this]; simp [← mul_add, card_le_of_embedding (p 0)]
  set Z := LinearMap.range s.mulVecLin
  have key (i w) : Z.mkQ ((X i ^ (n + t) : Pol r) • w) = Z.mkQ (γ i *ᵥ x *ᵥ w) := by
    have : LinearMap.range (P i).mulVecLin ≤ Z := by
      simp only [Z, range_mulVecLin]
      refine Submodule.span_le.2 (Set.range_subset_iff.2 fun a => ?_)
      obtain ⟨b, rfl⟩ | no := em (a ∈ Set.range (p i))
      exacts [Set.mem_of_eq_of_mem (funext (zero i · b)) (Submodule.zero_mem _), Submodule.subset_span ⟨⟨i, a, no⟩, rfl⟩]
    exact (Submodule.Quotient.eq _).2 (this ⟨w, by rw [mulVecLin_apply, eq, sub_mulVec, smul_mulVec]; simp⟩)
  choose σ e using fun b => exists_section (D := n + t) (fun i => Z.mkQ (γ i *ᵥ Pi.single b 1)) fun i j => by
    rw [← map_smul, key, mulVec_mulVec _ x, inv, smul_mulVec, one_mulVec, mulVec_smul, map_smul]
  obtain ⟨g, sum⟩ := exists_vectors (D := n + t) (v := v.col c) (k · c) (by linarith)
  have lift (i) (u : β → Pol r) : Z.mkQ (γ i *ᵥ u) = ∑ b, σ b (((X i ^ (n + t) : Pol r) • u) b) := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_comm _ (u _), e, ← map_smul, ← mulVec_smul, ← map_sum, ← mulVec_sum, ← pi_eq_sum_univ']
  have : Z.mkQ (v.col c) = ∑ b, σ b ((x *ᵥ v.col c) b) := by
    simp only [← sum, map_sum, key, lift, mulVec_sum, Finset.sum_apply, mulVec_smul]; exact Finset.sum_comm
  exact (Submodule.Quotient.mk_eq_zero _).1 (this.trans (Finset.sum_eq_zero fun b _ => congr(σ b ($z b c)).trans (map_zero _)))

variable (r) in
noncomputable def contraction (k : ℕ) : Matrix (Sym (Fin (r + 1)) k) (Sym (Fin (r + 1)) (k + 1)) (Pol r) := .of fun b a => ∑ j, if j ::ₛ b = a then X j else 0

abbrev IsDeep (k t : ℕ) (x : Matrix β α (Pol r)) : Prop := IsBundle t ((r + 1) * (k + 1) * t) ((r + 1) ^ 2 * (k + 1) * t) x

theorem contraction_forms (k) : Forms 1 (contraction r k) := fun _ _ => by
  rw [contraction, of_apply]; exact .sum _ _ _ fun _ _ => by split; exacts [isHomogeneous_X .., isHomogeneous_zero ..]

theorem isDeep_contraction (k t) : IsDeep k t ((contraction r k).map (expand t)) := by
  set x := (contraction r k).map (expand t)
  have entry (b a) : x b a = ∑ j, if j ::ₛ b = a then X j ^ t else 0 := by simp [x, contraction, apply_ite]
  have h : Forms t x := fun b a => entry b a ▸ .sum _ _ _ fun _ _ => by split; exacts [isHomogeneous_X_pow .., isHomogeneous_zero ..]
  rw [IsDeep, show (r + 1) * (k + 1) * t = (r * k + r + k) * t + t by ring]
  refine isBundle_of_minors (m := t * k) h (le_of_eq (by ring)) (by nlinarith [Nat.zero_le ((r + 1) * (k + 1) * t)]) fun n le i => ?_
  let p : Sym (Fin (r + 1)) k ↪ _ := ⟨(i ::ₛ ·), fun _ _ => (Sym.cons_inj_right ..).1⟩
  obtain ⟨N, e⟩ : ∃ N, N = (X i ^ t : Pol r) • 1 - x.submatrix id p := ⟨_, rfl⟩
  have hN (j) : Forms (t * j) (N ^ j) := j.rec .one fun _ k => Forms.mul k (e ▸ (Forms.scalar i t).sub fun _ _ => h _ _)
  have low (a b : Sym _ k) (l : a.1.count i ≤ b.1.count i) : N a b = 0 := by
    rw [e, Matrix.sub_apply, submatrix_apply, entry, Fintype.sum_eq_single i fun j ne => ite_eq_right fun q => ?_]
    · simp [show p b = i ::ₛ b from rfl, one_apply]
    have : (j ::ₘ a.1).count i = (i ::ₘ b.1).count i := congrArg (·.1.count i) q
    rw [Multiset.count_cons_of_ne ne.symm, Multiset.count_cons_self] at this; omega
  have nil (j) (a b : Sym _ k) (l : a.1.count i < b.1.count i + j) : (N ^ j) a b = 0 := by
    induction j generalizing b with
    | zero => exact one_apply_ne (by grind)
    | succ j ih => exact Finset.sum_eq_zero fun c _ => mul_eq_zero.2 ((lt_or_ge (b.1.count i) (c.1.count i)).imp (fun _ => ih c (by omega)) (low c b))
  replace nil : N ^ (k + 1) = 0 := Matrix.ext fun a b => nil _ _ _ (by have := (a.1.count_le_card i).trans a.2.le; omega)
  have c : Commute ((X i ^ t : Pol r) • 1) N := (Commute.one_left N).smul_left _
  have q : x.submatrix id p = (X i ^ t : Pol r) • 1 - N := by simp [e]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' le
  have top : (X i ^ n : Pol r) • (((X i ^ t : Pol r) • 1) ^ (k + 1) - N ^ (k + 1)) = (X i ^ (n + t * k + t) : Pol r) • 1 := by
    rw [nil, sub_zero, smul_pow, one_pow, smul_smul]; congr 1; ring
  refine ⟨p, (X i ^ n : Pol r) • ∑ j ∈ .range (k + 1), ((X i ^ t : Pol r) • 1) ^ j * N ^ (k + 1 - 1 - j), .smul (fun a b => ?_) i n,
    by rw [q, Matrix.mul_smul, c.mul_geom_sum₂, top], by rw [q, Matrix.smul_mul, c.geom_sum₂_mul, top]⟩
  rw [Matrix.sum_apply]
  refine .sum _ _ _ fun j m => ?_
  rw [smul_pow, one_pow, Matrix.smul_mul, one_mul, ← pow_mul]
  exact ((hN _).smul i _).cast (by rw [← mul_add]; congr 1; grind) a b

theorem exists_deep {a b k : ℕ} (l : (r + k + 1) * b ≤ (k + 1) * a) : ∃ n > 0, ∃ (α β : Type) (_ : Fintype α) (_ : Fintype β) (x : Matrix β α (Pol r)),
    card α = n * a ∧ card β = n * b ∧ Forms 1 x ∧ ∀ t, IsDeep k t (x.map (expand t)) := by
  let S : AddSubmonoid (ℕ × ℕ) := ⟨⟨{c | ∃ (α β : Type) (_ : Fintype α) (_ : Fintype β) (x : Matrix β α (Pol r)),
      card α = c.1 ∧ card β = c.2 ∧ Forms 1 x ∧ ∀ t, IsDeep k t (x.map (expand t))}, fun ⟨_, _, _, _, x, a, b, h, d⟩ ⟨_, _, _, _, x', a', b', h', d'⟩ =>
    ⟨_, _, inferInstance, inferInstance, fromBlocks x 0 0 x', by simp [a, a'], by simp [b, b'],
      fromRows_fromCols_eq_fromBlocks x 0 0 x' ▸ (h.cols .zero).rows (.cols .zero h'), fun t => by simpa [fromBlocks_map] using (d t).lower (d' t) .zero⟩⟩,
    Empty, Empty, inferInstance, inferInstance, 0, rfl, rfl, .zero, fun _ => .empty⟩
  have one : (1, 0) ∈ S := ⟨Unit, Empty, inferInstance, inferInstance, 0, rfl, rfl, .zero, fun t => by
    rw [IsDeep, show (r + 1) * (k + 1) * t = (r * k + r + k) * t + t by ring]
    exact isBundle_of_minors (m := t * k) isEmptyElim (le_of_eq (by ring)) (by nlinarith [Nat.zero_le ((r + 1) * (k + 1) * t)]) fun _ _ _ =>
      ⟨.ofIsEmpty, 0, .zero, Subsingleton.elim .., Subsingleton.elim ..⟩⟩
  have sym : ((r + k + 1).choose (k + 1), (r + k).choose k) ∈ S := ⟨_, _, inferInstance, inferInstance, contraction r k,
    by rw [Sym.card_sym_eq_choose, card_fin]; congr 1; omega, by rw [Sym.card_sym_eq_choose, card_fin]; congr 1; omega, contraction_forms k, isDeep_contraction k⟩
  obtain ⟨v, e⟩ := Nat.exists_eq_add_of_le (show b * (r + k + 1).choose (k + 1) ≤ (r + k).choose k * a from
    Nat.le_of_mul_le_mul_right (c := k + 1) (by rw [mul_assoc, ← Nat.add_one_mul_choose_eq]; nlinarith [Nat.mul_le_mul_left ((r + k).choose k) l]) k.succ_pos)
  refine ⟨(r + k).choose k, Nat.choose_pos (by simp), show (_, _) ∈ S from ?_⟩
  simpa [e, mul_comm b] using add_mem (nsmul_mem sym b) (nsmul_mem one v)

end FormsAsCovers.Summit.Products.Spans
