import Gln.GaussianModel.RankTwo.Planes.Matrices.Entries

noncomputable section
namespace RankTwoForms.Planes
open GaussianFoundations Maass Filter Matrix Topology
open GaussianFoundations.Motives (Qbar)
open Fintype (card)
open scoped Kronecker
set_option linter.unusedSectionVars false
variable {τ : Scale} {Q : Width τ} {ι ι' ι'' ι''' : τ → Type} {κ κ' κ'' κ''' μ α β : Type} [Finite κ] [Finite κ'] [Finite κ''] [Finite κ'''] [Finite μ]
  [∀ i, Fintype (ι i)] [∀ i, Fintype (ι' i)] [∀ i, Fintype (ι'' i)] [∀ i, Fintype (ι''' i)]

namespace Space

theorem card_le (A : Space Q ι κ) : ∀ᶠ i in τ.𝒰, card (ι i) ≤ Nat.card κ * Q i :=
  A.inj.mono fun _ h => by simpa [-Nat.card_eq_fintype_card, Fintype.card_eq_nat_card, Nat.card_fin] using Nat.card_le_card_of_injective _ h

theorem poly (A : Space Q ι κ) : τ.Poly fun i => card (ι i) := ((Scale.Poly.const _).mul Q.poly).mono A.card_le

theorem nonempty [Nonempty κ] (h : ∀ᶠ i in τ.𝒰, card (ι i) ≤ Nat.card κ * Q i) : Nonempty (Space Q ι κ) := by
  have := Fintype.ofFinite κ
  have (i : τ) : Nonempty (Fin (Q i)) := ⟨0, Q.pos i⟩
  obtain ⟨f, h⟩ := (skolem (α := fun i => ι i → κ × Fin (Q i)) (P := fun _ => Function.Injective)).1
    (h.mono fun i h => let ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := ι i) (β := κ × Fin (Q i)) (by simpa using h); ⟨e, e.2⟩)
  exact ⟨f, h⟩

variable (A : Space Q ι κ) (B : Space Q ι' κ')

open Classical in
def part (a : ∀ i, Matrix (ι' i) (ι i) Qbar) (k' : κ') (k : κ) (i) : Matrix (Fin (Q i)) (Fin (Q i)) Qbar :=
  .of fun p q => ∑ u, ∑ v, if (k', p) = B.emb i u ∧ (k, q) = A.emb i v then a i u v else 0

theorem part_eq (a k' k) : part A B a k' k = fun i => (B.mat i * a i * (A.mat i)ᵀ).submatrix (k', ·) (k, ·) := by
  ext i p q
  simp only [part, of_apply, submatrix_apply, mul_apply, Finset.sum_mul, transpose_apply, mat]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  split_ifs <;> simp_all

theorem _root_.RankTwoForms.Planes.Entries.part {P} [SumClosed P] {a} (h : Entries P a) (k' k) : Entries P (part A B a k' k) := h.of_entries <| by
  filter_upwards [A.inj, B.inj] with i e e' p q
  by_cases m : ∃ u v, (k', p) = B.emb i u ∧ (k, q) = A.emb i v
  · obtain ⟨u, v, x, y⟩ := m
    exact .inr ⟨u, v, by classical simp [Space.part, x, y, e.eq_iff, e'.eq_iff, ite_and]⟩
  · exact .inl (Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ite_eq_right fun h => m ⟨u, v, h⟩)

theorem transpose_mul [Fintype κ] [∀ i, DecidableEq (ι i)] : ∀ᶠ i in τ.𝒰, (A.mat i)ᵀ * A.mat i = 1 := A.inj.mono fun i h => by
  ext u v; simp [mul_apply, mat, h.eq_iff, one_apply, eq_comm]

end Space

namespace Acts
open Space (part part_eq)
variable {R : (τ → Qbar) → Prop} [RingClosed R] {L L' : Lin} (𝒜 : Acts Q R L) (A : Space Q ι κ) (B : Space Q ι' κ') (C : Space Q ι'' κ'') (D : Space Q ι''' κ''')
  {a a' : ∀ i, Matrix (ι' i) (ι i) Qbar} {b : ∀ i, Matrix (ι'' i) (ι' i) Qbar} {c : ∀ i, Matrix (ι'' i) (ι i) Qbar}

@[simp] theorem act_zero : 𝒜.act (fun _ => 0) = 0 := by simpa using 𝒜.act_add .zero .zero

theorem act_sum {s : Finset α} {a : α → ∀ i, Matrix (Fin (Q i)) (Fin (Q i)) Qbar} (h : ∀ k, Entries R (a k)) :
    (𝒜.act fun i => ∑ k ∈ s, a k i) = ∑ k ∈ s, 𝒜.act (a k) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons k s _ e => simp only [Finset.sum_cons, 𝒜.act_add (h k) (.sum fun k _ => h k), e]

omit [RingClosed R] in
theorem op_eq : 𝒜.op A B a = .comp (.ofMat (.pull (·, ()))) (.comp (.matrix fun k' k => 𝒜.act (part A B a k' k)) (.ofMat (.pull Prod.fst))) := by
  simp only [part_eq]; rfl

omit [RingClosed R] in
theorem op_apply [Fintype κ] (x k') : 𝒜.op A B a x k' = ∑ k, 𝒜.act (part A B a k' k) (fun _ => x k) () := by simp [op_eq]

theorem op_congr (h : Entries R a) (e : ∀ᶠ i in τ.𝒰, a i = a' i) : 𝒜.op A B a = 𝒜.op A B a' := by
  have (k') (k) : 𝒜.act (part A B a k' k) = 𝒜.act (part A B a' k' k) := 𝒜.act_congr (h.part ..) (e.mono fun i e => by simp only [part, e])
  simp only [op_eq, this]

theorem op_add (h : Entries R a) (h' : Entries R a') : (𝒜.op A B fun i => a i + a' i) = 𝒜.op A B a + 𝒜.op A B a' := by
  have := Fintype.ofFinite κ
  have (k') (k) : part A B (fun i => a i + a' i) k' k = fun i => part A B a k' k i + part A B a' k' k i := by
    simp only [part_eq, Matrix.mul_add, Matrix.add_mul]; rfl
  ext x k'; simp [op_apply, this, 𝒜.act_add (h.part ..) (h'.part ..), Finset.sum_add_distrib]

@[simp] theorem op_zero : 𝒜.op A B (fun _ => 0) = 0 := by simpa using 𝒜.op_add A B .zero .zero

theorem op_sub (h : Entries R a) (h' : Entries R a') : (𝒜.op A B fun i => a i - a' i) = 𝒜.op A B a - 𝒜.op A B a' := by
  simp [eq_sub_iff_add_eq, ← 𝒜.op_add A B (h.sub h') h']

theorem op_neg (h : Entries R a) : (𝒜.op A B fun i => -a i) = -𝒜.op A B a := by simpa using 𝒜.op_sub A B .zero h

theorem op_sum {s : Finset α} {a : α → ∀ i, Matrix (ι' i) (ι i) Qbar} (h : ∀ k ∈ s, Entries R (a k)) :
    (𝒜.op A B fun i => ∑ k ∈ s, a k i) = ∑ k ∈ s, 𝒜.op A B (a k) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons k s _ e => rw [Finset.forall_mem_cons] at h; simp only [Finset.sum_cons, 𝒜.op_add A B h.1 (.sum h.2), e h.2]

theorem op_comp (h : Entries R b) (h' : Entries R a) : (𝒜.op B C b).comp (𝒜.op A B a) = 𝒜.op A C fun i => b i * a i := by
  classical
  have := Fintype.ofFinite κ; have := Fintype.ofFinite κ'
  have e (l k) : 𝒜.act (part A C (fun i => b i * a i) l k) = ∑ j, 𝒜.act (part B C b l j) * 𝒜.act (part A B a j k) := by
    simp only [← 𝒜.act_mul (h.part ..) (h'.part ..)]
    rw [← 𝒜.act_sum fun _ => (h.part ..).mul (h'.part ..) (Space.block Q).poly]
    refine 𝒜.act_congr ((h.mul h' B.poly).part ..) (B.transpose_mul.mono fun i e => ?_)
    simp only [part_eq, show C.mat i * (b i * a i) * (A.mat i)ᵀ = C.mat i * b i * (B.mat i)ᵀ * (B.mat i * a i * (A.mat i)ᵀ) by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (B.mat i)ᵀ, e, Matrix.one_mul]]
    ext p q
    rw [submatrix_apply, mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]; rfl
  ext x l
  simp only [Lin.Map.comp_apply, op_apply, e, Lin.Map.sum_apply, Finset.sum_apply, Lin.Map.mul_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_fn, map_sum, Finset.sum_apply]

theorem op_op (h : Entries R b) (h' : Entries R a) (x) : 𝒜.op B C b (𝒜.op A B a x) = 𝒜.op A C (fun i => b i * a i) x := by rw [← 𝒜.op_comp A B C h h']; rfl

omit [RingClosed R] in
theorem sub_eq [∀ i, DecidableEq (ι i)] : 𝒜.sub A = (𝒜.op A A fun _ => 1).range := by simp only [sub, op, Matrix.mul_one]

theorem mem_sub [∀ i, DecidableEq (ι i)] {x} : x ∈ 𝒜.sub A ↔ 𝒜.op A A (fun _ => 1) x = x := by
  rw [sub_eq, Lin.Map.mem_image]
  exact ⟨by rintro ⟨x, -, rfl⟩; simp [op_op], fun h => ⟨x, trivial, h⟩⟩

theorem op_mem (h : Entries R a) (x) : 𝒜.op A B a x ∈ 𝒜.sub B := by classical simp [mem_sub, op_op, h]

theorem range_le_sub (h : Entries R a) : (𝒜.op A B a).range ≤ 𝒜.sub B := Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 (𝒜.op_mem A B h x)

theorem image_sub (h : Entries R a) : (𝒜.op A B a).image (𝒜.sub A) = (𝒜.op A B a).range := by
  classical rw [sub_eq, ← Lin.Map.image_comp, op_comp _ _ _ _ h .one]; simp

theorem op_block {a} : 𝒜.op (.block Q) (.block Q) a = 𝒜.act a := by
  have : part (.block Q) (.block Q) a () () = a := by ext; simp [part, ite_and]
  ext x; simp [op_apply, this]

theorem op_smul {x} (h : R x) (h' : Entries R a) (v k) : 𝒜.op A B (fun i => x i • a i) v k = 𝒜.act (fun i => x i • 1) (fun _ => 𝒜.op A B a v k) () := by
  have := Fintype.ofFinite κ
  have (j : κ) : part A B (fun i => x i • a i) k j = fun i => x i • 1 * part A B a k j i := by simp [part_eq]; rfl
  simp only [op_apply, this, 𝒜.act_mul (.scalar h) (h'.part ..)]
  rw [← Finset.sum_fn, map_sum, Finset.sum_apply]; rfl

theorem map_op (φ : Hom L L') : (𝒜.map φ).op A B a = φ.onMap (𝒜.op A B a) := by simp [op_eq]

theorem map_sub (φ : Hom L L') : (𝒜.map φ).sub A = φ (𝒜.sub A) := by classical simp [sub_eq, map_op]

omit [RingClosed R] in
theorem hasMap_op {P : Class L} (h : ∀ k' k, P.HasMap (𝒜.act (part A B a k' k))) : P.HasMap (𝒜.op A B a) := by
  rw [op_eq]; exact .comp (.ofMat _) (.comp (.matrix h) (.ofMat _))

theorem op_mem_right (h : Entries R a) {Y : L.Sub μ} (s : 𝒜.Stable Y) {x} (m : x ∈ Y.right κ) : (𝒜.op A B a).left μ x ∈ Y.right κ' := by
  have := Fintype.ofFinite κ
  simp only [Lin.Sub.mem_right, Lin.Map.left_apply, op_apply] at *
  intro k'; rw [← Finset.sum_fn]
  exact sum_mem fun k _ => s _ (h.part A B k' k) _ (m k)

theorem op_mem_left (h : Entries R a) {Y : L.Sub μ} (s : 𝒜.Stable Y) {x} (m : x ∈ Y.left κ) : (𝒜.op A B a).right μ x ∈ Y.left κ' := by
  simpa using 𝒜.op_mem_right A B h s (x := fun p => x p.swap) (by simpa using m)

theorem op_mem_pow (h : Entries R a) {Y : L.Sub Unit} (s : 𝒜.Stable Y) {x} (m : x ∈ Y.pow κ) : 𝒜.op A B a x ∈ Y.pow κ' := by
  simpa using 𝒜.op_mem_right A B h s (x := fun p => x p.1) (by simpa using m)

private theorem same [Fintype κ] {a b : κ → ∀ i, Matrix (Fin (Q i)) (Fin (Q i)) Qbar} {x : κ → Unit → L.M} (h : ∀ k i, a k i = b k i) : ∑ k, 𝒜.act (a k) (x k) () = ∑ k, 𝒜.act (b k) (x k) () := by
  rw [funext₂ h]

theorem op_fromRows (_ : Entries R a) (_ : Entries R c) : (𝒜.op A (B.sum C) fun i => fromRows (a i) (c i)) = (𝒜.op A B a).pair (𝒜.op A C c) := by
  have := Fintype.ofFinite κ
  ext x (k | k) <;> simp only [Lin.Map.pair_apply, Sum.elim_inl, Sum.elim_inr, op_apply] <;> exact same 𝒜 (by classical simp [part, Prod.ext_iff])

theorem op_fromCols (_ : Entries R c) (_ : Entries R b) : (𝒜.op (A.sum B) C fun i => fromCols (c i) (b i)) = (𝒜.op A C c).copair (𝒜.op B C b) := by
  have := Fintype.ofFinite κ; have := Fintype.ofFinite κ'
  ext x k; simp only [Lin.Map.copair_apply, Pi.add_apply, op_apply, Fintype.sum_sum_type]
  congr 1 <;> exact same 𝒜 (by classical simp [part, Prod.ext_iff])

theorem op_fromBlocks {d : ∀ i, Matrix (ι''' i) (ι' i) Qbar} (h : Entries R c) (h' : Entries R d) :
    (𝒜.op (A.sum B) (C.sum D) fun i => fromBlocks (c i) 0 0 (d i)) = (𝒜.op A C c).prod (𝒜.op B D d) := by
  simp only [← fromRows_fromCols_eq_fromBlocks]
  rw [op_fromRows _ _ _ _ (h.fromCols .zero) (.fromCols .zero h'), op_fromCols _ _ _ _ h .zero, op_fromCols _ _ _ _ .zero h']
  ext x : 1; simp

theorem op_to_pi [Fintype α] {ι' : α → τ → Type} [∀ k i, Fintype (ι' k i)] (B : ∀ k, Space Q (ι' k) κ') {a} (_ : Entries R a) :
    𝒜.op A (.pi B) a = .tuple fun k => 𝒜.op A (B k) fun i => (a i).submatrix (fun u => ⟨k, u⟩) id := by
  classical
  have := Fintype.ofFinite κ
  ext x k; simp only [Lin.Map.tuple_apply, op_apply]
  exact same 𝒜 (by simp [part, Prod.ext_iff, Fintype.sum_sigma, ite_and])

theorem op_from_pi [Fintype α] {ι : α → τ → Type} [∀ k i, Fintype (ι k i)] (A : ∀ k, Space Q (ι k) κ) {a} (_ : Entries R a) :
    𝒜.op (.pi A) B a = .cotuple fun k => 𝒜.op (A k) B fun i => (a i).submatrix id fun u => ⟨k, u⟩ := by
  classical
  have := Fintype.ofFinite κ
  ext x k; simp only [Lin.Map.cotuple_apply, op_apply, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => same 𝒜 (by simp [part, Prod.ext_iff, Fintype.sum_sigma, ite_and])

theorem op_copies [Fintype α] [Fintype β] (a) :
    𝒜.op (A.copies α) (B.copies β) a = .matrix fun l k => 𝒜.op A B fun i => (a i).submatrix (l, ·) (k, ·) := by
  classical
  have := Fintype.ofFinite κ
  ext x k; simp only [Lin.Map.matrix_apply, op_apply, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => same 𝒜 (by simp [part, Prod.ext_iff, Fintype.sum_prod_type, ite_and])

theorem op_zsmul (h : Entries R a) (n : ℤ) : (𝒜.op A B fun i => (n : Qbar) • a i) = n • 𝒜.op A B a := by
  simpa using map_zsmul (AddMonoidHom.mk' (fun n : ℤ => 𝒜.op A B fun i => (n : Qbar) • a i) fun m n => by
    simpa [add_smul] using 𝒜.op_add A B (h.smul (RingClosed.int m)) (h.smul (RingClosed.int n))) n 1

theorem op_kronecker [Fintype α] [Fintype β] (h : Entries R a) (f : Mat α β) (x p) :
    𝒜.op (A.copies α) (B.copies β) (fun i => (Matrix.of fun l k => (f.row l k : Qbar)) ⊗ₖ a i) x p = f.app (fun k => 𝒜.op A B a (fun j => x (k, j)) p.2) p.1 := by
  simp only [op_copies, Lin.Map.matrix_apply, Mat.app, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finsupp.linearCombination_apply]
  rw [Finsupp.sum_fintype _ _ (by simp)]
  exact Finset.sum_congr rfl fun k _ => congrArg (· (fun j => x (k, j)) p.2) (𝒜.op_zsmul A B h (f.row p.1 k))

theorem op_right [Fintype α] [DecidableEq α] : 𝒜.op (A.copies α) (B.copies α) (fun i => 1 ⊗ₖ a i) = (𝒜.op A B a).right α := by
  have (l k : α) i : (1 ⊗ₖ a i).submatrix (l, ·) (k, ·) = if l = k then a i else 0 := by ext; split <;> simp [*]
  ext x p
  simp only [op_copies, Lin.Map.matrix_apply, this]
  rw [Fintype.sum_eq_single p.1 fun k n => by simp [n.symm]]; simp

@[simp] theorem sub_sum : 𝒜.sub (A.sum B) = (𝒜.sub A).prod (𝒜.sub B) := by
  classical
  ext x; simp only [mem_sub, ← fromBlocks_one, op_fromBlocks _ _ _ _ _ .one .one]; simp [mem_sub, funext_iff]

@[simp] theorem sub_copies [Fintype α] : 𝒜.sub (A.copies α) = (𝒜.sub A).right α := by
  classical
  ext x; simp only [mem_sub, ← one_kronecker_one, op_right]; simp [mem_sub, funext_iff]

@[simp] theorem sub_pi [Fintype α] {ι : α → τ → Type} [∀ k i, Fintype (ι k i)] (A : ∀ k, Space Q (ι k) κ) : 𝒜.sub (.pi A) = .pi fun k => 𝒜.sub (A k) := by
  classical
  have (x) (p) : 𝒜.op (.pi A) (.pi A) (fun _ => 1) x p = 𝒜.op (A p.1) (A p.1) (fun _ => 1) (fun j => x (p.1, j)) p.2 := by
    rw [op_to_pi _ _ _ .one, Lin.Map.tuple_apply]; dsimp only
    rw [op_from_pi _ _ _ (Entries.one.submatrix ..), Lin.Map.cotuple_apply]; dsimp only
    rw [Fintype.sum_eq_single p.1 fun k n => ?_]
    · congr! 3; ext; simp [one_apply]
    · convert congrArg (· (fun j => x (k, j)) p.2) (𝒜.op_zero (A k) (A p.1)) using 3
      · ext; simp [n.symm]
      · rfl
  ext x; simp [mem_sub, funext_iff, this]

@[simp] theorem sub_block : 𝒜.sub (.block Q) = ⊤ := by simp [sub_eq, op_block, act_one]

@[simp] theorem sub_whole [Fintype κ] : 𝒜.sub (.whole κ Q) = ⊤ := by
  classical
  have (l k : κ) : part (.whole κ Q) (.whole κ Q) (fun _ => 1) l k = fun _ => if l = k then 1 else 0 := by
    ext; simp only [part, of_apply, Space.whole_emb, id, ite_and]; split <;> simp [*, one_apply]
  refine top_unique fun x _ => (𝒜.mem_sub _).2 (funext fun l => ?_)
  rw [op_apply, Fintype.sum_eq_single l fun k n => by simp [this, n.symm]]; simp [this, act_one]

section
variable (e : ∀ i, ι'' i → ι i) (j : ∀ᶠ i in τ.𝒰, Function.Injective (e i))

theorem op_inclusion [∀ i, DecidableEq (ι i)] [∀ i, DecidableEq (ι'' i)] :
    𝒜.op (A.comap e j) A (fun i => (1 : Matrix (ι i) (ι i) Qbar).submatrix id (e i)) = 𝒜.op (A.comap e j) (A.comap e j) fun _ => 1 := by
  have (i : τ) : A.mat i * (1 : Matrix (ι i) (ι i) Qbar).submatrix (id : ι i → ι i) (e i) = (A.comap e j).mat i := by
    ext; simp [mul_apply, one_apply]; rfl
  simp only [op, this, Matrix.mul_one]

theorem sub_comap_le : 𝒜.sub (A.comap e j) ≤ 𝒜.sub A := by
  classical rw [sub_eq, ← op_inclusion]; exact 𝒜.range_le_sub _ _ (Entries.one.submatrix ..)

theorem op_restrict (h : Entries R a) {x} (m : x ∈ 𝒜.sub (A.comap e j)) : 𝒜.op A B a x = 𝒜.op (A.comap e j) B (fun i => (a i).submatrix id (e i)) x := by
  classical
  conv_lhs => rw [← (𝒜.mem_sub _).1 m, ← op_inclusion, op_op _ _ _ _ h (Entries.one.submatrix ..)]
  congr! 3; ext; simp [mul_apply, one_apply]

end

theorem rk_sub_le [Ranked L] (l : ∀ᶠ i in τ.𝒰, card (ι i) ≤ card (ι' i)) : rk (𝒜.sub A) ≤ rk (𝒜.sub B) := by
  classical
  have (i : τ) : ∃ a : Matrix (ι' i) (ι i) Qbar, (∀ u v, a u v = 0 ∨ a u v = 1) ∧ (card (ι i) ≤ card (ι' i) → aᵀ * a = 1) := by
    by_cases l : card (ι i) ≤ card (ι' i)
    · obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le l
      exact ⟨.of fun u v => if u = e v then 1 else 0, by simp [em'], fun _ => by ext; simp [mul_apply, one_apply, eq_comm]⟩
    · exact ⟨0, by simp [l]⟩
  choose a z e using this
  have h : Entries R a := .of_zero_one z
  rw [𝒜.sub_eq A, ← 𝒜.op_congr A A (h.transpose.mul h B.poly) (l.mono e), ← 𝒜.op_comp A B A h.transpose h, Lin.Map.range, Lin.Map.image_comp]
  exact (Lin.Map.rk_image_le ..).trans (rk_mono (𝒜.range_le_sub A B h))

theorem ratio_sub [Ranked L] : Q.Ratio (fun i => card (ι i)) (rk (𝒜.sub A)) := by
  have btwn {s t : ℝ} (p : 0 ≤ s) (l : s < t) : ∃ m n : ℕ, (0 : ℝ) < n ∧ s * n < m ∧ m < t * n := by
    obtain ⟨q, a, b⟩ := exists_rat_btwn l
    lift q to ℚ≥0 using mod_cast p.trans a.le
    have p : (0 : ℝ) < q.den := mod_cast q.den_pos
    exact ⟨q.num, q.den, p, by rw [← lt_div_iff₀ p, ← div_lt_iff₀ p, ← NNRat.cast_def]; exact ⟨a, b⟩⟩
  have pos i : (0 : ℝ) < Q i := mod_cast Q.pos i
  refine tendsto_order.2 ⟨fun c l => ?_, fun c l => ?_⟩ <;> simp only [← not_le, Ultrafilter.eventually_not] <;> intro h
  · obtain ⟨i, z⟩ := h.exists
    obtain ⟨m, n, p, a, b⟩ := btwn (z.trans' (by positivity)) l
    have := 𝒜.rk_sub_le (A.copies (Fin n)) ((Space.block Q).copies (Fin m)) (h.mono fun i h => by
      rw [div_le_iff₀ (pos i)] at h; simp only [Fintype.card_prod, Fintype.card_fin]; rify; nlinarith [pos i])
    simp at this; linarith
  · obtain ⟨m, n, p, a, b⟩ := btwn (rk_nonneg _) l
    have := 𝒜.rk_sub_le ((Space.block Q).copies (Fin m)) (A.copies (Fin n)) (h.mono fun i h => by
      rw [le_div_iff₀ (pos i)] at h; simp only [Fintype.card_prod, Fintype.card_fin]; rify; nlinarith [pos i])
    simp at this; linarith

theorem rk_sub [Ranked L] {t} (h : Q.Ratio (fun i => card (ι i)) t) : rk (𝒜.sub A) = t := tendsto_nhds_unique (𝒜.ratio_sub A) h

end Acts
end RankTwoForms.Planes
