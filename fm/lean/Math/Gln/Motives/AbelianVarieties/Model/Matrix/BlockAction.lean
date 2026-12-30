import Gln.Motives.AbelianVarieties.Model.Matrix.Size
import Gln.Motives.AbelianVarieties.Model.UltraMatrices
import Gln.GaussianModel.Foundations.Classes.Transport
import Gln.GaussianModel.Foundations.Sites.Independence

noncomputable section
namespace ShtukaTheory
open GaussianFoundations (Lin On Neutral rk)
open Filter

variable {L : Lin} [GaussianFoundations.World L] {Zn : ModelOverPrimes.Zones L}

theorem ModelOverPrimes.Mx.exists_apart (M : ModelOverPrimes.Mx Zn) {T : Set GaussianFoundations.Site} (h : T.Countable) : ∃ M' : ModelOverPrimes.Mx Zn, Disjoint M'.sites T := by
  obtain ⟨g, d⟩ := GaussianFoundations.Site.exists_disjoint M.countable h
  let φ := (GaussianFoundations.perm (L := L) g).toHom
  have e (a : L.Map Unit Unit) : (φ.onMap a).graph = GaussianFoundations.perm g a.graph := φ.map_graph.symm
  refine ⟨⟨M.ultra, M.le_atTop, g '' M.sites, M.countable.image _, fun a => φ.onMap (M.op a), by rw [M.op_one, φ.onMap_one],
    fun a b => by rw [M.op_add a b, φ.onMap_add], fun a b => by rw [M.op_mul a b, φ.onMap_mul], fun a b => by rw [M.op_congr a b],
    fun a => e _ ▸ On.image (M.on_op a) g, fun a => ?_, fun s => ?_⟩, d.symm⟩
  · have m := Lin.Map.mor_iff.1 (M.mor a)
    rw [Lin.Map.mor_iff, e, GaussianFoundations.deg_perm g _ m.1]
    exact ⟨GaussianFoundations.Invariant.bdl_perm g m.1, m.2⟩
  · have r (a : L.Map Unit Unit) : rk (φ.onMap a).range = rk a.range := by
      have : GaussianFoundations.perm g a.range = (φ.onMap a).range := φ.map_image.trans (congrArg _ φ.map_top)
      rw [← this, GaussianFoundations.Emb.rk_eq]
    rw [r]
    exact M.rk_diagonal s

namespace Theta.Mx

theorem image_pow_le {ι κ : Type} [Finite ι] [Finite κ] {T : Set GaussianFoundations.Site} {f : L.Map ι κ} {Q : L.Sub Unit} (h : On T f.graph) (q : On Tᶜ Q) :
    f.image (Q.pow ι) ≤ Q.pow κ := by
  refine Lin.Map.image_le_iff.2 fun x hx => Lin.Map.mem_preimage.2 ?_
  have e := GaussianFoundations.map_inf_pow (On.indep_compl h q) (GaussianFoundations.Mat.fst (ι := ι) (κ := κ))
  rw [Lin.Map.graph_total, top_inf_eq] at e
  obtain ⟨y, hy, rfl⟩ := Lin.Sub.mem_map.1 (e.ge hx)
  rw [Lin.Sub.mem_inf, Lin.Map.mem_graph, Lin.Sub.mem_pow] at hy
  rw [GaussianFoundations.Mat.pull_app, hy.1, Lin.Sub.mem_pow]
  exact fun k => hy.2 (.inr k)

theorem Space.exists_blocks (X : Space) : ∃ n : ℕ, ∀ D, Nonempty (X.ix D ↪ Fin n × Fin (D ^ 2)) := by
  obtain ⟨C, h⟩ := X.fits
  refine ⟨⌈C⌉₊, fun D => Function.Embedding.nonempty_of_card_le ?_⟩
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have : (Fintype.card (X.ix D) : ℝ) ≤ ⌈C⌉₊ * (D : ℝ) ^ 2 := (h D).trans (by gcongr; exact Nat.le_ceil C)
  exact_mod_cast this

section Pad
variable {α α' β β' γ γ' : Type} (a : α ↪ α') (b : β ↪ β') (c : γ ↪ γ')

private def pad (A : Matrix α β Qbar) (p : α') (q : β') : Qbar := Function.extend a (fun y => Function.extend b (A y) 0 q) 0 p

private theorem pad_apply (A : Matrix α β Qbar) (y x) : pad a b A (a y) (b x) = A y x := by
  rw [pad, a.injective.extend_apply, b.injective.extend_apply]

private theorem pad_left (A : Matrix α β Qbar) {p} (q) (h : p ∉ Set.range a) : pad a b A p q = 0 := Function.extend_apply' _ _ _ h

private theorem pad_right (A : Matrix α β Qbar) (p) {q} (h : q ∉ Set.range b) : pad a b A p q = 0 := by
  by_cases m : p ∈ Set.range a
  · obtain ⟨y, rfl⟩ := m
    rw [pad, a.injective.extend_apply]
    exact Function.extend_apply' _ _ _ h
  · exact pad_left a b A q m

private theorem pad_cases (p : α') (q : β') : (∃ y x, a y = p ∧ b x = q) ∨ p ∉ Set.range a ∨ q ∉ Set.range b := by
  by_contra! h
  obtain ⟨h, ⟨y, m⟩, x, n⟩ := h
  exact h y x m n

private theorem pad_eq (A : Matrix α β Qbar) (p q) : pad a b A p q = 0 ∨ ∃ y x, pad a b A p q = A y x := by
  rcases pad_cases a b p q with ⟨y, x, rfl, rfl⟩ | h | h
  exacts [.inr ⟨y, x, pad_apply ..⟩, .inl (pad_left _ _ _ _ h), .inl (pad_right _ _ _ _ h)]

private theorem pad_add (A A' : Matrix α β Qbar) (p q) : pad a b (A + A') p q = pad a b A p q + pad a b A' p q := by
  rcases pad_cases a b p q with ⟨y, x, rfl, rfl⟩ | h | h
  · simp only [pad_apply, Matrix.add_apply]
  · simp only [pad_left _ _ _ _ h, add_zero]
  · simp only [pad_right _ _ _ _ h, add_zero]

private theorem pad_mul [Fintype β] [Fintype β'] (A : Matrix α β Qbar) (B : Matrix β γ Qbar) (p q) :
    pad a c (A * B) p q = ∑ m, pad a b A p m * pad b c B m q := by
  rcases pad_cases a c p q with ⟨y, x, rfl, rfl⟩ | h | h
  · rw [pad_apply, Matrix.mul_apply]
    exact Fintype.sum_of_injective b b.injective _ _ (fun m h => by rw [pad_left _ _ _ _ h, mul_zero]) fun m => by
      rw [pad_apply, pad_apply]
  · simp only [pad_left _ _ _ _ h, zero_mul, Finset.sum_const_zero]
  · simp only [pad_right _ _ _ _ h, mul_zero, Finset.sum_const_zero]

open Classical in
private theorem pad_one [DecidableEq α] (p q) : pad a a 1 p q = if p = q ∧ p ∈ Set.range a then 1 else 0 := by
  rcases pad_cases a a p q with ⟨y, x, rfl, rfl⟩ | h | h
  · simp [pad_apply, Matrix.one_apply]
  · rw [pad_left _ _ _ _ h, ite_eq_right fun m => h m.2]
  · rw [pad_right _ _ _ _ h, ite_eq_right fun m : p = q ∧ p ∈ Set.range a => h (m.1 ▸ m.2)]

end Pad

private abbrev unit : Space := ⟨fun D => Fin (D ^ 2), 1, fun D => by simp⟩

private theorem SizeLe.big {a : ModelOverPrimes.Big} {f} (h : SizeLe (X := unit) (Y := unit) a f) : a.SizeLe f :=
  ⟨h.simple, (h.small (.base 0)).field, h.integral, fun v => (h.small v).le⟩

private theorem Admissible.big {a : ModelOverPrimes.Big} (h : Admissible (X := unit) (Y := unit) a) : a.Admissible := h.imp fun _ => SizeLe.big

private theorem big_zero (M : ModelOverPrimes.Mx Zn) : M.op 0 = 0 := by
  have z : ModelOverPrimes.Big.Admissible 0 := Admissible.big .zero
  simpa using M.op_add z z

private theorem big_sum (M : ModelOverPrimes.Mx Zn) {ι : Type} (s : Finset ι) {a : ι → ModelOverPrimes.Big} (h : ∀ i, Admissible (X := unit) (Y := unit) (a i)) :
    Admissible (X := unit) (Y := unit) (∑ i ∈ s, a i : ModelOverPrimes.Big) ∧ M.op (∑ i ∈ s, a i) = ∑ i ∈ s, M.op (a i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨.zero, big_zero M⟩
  | cons i s _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons, M.op_add (h i).big ih.1.big, ih.2]
    exact ⟨(h i).add ih.1, rfl⟩

abbrev Space.ι (X : Space) : Type := Fin X.exists_blocks.choose

def Space.enum (X : Space) (D : ℕ) : X.ix D ↪ X.ι × Fin (D ^ 2) := (X.exists_blocks.choose_spec D).some

variable {X Y Z : Space} {A A' : Mat X Y} {B : Mat Z X} (M : ModelOverPrimes.Mx Zn)

def block (A : Mat X Y) (k : Y.ι) (i : X.ι) : ModelOverPrimes.Big := fun D => .of fun r s =>
  Function.extend (Y.enum D) (fun y => Function.extend (X.enum D) (A D y) 0 (i, s)) 0 (k, r)

def op (A : Mat X Y) : L.Map X.ι Y.ι :=
  (Lin.Map.ofMat (.pull fun k => (k, ()))).comp ((Lin.Map.matrix fun k i => M.op (block A k i)).comp (.ofMat (.pull Prod.fst)))

def Space.ob (X : Space) (M : ModelOverPrimes.Mx Zn) : L.Sub X.ι := (op M (fun _ => 1 : Mat X X)).range

private theorem block_apply (A : Mat X Y) (k i D r s) : block A k i D r s = pad (Y.enum D) (X.enum D) (A D) (k, r) (i, s) := rfl

private theorem SizeLe.block {f} (h : SizeLe A f) (k i) : SizeLe (X := unit) (Y := unit) (block A k i) f := by
  refine ⟨h.simple, h.integral.imp fun S hS => hS.mono fun D a v n r s => ?_,
    fun v => (h.small v).of_entries (.of_forall fun D r s => pad_eq ..)⟩
  rw [block_apply]
  rcases pad_eq (Y.enum D) (X.enum D) (A D) (k, r) (i, s) with e | ⟨y, x, e⟩ <;> rw [e]
  exacts [by simp, a v n y x]

private theorem Admissible.block (h : Admissible A) (k i) : Admissible (X := unit) (Y := unit) (block A k i) := h.imp fun _ h => h.block k i

theorem op_apply (A : Mat X Y) (x k) : op M A x k = ∑ i, M.op (block A k i) (fun _ => x i) () := by simp [op]

theorem op_add (h : Admissible A) (k : Admissible A') : op M (fun D => A D + A' D) = op M A + op M A' := by
  have e j i : block (fun D => A D + A' D) j i = block A j i + block A' j i := by
    ext D r s
    exact pad_add ..
  ext x j
  simp only [op_apply, e, M.op_add (h.block _ _).big (k.block _ _).big, Lin.Map.add_apply, Pi.add_apply, Finset.sum_add_distrib]

theorem op_sub (h : Admissible A) (k : Admissible A') : op M (fun D => A D - A' D) = op M A - op M A' := by
  rw [eq_sub_iff_add_eq, ← op_add M (h.sub k) k]
  simp only [sub_add_cancel]

theorem op_mul (h : Admissible A) (k : Admissible B) : op M (fun D => A D * B D) = (op M A).comp (op M B) := by
  have e l i : block (fun D => A D * B D) l i = ∑ j, block A l j * block B j i := by
    ext D r s
    rw [block_apply, pad_mul _ (X.enum D), Fintype.sum_prod_type, Finset.sum_apply, Matrix.sum_apply]
    rfl
  have s l i := (big_sum M .univ (a := fun j => block A l j * block B j i) fun j => (h.block l j).mul (k.block j i)).2
  ext x l
  simp only [Lin.Map.comp_apply, op_apply, e, s, M.op_mul (h.block _ _).big (k.block _ _).big, Lin.Map.sum_apply, Finset.sum_apply,
    Lin.Map.mul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_apply, ← map_sum]
  exact congrArg (M.op (block A l j) · ()) (funext fun _ => Finset.sum_apply ..)

theorem on_op (h : Admissible A) : On M.sites (op M A).graph :=
  GaussianFoundations.Class.HasMap.comp (.ofMat _) (.comp (.matrix fun k i => M.on_op (h.block k i).big) (.ofMat _))

theorem mor_op {f} (h : SizeLe A f) : (op M A).Mor (fun _ => 0) fun _ => Zn.div f :=
  .of_entries (fun k i => M.mor (h.block k i).big) (op_apply M A)

theorem operator_mem_object (h : Admissible A) (x) : op M A x ∈ Y.ob M := by
  refine Lin.Map.mem_image.2 ⟨op M A x, Lin.Sub.mem_top, ?_⟩
  rw [← Lin.Map.comp_apply, ← op_mul M .one h]
  simp only [Matrix.one_mul]

theorem op_one_apply {x} (h : x ∈ X.ob M) : op M (fun _ => 1 : Mat X X) x = x := by
  obtain ⟨y, -, rfl⟩ := Lin.Map.mem_image.1 h
  rw [← Lin.Map.comp_apply, ← op_mul M .one .one]
  simp only [Matrix.one_mul]

theorem on_sites_object (X : Space) : On M.sites (X.ob M) := GaussianFoundations.Class.HasMap.image (on_op M .one) (GaussianFoundations.Class.top _)

theorem neutral_object (X : Space) : Neutral (X.ob M) := by
  have m := mor_op M (SizeLe.one (X := X))
  rw [Zn.div_zero] at m
  exact GaussianFoundations.Class.HasMap.image (Lin.Map.mor_zero_iff.1 m) (GaussianFoundations.Class.top _)

theorem rank_object_eq_dim (X : Space) : rk (X.ob M) = X.dim M.ultra := by
  classical
  let s (i : X.ι) (D : ℕ) : Finset (Fin (D ^ 2)) := {r | (i, r) ∈ Set.range (X.enum D)}
  let P (i : X.ι) : L.Map Unit Unit := M.op fun D => .diagonal fun r => if r ∈ s i D then 1 else 0
  have on (i : X.ι) : M.op (block (fun _ => 1 : Mat X X) i i) = P i := by
    congr 1
    ext D r t
    rw [block_apply, pad_one, Matrix.diagonal_apply]
    simp [s, ite_and]
  have off {k i : X.ι} (n : i ≠ k) : M.op (block (fun _ => 1 : Mat X X) k i) = 0 := by
    rw [← big_zero M]
    congr 1
    ext D r t
    rw [block_apply, pad_one, ite_eq_right fun m => n (congrArg Prod.fst m.1).symm]
    rfl
  have app x k : op M (fun _ => 1 : Mat X X) x k = P k (fun _ => x k) () := by
    rw [op_apply, Finset.sum_eq_single k (fun i _ n => by rw [off n]; rfl) (by simp), on]
  have e : X.ob M = (Lin.Sub.pi fun i => (P i).range).reindex (Equiv.prodPUnit X.ι) := by
    ext y
    simp only [Space.ob, Lin.Sub.mem_reindex, Lin.Sub.mem_pi, Lin.Map.mem_image, Lin.Sub.mem_top, true_and, Equiv.prodPUnit_apply]
    constructor
    · rintro ⟨x, rfl⟩ k
      exact ⟨_, funext fun _ => (app x k).symm⟩
    · intro h
      choose x hx using h
      exact ⟨fun k => x k (), funext fun k => (app _ k).trans (congrFun (hx k) ())⟩
  rw [e, GaussianFoundations.rk_reindex, GaussianFoundations.rk_pi]
  refine tendsto_nhds_unique (tendsto_finsetSum _ fun i _ => M.rk_diagonal (s i)) ((X.tendsto_dim M.ultra).congr fun D => ?_)
  rw [← Finset.sum_div, ← Nat.cast_sum]
  congr 2
  simp only [s, Finset.card_filter]
  rw [← Fintype.sum_prod_type (f := fun p => if p ∈ Set.range (X.enum D) then 1 else 0), Fintype.card_eq_sum_ones]
  exact Fintype.sum_of_injective _ (X.enum D).injective _ _ (fun p h => ite_eq_right h) fun x => (ite_eq_left ⟨x, rfl⟩).symm

end Theta.Mx
end ShtukaTheory
