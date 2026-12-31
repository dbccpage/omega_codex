import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.MatrixAction
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Tower
noncomputable section
namespace SteinbergRankThree.Isogeny.Layers.Ulrich
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub TensorProduct
variable {L : Lin} [Scalars L] {R α β : Type} [CommRing R] [Algebra ℂ R] [Fintype α] [Fintype β]

variable (L R) in
structure Relations where
  sub {α : Type} [Fintype α] : (α → R) → L.Sub α
  sub_sum {α β : Type} [Fintype α] [Fintype β] (g : α → R) (A : Matrix α β ℂ) : sub (fun b => ∑ a, A a b • g a) = comapC A (sub g)
  le_mul {α : Type} [Fintype α] (g : α → R) (r : R) : sub g ≤ sub fun a => r * g a

namespace Relations
variable (Z : Relations L R) {g : α → R} {v : α → L.M}

theorem mem_congr {h : β → R} {w : β → L.M} (m : v ∈ Z.sub g) (e : ∑ a, g a ⊗ₜ[ℂ] v a = ∑ b, h b ⊗ₜ w b) : w ∈ Z.sub h := by
  classical
  obtain ⟨I, ⟨B⟩⟩ := Module.Basis.exists_basis ℂ R
  let s := (Finset.univ.biUnion fun a => (B.repr (g a)).support) ∪ Finset.univ.biUnion fun b => (B.repr (h b)).support
  have key {α : Type} [Fintype α] (g : α → R) (v) (l : ∀ a, (B.repr (g a)).support ⊆ s) :
      v ∈ Z.sub g ↔ (fun i : s => lift (.lsmul ℂ L.M ∘ₗ B.coord i) (∑ a, g a ⊗ₜ v a)) ∈ Z.sub fun i : s => B i := by
    have : g = fun a => ∑ i : s, Matrix.of (fun (i : s) a => B.repr (g a) i) i a • B i := funext fun a =>
      (B.linearCombination_repr _).symm.trans ((Finsupp.sum_of_support_subset _ (l a) _ (by simp)).trans (s.sum_coe_sort _).symm)
    conv_lhs => rw [this, Z.sub_sum, mem_comapC]
    congr! 1; ext; simp
  rwa [key h w (by grind), ← e, ← key g v (by grind)]

def kernel : Submodule R (R ⊗[ℂ] L.M) where
  carrier := {x | ∃ (α : Type) (_ : Fintype α) (g : α → R), ∃ v ∈ Z.sub g, ∑ a, g a ⊗ₜ v a = x}
  zero_mem' := ⟨Unit, inferInstance, 0, 0, zero_mem _, by simp⟩
  add_mem' := by
    rintro _ _ ⟨α, _, g, v, m, rfl⟩ ⟨β, _, h, w, n, rfl⟩
    exact ⟨α ⊕ β, inferInstance, Sum.elim g h, Sum.elim v (0 : β → L.M) + Sum.elim (0 : α → L.M) w, add_mem (Z.mem_congr m (by simp)) (Z.mem_congr n (by simp)), by simp⟩
  smul_mem' := by
    rintro r _ ⟨α, _, g, v, m, rfl⟩
    exact ⟨α, _, _, v, Z.le_mul g r m, by simp [Finset.smul_sum, smul_tmul']⟩

def Mod : Type := (R ⊗[ℂ] L.M) ⧸ Z.kernel deriving AddCommGroup, Module R

def of : L.M →+ Z.Mod := Z.kernel.mkQ.toAddMonoidHom.comp (TensorProduct.mk ℂ R L.M 1).toAddMonoidHom

private theorem smul_of (r : R) (v) : r • Z.of v = Z.kernel.mkQ (r ⊗ₜ v) :=
  congrArg Z.kernel.mkQ (show r • (1 : R) ⊗ₜ[ℂ] v = _ by simp [smul_tmul'])

theorem of_smul (c : ℂ) (v) : Z.of (c • v) = algebraMap ℂ R c • Z.of v := by
  rw [smul_of, Algebra.algebraMap_eq_smul_one, smul_tmul]; rfl

theorem mem_sub : v ∈ Z.sub g ↔ ∑ a, g a • Z.of (v a) = 0 := by
  have : ∑ a, g a • Z.of (v a) = Z.kernel.mkQ (∑ a, g a ⊗ₜ v a) := by simp only [smul_of, map_sum]; rfl
  rw [this]
  exact .trans ⟨fun m => ⟨α, _, g, v, m, rfl⟩, fun ⟨_, _, _, _, m, e⟩ => Z.mem_congr m e⟩ (Submodule.Quotient.mk_eq_zero Z.kernel).symm

theorem exists_expansion [Ranked L] {r : R} (i : Z.sub g = ⊥) (l : 1 ≤ rk (Z.sub (Sum.elim (fun _ : Unit => r) g))) :
    ∃ c : α → Op L, ∀ v, r • Z.of v = ∑ a, g a • Z.of (c a v) := by
  set X := Z.sub (Sum.elim (fun _ : Unit => r) g)
  have inj (x) (m : x ∈ X) (e : x (.inl ()) = 0) : x = 0 := by
    have : (fun a => x (.inr a)) ∈ Z.sub g := by simpa [X, mem_sub, e] using m
    simpa [i, funext_iff, Unique.forall_iff, e] using this
  have top : X.map .fst = ⊤ := eq_of_le_of_rk_le le_top <| by
    rw [rk_map_eq fun x m e => inj x m (by simpa using congrFun e ())]; simpa
  have sur (v) : ∃ x ∈ X, x (.inl ()) = v := by simpa [funext_iff, Unique.forall_iff] using top.ge (mem_top (x := fun _ => v))
  have (a : α) : ∃ c : Op L, c.graph = X.map (.pair .fst (.pull fun _ => .inr a)) := by
    refine Op.exists_graph.2 ⟨.trans (by ext; simp) top, eq_bot_iff.2 fun w m => ?_⟩
    obtain ⟨x, m, e, f⟩ : ∃ x ∈ X, x (.inl ()) = 0 ∧ x (.inr a) = w () := by simpa [funext_iff, Unique.forall_iff] using m
    simp [funext_iff, Unique.forall_iff, ← f, inj x m e]
  choose c h using this
  refine ⟨-c, fun v => ?_⟩
  obtain ⟨x, m, rfl⟩ := sur v
  have (a : α) : (-c) a (x (.inl ())) = -x (.inr a) :=
    congrArg Neg.neg <| (Op.rel_graph (v := fun i => x (.inl i)) (w := fun _ => x (.inr a))).1 (h a ▸ ⟨x, m, by simp⟩)
  simp only [this]
  simpa [X, mem_sub, eq_neg_iff_add_eq_zero] using m
