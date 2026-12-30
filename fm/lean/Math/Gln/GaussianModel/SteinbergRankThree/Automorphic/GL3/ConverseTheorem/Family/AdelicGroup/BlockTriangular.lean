import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.AdelicGroup.Characters

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic NumberField IsDedekindDomain Filter Topology
open scoped Pointwise Matrix

variable {k : Type} [Field k] [NumberField k] {n r s m : ℕ}
  {a b g u κ : G k n} {S S' : Set (Option (Place k))} {v : Place k} {ψ : AddChar (Adele k) Circle}

open Grp

section
variable (e : r + s = n) (h h' : G k r) (x x' : Matrix (Fin s) (Fin r) (Adele k)) (g g' : G k s)

@[simp] theorem val_split_inl (i) : (split e (.inl i)).1 = i.1 := rfl
@[simp] theorem val_split_inr (i) : (split e (.inr i)).1 = r + i.1 := rfl

theorem forall_split {P : Fin n → Prop} : (∀ i, P i) ↔ (∀ i, P (split e (.inl i))) ∧ ∀ i, P (split e (.inr i)) :=
  (split e).surjective.forall.trans Sum.forall

theorem sum_split {M : Type*} [AddCommMonoid M] (f : Fin n → M) :
    ∑ i, f i = ∑ i, f (split e (.inl i)) + ∑ i, f (split e (.inr i)) :=
  ((split e).sum_comp f).symm.trans (Fintype.sum_sum_type _)

theorem Grp.coe_block : (block e h x g).1 = Matrix.reindex (split e) (split e) (Matrix.fromBlocks h.1 0 x g.1) := rfl

@[simp] theorem block_apply (i j) : block e h x g (split e i) (split e j) = Matrix.fromBlocks h.1 0 x g.1 i j := by
  simp [Grp.coe_block]

theorem block_mul : block e h x g * block e h' x' g' = block e (h * h') (x * h'.1 + g.1 * x') (g * g') :=
  Units.ext (by simp [Grp.coe_block, Matrix.fromBlocks_multiply])

@[simp] theorem block_one : block e (1 : G k r) 0 1 = 1 := Units.ext (by simp [Grp.coe_block])

theorem block_inv : (block e h x g)⁻¹ = block e h⁻¹ (-(g⁻¹.1 * x * h⁻¹.1)) g⁻¹ := inv_eq_of_mul_eq_one_left (by
  rw [block_mul, inv_mul_cancel, inv_mul_cancel, Matrix.neg_mul, Matrix.mul_assoc _ _ h.1, Units.inv_mul, Matrix.mul_one,
    neg_add_cancel, block_one])

theorem block_inj : block e h x g = block e h' x' g' ↔ h = h' ∧ x = x' ∧ g = g' := by
  simp only [Units.ext_iff, Grp.coe_block, EmbeddingLike.apply_eq_iff_eq, Matrix.fromBlocks_inj, true_and]

theorem exists_block (ha : ∀ i j, a (split e (.inl i)) (split e (.inr j)) = 0) : ∃ h x g, a = block e h x g := by
  let b := a.1.submatrix (split e) (split e)
  have eq : a.1 = Matrix.reindex (split e) (split e) (Matrix.fromBlocks b.toBlocks₁₁ 0 b.toBlocks₂₁ b.toBlocks₂₂) := by
    rw [← show b.toBlocks₁₂ = 0 from Matrix.ext ha, Matrix.fromBlocks_toBlocks]
    simp [b]
  have u := Matrix.isUnits_det_units a
  rw [eq, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, IsUnit.mul_iff] at u
  exact ⟨.mk'' _ u.1, _, .mk'' _ u.2, Units.ext eq⟩

theorem det_block : (block e h x g).1.det = h.1.det * g.1.det := by
  rw [Grp.coe_block, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂]

theorem absDet_block : absDet (block e h x g) = absDet h * absDet g :=
  (congrArg ideleNorm (det_block e h x g)).trans (ideleNorm_mul _ _)

theorem generic_block : generic ψ (block e h x g) = generic ψ h * generic ψ g := by
  rw [generic, generic, generic, ← Circle.coe_mul, ← AddChar.map_add_eq_mul]
  have h1 (i : Fin s) (j : Fin r) : r + (i.1 + 1) ≠ j.1 := by omega
  congr 2
  simp only [Finset.sum_filter]
  simp [sum_split e, add_assoc, h1]

theorem Grp.one_split (i j) : (1 : Matrix (Fin n) (Fin n) (Adele k)) (split e i) (split e j) = Matrix.fromBlocks 1 0 0 1 i j := by
  simp [Matrix.one_apply]

theorem block_mem_Uni : block e h x g ∈ Uni k n ↔ h ∈ Uni k r ∧ x = 0 ∧ g ∈ Uni k s := by
  change (∀ i j : Fin n, j.1 ≤ i.1 → _) ↔ (∀ i j : Fin r, j.1 ≤ i.1 → _) ∧ _ ∧ ∀ i j : Fin s, j.1 ≤ i.1 → _
  have h1 (i : Fin s) (j : Fin r) : j.1 ≤ r + i.1 := by omega
  simp only [forall_split e, val_split_inl, val_split_inr, block_apply, Units.val_one, one_split, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
  simp [h1, forall_and, ← Matrix.ext_iff]

theorem block_mem_Mir (hs : 0 < s) :
    block e h x g ∈ MirabolicSubgroup₄ k n ↔ (∀ i j, i.1 + 1 = s → x i j = 0) ∧ g ∈ MirabolicSubgroup₄ k s := by
  change (∀ i j : Fin n, _) ↔ _ ∧ ∀ i j : Fin s, _
  have h1 (i : Fin r) : i.1 + 1 ≠ n := by omega
  have h2 (i : Fin s) : r + i.1 + 1 = n ↔ i.1 + 1 = s := by omega
  simp only [forall_split e, val_split_inl, val_split_inr, block_apply, Units.val_one, one_split, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂]
  simp [h1, h2, forall_and]

theorem Grp.block_entry_mem (R : Subring (Adele k)) :
    (∀ i j, block e h x g i j ∈ R) ↔ (∀ i j, h i j ∈ R) ∧ (∀ i j, x i j ∈ R) ∧ ∀ i j, g i j ∈ R := by
  simp [forall_split e, forall_and, and_assoc]

theorem block_mem_global :
    block e h x g ∈ global k n ↔ h ∈ global k r ∧ (∀ i j, ∃ a, principal k a = x i j) ∧ g ∈ global k s := by
  simp only [mem_global_iff]
  exact block_entry_mem e h x g (principal k).range

theorem block_mem_real [IsImaginaryQuadratic k] : block e h x g ∈ real k n ↔ h ∈ real k r ∧ (∀ i j, x i j ∈ realAdeles k) ∧ g ∈ real k s := by
  simp only [mem_real_iff, block_entry_mem]

theorem Grp.infPart_block (hx : ∀ i j, (x i j).1 = 0) : (infPart (block e h x g)).1 =
    Matrix.reindex (split e) (split e) (Matrix.fromBlocks (infPart h).1 0 0 (infPart g).1) :=
  Matrix.ext (by simp [forall_split e, hx])

theorem Grp.hasOrder_block (hh : HasOrder h v 0) (hx : ∀ i j, x i j ∈ intAt v) (hg : HasOrder g v 0) :
    HasOrder (block e h x g) v 0 :=
  ⟨(block_entry_mem e h x g (intAt v)).2 ⟨hh.1, hx, hg.1⟩, by simp [det_block, hh.2, hg.2]⟩

theorem block_mem_principalCongruenceAdelic {q} (hh : h ∈ PrincipalCongruenceAdelic k r q) (hx : ∀ i j, (x i j).1 = 0 ∧ IsMul q (x i j)) (hg : g ∈ PrincipalCongruenceAdelic k s q) :
    block e h x g ∈ PrincipalCongruenceAdelic k n q := by
  refine ⟨Units.ext ?_, fun v => hasOrder_block e h x g (hh.2.1 v) (fun i j => divides_zero.2 ((hx i j).2.isInt v)) (hg.2.1 v), ?_⟩
  · simp [infPart_block e h x g fun i j => (hx i j).1, hh.1, hg.1]
  · simp only [forall_split e, Matrix.sub_apply, block_apply, one_split]
    exact ⟨fun i => ⟨hh.2.2 i, by simp⟩, fun i => ⟨fun j => (hx i j).2.sub (isMul_zero q), hg.2.2 i⟩⟩

theorem block_mem_maximalCompact (hh : h ∈ Kmax k r) (hg : g ∈ Kmax k s) : block e h 0 g ∈ Kmax k n := by
  refine ⟨?_, fun v => hasOrder_block e h 0 g (hh.2 v) (fun _ _ => zero_mem _) (hg.2 v)⟩
  have h1 : _ * _ᴴ = _ := Matrix.mem_unitaryGroup_iff.1 hh.1
  have h2 : _ * _ᴴ = _ := Matrix.mem_unitaryGroup_iff.1 hg.1
  simp [infPart_block e h 0 g fun _ _ => rfl, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, h1, h2]

theorem part_block (S) : part S (block e h x g) = block e (part S h) (idem S • x) (part S g) := by
  refine Units.ext (Matrix.ext ?_)
  simp only [forall_split e, part_apply, block_apply, Units.val_one, one_split, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
  simp

end

variable (e : r + (m + 1) = n) (y y' : Fin m → Fin r → Adele k) (h h' : G k r) (z : Fin r → Adele k) (g g' : G k (m + 1))

theorem Grp.snoc_mul (x : Matrix (Fin r) (Fin r) (Adele k)) :
    Matrix.of (Fin.snoc y z) * x = Matrix.of (Fin.snoc (fun i => y i ᵥ* x) (z ᵥ* x)) :=
  Matrix.ext fun i j => by cases i using Fin.lastCases <;> simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]

theorem Grp.snoc_add (z' : Fin r → Adele k) :
    Matrix.of (Fin.snoc y z) + Matrix.of (Fin.snoc y' z') = Matrix.of (Fin.snoc (y + y') (z + z')) :=
  Matrix.ext fun i j => by cases i using Fin.lastCases <;> simp

@[simp] theorem shear_zero : shear e (0 : Fin m → Fin r → Adele k) = 1 := by
  rw [shear, ← block_one e, block_inj]
  exact ⟨rfl, Matrix.ext fun i j => by cases i using Fin.lastCases <;> simp, rfl⟩

theorem shear_add : shear e (y + y') = shear e y * shear e y' := by
  simp only [shear, block_mul, Units.val_one, Matrix.mul_one, Matrix.one_mul, mul_one, snoc_add, add_zero]

theorem shear_mem_Mir : shear e y ∈ MirabolicSubgroup₄ k n :=
  (block_mem_Mir e _ _ _ m.succ_pos).2 ⟨fun i j h => by simp [show i = Fin.last m from Fin.ext (by simpa using h)], one_mem _⟩

theorem shear_mem_global : shear e y ∈ global k n ↔ ∀ i j, ∃ a, principal k a = y i j := by
  simp [shear, block_mem_global, Fin.forall_fin_succ']

theorem shear_mul_frame : shear e y * frame e h z g = block e h (.of (Fin.snoc (fun i => y i ᵥ* h.1) z)) g := by
  simp only [shear, frame, block_mul, Units.val_one, Matrix.one_mul, one_mul, snoc_mul, snoc_add, add_zero, Matrix.zero_vecMul, zero_add]

theorem block_mul_frame : block e h' 0 1 * frame e h z g = frame e (h' * h) z g := by simp [frame, block_mul]

theorem frame_mul_block : frame e h z g * block e h' 0 g' = frame e (h * h') (z ᵥ* h'.1) (g * g') := by
  simp only [frame, block_mul, snoc_mul, Matrix.mul_zero, add_zero, Pi.zero_apply, Matrix.zero_vecMul]
  rfl

end AutomorphicGLn.Family
