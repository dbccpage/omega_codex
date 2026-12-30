import Gln.GaussianModel.SteinbergForms.Lifting.Functionals.TorsionModules
import Gln.GaussianModel.SteinbergForms.Lifting.Basic.BoundedFamilies

universe u v

noncomputable section

namespace SteinbergForms.Lifting.Nets
open CategoryTheory Limits RamanujanBound Finset Degrees

variable {ι κ : Type} [Fintype κ] [DecidableEq κ] {n W : ℕ}

section
variable {A : ℕ → Nets κ n} {C : ℕ → Type u} [∀ i, Category.{v} (C i)] [∀ i, Abelian (C i)] [∀ i, SemiLength (C i)] {e : ℕ → ℝ}
  {M N P : ∀ i, (A i).Mod (C i)} {u : ∀ i, M i ⟶ N i} {v : ∀ i, N i ⟶ P i} {S : ∀ i, ι → (A i).Parts} {F : ∀ i, (A i).Mod (C i) → ℝ}
  (h : ∀ i, Adds (S i) W (F i))
include h

theorem Null.adds (z : Null e N) (t : ∀ i, Tors (S i) (N i)) : Tiny e fun i => F i (N i) := ((z.size W).mul W).of_abs_le fun i => (h i).abs_le (t i)

theorem Regular.adds (p : Regular e M) (q : Regular e P) (s : ∀ i, Mod.IsShort (u i) (v i)) (t : ∀ i, Tors (S i) (N i)) :
    Tiny e fun i => F i (N i) - F i (M i) - F i (P i) := (((p.defect W).add (q.defect W)).mul W).of_abs_le fun i => (h i).ext (t i) (s i).ext

theorem NearIso.adds (z : NearIso e u) (r : Regular e N) (s : ∀ i, Tors (S i) (M i)) (t : ∀ i, Tors (S i) (N i)) : Tiny e fun i => F i (M i) - F i (N i) := by
  obtain ⟨K, I, Q, _, _, _, _, a, b, k, q, -⟩ := z.exists
  have m := (nearShort b).left r q.regular
  exact (((k.regular.adds h m a s).add (k.adds h fun i => ((s i).ext (a i).ext).1)).sub
    ((m.adds h q.regular b t).add (q.adds h fun i => ((t i).ext (b i).ext).2))).congr fun _ => by ring

theorem NearShort.adds (z : NearShort e u v) (p : Regular e M) (q : Regular e P) (r : ∀ i, Tors (S i) (M i)) (s : ∀ i, Tors (S i) (N i))
    (t : ∀ i, Tors (S i) (P i)) : Tiny e fun i => F i (N i) - F i (M i) - F i (P i) := by
  obtain ⟨_, _, _, _, _, _, k, a, b, -⟩ := z.exists
  have x (i) := (s i).ext (k i).ext
  exact ((((a.regular.1 p).adds h (b.regular.2 q) k s).sub (a.adds h (a.regular.1 p) r fun i => (x i).1)).add (b.adds h q (fun i => (x i).2) t)).congr
    fun _ => by ring

theorem Regular.euler {P : ∀ i, ℕ → (A i).Mod (C i)} {d : ∀ i j, P i j ⟶ P i (j + 1)} (z : ∀ i j, d i j ≫ d i (j + 1) = 0) (r : ∀ j, Regular e (P · j))
    (g : ∀ j a, Tiny e fun i => gap (fun j => (d i j).app a) j) (t : ∀ i j, Tors (S i) (P i j)) {k} (o : Null e (P · k)) :
    Tiny e fun i => ∑ j ∈ range k, (-1) ^ j * F i (P i j) := by
  have c := Regular.cokernels z r g
  have q (j i) := (t i j).quot (cokernel.π (prev (d i) j))
  have : Tiny e fun i => ∑ j ∈ range (k + 1), (-1) ^ j * F i (P i j) - (-1) ^ k * F i (cokernel (prev (d i) k)) := by
    clear o
    induction k with
    | zero => exact (NearIso.adds (u := fun i => cokernel.π (0 : P i 0 ⟶ P i 0)) h (fun a => Tiny.zero.congr fun i => isoError_of_isIso _) (c 0).1
        (t · 0) (q 0)).congr (by simp [prev])
    | succ k ih =>
      exact (ih.sub (((c k).2.adds h (c k).1 (c (k + 1)).1 (q k) (t · _) (q (k + 1))).mul ((-1) ^ k))).congr fun _ => by rw [sum_range_succ]; ring
  have w : Null e fun i => cokernel (prev (d i) k) := fun a => (o a).of_le (by simp) fun i => len_le_of_epi ((cokernel.π (prev (d i) k)).app a)
  exact (this.add (((w.adds h (q k)).sub (o.adds h (t · k))).mul ((-1) ^ k))).congr fun _ => by rw [sum_range_succ]; ring

end

variable (ι κ n W) in
theorem Adds.cospan : ∃ V : ℕ, ∀ {A : Nets κ n} {S : ι → A.Parts} {C : Type u} [Category.{v} C] [Abelian C] [SemiLength C] {F : A.Mod C → ℝ}, Adds S W F →
    ∀ {M N P : A.Mod C} (u : M ⟶ P) (v : N ⟶ P), Tors S M → Tors S N → Tors S P →
      |F M - F N| + A.defect W M ≤ V * (A.defect V N + ∑ a ∈ window κ V, (isoError (u.app a) + isoError (v.app a))) := by
  by_contra! h
  choose A S C _ _ _ F h M N P u v s t o l using h
  have y (i a) := add_nonneg (isoError_nonneg ((u i).app a)) (isoError_nonneg ((v i).app a))
  have z (i V) := sum_nonneg (s := window κ V) fun a _ => y i a
  obtain ⟨p, q⟩ := Tiny.of_lt (fun i V => add_nonneg ((A i).defect_nonneg V (N i)) (z i V))
    (fun i => ((A i).defect_mono _).add fun _ _ l => sum_le_sum_of_subset_of_nonneg (Iic_subset_Iic.2 fun _ => l) fun a _ _ => y i a) l
  have r := regular_iff.2 fun V => (p V).of_le (fun i => (A i).defect_nonneg V (N i)) fun i => le_add_of_nonneg_right (z i V)
  have k (a) := (exists_window a).elim fun V m => (p V).of_le (y · a) fun i =>
    le_add_of_nonneg_of_le (defect_nonneg ..) (single_le_sum (fun a _ => y i a) m)
  have a : NearIso _ u := fun a => (k a).of_le (by simp) (by simp)
  have b : NearIso _ v := fun a => (k a).of_le (by simp) (by simp)
  replace r := b.regular.1 r
  exact q ((((a.adds h r s o).sub (b.adds h r t o)).congr (by simp)).abs.add ((a.regular.2 r).defect W))

variable (ι κ n W) in
theorem Adds.nearIso : ∃ V : ℕ, ∀ {A : Nets κ n} {S : ι → A.Parts} {C : Type u} [Category.{v} C] [Abelian C] [SemiLength C] {F : A.Mod C → ℝ}, Adds S W F →
    ∀ {M N : A.Mod C} (u : M ⟶ N), Tors S M → Tors S N → |F M - F N| + A.defect W M ≤ V * (A.defect V N + ∑ a ∈ window κ V, isoError (u.app a)) :=
  (Adds.cospan.{u, v} ι κ n W).imp fun _ h _ _ _ _ _ _ _ f _ _ u s t => by simpa using h f u (𝟙 _) s t t

namespace Functional
variable {A : Nets κ n} {S : ι → A.Parts} {ν : Sides ι κ} (F : Functional S ν W) {C : Type*} [Category* C] [Abelian C] [SemiLength C] [LocallySmall.{0} C]

theorem valid : Valid S ν W fun N : A.Mod C => F N.ranks := by
  refine ⟨⟨fun {N} t => ?_, fun {M N P} t s => ?_⟩, fun {N} p t k => ?_⟩
  · obtain ⟨D, M, e⟩ := N.exists_copy
    have o := e.trans (one_smul ℝ _).symm
    simpa only [e, size_of_ranks o, one_mul] using (F.valid' D).abs_le (t.of_ranks o)
  · obtain ⟨D, X, e, k⟩ := Mod.exists_copies ![M, N, P]
    have o (i) := (e i).trans (one_smul ℝ _).symm
    simpa [e, defect_of_ranks (o _)] using (F.valid' D).ext (t.of_ranks (o 1)) (k 0 1 2 s)
  · obtain ⟨D, M, e⟩ := N.exists_copy
    have o := e.trans (one_smul ℝ _).symm
    simpa only [e, defect_of_ranks o, Mod.len_of_ranks o, one_mul] using (F.valid' D).side (t.of_ranks o) fun i => kills_of_ranks (k i) o

variable {F}

theorem IsLong.quot (h : F.IsLong) : Long S W fun N : A.Mod C => F N.ranks := fun k N P t s => by
  obtain ⟨D, X, e, z⟩ := Mod.exists_copies (Sum.elim N P)
  have o (i) := (e i).trans (one_smul ℝ _).symm
  simpa [e, defect_of_ranks (o _)] using h D k (X <| .inl ·) (X <| .inr ·) (t.of_ranks (o (.inl 0))) fun j l => z _ _ _ (s j l)

theorem IsLong.sub (h : F.IsLong) {k} {N P : ℕ → A.Mod C} (t : Tors S (N k)) (e : ∀ j < k, (N j).Ext (N (j + 1)) (P j)) :
    |F (N k).ranks - F (N 0).ranks - ∑ j ∈ range k, F (P j).ranks| ≤ W * (A.defect W (N 0) + ∑ j ∈ range k, A.defect W (P j)) := by
  obtain ⟨Q, a, z, b⟩ := Mod.exists_quotients e
  have o : (Q k).ranks = (0 : ℝ) • (Q k).ranks := funext fun _ => le_antisymm ((rank_le_src _).trans (by simp [len_of_isZero (Mod.isZero_iff.1 z _)])) (by simp [Mod.ranks])
  have := h.quot (k + 1) (Nat.casesOn · (N k) Q) (Nat.casesOn · (N 0) P) t fun | 0, _ => a | j + 1, l => b j (by omega)
  simp only [sum_range_succ'] at this
  rw [defect_of_ranks o, o, F.smul] at this
  simpa [sub_sub, add_comm] using this

end SteinbergForms.Lifting.Nets.Functional
