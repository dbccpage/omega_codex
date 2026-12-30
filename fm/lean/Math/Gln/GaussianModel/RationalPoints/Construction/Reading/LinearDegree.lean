import Gln.GaussianModel.RationalPoints.Construction.Reading.Defs
import Gln.GaussianModel.RationalPoints.Construction.Reading.PencilEmbedding
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Basic

noncomputable section
namespace GaussianFoundations.Points.Construction
open Lin.Sub MeasureTheory Galois Topology
open Filter hiding mem_bot mem_top mem_map mem_comap mem_sup map comap pi ker
open Zeros (Spectrum)
variable {Z : Flow} {S : Spectrum Z} {k : Type} [Field k] [Ground k] {ι κ σ τ E U X : Type} [Finite ι] [Finite κ] [Fintype σ] [Fintype τ] [Variety k X]
  [AddCommGroup E] [Module ℝ E] [ShiftRightModule S E] [AddCommGroup U] [Module ℝ U] [ShiftRightModule S U] {K : Lin} [Ranked K] [Module k K.M] [Linear k K]

namespace FlatSheaf.Exact
open Herm
variable {W : FlatSheaf k U K} {x : U}

theorem ht_eq' {P : LPoint X K} (h : W.Exact x P) (f : Matrix κ ι k) {C A : X → Submodule k (ι → k)} {B} (c : Subbundle C) (a : Subbundle A) (b : Subbundle B)
    (e : ∀ p, (A p).map (actₗ k f) = B p) (z : ∀ p v, v ∈ C p ↔ v ∈ A p ∧ act f v = 0) : W.ht x (P A) = W.ht x (P C) + W.ht x (P B) := by
  rw [h.ht_eq f a b e, P.ker_eq f a c z]

variable {P : LPoint (σ → M k) K} (h : W.Exact x P) (n : W.Neutral x P.base)
include h n

theorem exists_degree : ∃ d : Herm σ →+ ℝ, ∀ (V : QuotientVectorBundle (σ → M k)) (r : ℕ) (N : Herm σ), V.cls = r * Vect.L k N → W.ht x (P V.bot) - W.ht x (P V.top) = r * d N := by
  classical
  obtain ⟨χ, adds, cls, of⟩ := Vect.exists_adds (fun A => W.ht x (P A)) fun f _ _ _ => h.ht_eq' f
  have det := adds.determinantal.comp_neg
  have z : χ 1 = 0 := by rw [Vect.one_def, cls]; simp [W.ht_of_neutral n]
  have key (s : Finset σ) : ∃ (ι : Type) (_ : Finite ι) (C : ℝ), ∀ m : ℕ, ∃ A : (σ → M k) → Submodule k (ι → k), Subbundle A ∧
      Vect.of A = Vect.L k (-(m • ∑ j ∈ s, square (Pi.single j 1))) ∧ W.ht x (P A) ≤ C * m := by
    induction s using Finset.induction with
    | empty => exact ⟨Unit, inferInstance, 0, fun _ => ⟨fun _ => ⊤, by simp [W.ht_of_neutral n]⟩⟩
    | insert j s m ih =>
      obtain ⟨ι, _, C, ih⟩ := ih
      refine ⟨_root_.Fin 2 × ι, inferInstance, Nat.card ι * χ (Vect.L k (-square (Pi.single j 1))) + 2 * C, fun r => ?_⟩
      obtain ⟨A, a, e, l⟩ := ih r
      have f i : IsForm _ fun p : σ → M k => pen (p j) i ^ r := (IsForm.pen (X := σ → M k) j i).pow r
      have o (p : σ → M k) : (fun i => pen (p j) i ^ r) ≠ 0 := fun z => (exists_pencil_eq_one (p j)).elim fun i e => by simpa [e] using congrFun z i
      have b : Subbundle fun p : σ → M k => k ∙ fun i => pen (p j) i ^ r := .span ⟨_, f⟩ o
      have e' : Vect.of (fun p : σ → M k => k ∙ fun i => pen (p j) i ^ r) = Vect.L k (-(r • square (Pi.single j 1))) :=
        (Vect.of_forms f o).trans (by simp [diag_eq, Finsupp.single_apply])
      refine ⟨_, b.tensor a, by rw [Vect.of_tensor b a, e, e', ← Vect.L_add, Finset.sum_insert m, smul_add, neg_add], ?_⟩
      have := det.add_zsmul 0 (Pi.single j 1) r
      grw [P.tensor_eq b a, tens, W.ht_inf_le (Class.left _ (h.fin.mem _)) (Class.right _ (h.fin.mem _)), W.ht_left (h.fin.mem _), W.ht_right (h.fin.mem _),
        l, ← of b, e']
      simp [z] at this; simp [this]; linarith
  obtain ⟨ι, _, C, key⟩ := key .univ
  obtain ⟨d, e⟩ := det.exists_hom (C := C) (fun N p => by obtain ⟨ι, _, A, a, e⟩ := Vect.exists_sub k p; rw [← e, of a]; exact W.ht_nonneg (h.fin.mem _))
    fun m => by obtain ⟨A, a, e, l⟩ := key m; rwa [one_eq, ← e, of a]
  refine ⟨d, fun V r N v => ?_⟩
  have := congrFun e (-N)
  rw [← neg_sub, ← cls, v, adds.natCast_mul]; simp at this; simp [← this]

def degree : Herm σ →+ ℝ := (h.exists_degree n).choose

theorem degree_eq {V : QuotientVectorBundle (σ → M k)} {r : ℕ} {N : Herm σ} (e : V.cls = r * Vect.L k N) : W.ht x (P V.bot) - W.ht x (P V.top) = r * h.degree n N :=
  (h.exists_degree n).choose_spec V r N e

theorem degree_square (a) : h.degree n (square a) = W.ht x (P fun p => pencil (M.row a p)) := by
  simpa using (h.degree_eq n (r := 1) ((cls_sub_row a).trans (by simp : _ = _ * Vect.L k (-square a)))).symm

theorem ht_line (a) : W.ht x (P fun p => line (M.row a p)) = 2 * W.ht x (P fun p => pencil (M.row a p)) := by
  have := h.degree_eq n (r := 1) (V := .sub (Subbundle.line.comp (M.row a))) (N := -(2 • square a)) (by rw [← Vect.of_eq, Vect.of_line]; simp)
  rw [map_neg, map_nsmul, degree_square] at this; simpa using this

end FlatSheaf.Exact

theorem square_add_null {d : Herm σ →+ ℝ} (p : ∀ a, 0 ≤ d (.square a)) {b} (z : d (.square b) = 0) (a) : d (.square (a + b)) = d (.square a) := by
  have e (m : ℤ) : Herm.square (a + m • b) = .square a + m • (.square (a + b) - .square a) + (m ^ 2 - m) • .square b := Herm.ext' fun _ _ => by simp; ring
  by_contra n
  obtain ⟨m, l⟩ := exists_nat_gt (d (.square a) / |d (.square (a + b)) - d (.square a)|)
  rw [div_lt_iff₀ (abs_sub_pos.2 n)] at l
  have u := p (a + (m : ℤ) • b)
  have v := p (a + (-m : ℤ) • b)
  rw [e] at u v; simp [z] at u v
  cases abs_choice (d (.square (a + b)) - d (.square a)) <;> nlinarith

end GaussianFoundations.Points.Construction
