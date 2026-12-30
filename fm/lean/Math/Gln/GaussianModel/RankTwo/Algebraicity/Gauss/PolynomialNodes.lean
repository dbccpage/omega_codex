import Gln.GaussianModel.Foundations.LinearAlgebra.Homomorphisms
import Mathlib.RingTheory.AdjoinRoot

noncomputable section
namespace RankTwoForms.Algebraicity₂.Gauss
open GaussianFoundations Lin.Sub Finset

open Polynomial in
theorem exists_units (n : ℕ) : ∃ (O : Type) (_ : CommRing O) (_ : Nontrivial O) (_ : Module.Free ℤ O) (_ : Module.Finite ℤ O) (x : Fin (n + 1) → O),
    Pairwise fun i j => IsUnit (x i - x j) := by
  induction n with
  | zero => exact ⟨ℤ, inferInstance, inferInstance, inferInstance, inferInstance, 0, fun i j h => (h (Subsingleton.elim (α := Fin 1) i j)).elim⟩
  | succ n ih =>
    obtain ⟨O, _, _, _, _, x, h⟩ := ih
    let q : O[X] := ∏ i, (X - C (x i))
    have m : q.Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
    have d : q.natDegree = n + 1 := by simp [q]
    have m' : (q - C 1).Monic := m.sub_of_left (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.1 (by omega)))
    let b := (Module.Free.chooseBasis ℤ O).smulTower (AdjoinRoot.powerBasis' m').basis
    have u (i) : IsUnit (AdjoinRoot.root (q - C 1) - AdjoinRoot.of _ (x i)) := by
      have e : AdjoinRoot.mk (q - C 1) q = AdjoinRoot.mk _ (C 1) := AdjoinRoot.mk_eq_mk.2 dvd_rfl
      have := map_dvd (AdjoinRoot.mk (q - C 1)) (show X - C (x i) ∣ q from dvd_prod_of_mem (fun i => X - C (x i)) (mem_univ i))
      rw [e, AdjoinRoot.mk_C, (AdjoinRoot.of _).map_one] at this
      exact isUnit_of_dvd_one this
    refine ⟨AdjoinRoot (q - C 1), inferInstance, ⟨_, _, (AdjoinRoot.powerBasis' m').basis.ne_zero ⟨0, ?_⟩⟩, .of_basis b, .of_basis b,
      Fin.cons (AdjoinRoot.root _) fun i => AdjoinRoot.of _ (x i), fun i j e => ?_⟩
    · rw [AdjoinRoot.powerBasis'_dim, natDegree_sub_C]; omega
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]
    · exact (e rfl).elim
    · exact u _
    · rw [← neg_sub (AdjoinRoot.root _)]; exact (u _).neg
    · rw [← map_sub]; exact (h fun k => e (congrArg _ k)).map _

variable {L L' : Lin} {ι κ μ D M : Type} [AddCommGroup M]

def blocks (X : κ → Mat μ μ) : Mat (κ × μ) (κ × μ) := .of (fun p u => (X u.1).app (fun i => p (u.1, i)) u.2) fun _ _ _ => Mat.app_natural ..

def coord (j : κ) : Mat (κ × μ) μ := .pull (j, ·)

@[simp] theorem coord_blocks (X : κ → Mat μ μ) (j) (p : κ × μ → M) : (coord j).app ((blocks X).app p) = (X j).app ((coord j).app p) := by simp [coord, blocks]

theorem ext_coord {p q : κ × μ → M} : p = q ↔ ∀ j, (coord j).app p = (coord j).app q := by simp [coord, funext_iff]

theorem mem_pi_coord [Finite κ] [Finite μ] {A : κ → L.Sub μ} {p} : p ∈ Lin.Sub.pi A ↔ ∀ j, (coord j).app p ∈ A j := by simp [coord]

structure Nodes (X : κ → Mat μ μ) (A : L.Sub μ) : Prop where
  comm (i j) (x : μ → L.M) : (X i).app ((X j).app x) = (X j).app ((X i).app x)
  mem (i) {x} : x ∈ A → (X i).app x ∈ A
  inv {i j x} : i ≠ j → (X i).app x - (X j).app x ∈ A → x ∈ A

theorem exists_nodes (ι : Type) [Finite ι] (n : ℕ) : ∃ (D : Type) (_ : Fintype D) (_ : Nonempty D) (X : Fin n → Mat (D × ι) (D × ι)),
    ∀ {L : Lin} (A : L.Sub ι), Nodes X (A.right D) := by
  classical
  obtain ⟨O, _, _, _, _, x, h⟩ := exists_units n
  let D := Module.Free.ChooseBasisIndex ℤ O
  let r := Algebra.leftMulMatrix (Module.Free.chooseBasis ℤ O)
  let ρ (a : O) : Mat (D × ι) (D × ι) := .of fun p u => ∑ d, r a u.1 d • p (d, u.2)
  have mul {L : Lin} (a b) (p : _ → L.M) : (ρ a).app ((ρ b).app p) = (ρ (a * b)).app p := by
    ext; simp only [ρ, Mat.of_app, map_mul, Matrix.mul_apply, smul_sum, sum_smul, mul_smul]; exact sum_comm
  have mem {L : Lin} {A : L.Sub ι} (a) {p} (m : p ∈ A.right D) : (ρ a).app p ∈ A.right D := mem_right.2 fun k => by
    convert sum_mem fun d (_ : d ∈ univ) => zsmul_mem (mem_right.1 m d) (r a k d); simp [ρ]; rfl
  refine ⟨D, inferInstance, inferInstance, fun i => ρ (x i.castSucc), fun A => ⟨by simp [mul, mul_comm], fun _ _ => mem _, fun {i j p} e m => ?_⟩⟩
  obtain ⟨y, e⟩ := (h ((Fin.castSucc_injective _).ne e)).exists_left_inv
  have s : (ρ (x i.castSucc)).app p - (ρ (x j.castSucc)).app p = (ρ (x i.castSucc - x j.castSucc)).app p := by ext; simp [ρ, sub_smul]
  convert mem y m
  rw [s, mul, e]; simp [ρ, Matrix.one_apply]

variable [Fintype κ] [Finite μ] {X : κ → Mat μ μ} {N K : L.Sub μ} {m : ℕ} {p : κ × μ → L.M}

def poly (X : κ → Mat μ μ) (N : L.Sub μ) : ℕ → L.Sub (κ × μ)
  | 0 => ⊥
  | m + 1 => N.map (.pull Prod.snd) ⊔ (poly X N m).map (blocks X)

@[simp] theorem poly_zero : poly X N 0 = ⊥ := rfl

theorem mem_poly : p ∈ poly X N (m + 1) ↔ ∃ a ∈ N, ∃ q ∈ poly X N m, ∀ j, (coord j).app p = a + (X j).app ((coord j).app q) := by
  have (j : κ) (a : μ → L.M) : (coord j).app ((Mat.pull Prod.snd).app a) = a := by simp [coord]
  simp only [poly, Lin.Sub.mem_sup, Lin.Sub.mem_map, exists_exists_and_eq_and, eq_comm (b := p), ext_coord (p := p), map_add, this, coord_blocks]

theorem poly_mono (l : K ≤ N) : poly X K m ≤ poly X N m := by
  induction m with
  | zero => rfl
  | succ m ih => unfold poly; gcongr

theorem poly_le_succ : poly X N m ≤ poly X N (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih => exact sup_le_sup_left (map_mono _ ih) _

theorem poly_mem {P : Class L} (h : P N) : P (poly X N m) := by
  induction m with
  | zero => exact P.bot
  | succ m ih => exact P.sup (P.map h) (P.map ih)

@[simp] theorem map_poly (σ : Hom L L') : σ (poly X N m) = poly X (σ N) m := by
  induction m with
  | zero => simp
  | succ m ih => simp [poly, σ.map_map, ih]

namespace Nodes
variable (h : Nodes X N)
include h

theorem coord_mem (u : p ∈ poly X N m) (j) : (coord j).app p ∈ N := by
  induction m generalizing p with
  | zero => simp [mem_bot.1 u]
  | succ m ih => obtain ⟨a, n, q, u, e⟩ := mem_poly.1 u; exact e j ▸ add_mem n (h.mem _ (ih u))

theorem smul_mem (u : p ∈ poly X N m) (c) : (blocks fun _ => X c).app p ∈ poly X N m := by
  induction m generalizing p with
  | zero => simp [mem_bot.1 u]
  | succ m ih => obtain ⟨a, n, q, u, e⟩ := mem_poly.1 u; exact mem_poly.2 ⟨_, h.mem c n, _, ih u, fun j => by simp [e, h.comm c]⟩

theorem exists_div (u : p ∈ poly X N (m + 1)) (c) : ∃ q ∈ poly X N m, ∀ j, (X j).app ((coord j).app q) = (X c).app ((coord j).app q) + ((coord j).app p - (coord c).app p) := by
  induction m generalizing p with
  | zero => obtain ⟨a, n, q, u, e⟩ := mem_poly.1 u; exact ⟨0, by simp, by simp [e, mem_bot.1 u]⟩
  | succ m ih =>
    obtain ⟨a, n, q, u, e⟩ := mem_poly.1 u
    obtain ⟨r, v, f⟩ := ih u
    refine ⟨_, add_mem u (poly_le_succ (h.smul_mem v c)), fun j => ?_⟩
    simp only [map_add, coord_blocks, h.comm j c, f, e, map_sub]; abel

theorem eq_zero (b : Nodes X (⊥ : L.Sub μ)) (u : p ∈ poly X N m) {s : Finset κ} (l : m ≤ #s) (z : ∀ j ∈ s, (coord j).app p = 0) : p = 0 := by
  classical
  induction m generalizing p s with
  | zero => exact mem_bot.1 u
  | succ m ih =>
    obtain ⟨c, i⟩ := (card_pos (s := s)).1 (by omega)
    obtain ⟨q, v, e⟩ := h.exists_div u c
    obtain rfl := ih v (s := s.erase c) (by rw [card_erase_of_mem i]; omega) fun j k =>
      mem_bot.1 (b.inv (ne_of_mem_erase k) (by simp [e, z c i, z j (mem_of_mem_erase k)]))
    exact ext_coord.2 fun j => by simpa [z c i] using (e j).symm

variable [Ranked L]

theorem rk_poly (b : Nodes X (⊥ : L.Sub μ)) (l : m ≤ Fintype.card κ) : rk (poly X N m) = m * rk N := by
  classical
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨c⟩ := (Fintype.card_pos_iff (α := κ)).1 (by omega)
    rw [Nat.cast_succ, add_one_mul, ← ih (by omega)]
    refine le_antisymm ((rk_sup_le _ _).trans ((add_le_add (rk_map_le ..) (rk_map_le ..)).trans (add_comm ..).le)) ?_
    rw [← rk_exact (coord c) (poly X N (m + 1)), ← rk_map_eq (X := poly X N m) (f := blocks X - blocks fun _ => X c)]
    · refine add_le_add (rk_mono (map_le_iff.2 fun q u => ?_)) (rk_mono fun a n => ?_)
      · refine ⟨?_, by simp⟩
        rw [Mat.sub_app]
        exact sub_mem (H := poly X N (m + 1)) (mem_poly.2 ⟨0, by simp, q, u, by simp⟩) (poly_le_succ (h.smul_mem u c))
      · exact ⟨a ∘ Prod.snd, mem_poly.2 ⟨a, n, 0, by simp, fun _ => by simp only [map_zero]; simp [coord]⟩, by simp [coord]⟩
    · exact fun q u z => h.eq_zero b u (s := univ.erase c) (by simp; omega) fun j k =>
        mem_bot.1 (b.inv (ne_of_mem_erase k) (by simpa using ext_coord.1 z j))

end Nodes
end RankTwoForms.Algebraicity₂.Gauss
