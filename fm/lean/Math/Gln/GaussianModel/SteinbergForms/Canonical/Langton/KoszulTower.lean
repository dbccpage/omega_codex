import Gln.GaussianModel.SteinbergForms.Canonical.Langton.FunctionalProductsLimits
import Gln.GaussianModel.SteinbergForms.Canonical.Langton.FibreAxioms
import Gln.GaussianModel.SteinbergForms.Canonical.Langton.Whitney
import Gln.GaussianModel.SteinbergForms.Cycles.Rounding.Koszul

noncomputable section
namespace SteinbergForms.Canonical.Langton
open CategoryTheory Round Cx Finset Matrix
open Theory hiding h_tensor
open Lifting.Koszul (Face wedge)

variable {σ α β : Type} [Fintype α] [Fintype β] {𝔉 : Bundles σ} {n c : ℕ} {m : ℝ} {L : Theory 𝔉}

section
variable {X : ℕ → Cx 𝔉} (d : ∀ j, X j ⟶ X (j + 1))

structure Tower where
  Z : ℕ → Cx 𝔉
  q (j) : Z j ⟶ X j
  e (j) : Like (cone (q j)) (Z (j + 1))
  comp (j) : toMappingCone (q j) ≫ (e j).map ≫ q (j + 1) = d j
  zero (L : Theory 𝔉) : L.h (Z 0) ≤ 0

theorem nonempty_tower (z : ∀ j, d j ≫ d (j + 1) = 0) : Nonempty (Tower d) := by
  let s (j) : Σ Z, {q : Z ⟶ X j // mat (d j) * mat q = 0} := Nat.rec ⟨free (𝔉.O 0) Empty 0, 0, by simp⟩ (fun j p =>
    ⟨cone p.2.1, hom (fromCols (mat (d j)) 0) (cols_maps (mat_maps _) (zero_mem _)) (by blocks [d_mat, p.2.2]), by
      rw [mat_hom, mul_fromCols, ← mat_comp, z]; simp⟩) j
  refine ⟨(s · |>.1), (s · |>.2.1), fun j => { e := .refl (cone (s j).2.1).ι, line _ := rfl, deg _ := rfl, d _ _ := rfl }, fun j => ?_, fun L => L.h_le_cells nofun⟩
  have {F G : Cx 𝔉} (f : F ⟶ G) : Like.map (F := F) { e := .refl _, line _ := rfl, deg _ := rfl, d _ _ := rfl } ≫ f = f := by ext; simp [Like.map]
  exact (congrArg _ (this (F := cone (s j).2.1) _)).trans (Cx.hom_ext ((fromCols_mul_fromRows ..).trans (by simp)))

namespace Tower
variable {d} (T : Tower d) (L)

theorem h_succ (i j) : (L.tw i 0).h (T.Z (j + 1)) = (L.tw i 0).h (X j) - (L.tw i 0).ρ (T.q j) + ((L.tw (i + 1) 0).h (T.Z j) - (L.tw (i + 1) 0).ρ (T.q j)) := by
  simp [← h_like _ (T.e j), h_cone]

theorem ρ_d (j) : L.ρ (d j) ≤ L.ρ (T.q (j + 1)) ∧ L.h (X j) - L.ρ (T.q j) + L.ρ (T.q (j + 1)) ≤ L.h (T.Z (j + 1)) + L.ρ (d j) := by
  have := sylvester L (toMappingCone (T.q j) ≫ (T.e j).map) (T.q (j + 1))
  rw [comp_iso, Category.assoc, T.comp] at this
  exact ⟨T.comp j ▸ (L.le_right ..).trans (L.le_right ..), by linarith [L.exact (exact_cokernel₂ (T.q j))]⟩

variable {L}

theorem above (j : ℕ) (i : ℤ) (h : ∀ a < j, ∀ k, i ≤ k → k < i + j → (L.tw k 0).h (X a) ≤ m) : (L.tw i 0).h (T.Z j) ≤ j * m := by
  induction j generalizing i with
  | zero => simpa using T.zero _
  | succ j r =>
    grw [h_succ, ← nonneg _ (T.q j), ← nonneg _ (T.q j), h j (by simp) i le_rfl (by omega), r _ fun a _ k _ _ => h a (by omega) k (by omega) (by omega)]
    push_cast; linarith

theorem null (a : ∀ i ≠ 0, ∀ j, (L.tw i 0).h (X j) ≤ 0) (top : L.h (X (n + 1)) ≤ 0) (h : ∑ j ∈ range (n + 1), L.h (X j) ≤ 2 * ∑ j ∈ range (n + 1), L.ρ (d j)) (i) :
    (L.tw i 0).h (T.Z (n + 1)) ≤ 0 := by
  let g j := ∑ j ∈ range j, L.h (X j) - 2 * ∑ j ∈ range j, L.ρ (d j) + 2 * L.ρ (T.q j) - L.h (T.Z j)
  have main (j : ℕ) : 0 ≤ g j ∧ (g j ≤ 0 → ∀ i < 0, (L.tw i 0).h (T.Z j) ≤ 0) := by
    induction j with
    | zero => exact ⟨by simp [g]; linarith [T.zero L, L.nonneg (T.q 0)], fun _ _ _ => T.zero _⟩
    | succ j r =>
      have x := T.h_succ L 0 j
      have y := T.above j 1 fun _ _ k _ _ => a k (by omega) _
      have z := L.le_source (T.q j)
      have : g j + (L.h (T.Z j) - L.ρ (T.q j)) ≤ g (j + 1) := by simp [g, sum_range_succ] at x y ⊢; linarith [(T.ρ_d L j).1, (L.tw 1 0).nonneg (T.q j)]
      refine ⟨by linarith [r.1], fun _ i _ => ?_⟩
      grw [h_succ, a i (by omega), ← (L.tw i 0).nonneg]
      obtain rfl | _ := eq_or_ne i (-1); simp; linarith [r.1]
      grw [r.2 (by linarith) _ (by omega)]; simp
  have t := L.le_target (T.q (n + 1))
  have z : L.h (T.Z (n + 1)) ≤ 0 := by have := (main (n + 1)).1; dsimp only [g] at this; linarith
  obtain l | rfl | l := lt_trichotomy i 0
  exacts [(main _).2 (by dsimp only [g]; linarith [L.nonneg (𝟙 (T.Z (n + 1)))]) i l, by simpa, by simpa using T.above (n + 1) i fun _ _ k _ _ => a k (by omega) _]

variable (z : ∀ i, (L.tw i 0).h (T.Z (n + 1)) ≤ 0) (p : 0 ≤ m)
include z p

theorem le (h : ∀ j ≤ n, ∀ i ≠ 0, Int.natAbs i ≤ c + n + 1 → (L.tw i 0).h (X j) ≤ m) {j i} (a : j ≤ n + 1) (b : i ≠ 0) (u : Int.natAbs i ≤ c) :
    (L.tw i 0).h (T.Z j) ≤ (n + 1 : ℕ) * m := by
  obtain l | l := b.lt_or_gt; swap; grw [T.above j i fun a _ k _ _ => h a (by omega) k (by omega) (by omega), a]
  suffices ∀ k j i, j + k = n + 1 → i < 0 → Int.natAbs i ≤ c + j → (L.tw i 0).h (T.Z j) ≤ k * m by grw [this (n + 1 - j) j i (by omega) l (by omega), Nat.sub_le]
  intro k; induction k with
  | zero => rintro _ i rfl - -; simpa using z i
  | succ k r =>
    intro j i _ _ _
    grw [h_le_fibre _ (T.q j), le_target, h_like _ (T.e j), tw_tw, add_zero, r _ _ (by omega) (by omega) (by omega), h j (by omega) i (by omega) (by omega)]
    push_cast; linarith

theorem gaps (h : ∀ j ≤ n, ∀ i ≠ 0, Int.natAbs i ≤ 1 + n + 1 → (L.tw i 0).h (X j) ≤ m) :
    ∑ j ∈ range (n + 1), L.h (X j) - 2 * ∑ j ∈ range (n + 1), L.ρ (d j) ≤ (n + 1 : ℕ) * (2 * ((n + 1 : ℕ) * m)) := by
  have o : L.h (T.Z (n + 1)) ≤ 0 := by simpa using z 0
  suffices ∀ k ≤ n + 1, ∑ j ∈ range k, L.h (X j) - 2 * ∑ j ∈ range k, L.ρ (d j) + L.ρ (T.q k) ≤ k * (2 * ((n + 1 : ℕ) * m)) by
    linarith [this _ le_rfl, L.nonneg (T.q (n + 1))]
  intro k u; induction k with
  | zero => simpa using (L.le_source _).trans (T.zero L)
  | succ k r =>
    have a := T.le z p h (j := k) (by omega) one_ne_zero le_rfl
    have b : L.h (T.Z (k + 1)) ≤ L.ρ (T.q (k + 1)) + (n + 1 : ℕ) * m := by
      obtain rfl | _ := eq_or_ne k n; exact o.trans (add_nonneg (by simp) (by positivity))
      grw [h_le_fibre _ (T.q _), h_like _ (T.e _), T.le z p h (by omega) (by simp) (by simp)]
    have e := T.h_succ L 0 k
    simp only [sum_range_succ, tw_zero, zero_add, Nat.cast_succ k] at e ⊢; linarith [r (by omega), (T.ρ_d L k).2, (L.tw 1 0).nonneg (T.q k)]

omit z in
theorem euler {W δ} (A : Adds L W δ) (z : ∀ i w, (L.twist i w).h (T.Z (n + 1)) ≤ 0) (u : ∀ q ∈ W, q.1.natAbs ≤ c)
    (h : ∀ q ∈ W, ∀ j ≤ n, ∀ i ≠ 0, Int.natAbs i ≤ c + n + 1 → (L.twist i q.2).h (X j) ≤ m) :
    |∑ j ∈ range (n + 1), (-1) ^ j * δ (X j)| ≤ (n + 1 : ℕ) * (3 * (#W * ((n + 1 : ℕ) * m))) := by
  have s {F} (h : ∀ q ∈ W, q.1 ≠ 0 → (L.twist q.1 q.2).h F ≤ (n + 1 : ℕ) * m) : defect L W F ≤ #W * ((n + 1 : ℕ) * m) := by
    grw [defect, size, sum_le_card_nsmul _ _ _ fun q a => h q (mem_filter.1 a).1 (mem_filter.1 a).2, nsmul_eq_mul, card_filter_le]
  have a {j} (l : j ≤ n + 1) := @s (T.Z j) fun q a b => twist_eq L _ _ ▸ T.le (by simp only [← twist_eq, z, implies_true]) p (by simpa only [← twist_eq] using h q a) l b (u q a)
  have o {F} (h : ∀ i w, (L.twist i w).h F ≤ 0) : δ F = 0 := abs_nonpos_iff.1 ((A.abs_le _).trans (sum_nonpos fun _ _ => h ..))
  suffices ∀ k ≤ n + 1, |∑ j ∈ range k, (-1) ^ j * δ (X j) + (-1) ^ k * δ (T.Z k)| ≤ k * (3 * (#W * ((n + 1 : ℕ) * m))) by simpa [o z] using this _ le_rfl
  intro k l; induction k with
  | zero => simp [o fun _ _ => T.zero _]
  | succ k r =>
    have b := @s (X k) fun q a b => (h q a k (by omega) _ b (by grind)).trans (le_mul_of_one_le_left p (by simp))
    have e : defect L W (cone _) = defect L W _ := sum_congr rfl fun _ _ => h_like _ (T.e k)
    have x := A.cone (T.q k)
    grw [e, a l, a (by omega), b, δ.like (T.e k)] at x
    replace r := r (by omega)
    rw [sum_range_succ, pow_succ, Nat.cast_succ k]; rw [abs_le] at r x ⊢
    obtain e | e := neg_one_pow_eq_or ℝ k <;> rw [e] at r ⊢ <;> constructor <;> linarith

end Tower
end

variable {y : Fin n → 𝔉.R} {u w : σ → ℝ} {F G : Cx 𝔉}

theorem pure_cells (w : σ → ℝ) : Pure (cells 𝔉 fun _ : α => w) w 0 := ⟨by simp, by simp⟩

theorem twist_arrow (s : 𝔉.width.Injective) (L : Theory 𝔉) (f : F ⟶ G) {v v' : α → σ → ℝ} {w w' : β → σ → ℝ} {x : α → β → 𝔉.R} (a : ∀ i, v i + u = v' i)
    (b : ∀ j, w j + u = w' j) (h : ∀ i j, x i j ∈ 𝔉.Hom (𝔉.O (v i)) (𝔉.O (w j))) (k : ∀ i j, x i j ∈ 𝔉.Hom (𝔉.O (v' i)) (𝔉.O (w' j))) :
    (L.twist 0 u).ρ (f ⊡ arrow v w x) = L.ρ (f ⊡ arrow v' w' x) := by
  let p {α} [Fintype α] {v v' : α → σ → ℝ} (a : ∀ i, v i + u = v' i) : Like (cells 𝔉 v ⊠ free (𝔉.O u) Unit (-0)) ((cells 𝔉 v').move .left) :=
    { e := .prodPUnit _, line _ := s (by simp [a]), deg := by simp, d := by simp }
  rw [twist, tensor_ρ, ← L.assoc, L.comm f (arrow ..), ← L.move_tensor .left (arrow ..), L.comm _ f]
  exact (L.iso₂ f (p a) (p b) (by simp [p, mat_arrow h, mat_arrow k])).antisymm (L.iso₂ f (p a).symm (p b).symm (by simp [p, Like.symm, mat_arrow h, mat_arrow k]))

theorem tensor_faces (L : Theory 𝔉) (j) : L.tensor (faces 𝔉 n w u j) = (n.choose j : NNReal) • L.twist 0 (w + j • u) := by simp [L.tensor_pure (pure_cells _)]

theorem h_faces (L : Theory 𝔉) (j) : (L.tensor F).h (faces 𝔉 n w u j) = n.choose j * (L.twist 0 (w + j • u)).h F := by
  rw [Theory.h_tensor, tensor_faces]; simp

namespace IsNet
variable (h : IsNet L u y)
include h

theorem mem (w j) (I K) : ∑ i, wedge i j I K • y i ∈ 𝔉.Hom (𝔉.O (w + j • u)) (𝔉.O (w + (j + 1) • u)) :=
  sum_mem fun i _ => zsmul_mem (h.form i _ _ (by rw [succ_nsmul, add_assoc])) _

theorem square (w j) : koszul y w u j ≫ koszul y w u (j + 1) = 0 := by
  ext K I
  have : ∑ p : Fin n × Fin n, (wedge p.1 j * wedge p.2 (j + 1)) I K • (y p.2 * y p.1) = 0 := sum_ninvolution Prod.swap
    (fun p => by simp [(h.comm p.1 p.2).eq, ← add_smul, ← Matrix.add_apply, Lifting.Koszul.wedge_comm, -zsmul_eq_mul])
    (fun p n e => n (by simp [show p.2 = p.1 from congrArg Prod.fst e, Lifting.Koszul.wedge_self])) (by simp) (by simp)
  simp only [mat_comp, koszul, mul_apply, mat_arrow (h.mem w _), sum_mul_sum, smul_mul_smul, sum_smul, Fintype.sum_prod_type_right] at this ⊢
  rw [sum_comm]; refine .trans (sum_congr rfl fun _ _ => sum_comm.trans ?_) this
  simp only [mul_comm]

variable (s : 𝔉.width.Injective) {N} (d : L.Dim N) (a : ∀ {j w}, j ≠ 0 → (∀ s, 0 < w s) → (L.twist j w).h 𝔉.unit ≤ 0) (p : 0 ≤ u)
include s d a p

theorem exists_tower [Finite σ] (w) : ∃ T : Tower (koszul y w u), ∀ F i v, ((L.tensor F).twist i v).h (T.Z (n + 1)) ≤ 0 := by
  obtain ⟨T⟩ := nonempty_tower _ (h.square w)
  have z (k : ℕ) := T.null (n := n) (L := L.twist 0 (1 - w + fun _ => (k : ℝ))) (fun i e j => h_le_cells _ fun _ => by
    simp only [tw, twist_twist]; exact a (by simpa) fun s => by have : 0 ≤ u s := p s; simp; linarith [show 0 ≤ k + j * u s by positivity])
    (h_le_cells _ fun I => by simpa [I.2] using card_le_univ I.1) (by
      convert h.exact (w + (1 - w + fun _ => (k : ℝ))) (fun s => by simp [← add_assoc]) using 2 with j
      · rw [← L.tensor_unit, ← twist_tensor, h_faces, h_faces, twist_twist]; congr 3; abel
      · refine sum_congr rfl fun j _ => ?_
        simpa only [Theory.comm _ (𝟙 _), Theory.unit, koszul] using
          twist_arrow s L (𝟙 𝔉.unit) (fun _ => add_right_comm ..) (fun _ => add_right_comm ..) (h.mem w j) (h.mem _ j))
  have (i : ℤ) (v : σ → ℝ) : (L.twist i v).h (T.Z (n + 1)) ≤ 0 := by
    obtain ⟨R, b⟩ := Finite.exists_le fun s => ⌈|(v - (1 - w)) s|⌉₊
    simpa using Dim.twist_le (K := L.twist i (1 - w)) (d.tensor _) (F := T.Z (n + 1)) (w := v - (1 - w)) le_rfl
      (fun j _ k _ => by simpa [tw, ← Pi.zero_def] using z k (i + j)) fun s => Nat.ceil_le.1 (b s)
  refine ⟨T, fun F i v => ?_⟩
  rw [← twist_tensor, Theory.h_tensor]
  exact h_le_cells _ fun _ => by rw [← twist_tensor, Theory.h_tensor, tensor_unit, twist_twist]; exact this ..

end IsNet
end SteinbergForms.Canonical.Langton
