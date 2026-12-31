import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.LengthIndependence
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Module.Submodule.Union

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Slow
open GaussianFoundations GaussianFoundations.Laurent Filter Topology FormsAsCovers.Blur Finset
open QuaternionForms hiding red ulim
open scoped ENNReal

variable {V K ι P Λ W W' : Type} [AddCommGroup V] [OpField K] {ε : ℝ}

structure Box (v : P → V) (ε : ℝ) where
  n : ℕ
  pos : Fin (n + 1) ↪ V
  inner : Finset (Fin (n + 1))
  next : P → Fin (n + 1) → Fin (n + 1)
  eq (p : P) : ∀ j ∈ inner, pos (next p j) = pos j + v p
  mem (j : Fin (n + 1)) : pos j ∈ AddSubmonoid.closure (.range v)
  large : (1 - ε) * (n + 1) ≤ #inner

theorem nonempty_box [Fintype P] (v : P → V) (p : 0 < ε) : Nonempty (Box v ε) := by
  classical
  let A (N : ℕ) := (Fintype.piFinset fun _ : P => range (N + 1)).image fun k => ∑ p, k p • v p
  have ne (N) : 1 ≤ #(A N) := by simp [A]
  obtain ⟨N, large⟩ : ∃ N, max (1 - ε) 0 * #(A (N + 1)) ≤ #(A N) := by
    by_contra! bad
    have grows (N) : 1 ≤ #(A N) * max (1 - ε) 0 ^ N := by
      induction N with
      | zero => simpa using ne 0
      | succ N i => grw [pow_succ', ← mul_assoc, mul_comm _ (max _ _), ← bad N, ← i]
    have pos : 0 < max (1 - ε) 0 := pos_of_mul_pos_left ((Nat.cast_nonneg _).trans_lt (bad 0)) (Nat.cast_nonneg _)
    obtain ⟨N, small⟩ := (((tendsto_pow_const_mul_const_pow_of_lt_one (Fintype.card P) pos.le (by simpa)).comp (tendsto_add_atTop_nat 1)).eventually_lt_const pos).exists
    have : (#(A N) : ℝ) ≤ (N + 1 : ℕ) ^ Fintype.card P := mod_cast card_image_le.trans (by simp)
    grw [Function.comp, ← this, pow_succ, ← mul_assoc, ← grows N, one_mul] at small; exact small.false
  obtain ⟨n, e⟩ := Nat.exists_eq_add_of_le' (ne (N + 1))
  let pos := (equivFinOfCardEq e).symm.toEmbedding.trans (.subtype _)
  have onto {x} (m : x ∈ A (N + 1)) : ∃ j, pos j = x := ⟨equivFinOfCardEq e ⟨x, m⟩, by simp [pos]⟩
  have sub : A N ⊆ A (N + 1) := image_subset_image (Fintype.piFinset_subset _ _ (by simp))
  refine ⟨n, pos, (A N).preimage pos pos.injective.injOn, fun p j => Function.invFun pos (pos j + v p), fun p j m => Function.invFun_eq (onto ?_), fun j => ?_, ?_⟩
  · obtain ⟨k, m, e⟩ := mem_image.1 (mem_preimage.1 m)
    refine mem_image.2 ⟨k + Pi.single p 1, Fintype.mem_piFinset.2 fun i => ?_, by simp [add_smul, sum_add_distrib, e, Pi.single_apply]⟩
    have := mem_range.1 (Fintype.mem_piFinset.1 m i); simp only [mem_range, Pi.add_apply, Pi.single_apply]; split_ifs <;> omega
  · obtain ⟨k, -, e⟩ := mem_image.1 ((equivFinOfCardEq e).symm j).2
    exact Set.mem_of_eq_of_mem e.symm (sum_mem fun p _ => nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self p)) _)
  rw [card_preimage, filter_true_of_mem (p := (· ∈ Set.range pos)) fun _ m => onto (sub m)]; grw [← large, e, ← le_max_left]; simp

theorem norm_unit [Fintype ι] [DecidableEq ι] {E : ι → ι → K} (units : Hall.IsUnits E) (i) : ‖E i i‖ = (Fintype.card ι : ℝ)⁻¹ := eq_inv_of_mul_eq_one_right <| by
  have le (i j) : ‖E j j‖ ≤ ‖E i i‖ := by simpa [units.mul] using (rank_mul_le_left (E j i * E i i) (E i j)).trans (rank_mul_le_right ..)
  have this (Z : Finset ι) : Z.card * ‖E i i‖ = ‖∑ j ∈ Z, E j j‖ := by
    induction Z using Finset.cons_induction with
    | empty => simp
    | cons j Z n e =>
      rw [Finset.sum_cons, OpField.rank_add, ← e, (le i j).antisymm (le j i)] <;> simp +contextual [Finset.sum_mul, Finset.mul_sum, units.mul, n, add_mul, add_comm]
  simpa [units.sum] using this .univ

namespace Box
variable {v : P → V} (B : Box v ε) (E : Fin (B.n + 1) → Fin (B.n + 1) → K)

def shift (p : P) : K := ∑ j ∈ B.inner, E (B.next p j) j

variable {E} (units : Hall.IsUnits E)
include units

theorem exists_split (x : AddChar V (Subring.center K)) (h : ∀ a b, a ≠ b → IsUnit (x a - x b)) :
    ∃ N : Fin (B.n + 1) → K, ∑ k, ‖N k‖ ≤ 1 ∧ ∀ p, B.shift E p = ∑ k, x (k.1 • v p) * N k := by
  have inv := Matrix.mul_nonsing_inv (.vandermonde (x <| B.pos ·)) (by
    simp only [Matrix.det_vandermonde, IsUnit.prod_iff]; exact fun i _ j m => h _ _ (B.pos.injective.ne (mem_Ioi.1 m).ne'))
  generalize (Matrix.vandermonde (x <| B.pos ·))⁻¹ = c at inv
  refine ⟨fun k => (∑ u, c k u • E u 0) * E 0 0 * ∑ j ∈ B.inner, x (B.pos j) ^ k.1 • E 0 j,
    (sum_le_sum fun k _ => rank_mul_le_mid ..).trans (by simp [norm_unit units, mul_inv_le_one]), fun p => ?_⟩
  simp only [← smul_eq_mul (x _).1, ← Subring.smul_def]
  simp only [sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, units.mul, ↓reduceIte, smul_sum, smul_smul]
  refine (sum_congr rfl fun j m => ?_).trans sum_comm
  have this (u) := congrFun₂ inv (B.next p j) u
  simp only [Matrix.mul_apply, Matrix.vandermonde_apply, B.eq p j m, add_comm (B.pos j), x.map_add_eq_mul, mul_pow, mul_assoc] at this
  rw [sum_comm]; simp only [← sum_smul, x.map_nsmul_eq_pow, this]; simp [Matrix.one_apply]

theorem len_le [Module ℚ V] [Algebra ℚ K] [Ring Λ] [AddCommGroup W] [Module Λ W] [AddCommGroup W'] [Module Λ W'] [Fintype P] (G : Gauge Λ) (κ : K →+* Module.End Λ W)
    (f : P → W →ₗ[Λ] W') (κ' : K →+* Module.End Λ W') (comm : ∀ p c ξ, f p (κ c ξ) = κ' c (f p ξ)) {Y : Submodule Λ W} (st : ∀ c, ∀ ξ ∈ Y, κ c ξ ∈ Y) (fin : G Y ⊥ ≠ ∞) :
    G (Y.map (∑ p, f p)) ⊥ ≤ G (Y.map (∑ p, f p ∘ₗ κ (B.shift E p))) ⊥ + .ofReal ε * G Y ⊥ := by
  classical
  obtain ⟨l, ne⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℚ) (fun i : {i : _ × _ // i.1 ≠ i.2} => B.pos i.1.1 - B.pos i.1.2) fun i => sub_ne_zero.2 (B.pos.injective.ne i.2)
  let m (k : ℕ) : K := ∑ u, l (B.pos u) ^ k • E 0 u
  let e := ∑ j ∈ B.inner, E j j
  have app (a b ξ) : κ a (κ b ξ) = κ (a * b) ξ := by rw [map_mul]; rfl
  have left (k) (g : _ → _) : m k * ∑ j ∈ B.inner, E (g j) j = ∑ j ∈ B.inner, l (B.pos (g j)) ^ k • E 0 j := by simp [m, mul_sum, sum_mul, units.mul]
  have step (k p) : m k * B.shift E p = ∑ i ∈ range (k + 1), (l (v p) ^ (k - i) * k.choose i) • (m i * e) := by
    simp only [shift, e, left, smul_sum, smul_smul]
    refine (sum_congr rfl fun j m => ?_).trans sum_comm
    rw [B.eq p j m, map_add, add_pow, sum_smul]; exact sum_congr rfl fun _ _ => by rw [mul_assoc, mul_comm]
  let T := ∑ p, f p ∘ₗ κ (B.shift E p)
  let Z (k : ℕ) := Y ⊓ (T.ker ⊓ (κ (1 - e)).ker) ⊓ ⨅ i < k, (κ (m i)).ker
  have fix {k ξ} (x : ξ ∈ Z k) : κ e ξ = ξ := (sub_eq_zero.1 (by simpa using x.1.2.2)).symm
  have last : Z (B.n + 1) = ⊥ := eq_bot_iff.2 fun ξ x => by
    have inv := Matrix.mul_nonsing_inv (.vandermonde (l <| B.pos ·)) (Matrix.det_vandermonde_ne_zero_iff.2 fun i j e => by_contra fun n => ne ⟨(i, j), n⟩ (by simp [e])).isUnit
    generalize (Matrix.vandermonde (l <| B.pos ·))⁻¹ = c at inv
    have this (j u) := congrFun₂ inv j u
    simp only [Matrix.mul_apply, Matrix.vandermonde_apply, mul_comm _ (c _ _)] at this
    have one : ∑ u, ∑ k, (c k u • E u 0) * m k = 1 := (sum_congr rfl fun u _ => by
      simp only [m, mul_sum, smul_mul_smul_comm]; rw [sum_comm]; simp only [← sum_smul, this]; simp [Matrix.one_apply, units.mul]).trans units.sum
    have z (k : Fin (B.n + 1)) : κ (m k) ξ = 0 := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 x.2 k) k.2
    simpa only [map_sum, LinearMap.sum_apply, ← app, z, map_zero, sum_const_zero, map_one, Module.End.one_apply, Submodule.mem_bot] using congr(κ $one ξ).symm
  have each (k) : G (Z k) (Z (k + 1)) ≤ .ofReal ‖E 0 0‖ * G (Y ⊓ (∑ p, f p).ker) ⊥ := by
    rw [← gauge_corner κ (A := Y ⊓ (∑ p, f p).ker) (fun c ξ x => ⟨st c ξ x.1, by simpa [comm] using congrArg (κ' c) (LinearMap.mem_ker.1 x.2)⟩) (by simp) (ne_top_of_le_ne_top fin (G.mono_left inf_le_left)),
      show Z (k + 1) = Z k ⊓ (κ (m k)).ker by simp only [Z, Nat.iInf_lt_succ, inf_assoc], G.self_inf, ← G.map_bot]
    refine G.mono_left (Submodule.map_le_iff_le_comap.2 fun ξ x => ⟨κ (m k) ξ, ⟨st _ ξ x.1.1, ?_⟩, by rw [app]; simp [m, mul_sum, units.mul]⟩)
    have same (p) : κ (m k) (κ (B.shift E p) ξ) = κ (m k) ξ := by
      rw [app, step]; simp only [map_sum, LinearMap.sum_apply, Algebra.smul_def, ← app, fix x]
      rw [sum_range_succ, sum_eq_zero fun i l => by rw [show κ (m i) ξ = 0 from (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 x.2 i) (mem_range.1 l), map_zero]]; simp
    simpa [T, ← comm, same] using congrArg (κ' (m k)) (LinearMap.mem_ker.1 x.1.2.1)
  have total := (G.le_sum_chain Z (B.n + 1)).trans (sum_le_card_nsmul _ _ _ fun k _ => each k)
  rw [last, ← smul_mul_assoc, ← ENNReal.ofReal_nsmul, norm_unit units, card_range, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul] at total
  have edge : G (Y ⊓ T.ker) (Z 0) ≤ .ofReal ε * G Y ⊥ := by
    rw [show Z 0 = Y ⊓ T.ker ⊓ (κ (1 - e)).ker by simp [Z, inf_assoc], G.self_inf]
    grw [G.mono_left inf_le_left, ← G.map_bot, gauge_corner κ st (by simp) fin, ← units.sum, ← sum_compl_add_sum B.inner, add_sub_cancel_right, norm_sum_le]; gcongr
    simp only [norm_unit units, sum_const, card_compl, nsmul_eq_mul, Nat.cast_sub (card_le_univ _)]
    rw [mul_inv_le_iff₀ (by positivity), Fintype.card_fin]; push_cast; linarith [B.large]
  refine (ENNReal.add_le_add_iff_right (ne_top_of_le_ne_top fin (G.mono_left (inf_le_left (b := (∑ p, f p).ker))))).1 ?_
  rw [G.map_add_ker, add_assoc]; exact (G.map_add_ker T Y).ge.trans (add_le_add le_rfl ((G.triangle ..).trans (add_le_add edge total)))

end Box
end FormsAsCovers.Summit.Robustness.Slow
