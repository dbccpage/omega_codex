import Gln.GaussianModel.SteinbergForms.Deformation.Tubes.Fibre

noncomputable section

namespace SteinbergForms.Deform.Tube

open SteinbergRankThree.Half SteinbergRankThree.Half.Coef Submodule Filter Abelian Pair Matrix
open SteinbergRankThree (Entries)
open Maass (Scale)
open scoped NNReal

variable [SteinbergRankThree.Datum] {𝕜 𝕜' : Coef} {ι α I : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype I] {w : ι → ℝ} {σ : Scale} {θ κ u : ℝ} {J J' c : ℕ} {C : ι → ℕ}
  {τ τ' : Tub 𝕜 ι} {X X' : Set (ι → Cl)} {F F' : (ι → Cl) → ι → Cl} {A A' : Matrix ι ι Cl} {T : ι → MvPowerSeries ι Cl} {r : ℝ≥0}

theorem small_anti (l : J ≤ J') : (ℓ : ℝ≥0)⁻¹ ^ J' ≤ (ℓ : ℝ≥0)⁻¹ ^ J := pow_le_pow_of_le_one zero_le (inv_le_one_of_one_le₀ one_lt_ell.le) l

theorem near_trans {a b c : Cl} (h : ‖a - b‖₊ ≤ r) (k : ‖b - c‖₊ ≤ r) : ‖a - c‖₊ ≤ r := nnnorm_le_of_sub (by simpa) k

theorem near_symm {a b : Cl} (h : ‖a - b‖₊ ≤ r) : ‖b - a‖₊ ≤ r := by rwa [← nnnorm_neg, neg_sub]

theorem nnnorm_mulVec_le {v : ι → Cl} {i} (h : ∀ j, ‖A i j‖₊ ≤ 1) (k : ∀ j, ‖v j‖₊ ≤ r) : ‖(A *ᵥ v) i‖₊ ≤ r :=
  IsUltrametricDist.nnnorm_sum_le_of_forall_le fun j _ => (nnnorm_mul ..).trans_le (mul_le_of_le_one_of_le (h j) (k j))

def mix (A : Matrix ι ι Cl) (T : ι → MvPowerSeries ι Cl) (i : ι) : MvPowerSeries ι Cl := ∑ j, A i j • T j

theorem ev_mix (h : ∀ j, T j ∈ analytic ι) {x} (l : ‖x‖₊ < 1) (i) : ev (mix A T i) x = (A *ᵥ fun j => ev (T j) x) i := by
  rw [mix, ev_sum (fun j _ => Subalgebra.smul_mem _ (h j) _) l]; simp [mulVec, dotProduct]

variable (𝕜 w) in
structure Block (A : Matrix ι ι Cl) : Prop where
  int : Entries 𝕜.int A
  zero (i j : ι) : w j ≠ w i → A i j = 0

theorem Block.one : Block 𝕜 w 1 := ⟨.one, fun _ _ n => one_apply_ne (by grind)⟩

theorem Block.mix_mem (h : Block 𝕜 w A) (T i) : mix A T i ∈ span 𝕜.int (T '' {j | w j = w i}) := sum_mem fun j _ =>
  (em _).elim (fun e => smul_mem _ (⟨_, h.int i j⟩ : 𝕜.int) (subset_span ⟨j, e, rfl⟩)) fun n => by simp [h.zero i j n]

variable (𝕜 w κ X) in
def Kin (F F' : (ι → Cl) → ι → Cl) : Prop := ∃ A, Block 𝕜 w A ∧ ∀ i, ∃ J : ℕ, w i ≤ κ * J ∧ ∀ x ∈ X, ‖F' x i - (A *ᵥ F x) i‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ J

variable (𝕜 w C) in
structure Change (A A' : Matrix ι ι Cl) : Prop where
  inv : A' * A = 1
  int (i j : ι) : (ℓ : Cl) ^ C i * A i j ∈ 𝕜.int ∧ (ℓ : Cl) ^ C i * A' i j ∈ 𝕜.int
  zero (i j : ι) : w j = w i ∧ C j = C i ∨ A i j = 0 ∧ A' i j = 0

theorem Change.one : Change 𝕜 w C 1 1 :=
  ⟨one_mul _, fun i j => and_self_iff.2 (mul_mem (pow_mem (natCast_mem ..) _) (Entries.one i j)), fun i j => by by_cases e : i = j <;> simp [e]⟩

theorem Change.mul (h : Change 𝕜 w C A A') : (of fun i j => (ℓ : Cl) ^ C i * A' i j) * (of fun i j => ((ℓ : Cl) ^ C i)⁻¹ * A i j) = 1 := by
  rw [← h.inv]; ext i k; refine Finset.sum_congr rfl fun j _ => ?_
  have := ell_ne
  obtain ⟨-, e⟩ | ⟨-, e⟩ := h.zero i j <;> simp [e]; field_simp

structure Describes (τ : Tub 𝕜 ι) (X : Set (ι → Cl)) (F : (ι → Cl) → ι → Cl) (J : ℕ) : Prop where
  tube : τ.IsTube
  points : τ.points = X
  near : ∀ x ∈ X, ∀ i, ‖ev (τ.T i) x - F x i‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ J

namespace Describes

variable (h : Describes τ X F J)

include h

theorem mono (l : J' ≤ J) : Describes τ X F J' := ⟨h.1, h.2, fun x m i => (h.3 x m i).trans (small_anti l)⟩

theorem lt_one {x} (m : x ∈ X) : ‖x‖₊ < 1 := (h.points.ge m).1

theorem analytic (i) : τ.T i ∈ analytic ι := analytic_of_bdd (h.tube.bdd (h.tube.mem i))

theorem lift (l : 𝕜 ≤ 𝕜') : Describes (τ.lift 𝕜') X F J :=
  ⟨(h.tube.extend_field l).1, (pts_ring (Set.forall_mem_image.2 fun _ m => bdd_mono l (h.tube.bdd m))).trans (by simpa using h.points), h.near⟩

theorem pull {ψ : Germ ι ι Cl} {e : I → MvPowerSeries ι Cl} (b : IsBasis 𝕜 ψ e) :
    Describes (τ.pull 𝕜 ψ.pull) {x | ‖x‖₊ < 1 ∧ ψ.ev x ∈ X} (fun x => F (ψ.ev x)) J := by
  have i : ψ.IsInt := ⟨𝕜, b.germ⟩
  refine ⟨b.splits.isTube h.tube, (pts_ring (Set.forall_mem_image.2 fun _ m => b.splits.map_bdd (h.tube.bdd m))).trans (Set.ext fun x => and_congr_right fun l => ?_),
    fun x m j => (i.ev_pull (h.analytic j) m.1).symm ▸ h.near _ m.2 j⟩
  rw [← h.points, Set.forall_mem_image]
  exact (forall₂_congr fun f m => by rw [i.ev_pull (analytic_of_bdd (h.tube.bdd m)) l]).trans (and_iff_right (i.ev_lt l)).symm

theorem akin (h' : Describes τ' X F' J) (l : ∀ i, w i ≤ κ * J) (k : Kin 𝕜 w κ X F F') : τ.Akin τ' w κ := fun i => by
  obtain ⟨A, b, k⟩ := k
  obtain ⟨J', l', k⟩ := k i
  refine ⟨min J J', by obtain e | e := min_choice J J' <;> simp only [e, l, l'], _, b.mix_mem _ i, fun x m => ?_⟩
  rw [ev_mix h.analytic m.1]; rw [h.points] at m
  refine near_trans ((h'.mono inf_le_left).near x m i) (near_trans ((k x m).trans (small_anti inf_le_right)) (near_symm ?_))
  rw [← Pi.sub_apply, ← mulVec_sub]; exact nnnorm_mulVec_le (fun j => (b.int i j).2) ((h.mono inf_le_left).near x m)

theorem same (h' : Describes τ' X F' J) (p : 0 ≤ κ) (l : ∀ i, w i ≤ κ * J) (k : Kin 𝕜 w κ X F F') (k' : Kin 𝕜 w κ X F' F) : τ.Same τ' w κ :=
  ⟨h.1, h'.1, h.2.trans h'.2.symm, p, h.akin h' l k, h'.akin h l k'⟩

theorem same_of_near (h' : Describes τ' X F' J) (p : 0 ≤ κ) (l : ∀ i, w i ≤ κ * J) (k : ∀ i, ∃ J : ℕ, w i ≤ κ * J ∧ ∀ x ∈ X, ‖F' x i - F x i‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ J) :
    τ.Same τ' w κ := h.same h' p l ⟨1, .one, by simpa only [one_mulVec]⟩ ⟨1, .one, fun i => (k i).imp fun _ k => ⟨k.1, fun x m => one_mulVec (F' x) ▸ near_symm (by simpa using k.2 x m)⟩⟩

theorem same_of_unit (h' : Describes τ' X F' J) (p : 0 ≤ κ) (l : ∀ i, w i ≤ κ * J) (a : Block 𝕜 w A) (b : Block 𝕜 w A') (e : A' * A = 1)
    (k : ∀ x ∈ X, ∀ i, ‖F' x i - (A *ᵥ F x) i‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ J) : τ.Same τ' w κ :=
  h.same h' p l ⟨A, a, fun i => ⟨J, l i, (k · · i)⟩⟩ ⟨A', b, fun i => ⟨J, l i, fun x m => near_symm <| by
    simpa only [mulVec_sub, mulVec_mulVec, e, one_mulVec, Pi.sub_apply] using nnnorm_mulVec_le (v := F' x - A *ᵥ F x) (fun j => (b.int i j).2) (k x m)⟩⟩

omit h in
theorem shrink (h : Describes τ X F (J + c)) (l : ∀ i, 2 * C i ≤ c) (a : Change 𝕜 w C A A') : ∃ T, τ.Shrinks T w (2 * C ·) ∧
    Describes (join τ.E T) {x ∈ X | ∀ i, ‖((ℓ : Cl) ^ C i)⁻¹ * (A *ᵥ F x) i‖₊ ≤ 1} (fun x i => ((ℓ : Cl) ^ C i)⁻¹ * (A *ᵥ F x) i) J := by
  have := ell_ne
  have b : Block 𝕜 w (of fun i j => (ℓ : Cl) ^ C i * A i j) := ⟨fun i j => (a.int i j).1, fun i j n => by simp [((a.zero i j).resolve_left (n ·.1)).1]⟩
  have b' : Block 𝕜 w (of fun i j => (ℓ : Cl) ^ C i * A' i j) := ⟨fun i j => (a.int i j).2, fun i j n => by simp [((a.zero i j).resolve_left (n ·.1)).2]⟩
  let T := mix (of fun i j => ((ℓ : Cl) ^ C i)⁻¹ * A i j) τ.T
  have s : τ.Shrinks T w (2 * C ·) := by
    refine ⟨fun i => ?_, fun i => ?_, fun i => ((ℓ : Cl) ^ (2 * C i))⁻¹ • τ.T i, fun i => ⟨?_, ?_⟩⟩
    · have e (A B) : mix A (mix B τ.T) i = mix (A * B) τ.T i := by simp only [mix, Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul, mul_smul]; exact Finset.sum_comm
      convert b'.mix_mem T i; rw [e, a.mul]; simp [mix, one_apply]
    · refine (span_le (p := τ.E.toSubmodule)).2 (Set.image_subset_iff.2 fun j _ => h.tube.mem j) (Set.mem_of_eq_of_mem ?_ (b.mix_mem τ.T i))
      rw [← ell_smul (𝕜 := 𝕜)]; simp only [int_smul, T, mix, Finset.smul_sum, smul_smul, of_apply]; congr! 2; push_cast; field_simp; ring
    · rw [← ell_smul (𝕜 := 𝕜)]; exact (smul_inv_smul₀ (pow_ne_zero _ ell_ne) _).symm
    · refine Set.mem_of_eq_of_mem ?_ (b.mix_mem _ i); simp only [T, mix, smul_smul, of_apply]; congr! 2 with j
      obtain ⟨-, e⟩ | ⟨e, -⟩ := a.zero i j <;> simp [e]; field_simp; ring
  have n (x) (m : x ∈ X) (i) : ‖ev (T i) x - ((ℓ : Cl) ^ C i)⁻¹ * (A *ᵥ F x) i‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ J := by
    have e : ev (T i) x - ((ℓ : Cl) ^ C i)⁻¹ * (A *ᵥ F x) i = ((of fun i j => (ℓ : Cl) ^ C i * A i j) *ᵥ fun j => ev (τ.T j) x - F x j) i / ℓ ^ (2 * C i) := by
      simp only [T, ev_mix h.analytic (h.lt_one m), mulVec, dotProduct, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib, of_apply]; congr! 1; field_simp; ring
    grw [e, nnnorm_div, nnnorm_mulVec_le (fun j => (b.int i j).2) ((h.mono (Nat.add_le_add_left (l i) J)).near x m), pow_add]
    simp [(Fact.out : ℓ.Prime).ne_zero]
  refine ⟨T, s, ⟨h.tube.shrink s, h.tube.add (Set.finite_range _) (h.tube.bdd_shrink s)⟩, (h.tube.pts_add (h.tube.bdd_shrink s)).trans ?_, fun x m => n x m.1⟩
  rw [Set.inter_comm, ← Pair.points, h.points]
  refine Set.ext fun x => and_congr_right fun m => (and_iff_right (h.lt_one m)).trans (Set.forall_mem_range.trans (forall_congr' fun i => ?_))
  have := (n x m i).trans (small_anti J.zero_le)
  exact ⟨nnnorm_le_of_sub (near_symm this), nnnorm_le_of_sub this⟩

omit h in
theorem frame (h : Describes τ X F (J + c)) (h' : Describes τ' X' F' (J + c)) (l : ∀ i, 2 * C i ≤ c) (a : Change 𝕜 w C A A') (p : 0 ≤ κ) (k : ∀ i, w i ≤ κ * J)
    (e : ∀ x, ‖x‖₊ < 1 → F' x = A *ᵥ F x) (s : ∀ x, (∀ i, ‖F x i‖₊ ≤ 1) → (∀ i, ‖F' x i‖₊ ≤ 1) → (x ∈ X ↔ x ∈ X')) :
    ∃ T T', τ.Shrinks T w (2 * C ·) ∧ τ'.Shrinks T' w (2 * C ·) ∧ (join τ.E T).Same (join τ'.E T') w κ := by
  obtain ⟨T, t, d⟩ := h.shrink l a
  obtain ⟨T', t', d'⟩ := h'.shrink (w := w) l .one
  simp only [one_mulVec] at d'
  have (x) (z : ‖x‖₊ < 1) (b : ∀ i, ‖((ℓ : Cl) ^ C i)⁻¹ * (A *ᵥ F x) i‖₊ ≤ 1) : x ∈ X ↔ x ∈ X' := s x (fun i => by
    have := nnnorm_mulVec_le (A := of fun i j => (ℓ : Cl) ^ C i * A' i j) (v := (of fun i j => ((ℓ : Cl) ^ C i)⁻¹ * A i j) *ᵥ F x) (r := 1) (fun j => (a.int i j).2.2)
      (by simpa only [mulVec, dotProduct, Finset.mul_sum, of_apply, mul_assoc] using b)
    rwa [mulVec_mulVec, a.mul, one_mulVec] at this) fun i => by
      rw [e x z, ← mul_inv_cancel_left₀ (pow_ne_zero (C i) ell_ne) ((A *ᵥ F x) i), nnnorm_mul]; exact mul_le_one' (pow_mem (natCast_mem 𝕜.int ℓ) _).2 (b i)
  refine ⟨T, T', t, t', d.same_of_near (F' := fun x i => ((ℓ : Cl) ^ C i)⁻¹ * F' x i) ?_ p k fun i => ⟨J, k i, fun x m => by simp [e x (h.lt_one m.1)]⟩⟩
  convert d' using 3 with x
  exact ⟨fun ⟨m, b⟩ => ⟨(this x (h.lt_one m) b).1 m, e x (h.lt_one m) ▸ b⟩, fun ⟨m, b⟩ => by rw [e x (h'.lt_one m)] at b; exact ⟨(this x (h'.lt_one m) b).2 m, b⟩⟩

end Describes

theorem Orders.close_of_frame [Nonempty α] [Nonempty ι] (o : Orders ι α) (h : τ.IsTube) (h' : τ'.IsTube) {T'} (s : τ.Shrinks T o.w C) (s' : τ'.Shrinks T' o.w C)
    (e : (join τ.E T).Same (join τ'.E T') o.w κ) {Θ : σ → Set (α → MvPowerSeries ι Cl)} (m : HasIntegralCoeffs 𝕜 Θ) (p : 0 < u) (t : 0 ≤ θ) :
    Close (sys o.w o.ν (fun _ => τ) Θ u) (sys o.w o.ν (fun _ => τ') Θ u) θ ((4 * ∑ i, C i * (o.H / o.w i) + 2 * (κ * θ ^ 2)) * (τ.degree / u * o.C)) := by
  have d := (h.join s o.w_pos).2
  refine (((o.close_of_shrink h s m p).trans (o.close_of_same (fun _ => e) (fun _ => d) m p t)).trans (o.close_of_shrink h' s' m p).symm).mono ?_
  rw [← (h'.join s' o.w_pos).2, ← e.degree o.w_pos, d]; linarith

end SteinbergForms.Deform.Tube
