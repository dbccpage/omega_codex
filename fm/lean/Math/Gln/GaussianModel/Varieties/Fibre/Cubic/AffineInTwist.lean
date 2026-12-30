import Gln.GaussianModel.Varieties.Fibre.Cubic.TwistInvariance
import Gln.GaussianModel.Varieties.Jets.ChangeOfAxes

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Fibre
open RamanujanBound RamanujanBound.Variety Function Finset CategoryTheory Filter Topology Fam
open Jets (rlen kos)

variable {k σ : Type} [Field k] {X : Variety k} {x : X.System σ} {y z : σ} {Λ : ℕ → Type} [∀ t, Ring (Λ t)] [∀ t, Algebra k (Λ t)] [∀ t, BigLength (Λ t)]
  {𝒰 : Ultrafilter ℕ} {E : Fam x Λ 𝒰} [Fintype σ] [LinearOrder σ] {ν : Fam x Λ 𝒰 → ℝ} {L n : ℕ} {a b : ℤ} (H : IsCubic x y z)

theorem IsTest.tw_of_tame (T : IsTest ν L) (h : E.Tame y b (L + Fintype.card σ + 1) 0) : ν (E.tw b) = ν (E.tw (b + -1)) := by
  have s := Fam.short_ker (E.mul y); have t := Fam.short_coker (E.mul y)
  have null (i) (l : b - L ≤ i ∧ i ≤ b + L + Fintype.card σ) : (ker (E.mul y)).dim i ≤ 0 ∧ (coker (E.mul y)).dim i ≤ 0 := by
    have p := (le_of_tendsto_of_tendsto' (lim_dim ..) ((ker (E.mul y)).lim_null y i) fun t => realLength_mono fun m h => ⟨h, Subtype.ext m.2⟩).trans (s.null_le y i)
    have q := s.dim i
    have r := h (i + -1) (by omega)
    rw [Fam.null_tw] at p; rw [dim_tw] at q; rw [neg_add_cancel_right] at r
    constructor <;> linarith [t.dim i, r.1, r.2]
  have dk (i) (l : b - L ≤ i ∧ i ≤ b + L) := (Fam.defect_le (b := i) fun j _ => (null j (by omega)).1).trans (mul_zero _).le
  have dc (i) (l : b - L ≤ i ∧ i ≤ b + L) := (Fam.defect_le (b := i) fun j _ => (null j (by omega)).2).trans (mul_zero _).le
  have di (i l) := (t.defect_le i).trans (add_nonpos (by simpa using h.defect_le i (by have : b - L ≤ i ∧ i ≤ b + L := l; omega)) (dc i l))
  have p := T.additive_tw s b fun i l => ⟨dk i l, di i l⟩
  have q := T.additive_tw t b fun i l => ⟨di i l, dc i l⟩
  have u := T.bounded_tw b fun i _ => (null i (by omega)).1
  have v := T.bounded_tw b fun i _ => (null i (by omega)).2
  rw [abs_nonpos_iff] at p q u v; rw [Fam.tw_tw] at p
  linarith

include H

theorem IsCubic.coker_le (reg : ∀ i ≥ a, E.defect i ≤ 0) : (coker (E.mul z)).null y (a + 1) ≤ 0 ∧ (coker (E.mul z)).dim (a + 2) - (coker (E.mul z)).dim (a + 1) ≤ 0 := by
  let ε (t) := ∑ i ∈ range (Fintype.card σ * 3 + 3), Fibre.defect x (E.obj t) (a + i)
  have lim := ((tendsto_finsetSum (range (Fintype.card σ * 3 + 3)) fun i _ => E.lim_defect (a + i)).const_mul (2 ^ 2)).const_mul (Jets.loss σ 3 : ℝ)
  rw [sum_eq_zero fun i _ => (reg _ (by omega)).antisymm (E.defect_nonneg _), mul_zero, mul_zero] at lim
  suffices ∀ t, _ ∧ _ from ⟨le_of_tendsto_of_tendsto' (lim_null ..) lim (this · |>.1), le_of_tendsto_of_tendsto' ((lim_dim ..).sub (lim_dim ..)) lim (this · |>.2)⟩
  intro t
  let P : Jets.GradedSubspaceAction (fun b : ℤ => (X.deg (b • x.deg) : Set X.A)) (Λ t) (E.obj t) := ⟨piece x _, have := SMulCommClass.symm (Λ t) X.A (E.obj t); Module.toModuleEnd (Λ t) _,
    fun p m => (E.obj t).smul_mem' p m (by module), fun b => (E.fin t b).1⟩
  have up (j) : P.Raises 1 (x.val j) := P.raises (by simpa using x.mem j)
  let d := kos fun i => P.act (x.val (![z, y] i))
  have small : P.defect (fun i => x.val (![z, y] i)) (fun _ => 1) a ≤ Jets.loss σ 3 * (2 ^ 2 * ε t) := P.defect_le up (fun _ => up _) (fun j => by
    obtain ⟨i, f, e⟩ : ∃ i, x.val (![z, y] i) ∣ x.val j ^ 3 := (eq_or_ne j y).elim (fun e => ⟨1, e ▸ dvd_pow_self _ three_ne_zero⟩) fun n => ⟨0, H.cube n⟩
    exact ⟨i, _, P.raises (X.O.mem_of_eq (X.O.proj_mem (3 • x.deg - x.deg) f) (by module)),
      (X.O.proj_of_mem (X.pow_mem (x.mem j) 3)).symm.trans ((congrArg _ e).trans (X.O.proj_smul (x.mem _) ..))⟩) fun T q l => by
    have := T.card_le_univ
    refine le_of_eq_of_le ?_ (single_le_sum (a := #T + q) (fun i _ => Fibre.defect_nonneg x (E.obj t) (a + (i : ℕ))) (by simp at this ⊢; omega))
    refine .trans (by congr 1; simp [add_assoc]) ((P.defect_axial (g := 0) up (a + (#T + q : ℕ))).symm.trans ?_)
    exact congrArg (Jets.Axial.defect · _) (by simp only [Jets.GradedSubspaceAction.axial, zero_add, smul_eq_mul, mul_one]; rfl)
  let S : Submodule (Λ t) (Finset (Fin 2) → E.obj t) := .pi .univ fun T => piece x (E.obj t) (a + #T)
  rw [Jets.GradedSubspaceAction.defect, show Jets.strand P.deg (fun _ => 1) a = S by simp [Jets.strand, S, P]] at small
  have two : ∀ T : Finset (Fin 2), T = ∅ ∨ T = {0} ∨ T = {1} ∨ T = {0, 1} := by decide
  have val (c) : d c ∅ = 0 ∧ d c {0} = x.val z • c ∅ ∧ d c {1} = x.val y • c ∅ ∧ d c {0, 1} = x.val z • c {1} - x.val y • c {0} := by
    simp +decide [d, Jets.kos_apply, Koszul.sign, P, sub_eq_add_neg, filter_insert, filter_singleton, erase_insert_of_ne]
  have cyc (p q r : E.obj t) (hp : p ∈ piece x _ (a + 1)) (hq : q ∈ piece x _ (a + 1)) (hr : r ∈ piece x _ (a + 2)) (e : x.val z • q = x.val y • p) :
      ∃ c ∈ S ⊓ d.ker, c ∅ = 0 ∧ c {0} = p ∧ c {1} = q ∧ c {0, 1} = r := by
    refine ⟨fun T => if T = ∅ then 0 else if T = {0} then p else if T = {1} then q else r, ⟨fun T _ => ?_, funext fun T => ?_⟩, rfl, rfl, rfl, rfl⟩
    all_goals obtain rfl | rfl | rfl | rfl := two T <;> simp +decide [val, hp, hq, hr, e]
  have le : S.map d ≤ S ⊓ d.ker := Submodule.map_le_iff_le_comap.2 fun c m => by
    have p (j) := smul_mem_piece (c := a + 1) j (m ∅ trivial) (by simp)
    obtain ⟨w, h, e⟩ := cyc _ _ _ (p z) (p y) (sub_mem (smul_mem_piece z (m {1} trivial) (add_assoc ..)) (smul_mem_piece y (m {0} trivial) (add_assoc ..))) (smul_comm ..)
    exact Set.mem_of_eq_of_mem (s := ↑(S ⊓ d.ker)) (x := d c) (funext fun T => by obtain rfl | rfl | rfl | rfl := two T <;> simp only [val, e]) h
  have split := rlen_eq_rlen_inf_ker_add_rlen_map S d
  let π : E.obj t →ₗ[Λ t] (coker (E.mul z)).obj t := (Rep.toCoker (E.mul z t)).lin
  have zero (m) : π (x.val z • m) = 0 := (Submodule.Quotient.mk_eq_zero _).2 ⟨m, rfl⟩
  constructor
  · have g := rlen_map_sub_rlen_map_le (π ∘ₗ .proj {0}) le
    rw [realLength_bot (A := (S.map d).map _) (by rintro _ ⟨_, ⟨c, -, rfl⟩, rfl⟩; simp [val, zero])] at g
    refine (realLength_mono (B := (S ⊓ d.ker).map (π ∘ₗ .proj {0})) ?_).trans (by linarith)
    rintro _ ⟨⟨m, h, rfl⟩, e⟩
    obtain ⟨q, hq, e⟩ := exists_lift (E.mul z t) (smul_mem_piece y h rfl) ((Submodule.Quotient.mk_eq_zero _).1 e)
    obtain ⟨c, k, e⟩ := cyc m q 0 h (by simpa using (piece_tw x (E.obj t) _ _).le hq) (zero_mem _) e
    exact ⟨c, k, congrArg π e.2.1⟩
  · have g := rlen_map_sub_rlen_map_le (π ∘ₗ .proj {0, 1}) le
    have p := (realLength_mono (A := (S.map d).map (π ∘ₗ .proj {0, 1})) (by
      rintro _ ⟨_, ⟨c, m, rfl⟩, rfl⟩
      exact ⟨π (-c {0}), ⟨_, neg_mem (m {0} trivial), rfl⟩, show π (x.val y • -c {0}) = _ by simp [val, zero]⟩)).trans
        (realLength_le (moduleLength_map_le (mulBy x ((coker (E.mul z)).obj t) y) (piece x _ (a + 1))))
    have q := realLength_mono (A := piece x ((coker (E.mul z)).obj t) (a + 2)) (B := (S ⊓ d.ker).map (π ∘ₗ .proj {0, 1})) <| by
      rintro _ ⟨m, h, rfl⟩
      exact (cyc 0 0 m (zero_mem _) (zero_mem _) h (by simp)).imp fun c e => ⟨e.1, congrArg π e.2.2.2.2⟩
    unfold len; linarith

theorem IsCubic.tame_coker (reg : ∀ i ≥ a, E.defect i ≤ 0) (l : a + n < b) : (coker (E.mul z)).Tame y b n 0 := fun i _ => by
  have := H.coker_le (E := E) (a := i - 1) fun j _ => reg j (by omega)
  rw [sub_add_cancel, show i - 1 + 2 = i + 1 by omega] at this
  exact ⟨this.1, by linarith [this.1, this.2]⟩

theorem IsTest.affine (T : IsTest ν L) (reg : ∀ i ≥ b - L - Fintype.card σ - 2, E.defect i ≤ 0) : ν (E.tw (b + 2)) - ν (E.tw (b + 1)) = ν (E.tw (b + 1)) - ν (E.tw b) := by
  have dc {E : Fam x Λ 𝒰} {a} (reg : ∀ i ≥ a, E.defect i ≤ 0) (i) (l : i ≥ a + 1) : (coker (E.mul z)).defect i ≤ 0 := by
    simpa using (H.tame_coker (b := i + Fintype.card σ) (n := Fintype.card σ) reg (by omega)).defect_le i (by omega)
  have di {E : Fam x Λ 𝒰} {a} (reg : ∀ i ≥ a, E.defect i ≤ 0) (i) (l : i ≥ a + 1) := ((Fam.short_coker (E.mul z)).defect_le i).trans (add_nonpos (reg i (by omega)) (dc reg i l))
  have dk (i) (l : i ≥ b - L - Fintype.card σ - 2 + 1) := ((Fam.short_ker (E.mul z)).defect_le i).trans (add_nonpos ((Fam.defect_tw ..).trans_le (reg _ (by omega))) (di reg i l))
  have (c) (l : b ≤ c) : ν (E.tw c) - ν (E.tw (c + -1)) = ν ((coker (E.mul z)).tw c) - ν ((coker ((ker (E.mul z)).mul z)).tw c) := by
    have p := T.additive_tw (Fam.short_ker (E.mul z)) c fun i _ => ⟨dk i (by omega), di reg i (by omega)⟩
    have q := T.additive_tw (Fam.short_coker (E.mul z)) c fun i _ => ⟨di reg i (by omega), dc reg i (by omega)⟩
    have r := T.additive_tw (Fam.short_coker ((ker (E.mul z)).mul z)) c fun i _ => ⟨di dk i (by omega), dc dk i (by omega)⟩
    have s := T.bounded_tw c fun i _ => ((image ((ker (E.mul z)).mul z)).dim_eq_zero i (by rintro t ⟨_, m, rfl⟩ -; exact Subtype.ext (Subtype.ext m.2))).le
    rw [abs_nonpos_iff] at p q r s; rw [Fam.tw_tw] at p
    linarith
  have p := this (b + 2) (by omega); have q := this (b + 1) (by omega)
  rw [T.tw_of_tame (H.tame_coker reg (by omega)), T.tw_of_tame (H.tame_coker dk (by omega)), show b + 2 + -1 = b + 1 by omega] at p
  rw [p, ← q, add_neg_cancel_right]

end GaussianVarieties.Fibre
