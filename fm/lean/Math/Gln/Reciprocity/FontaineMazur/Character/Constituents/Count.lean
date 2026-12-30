import Gln.Reciprocity.FontaineMazur.Traces.Poles.ShiftRemoval
import Gln.Reciprocity.FontaineMazur.Traces.Hashing

noncomputable section

open Finset Real Function CatZeroCone EuclideanCone FontaineMazurTheory.Traces FontaineMazurTheory.Traces.Poles
open scoped RealInnerProductSpace BigOperators

namespace FontaineMazurTheory.Character

variable {ι V Seed G : Type} [DecidableEq ι] [Fintype ι] [AddCommGroup V] [Finite V] [Finite Seed] [Nonempty Seed]
  [AddCommGroup G] (M : Traces.Model) {Z : V →+ G} {z : ι → Seed → G} {Y : M.Point V}

omit [DecidableEq ι] [Fintype ι] [Finite V] [Finite Seed] [Nonempty Seed] in
theorem absorbs_of_mem_range (h : ∀ i s, z i s ∈ Z.range) : Absorbs Z z := fun i s =>
  let ⟨ψ, e⟩ := h i s
  ⟨.addRight ψ, fun v => by simp [e]⟩

theorem inner_shifted_erase_le (range : ∀ i s, z i s ∈ Z.range) {t : Finset ι} {i : ι} (hi : i ∈ t) {q : ℕ} (hq : q.Prime)
    {c δ σ e d : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (height : M.HeightLE Y (c * δ)) {good : M.Place q → Prop} [DecidablePred good]
    {ψ : M.Place q → Seed → V} {Y' : M.Place q → M.Point V} (share : σ ≤ 𝔼 v, if good v then 1 else 0)
    (image : ∀ v, good v → ∀ s, Z (ψ v s) = z i s)
    (unseen : ∀ v, -e ≤ ⟪M.noise (kept i fun s => .addRight (ψ v s)), M.sum (Y' v) 0⟫)
    (near : 𝔼 v, (M.atDepth v δ).dis Y (Y' v) ≤ d) :
    ⟪M.sum Y 0, M.info (shifted Z z (t.erase i))⟫ ≤ ⟪M.sum Y 0, M.info (shifted Z z t)⟫ +
      (log (Nat.card Seed) / 2 + e + (2 * c + √(log (Nat.card Seed)) * d) / σ) := by
  set L := log (Nat.card Seed)
  set F := ⟪M.sum Y 0, M.info (shifted Z z t)⟫
  set F' := ⟪M.sum Y 0, M.info (shifted Z z (t.erase i))⟫
  let excess (v : M.Place q) := (M.atDepth v δ).pair (M.sum Y 0) (M.info (shifted Z z t)) - F
  have nonneg (v) : 0 ≤ excess v := sub_nonneg.2 (Points.Pairing.inner_le_pair ..)
  have mean : 𝔼 v, excess v ≤ 2 * c := by
    have h := M.liouville (s := {q}) (by simpa) hδ (M.height_sum height M.height_zero) (M.height_info (shifted Z z t))
    have e : 𝔼 v, excess v = 𝔼 v : M.Place q, (M.atDepth v δ).pair (M.sum Y 0) (M.info (shifted Z z t)) - F := by
      simp only [excess, expect_sub_distrib, Fintype.expect_const]
    rw [sum_singleton, ← e, mul_zero, sqrt_zero, mul_zero, add_zero, add_zero, mul_comm c] at h
    have two : log 2 ≤ log q := log_le_log two_pos (mod_cast hq.two_le)
    nlinarith [le_of_mul_le_mul_left h hδ, log_two_gt_d9, expect_nonneg (s := univ) fun v _ => nonneg v]
  have key (v) : max (F' - F - L / 2 - e) 0 * (if good v then 1 else 0) ≤ excess v + √L * (M.atDepth v δ).dis Y (Y' v) := by
    have pos := add_nonneg (nonneg v) (mul_nonneg (sqrt_nonneg L) ((M.atDepth v δ).inducedDist_nonneg Y (Y' v)))
    split_ifs with hv
    swap; · simpa
    have step := pair_noise_add_le M (absorbs_of_mem_range range) (isUniform_addMonoidHom Z) hi
      (τ := fun s => .addRight (ψ v s)) (fun s x => by simp [image v hv]) v δ Y
    have norm := norm_noise_kept_sq M i fun s => Equiv.addRight (ψ v s)
    have test := unseen v
    generalize M.noise (kept i fun s => Equiv.addRight (ψ v s)) = w at step norm test
    have move := (abs_le.1 ((M.atDepth v δ).abs_pair_sub_le_norm_mul_pairingDist w (M.sum Y 0) (M.sum (Y' v) 0))).1
    rw [Points.Pairing.dis_sum_sum_left, ← sqrt_sq (EuclideanCone.norm_nonneg w), norm] at move
    rw [mul_one]
    refine max_le ?_ pos
    simp only [excess]
    linarith [(M.atDepth v δ).inner_le_pair w (M.sum (Y' v) 0), (M.atDepth v δ).pair_le_pair_add (M.sum Y 0) w]
  have total := expect_le_expect (s := univ) fun v _ => key v
  rw [← mul_expect, expect_add_distrib, ← mul_expect] at total
  have : max (F' - F - L / 2 - e) 0 ≤ (2 * c + √L * d) / σ := by
    rw [le_div_iff₀ hσ]
    grw [share, total, mean, near]
  linarith [le_max_left (F' - F - L / 2 - e) 0]

theorem card_mul_le_dist_sq {ℓ a k : ℕ} (hℓ : ℓ.Prime) (card : Nat.card V = ℓ ^ a) (seeds : Nat.card Seed = ℓ ^ k)
    (range : ∀ i s, z i s ∈ Z.range) (independent : Injective fun s : ι → Seed => ∑ i, z i (s i))
    (step : ∀ (t : Finset ι), ∀ i ∈ t, ⟪M.sum Y 0, M.info (shifted Z z (t.erase i))⟫ ≤
      ⟪M.sum Y 0, M.info (shifted Z z t)⟫ + 3 / 4 * log (Nat.card Seed)) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    Fintype.card ι * log (Nat.card Seed) ≤ 64 * dist (M.whole V) Y ^ 2 + 8 * Hash.error ℓ (log (Nat.card V)) Λ := by
  have uniform (t) : IsUniform (shifted Z z t) :=
    ((absorbs_of_mem_range range).isIndependent (isUniform_addMonoidHom Z) t isUniform_id).left
  have all (t : Finset ι) : ⟪M.sum Y 0, M.info (shifted Z z ∅)⟫ ≤
      ⟪M.sum Y 0, M.info (shifted Z z t)⟫ + 3 / 4 * (#t * log (Nat.card Seed)) := by
    induction t using Finset.induction with
    | empty => simp
    | insert i t hi ih =>
      have := step _ i (mem_insert_self i t)
      rw [erase_insert hi] at this
      rw [card_insert_of_notMem hi]; push_cast; linarith
  specialize all univ
  have total : Fintype.card ι * log (Nat.card Seed) = log (Nat.card (ι → Seed)) := by simp [Nat.card_fun]
  rw [card_univ, total, EuclideanCone.inner_comm (M.sum Y 0), EuclideanCone.inner_comm (M.sum Y 0)] at all
  rw [total]
  have empty : shifted Z z ∅ = fun x => Z x.1 := by ext; simp [shifted]
  have small : logRange (shifted Z z univ) ≤ logRange Z :=
    logRange_le_log_ncard (Set.finite_range Z) fun x => Z.range.add_mem ⟨_, rfl⟩ (sum_mem fun i _ => range i _)
  have seen : ⟪M.info (shifted Z z ∅), M.info Prod.fst⟫ = logRange Z := by
    rw [M.inner_info_of_factorsThrough (uniform _) isUniform_fst (by rw [empty]; exact fun _ _ => congrArg Z), empty,
      logRange_comp Prod.fst_surjective]
  have hidden := M.noise_inner_info_infoSubWhole_le (i := a + k * Nat.card ι) (c := log (Nat.card (ι → Seed))) hℓ
    (by rw [Nat.card_prod, Nat.card_fun, card, seeds, pow_add, pow_mul]) (uniform univ) isUniform_fst hΛ fun x => by
      have pos : (0 : ℝ) < Nat.card (ι → Seed) := mod_cast Nat.card_pos
      have e : {y : V × (ι → Seed) // y.1 = x.1} ≃ (ι → Seed) :=
        ⟨fun y => y.1.2, fun s => ⟨(x.1, s), rfl⟩, fun y => Subtype.ext (Prod.ext y.2.symm rfl), fun _ => rfl⟩
      rw [Nat.card_congr e, exp_neg, exp_log pos, inv_mul_cancel₀ pos.ne', Nat.cast_le_one,
        Finite.card_le_one_iff_subsingleton]
      exact ⟨fun ⟨y, h₁, h₂⟩ ⟨y', h₁', h₂'⟩ => Subtype.ext (Prod.ext (h₁.trans h₁'.symm)
        (independent (by simpa [shifted, h₁, h₁'] using h₂.trans h₂'.symm)))⟩
  rw [M.noise_inner_infoSubWhole_right, M.mass_info (uniform _)] at hidden
  have error : Hash.error ℓ (logRange (shifted Z z univ)) Λ ≤ Hash.error ℓ (log (Nat.card V)) Λ := by
    unfold Hash.error
    grw [small, logRange_le_log_card]
  have near := M.dist_info_sq_le (uniform ∅) (uniform univ) Prod.snd fun x y e => by simp [shifted, e]
  rw [logRange_of_surjective Prod.snd_surjective] at near
  have four := M.innerPairing.four_points_dist (M.info (shifted Z z ∅)) (M.info (shifted Z z univ)) (M.sum (M.whole V) 0)
    (M.sum Y 0)
  rw [M.dist_sum_left, ← M.info_fst] at four
  simp only [Points.innerPairing_pair] at four
  nlinarith [sq_nonneg (dist (M.info (shifted Z z ∅)) (M.info (shifted Z z univ)) - 16 * dist (M.whole V) Y)]

end FontaineMazurTheory.Character
