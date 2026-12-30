import Gln.Motives.AbelianVarieties.Shtukas.Count.DitheredReadings
import Gln.Motives.AbelianVarieties.Shtukas.Chart.BetaFlags
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Count
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Real Equiv

theorem ncard_le_of_equiv {Ω A E : Type} [Finite A] [Finite E] (e : Ω ≃ A × E) (P : A → Set E) {η : ℝ}
    (h : ∀ a, ((P a).ncard : ℝ) ≤ η * Nat.card E) {s : Set Ω} (k : ∀ x ∈ s, (e x).2 ∈ P (e x).1) :
    (s.ncard : ℝ) ≤ η * Nat.card Ω := by
  have := Fintype.ofFinite A
  have l := Nat.card_le_card_of_injective (fun x : s => (⟨(e x).1, (e x).2, k x x.2⟩ : Σ a, P a)) fun x y h =>
    Subtype.ext (e.injective (congrArg (fun z : Σ a, P a => (z.1, z.2.1)) h))
  rw [Nat.card_sigma] at l
  simp only [Nat.card_coe_set_eq] at l
  grw [l, Nat.cast_sum, Finset.sum_le_sum fun a _ => h a]
  simp [Nat.card_congr e, mul_left_comm]

theorem val_div {N A G : ℕ} [NeZero N] (h : N = A * G) (w : ℤ) : (((w : ZMod N).val / A : ℕ) : ℤ) = w / A % G := by
  have A0 : (0 : ℤ) < A := Nat.cast_pos.2 (Nat.pos_of_ne_zero fun e => NeZero.ne N (by simp [h, e]))
  rw [Int.natCast_div, ZMod.val_intCast, h, Nat.cast_mul, Int.emod_def, Int.emod_def, mul_assoc,
    Int.sub_mul_ediv_left _ _ A0.ne', Int.ediv_ediv_of_nonneg A0.le]

theorem exists_dither {X ι : Type} [AddCommGroup X] [Fintype ι] {N B : ℕ} [NeZero N] [NeZero B]
    (e : X ≃+ (ι → ZMod N)) {A G : ι → ℕ} (h : ∀ j, N = A j * G j) {η K : ℝ} (hη : Fintype.card ι ≤ η * B)
    (hK : ((∏ j, G j * B ^ 2 : ℕ) : ℝ) ≤ exp K) :
    Nonempty (Dither (Setoid.ker fun x j => (e x j).val / A j) B η (5 ^ Fintype.card ι) K) := by
  classical
  have this (j) : NeZero (A j) := ⟨fun k => NeZero.ne N (by simp [h j, k])⟩
  have : Finite X := .of_equiv _ e.symm.toEquiv
  have A0 (j) := NeZero.pos (A j)
  have B0 := NeZero.pos B
  let D (j) := A j / B ^ 2 + 1
  let c (f : ι → ℕ) : X := e.symm fun j => f j
  refine ⟨{
    E := ∀ j, ZMod (A j)
    v z := c fun j => (z j).val
    rounding₂ x := c fun j => D j * ((e x j).val / D j)
    turn x b := .subRight fun j => (b * ((e x j).val % D j) : ℕ)
    reading := ?_
    bad x b := ?_
    count := le_trans (Nat.cast_le.2 ?_) hK
    ncardClassesLe₂ y := ?_ }⟩
  · let f (x : X) (j) : Fin (G j) := ⟨(e x j).val / A j, Nat.div_lt_of_lt_mul ((ZMod.val_lt _).trans_eq (h j))⟩
    let g (x : X) (j) : Fin (A j) := ⟨(e x j).val % A j, Nat.mod_lt _ (A0 j)⟩
    have := (isChart_pair (f := f) (g := g) (Function.Injective.bijective_of_nat_card_le (fun x y k => ?_) ?_)).isReading 0
    · change IsEquipartitionReading₂ (Setoid.ker f) at this
      convert this using 1
      exact Setoid.ext fun x y => by simp [Setoid.ker_def, f, funext_iff]
    · simp only [Prod.mk.injEq, funext_iff, f, g, Fin.mk.injEq] at k
      exact e.injective (funext fun j => ZMod.val_injective _ (Nat.ext_div_mod (k.1 j) (k.2 j)))
    · simp [Nat.card_congr e.toEquiv, ← Finset.prod_mul_distrib, mul_comm (G _), ← h]
  · let r (j) := b * ((e x j).val % D j)
    have one (j) : ({z : ∀ j, ZMod (A j) | (z j).val < r j}.ncard : ℝ) ≤ (B : ℝ)⁻¹ * Nat.card (∀ j, ZMod (A j)) := by
      refine ncard_le_of_equiv ((piSplitAt j _).trans (.prodComm _ _)) (fun _ => {z : ZMod (A j) | z.val < r j}) (fun _ => ?_)
        fun _ m => m
      have a : {z : ZMod (A j) | z.val < r j}.ncard ≤ r j := by
        simpa using Set.ncard_le_ncard_of_injOn (s := {z : ZMod (A j) | z.val < r j}) (t := Set.Iio (r j)) ZMod.val
          (fun _ m => m) (ZMod.val_injective _).injOn
      have l : B * r j ≤ A j := le_trans (by
        rw [sq, mul_assoc, ← sq]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul b.2.le (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _)))))
        (Nat.mul_div_le (A j) (B ^ 2))
      rw [Nat.card_zmod, le_inv_mul_iff₀ (by positivity)]
      exact_mod_cast (Nat.mul_le_mul_left _ a).trans l
    refine le_trans (Nat.cast_le.2 ((Set.ncard_le_ncard fun z m => ?_).trans
      (Set.ncard_iUnion_le_of_fintype fun j => {z : ∀ j, ZMod (A j) | (z j).val < r j}))) ?_
    · by_contra k
      simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_lt] at k
      refine m (e.injective (funext fun j => ?_))
      have v : (z j - (r j : ℕ)).val = (z j).val - r j := by
        have := ZMod.val_cast_of_lt ((k j).trans_lt (ZMod.val_lt _))
        rw [ZMod.val_sub (by rw [this]; exact k j), this]
      have w := congrArg (Nat.cast (R := ZMod N)) (Nat.div_add_mod (e x j).val (D j))
      rw [ZMod.natCast_zmod_val] at w
      simp only [map_add, map_nsmul, c, AddEquiv.apply_symm_apply, Pi.add_apply, Pi.smul_apply, subRight_apply,
        Pi.sub_apply]
      rw [v, Nat.cast_sub (k j)]
      simp only [r, nsmul_eq_mul, Nat.cast_mul, Nat.cast_add] at w ⊢
      linear_combination -(b.1 : ZMod N) * w
    · grw [Nat.cast_sum, Finset.sum_le_sum fun j _ => one j]
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, Finset.card_univ]
      gcongr
      rwa [mul_inv_le_iff₀ (by positivity)]
  · refine ((Set.ncard_le_ncard ?_).trans (Set.ncard_image_le (s := Set.univ)
      (f := fun z : ∀ j, Fin (G j * B ^ 2) => c fun j => D j * z j))).trans (by simp [Set.ncard_univ])
    rintro _ ⟨x, rfl⟩
    refine ⟨fun j => ⟨(e x j).val / D j, Nat.div_lt_of_lt_mul ((ZMod.val_lt _).trans_le ((h j).le.trans ?_))⟩, trivial, rfl⟩
    have : A j < B ^ 2 * D j := Nat.lt_mul_div_succ _ (by positivity)
    nlinarith
  · refine ((Set.ncard_le_ncard ?_).trans (Set.ncard_image_le (s := Set.univ) (f := fun z : ι → Fin 5 =>
      Quotient.mk _ (e.symm fun j => ((e y j).val + (z j - 2) * A j : ℤ))))).trans (by simp [Set.ncard_univ])
    rintro _ ⟨_, ⟨a, a', u, u', k, rfl⟩, rfl⟩
    let w (j) : ℤ := (e y j).val + ((e a j).val - (e a' j).val) + ((u j).val - (u' j).val)
    have this (j) : ∃ z : Fin 5, ((e y j).val / A j : ℤ) + (z - 2) = w j / A j := by
      have p : (0 : ℤ) < A j := Nat.cast_pos.2 (A0 j)
      have k : (e a j).val / A j = (e a' j).val / A j := congrFun k j
      have := Nat.div_add_mod (e a j).val (A j)
      have := k ▸ Nat.div_add_mod (e a' j).val (A j)
      have := Nat.mod_lt (e a j).val (A0 j)
      have := Nat.mod_lt (e a' j).val (A0 j)
      have := ZMod.val_lt (u j)
      have := ZMod.val_lt (u' j)
      have l := Int.ediv_le_ediv p (show (e y j).val + -2 * (A j : ℤ) ≤ w j by simp only [w]; omega)
      have r := Int.ediv_le_ediv p (show w j ≤ (e y j).val + 2 * (A j : ℤ) by simp only [w]; omega)
      rw [Int.add_mul_ediv_right _ _ p.ne'] at l r
      generalize ((e y j).val / A j : ℤ) = s at l r
      generalize w j / A j = t at l r
      exact ⟨⟨(t - s + 2).toNat, by omega⟩, by dsimp only; omega⟩
    choose z hz using this
    refine ⟨z, trivial, Quotient.sound (funext fun j => Int.natCast_inj.1 ?_)⟩
    have : e (y + (a - a') + ((c fun j => (u j).val) - c fun j => (u' j).val)) j = (w j : ℤ) := by simp [c, w]
    dsimp only
    rw [this, AddEquiv.apply_symm_apply, val_div (h j), val_div (h j),
      Int.add_mul_ediv_right _ _ (Nat.cast_ne_zero.2 (A0 j).ne'), hz]

variable {R : Type} [CommRing R] [Adic R] {n b : ℕ}

theorem dither_cell {X ι : Type} [AddCommGroup X] [Fintype ι] (e : X ≃+ (ι → Res R R n)) {t : ι → ℕ} (ht : ∀ j, t j ≤ n)
    {η : ℝ} (hη : Fintype.card ι ≤ η * (Adic.L R ^ b : ℕ)) :
    Nonempty (Dither (cell e t) (Adic.L R ^ b) η (5 ^ Fintype.card ι) (∑ j, (n - t j + 2 * b) * log (Adic.L R))) := by
  simp only [cell, Res.val_eq]
  refine exists_dither (e.trans (.piCongrRight fun _ => Res.zmod R n)) (A := fun j => Adic.L R ^ t j)
    (G := fun j => Adic.L R ^ (n - t j)) (fun j => (pow_mul_pow_sub _ (ht j)).symm) hη (le_of_eq ?_)
  rw [exp_sum, Nat.cast_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [show (n - t j + 2 * b : ℝ) = (n - t j + 2 * b : ℕ) by push_cast [ht j]; rfl, exp_nat_mul,
    exp_log (Adic.pos_real R)]
  push_cast; ring

theorem exists_digits (S : System) (hS : S.Exact) (h : b ≤ n) {u : ℝ} (hu : 0 ≤ u) :
    ∃ e : Fin (Adic.L R ^ (n - b)) × Fin (Adic.L R ^ b) ≃ Res R R n,
      (∀ z, e z = (Adic.L R ^ b * z.1 + z.2) • Submodule.Quotient.mk 1) ∧
      ((u : ℝ) • S.β R n b) = S.move e (S.oplus 0 (S.whole _ (-u))) := by
  let e := (finProdFinEquiv.trans (finCongr (pow_sub_mul_pow (Adic.L R) h))).trans (Res.fin R n).symm
  have v (z) : Res.val (e z) = z.2 + Adic.L R ^ b * z.1 := congrArg Fin.val ((Res.fin R n).apply_symm_apply _)
  refine ⟨e, fun z => ?_, ?_⟩
  · rw [add_comm, ← v, ← Submodule.Quotient.mk_smul, nsmul_one]
    exact (Res.mk_val _).symm
  have : S.read (Setoid.ker fun x : Res R R n => Res.val x / Adic.L R ^ b) = S.move e (S.oplus (S.read ⊥) (S.read ⊤)) := by
    rw [S.oplus_read isReading_bot isReading_top, S.move_read _ (isReading_bot.prod isReading_top)]
    refine congrArg _ (Setoid.ext (e.surjective.forall₂.2 fun x y => ?_))
    simp only [Setoid.ker_def, v, Nat.add_mul_div_left _ _ (NeZero.pos (Adic.L R ^ b)), Nat.div_eq_of_lt (Fin.is_lt _),
      Setoid.comap_rel, symm_apply_apply]
    change _ ↔ x.1 = y.1 ∧ True
    simp [Fin.ext_iff]
  rw [System.beta_eq_read_add_whole R, this, ← S.move_whole _ e, ← S.move_add₃, ← S.move_dil, ← S.oplus_whole, S.oplus_add_oplus₃ _ _ _ _ hS]
  simp [S.whole_add_whole₂, S.dil_oplus, S.dil_whole _ hu]

end ShtukaTheory.Count
