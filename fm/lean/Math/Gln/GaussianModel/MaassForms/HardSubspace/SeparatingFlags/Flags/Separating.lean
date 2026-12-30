import Gln.GaussianModel.MaassForms.HardSubspace.SeparatingFlags.Defs
import Gln.GaussianModel.MaassForms.HardSubspace.SeparatingFlags.Flags.FourthMoment
import Gln.GaussianModel.MaassForms.HardSubspace.SeparatingFlags.Flags.PartialBitMatrices

noncomputable section
namespace Maass.HardSubspace₂.SeparatingFlags₂.Flags
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Scales Function Set Filter
variable {L : Lin} {N : ℕ} {c : ℝ}

section
variable [Ranked L]

theorem exists_regular {P : Class L} (h : NoExpanders P) : ∃ c > (0 : ℝ), ∀ (N J : ℕ) (g : Fin J → Bool → Mat (Bits (2 ^ N)) (Bits (2 ^ N))),
    ∃ y : SubspaceFlag₂ L (Bits (2 ^ N)), (∀ t, P (y t)) ∧ Scales.Bounded y ∧ Condition.Semistable y ∧ c * √2 ^ N ≤ exchangeDisplacement y univ ∧ Regular y 40 ∧
      ∀ j b, Scales.Lowers y (g j b) (3 * Real.log (2 * J)) := by
  obtain ⟨c, p, h⟩ := h
  refine ⟨c, p, fun N J g => ?_⟩
  let r (i : ℕ) : Mat (Bits (2 ^ N)) _ := if i < 4 then unit (i % 2 = 1) (i / 2 = 1) else .pull (· ∘ blockSwap (2 ^ (i - 4)) (2 ^ (i - 4)))
  let s (i : ℕ) := if h : i / 2 < J then g ⟨_, h⟩ (i % 2 = 1) else 1
  obtain ⟨b, y, m, f⟩ := h ⟨2 ^ N, 2 * 2 ^ N + 8 + 4 * J, N.two_pow_pos, fun t => if t.1 % 2 = 0 then r (t / 2) else s (t / 2)⟩
  have u (i : ℕ) (l : i < 2 ^ N + 4) : Scales.Lowers y (r i) (4 * i + 1) := by
    refine Scales.Lowers.mono (l := Real.log (2 * (2 * i + 1))) ?_ (by grw [Real.log_le_sub_one_of_pos (by positivity)]; linarith)
    change SeparatingFlags₂.Lowers _ _ _; simpa using f.lowers ⟨2 * i, by dsimp only; omega⟩
  have v (i : ℕ) (l : i < 2 * J) : SeparatingFlags₂.Lowers (s i) y (Real.log (2 * (2 * i + 1 + 1))) := by
    simpa [show (2 * i + 1) / 2 = i by omega] using f.lowers ⟨2 * i + 1, by dsimp only; omega⟩
  have st : Condition.Semistable y := .of_unit (le_antisymm (by simpa using f.semistable ⊤) (by simpa using f.mean)) f.semistable
  have sc := GaussianFoundations.Flag.lawSupportedIn_Icc_iff.1 f.lawSupportedInIcc₂
  refine ⟨y, m, ⟨b + 1, top_unique (sc.1.ge.trans (y.antitone (by simp))), sc.2 _ (by simp)⟩, st, ?_, ⟨by simp, fun a b => ?_, fun i l => ?_⟩, fun j b => ?_⟩
  · have := f.norm.trans (norm_le_whole st)
    rw [show whole y = exchangeDisplacement y univ from (congrArg measureRootMeanSquare (ex_univ y)).symm] at this
    exact le_of_sq_le_sq (by rw [mul_pow, pow_right_comm]; simpa using this) (measureRootMeanSquare_nonneg _)
  · convert (u (a.toNat + 2 * b.toNat) (by linarith [a.toNat_le, b.toNat_le, N.two_pow_pos])).mono (m := 40) ?_ <;> cases a <;> cases b <;> norm_num [r]
  · convert (u (i + 4) (by have := i.lt_two_pow_self; omega)).mono ?_
    · simp [r]
    grw [← pow_succ', Real.log_pow, ← Real.log_two_gt_d9]; push_cast; linarith [i.cast_nonneg (α := ℝ)]
  · have l : 2 * j + b.toNat < 2 * J := by have := b.toNat_le; omega
    convert Scales.Lowers.mono (v _ l) ?_
    · cases b <;> simp [s, show (2 * j.1 + 1) / 2 = j by omega]
    rw [← Nat.cast_three, ← Real.log_pow]; gcongr; norm_cast; linarith [Nat.le_self_pow three_ne_zero J]

variable {y : SubspaceFlag₂ L (Bits (2 ^ (N + 1)))}

theorem Regular.disp_block_le_sqrt (r : Regular y 40) {k : ℕ} (l : k ≤ 2 ^ N) : exchangeDisplacement y (block 0 k) ≤ 5000 * √k := by
  obtain rfl | p := eq_or_ne k 0
  · rw [show block 0 0 = (∅ : Set (Fin (2 ^ (N + 1)))) by grind, disp_empty_eq_zero]; simp
  have a := Nat.pow_log_le_self 2 p
  have b := Nat.lt_pow_succ_log_self one_lt_two k
  have : √2 ^ Nat.log 2 k ≤ √k := Real.le_sqrt_of_sq_le (by rw [pow_right_comm, Real.sq_sqrt zero_le_two]; exact mod_cast a)
  grw [disp_le_two_mul_of_subset y (T := block 0 (2 ^ (Nat.log 2 k + 1))) (by grind), r.upper (by omega), pow_succ, this, Real.sqrt_two_lt_three_halves]
  linarith [Real.sqrt_nonneg k]

def lastBitsEmbedding (N : ℕ) : Fin (2 ^ N) ↪ Fin (2 ^ (N + 1)) := ⟨fun a => ⟨2 ^ N + a, by omega⟩, fun _ _ => by grind⟩

@[grind =] theorem val_eq_two_pow_add (a) : (lastBitsEmbedding N a).1 = 2 ^ N + a := rfl

theorem Regular.le_disp_range_add_of_regular (r : Regular y 40) (h : c * √2 ^ (N + 1) ≤ exchangeDisplacement y univ) : c * √2 ^ N ≤ exchangeDisplacement y (range (lastBitsEmbedding N)) + 160 * (N + 1) := by
  have a := disp_block_le_add_sum_halves y N.le_succ le_rfl
  have b := disp_le_add_rms_gap y (y.map (push (blockSwap (2 ^ N) (2 ^ N)))) (block 0 (2 ^ N))
  have e := (r.close (Nat.pow_lt_pow_succ one_lt_two)).rms_gap_le
  rw [show block 0 (2 ^ N.succ) = (univ : Set (Fin (2 ^ (N + 1)))) by grind, Nat.Ico_succ_singleton, Finset.sum_singleton, ← mul_div_assoc, ← add_div, halves] at a
  replace a := (le_div_iff₀ (by positivity)).1 (((le_div_iff₀ (by positivity)).2 h).trans a)
  rw [exchangeDisplacement.eq_1 (y.map _), ex_push, rootMeanSquare_comm y, show blockSwap (2 ^ N) (2 ^ N) ⁻¹' block 0 (2 ^ N) = range (lastBitsEmbedding N) from ?_] at b
  · linarith
  clear a b e h r; ext p
  exact ⟨fun m => ⟨⟨p - 2 ^ N, by omega⟩, Fin.ext (by grind [swapNat])⟩, by rintro ⟨a, rfl⟩; grind [swapNat]⟩

def places {k} (l : k ≤ 2 ^ N) : Fin k ⊕ Fin (2 ^ N) ↪ Fin (2 ^ (N + 1)) :=
  ⟨Sum.elim (Fin.castLE (by omega)) (lastBitsEmbedding N), (Fin.castLE_injective _).sumElim (lastBitsEmbedding N).injective fun a b => Fin.ne_of_val_ne (by rw [val_eq_two_pow_add, Fin.val_castLE]; omega)⟩

end

theorem hasSeparatingFlags [Tensor L] [Complete L] [IsAddTorsionFree L.M] {k : SubField L} (packs : k.HasPackings) (h : NoExpanders k.toClass) :
    HasSeparatingFlags k.toClass := by
  obtain ⟨c, p, h⟩ := exists_regular h
  obtain ⟨A, q, hA⟩ : ∃ A > (0 : ℝ), A * c = 16 * 44000 ^ 2 := ⟨_, by positivity, div_mul_cancel₀ _ p.ne'⟩
  obtain ⟨j₀, large⟩ := eventually_atTop.1 <| (eventually_ge_atTop 1).and <|
    (tendsto_pow_const_div_const_pow_of_one_lt 1 Real.one_lt_sqrt_two).eventually_le_const (show 0 < c / 640 by positivity)
  refine ⟨max (4 * A / c) (max (10000 / A) 2), by positivity, j₀, fun ⟨N, J, n, g⟩ l inj => ?_⟩
  dsimp only at l inj ⊢
  choose f u using fun j => exists_undoes L (inj j)
  obtain ⟨z, m, b, s, far, r, low⟩ := h (N + 1) J fun j b => if l : n j ≤ 2 ^ N then onBits (places l) (if b then f j else g j) else 1
  have root : √(2 ^ N) = √2 ^ N := (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2 (by rw [pow_right_comm]; simp)
  have K : 0 < A * √2 ^ N := by positivity
  obtain ⟨y, m, sc, e⟩ := exists_pack packs (Y := front (lastBitsEmbedding N) ((A * √2 ^ N)⁻¹ • cut (A * √2 ^ N) z))
    (fun t => k.toClass.reindex (k.toClass.left (k.toClass.reindex (k.toClass.left
      ((GaussianFoundations.Flag.In.comp m (GaussianFoundations.Flag.isLat_class k.toClass) _).smul (GaussianFoundations.Flag.isLat_class k.toClass) _ t))))) (((lawSupportedIn_inv_smul_cut K z).map _).map _)
  replace e {κ : Type} [Finite κ] {g : Mat (κ × _) _} (h : Injects L g) := (e h).trans (c := moves (front (lastBitsEmbedding N) (cut (A * √2 ^ N) z)) h / (A * √2 ^ N)) <| by
    simp only [moves, front, GaussianFoundations.Flag.map_smul, rootMeanSquare_gap, GaussianFoundations.Flag.d2_smul _ _ (inv_pos.2 K).le]; ring
  refine ⟨y, m, sc, ?_, fun j => ⟨(y.map (repeats _)).map (u j).injects.map, fun _ => rfl, ?_⟩⟩
  · have := r.fourth b le_rfl
    rw [show block 0 (2 ^ (N + 1)) = (univ : Set (Fin (2 ^ (N + 1)))) by ext; simp, ex_univ] at this
    have near : measureRootMeanSquare (gap z (cut (A * √2 ^ N) z)) ≤ c / 8 * √2 ^ N :=
      (rms_gap_cut_le_of_fourth_moment b ((fourth_le_gap s b).trans (mul_le_mul_of_nonneg_left this (by positivity))) K).trans_eq <| by
        rw [div_eq_iff K.ne', pow_succ _ N]; linear_combination (√2 ^ N) ^ 2 * (44000 ^ 2 * Real.sq_sqrt zero_le_two - hA / 8)
    have i : Injects L (.pull (Prod.swap : Bits (2 ^ N) × _ → _)) := (unimodular_swap L.M).1
    replace e := e i
    rw [rootMeanSquare_gap, moves_swap] at e; refine le_of_le_of_eq ?_ e.symm
    grw [← le_max_left, le_div_iff₀ K, show (4 * A / c)⁻¹ * (A * √2 ^ N) = c / 4 * √2 ^ N by field_simp]
    linarith [r.le_disp_range_add_of_regular far, disp_le_add_rms_gap z (cut (A * √2 ^ N) z) (range (lastBitsEmbedding N)), (div_le_iff₀ (by positivity)).1 (large N l).2,
      (Nat.one_le_cast (α := ℝ)).2 (large N l).1]
  have lg : 0 ≤ Real.log (2 * J) := mod_cast Real.log_natCast_nonneg (2 * J)
  rw [show (2 ^ (n j + 2 ^ N) : ℝ) = Nat.card (Bits (n j) × Bits (2 ^ N)) by simp [pow_add], ← rootMeanSquare_gap]
  grw [← le_max_right]
  by_cases! o : n j ≤ 2 ^ N
  · have a := moves_le (s := lastBitsEmbedding N) (e := places o) (y := z) (w := 3 * Real.log (2 * J)) (fun _ => rfl) (u j) (by simpa [o] using low j false) (by simpa [o] using low j true)
    rw [show (range fun b => places o (.inl b)) = block 0 (n j) from (Fin.range_castLE (by omega : n j ≤ 2 ^ (N + 1))).trans (by ext; simp)] at a
    have : moves (front (lastBitsEmbedding N) (cut (A * √2 ^ N) z)) (u j).injects ≤ moves (front (lastBitsEmbedding N) z) (u j).injects := by
      simp only [moves, front, cut, GaussianFoundations.Flag.map_comp]; exact rms_gap_cut_cut_le ..
    grw [e, this, a, r.disp_block_le_sqrt o, ← le_max_left, root, ← div_div, div_mul_eq_mul_div]; gcongr ?_ / _ / _; linarith
  · have close {ι : Type} [Finite ι] {a b : SubspaceFlag₂ L ι} (u : a.LawSupportedIn (Icc (-1) 1)) (v : b.LawSupportedIn (Icc (-1) 1)) t : a t ≤ b (t - 2) := by
      rw [GaussianFoundations.Flag.lawSupportedIn_Icc_iff] at u v
      obtain l | l := le_or_gt t 1
      exacts [le_top.trans (v.1.ge.trans (b.antitone (by linarith))), by simp [u.2 t l]]
    refine (Close.rms_gap_le fun t => ⟨close (sc.map _) ((sc.map _).map _) t, close ((sc.map _).map _) (sc.map _) t⟩).trans ?_
    grw [← le_max_right, ← lg, add_zero, le_div_iff₀ (by positivity)]; gcongr; exact mod_cast o.le

end Maass.HardSubspace₂.SeparatingFlags₂.Flags
