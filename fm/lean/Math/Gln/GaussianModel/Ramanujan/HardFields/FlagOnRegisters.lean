import Gln.GaussianModel.Ramanujan.HardFields.SumOfCopies
import Gln.GaussianModel.Ramanujan.HardFields.WitnessWordsFlag
import Gln.GaussianModel.MaassForms.HardSubspace.SeparatingFlags.Lists.LogarithmicDescent

noncomputable section

namespace RamanujanBound.HardFields

open GaussianFoundations Lin.Sub Maass.HardSubspace₂.Scales Filter
open Maass.HardSubspace₂ (Letters Obeys Bits)
open Maass.HardSubspace₂.Copies (ofMatrix)
open scoped symmDiff

variable {L : Lin} [Ranked L] {ι R : Type} {p M k n : ℕ} {w : ℝ}

def Witnesses (p : ℕ) : Prop :=
  ∃ c > (0 : ℝ), ∃ᶠ n : ℕ in atTop, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (q : ℕ) (𝓛 : Finset (Matrix ι ι ℤ)),
    Fintype.card ι = 2 ^ q → n ≤ q → q ≤ 2 * n → (𝓛.card : ℝ) ≤ 2 ^ (c * √n) → HasWitness p c 𝓛

def alphabet (s : ℕ → Mat ι ι) : Letters ι := .range fun t => (entries (s t), t + 3)

def flips (t : ℕ) (I : Finset (Fin M)) : Fin M × Bits k × Fin n ↪ Fin M × Bits k × Fin n :=
  ⟨fun p => (p.1, fun u => p.2.1 u ^^ (p.1 ∈ I ∧ u.1 = t), p.2.2), Function.Involutive.injective fun _ => by simp⟩

theorem flips_apply (t) (I : Finset (Fin M)) (p : _ × Bits k × Fin n) : flips t I p = (p.1, fun u => p.2.1 u ^^ (p.1 ∈ I ∧ u.1 = t), p.2.2) := rfl

theorem descend {y : SubspaceFlag₂ L (Fin M × Bits k × Fin n → Bool)} (h : ∀ (t : ℕ) s, Lowers y (.pull (· ∘ flips t {s})) (t + 3)) :
    whole y / √2 ^ k ≤ exchangeDisplacement y {p | p.2.1 = fun _ => false} + 90 * √M := by
  have enflo (t : ℕ) (I : Finset (Fin M)) : measureRootMeanSquare (gap (y.map (push (flips t I))) y) ^ 2 ≤ I.card * (t + 3) ^ 2 := by
    let Y (I : Finset (Fin M)) := y.map (push (flips t I))
    have zero : Y ∅ = y := by
      refine Eq.trans ?_ (map_push_refl y); simp only [Y]; congr 2; ext1; simp [flips_apply]
    have move I J : (Y I).map (push (flips t J)) = Y (I ∆ J) := by
      simp only [Y, map_push]; congr 2; ext1; simp [flips_apply, Finset.mem_symmDiff]; grind
    have d I J : gap (Y I) (Y J) = gap (Y (I ∆ J)) y := by rw [← gap_push _ _ (flips t J), move, move, symmDiff_self, ← zero]; rfl
    induction I using Finset.induction with
    | empty => change measureRootMeanSquare (gap (Y ∅) y) ^ 2 ≤ _; simp [zero, rootMeanSquare_gap]
    | insert s I m ih =>
      have i : Function.Involutive (flips (k := k) (n := n) t {s}) := fun _ => by simp [flips_apply]
      have one := pow_le_pow_left₀ (measureRootMeanSquare_nonneg _) (close_of_le i fun u v m => (mem_push_equiv (e := i.toPerm)).2 (by simpa using h t s u v m)).rms_gap_le 2
      have := rootMeanSquare_quadrilateral (Y (I ∆ {s})) (Y I) (Y ∅) (Y {s})
      simp only [d, symmDiff_symmDiff_self', symmDiff_comm {s}, symmDiff_symmDiff_cancel_right, ← Finset.bot_eq_empty, symmDiff_bot, bot_symmDiff] at this
      rw [show I ∆ {s} = insert s I by ext; simp [Finset.mem_symmDiff]; clear * - m; grind] at this
      rw [Finset.card_insert_of_notMem m]; push_cast; linarith
  let S (i : ℕ) : Set (Fin M × Bits k × Fin n) := {p | ∀ u, p.2.1 u → u.1 < i}
  have := Maass.HardSubspace₂.SeparatingFlags₂.descent (d := fun i => exchangeDisplacement y (S i)) (a := 3 * √M) (by positivity) (fun _ => measureRootMeanSquare_nonneg _) k.zero_le fun i l => by
    have a := disp_le_add_rms_gap (y.map (push (flips i .univ))) y (S i)
    have b : measureRootMeanSquare (gap (y.map (push (flips i .univ))) y) ≤ (i + 1) * (3 * √M) := le_of_sq_le_sq ((enflo i _).trans (by
      rw [← mul_assoc, mul_pow, Real.sq_sqrt (by simp), Finset.card_fin, mul_comm]; gcongr; linarith [i.cast_nonneg (α := ℝ)])) (by positivity)
    grw [exchangeDisplacement, ex_push, b] at a
    grw [show S (i + 1) = S i ∆ (flips i .univ ⁻¹' S i) from ?_, disp_symmDiff_sq_le]
    · gcongr; exact measureRootMeanSquare_nonneg _
    ext p; simp only [S, Set.mem_symmDiff, Set.mem_preimage, Set.mem_ofPred_eq, flips_apply]
    have (u : Fin k) (e : u.1 = i) : u = ⟨i, l⟩ := Fin.ext e
    clear a b enflo h; cases e : p.2.1 ⟨i, l⟩ <;> grind
  rw [whole_eq_disp_univ]; convert this using 1
  · simp [S]
  · simp [S, funext_iff]; ring

theorem onSite_app [Fintype R] [DecidableEq R] {V : Type} [AddCommGroup V] (s : Fin M) (g : Mat (R → Bool) (R → Bool)) (v : _ → V) (x : Fin M → R → Bool) :
    (onPos (.sectR s R) g).app v (Function.uncurry x) = (ofMatrix (Letters.onSite s (entries g))).app (fun x => v (Function.uncurry x)) x := by
  conv_lhs => rw [onPos_app, ← ofMatrix_entries g]
  simp only [ofMatrix, Mat.of_app, Letters.onSite, Matrix.of_apply]
  refine Fintype.sum_of_injective _ (Function.update_injective x s) _ _ (fun y n => ?_) fun u => ?_
  · rw [ite_eq_right fun h => n ⟨y s, Function.update_eq_iff.2 ⟨rfl, h⟩⟩, zero_smul]
  rw [ite_eq_left (by simp +contextual), Function.update_self]; congr 2
  exact extend_eq (by simp) fun p h => by simp [Function.uncurry, show p.1 ≠ s from fun e => h ⟨p.2, by simp [← e]⟩]

theorem lowers_curry [Fintype R] [DecidableEq R] {T : Letters (R → Bool)} {y : SubspaceFlag₂ L (Fin M → R → Bool)} (h : Obeys (T.power M) y) {g l}
    (m : (entries g, l) ∈ T) (s : Fin M) : Lowers (y.map (rename (Equiv.curry ..).symm)) (onPos (.sectR s R) g) l := by
  refine lowers_rename _ (g := ofMatrix (Letters.onSite s (entries g))) (fun t v k => by rw [Maass.HardSubspace₂.Copies.ofMatrix_app]; exact h (_, l) ⟨s, _, m, rfl⟩ t v k) fun v x => ?_
  exact onSite_app s g v x

theorem exists_first (H : Witnesses p) : ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ s : ℕ → Mat (Bits n) (Bits n), ∀ M > 0,
    ∃ (L : Lin) (_ : Ranked L) (_ : Complete L) (_ : HasChar L p) (y : SubspaceFlag₂ L _), Maass.HardSubspace₂.IsFar ((alphabet s).power M) (c * n * M) y := by
  obtain ⟨c, pos, H⟩ := H
  have root (a : ℝ) {c : ℝ} (p : 0 < c) : ∀ᶠ n : ℕ in atTop, a ≤ c * √n :=
    ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop p).eventually_ge_atTop a
  refine ⟨(c ^ 2 / 8) ^ 2, by positivity, ?_⟩
  filter_upwards [root 90 (c := c ^ 2 / 8) (by positivity), eventually_gt_atTop 0] with n big n0 s M M0
  obtain ⟨q, H, large, room⟩ := (H.and_eventually ((root (2 * M + 2) (half_pos pos)).and (eventually_ge_atTop (M * n)))).exists
  obtain ⟨k, lo, hi⟩ : ∃ k, q ≤ 2 ^ k * (M * n) ∧ 2 ^ k * (M * n) ≤ 2 * q := by
    have p := Nat.mul_pos M0 n0
    refine ⟨_, ((Nat.div_lt_iff_lt_mul p).1 (Nat.lt_pow_succ_log_self one_lt_two _)).le, ?_⟩
    rw [pow_succ', mul_assoc]; gcongr; exact (Nat.le_div_iff_mul_le p).1 (Nat.pow_log_le_self 2 (Nat.div_pos room p).ne')
  let e : Fin n ↪ Bits k × Fin n := .sectR (fun _ => false) _
  let T := alphabet (fun t => onPos e (s t)) ∪ alphabet fun t => .pull (· ∘ fun p : Bits k × Fin n => (fun u => p.1 u ^^ (u.1 = t), p.2))
  have mass : (T.power M).mass ≤ (2 ^ M : ℕ) := (T.mass_power M).trans <| by
    push_cast; gcongr
    refine Letters.mass_le_two ((Letters.weight_union ..).trans ((add_le_add (Letters.weight_seq _ 2) (Letters.weight_seq _ 2)).trans ?_))
    rw [sq, ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  have M1 := M.cast_nonneg (α := ℝ)
  have := Classical.decEq (Matrix (Fin M → Bits k × Fin n → Bool) (Fin M → Bits k × Fin n → Bool) ℤ)
  obtain ⟨words, few, hw⟩ := exists_words mass ⌈c / 2 * √q⌉₊
  obtain ⟨L, _, _, _, y, b, obeys, far⟩ := exists_flag hw (Nat.ceil_pos.2 (by linarith)) <| H _ _ _ (by simp [← pow_mul]; ring_nf) lo hi <| by
    grw [Finset.card_image_le, few, ← pow_add, Nat.cast_pow, ← Real.rpow_natCast]; push_cast
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [Nat.ceil_lt_add_one (a := c / 2 * √q) (by positivity)])
  have down := descend (y := y.map (rename (Equiv.curry ..).symm)) fun t r => by
    convert lowers_curry obeys (.inr ⟨t, rfl⟩) r
    · exact (onPos_pull _ (by simp [flips_apply]) fun p h => by simp [flips_apply, show p.1 ≠ r from fun e => h ⟨p.2, by simp [← e]⟩]).symm
    simp
  obtain ⟨L', _, _, _, z, b, size, low⟩ := exists_forget (p := p) (.prodMap (.refl (Fin M)) e) (b.map (rename (Equiv.curry ..).symm))
  refine ⟨L', _, ‹_›, ‹_›, z.map (rename (.curry ..)), b.map _, ?_, ?_⟩
  · rintro ⟨_, _⟩ ⟨r, _, ⟨t, ⟨⟩⟩, ⟨⟩⟩
    have := low (onPos (.sectR r _) (s t)) _ (by rw [onPos_onPos]; exact onPos_onPos e (.sectR r _) (s t) ▸ lowers_curry obeys (.inl ⟨t, rfl⟩) r)
    simpa only [Lowers, Maass.HardSubspace₂.Copies.ofMatrix_app] using! lowers_rename (Equiv.curry ..) (g' := ofMatrix (Letters.onSite r (entries (s t)))) this fun v x => (onSite_app r (s t) (fun i => v (Function.curry i)) (Function.curry x)).symm
  rw [whole_rename, show {p | p.2.1 = fun _ => false} = Set.range (Function.Embedding.prodMap (.refl (Fin M)) e) by ext ⟨a, b, c⟩; simp [e, eq_comm], ← size] at down
  have : √2 ^ k * (√M * √n) ≤ 2 * √q := le_of_sq_le_sq (by simp only [mul_pow, sq_root, Real.sq_sqrt (Nat.cast_nonneg _)]; norm_cast; omega) (by positivity)
  have : c ^ 2 / 4 * (√M * √n) ≤ whole y / √2 ^ k := by
    grw [le_div_iff₀ (by positivity), ← far, ← Nat.le_ceil]; nlinarith [sq_nonneg c]
  have : c ^ 2 / 8 * √n * √M ≤ whole z := by nlinarith [Real.sqrt_nonneg M]
  rw [displacement_eq, whole_rename]; simpa only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] using pow_le_pow_left₀ (by positivity) this 2

end RamanujanBound.HardFields
