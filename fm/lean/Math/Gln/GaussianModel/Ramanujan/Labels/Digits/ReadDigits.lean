import Gln.GaussianModel.Ramanujan.Labels.Digits.CellsAndDigits

noncomputable section

namespace RamanujanBound.Labels.Digits
open Entropy Finset Real Gauss

variable {F X ι κ : Type} [NormedField F] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {b n M : ℕ} (B : Base F b) {C K : ℝ}

def seg (d : ℕ → X → ZMod b) (i : ℕ) : Var X := .of fun x (j : Fin i) => d j x

@[simp] theorem val_seg {d : ℕ → X → ZMod b} {i x y} : (seg d i).val x = (seg d i).val y ↔ ∀ j < i, d j x = d j y := by
  rw [seg, Var.val_of, funext_iff, Fin.forall_iff]

variable [Fintype X]

theorem H_seg_le [NeZero b] (d : ℕ → X → ZMod b) (n : ℕ) : (seg d n).H ≤ n * logb 2 b := by
  rw [seg, Var.H_of]; exact (ent_le_card _).trans_eq (by simp [logb_pow])

theorem H_iSup_le (P : κ → Var X) : (⨆ a, P a).H ≤ ∑ a, (P a).H := by
  rw [← sup_univ_eq_iSup]
  induction (univ : Finset κ) using Finset.induction with
  | empty => simp
  | insert a s h ih => rw [sup_insert, sum_insert h]; linarith [Var.H_sup_le (P a) (s.sup P)]

theorem Base.frac_eq {x y : F} {i : ℕ} (h : ∀ j < i, B.dig j x = B.dig j y) : B.cut i x - B.cut 0 x = B.cut i y - B.cut 0 y := by
  induction i with
  | zero => simp
  | succ i ih => rw [B.cut_succ, B.cut_succ, h i (by simp)]; linear_combination ih fun j l => h j (by omega)

theorem exists_reads (ξ : κ → X → F) (full : Fintype.card κ * (n * logb 2 b) ≤ (⨆ a, seg (fun j x => B.dig j (ξ a x)) n).H) (o e : κ) (c : κ → F)
    (ce : c e = 1) (one : 1 ≤ C) (bound : ∀ a, ‖c a‖ ≤ C) (small : e = o → ∀ a ≠ o, ‖c a‖ ≤ C / b) (hξ : ∀ a x, ‖ξ a x‖ ≤ C) (Z : Var X)
    (hZ : ∀ x y, Z.val x = Z.val y → ‖∑ a, c a * ξ a x - ∑ a, c a * ξ a y‖ ≤ C / b ^ n) :
    ∃ D, Reads (fun i => ⨆ a, seg (fun j x => B.dig j (ξ a x)) i) (fun i => ⨆ a, seg (fun j x => B.dig j (ξ a x)) (if a = o then i + 1 else i))
      n (n * logb 2 b) (e = o) D ∧ D.H = n * logb 2 b ∧
        extra D Z ≤ n * logb 2 (4 * ((2 * Fintype.card κ + 1) * C)) + Fintype.card κ * logb 2 (4 * C) := by
  have pos := B.pos
  have : NeZero b := ⟨pos.ne'⟩
  let d (a j x) := B.dig j (ξ a x)
  let l (a) (j : ℕ) := if e = o ∧ a ≠ o then j else j + 1
  let S (j x) := ∑ a, c a * (B.cut (l a j) (ξ a x) - B.cut 0 (ξ a x))
  let d' (a j x) := if a = e then B.dig j (S j x) else d a j x
  have other {a} (h : a ≠ e) : d' a = d a := by simp [d', h]
  have tri {i x y} (h : ∀ a, ∀ j < i, d a j x = d a j y) (h' : e ≠ o → ∀ a ≠ e, d a i x = d a i y) : d' e i x = d' e i y ↔ d e i x = d e i y := by
    have s : S i x - S i y = (d e i x).val * B.unit i - (d e i y).val * B.unit i := by
      rw [← sum_sub_distrib, Fintype.sum_eq_single e]
      · simp only [l, and_not_self, ite_false, ce, B.cut_succ]; linear_combination B.frac_eq (h e)
      · intro a ne
        rw [sub_eq_zero, B.frac_eq]
        simp only [l]; split_ifs with k
        exacts [h a, Nat.forall_lt_succ_right.2 ⟨h a, h' (fun q => k ⟨q, q ▸ ne⟩) a ne⟩]
    have := congrArg (B.dig i) ((sub_eq_sub_iff_add_eq_add.1 s).trans (add_comm ..))
    simp only [B.digitAdd, ZMod.natCast_zmod_val] at this
    simp only [d', ite_true]
    exact ⟨fun k => by linear_combination k - this, fun k => by linear_combination k + this⟩
  have step {i x y} (h : ∀ a, ∀ j < i, d a j x = d a j y) : (∀ a, d' a i x = d' a i y) ↔ ∀ a, d a i x = d a i y := by
    constructor <;> intro k a <;> obtain rfl | ne := eq_or_ne a e
    exacts [(tri h fun _ a ne => other ne ▸ k a).1 (k _), other ne ▸ k a, (tri h fun _ a _ => k a).2 (k _), other ne ▸ k a]
  have all (i x y) : (∀ a, ∀ j < i, d' a j x = d' a j y) ↔ ∀ a, ∀ j < i, d a j x = d a j y := by
    induction i with
    | zero => simp
    | succ i ih => simp only [Nat.forall_lt_succ_right, forall_and, ih]; exact and_congr_right step
  have A (i) : ⨆ a, seg (d a) i = ⨆ a, seg (d' a) i := by ext; simp only [Var.val_iSup, val_seg, all]
  have up := sum_le_sum fun a (_ : a ∈ univ) => H_seg_le (d' a) n
  have lo : ∑ _a : κ, n * logb 2 b ≤ (⨆ a, seg (d' a) n).H := by rw [← A]; simpa using full
  have H (a) := (sum_eq_sum_iff_of_le fun a _ => H_seg_le (d' a) n).1 (up.antisymm (lo.trans (H_iSup_le _))) a (mem_univ a)
  refine ⟨seg (d' e) n, ⟨κ, ‹_›, ‹_›, fun a => seg (d' a), o, e, ⟨fun a => by ext; simp, fun a i _ => ?_, (H_iSup_le _).antisymm (up.trans lo)⟩, H o,
    rfl, by simp, fun i => ⟨A i, ?_⟩⟩, H e, ?_⟩
  · simp only [Var.le_def, val_seg]; exact fun x y h j l => h j (by omega)
  · have (p : κ → ℕ → Prop) : (∀ a, ∀ j < (if a = o then i + 1 else i), p a j) ↔ (∀ a, ∀ j < i, p a j) ∧ p o i := by clear * -; grind
    ext x y
    simp only [Var.val_iSup, val_seg, this, all]
    refine and_congr_right fun h => ?_
    obtain rfl | ne := eq_or_ne o e
    · exact (tri h (by simp)).symm
    · rw [other ne]
  have le : seg (d' e) n ≤ (range n).sup fun j => .of fun x => B.cut (j + 1) (S j x) := by
    simp only [Var.le_def, val_seg, Var.val_finsetSup, Var.val_of, mem_range, d', ite_true]
    exact fun x y h j l => (B.of_succ (h j l)).2
  refine (extra_mono le le_rfl).trans <| (extra_le_add _ (univ.sup fun a => .of fun x => B.cut 0 (ξ a x)) _).trans <| add_le_add
    ((extra_finsetSup fun j m => ?_).trans_eq (by rw [card_range]))
    (extra_finsetSup fun a _ => (extra_le_H ..).trans ((B.H_le one (hξ a) 0).trans_eq (by simp)))
  refine B.extra_le (one_le_mul_of_one_le_of_one_le (by simp) one) fun x y h => ?_
  simp only [Var.val_sup, Var.val_finsetSup, Var.val_of, mem_univ, forall_const] at h
  have err (x) : ‖∑ a, c a * (ξ a x - B.cut (l a j) (ξ a x))‖ ≤ ∑ _a : κ, C / b ^ (j + 1) := norm_sum_le_of_le _ fun a _ => by
    simp only [l]; split_ifs with k
    · exact (norm_mul_le_of_le (small k.1 a k.2) (B.norm_sub ..)).trans_eq (by ring)
    · exact (norm_mul_le_of_le (bound a) (B.norm_sub ..)).trans_eq (by ring)
  have z := (hZ x y h.2).trans (div_le_div_of_nonneg_left (c := (b : ℝ) ^ (j + 1)) (by positivity) (by positivity)
    (pow_le_pow_right₀ B.one_le (mem_range.1 m)))
  convert norm_add_le_of_le (norm_sub_le_of_le z (err x)) (err y) using 1
  · congr 1; simp only [S, mul_sub, sum_sub_distrib, h.1]; ring
  · simp; ring

abbrev Box (ι : Type) (M : ℕ) := Fin M × (ι → Fin M)

def Base.zeta (u : ι → F) (x : Box ι M) : F := B.scale M * x.1.1 + ∑ i, u i * (B.scale M * (x.2 i).1)

theorem Base.norm_fin (x : Fin M) : ‖B.scale M * x.1‖ ≤ 1 := by exact_mod_cast B.norm_scale (x := x.1) (M := M) (by simp)

omit [DecidableEq ι] in
theorem Base.norm_zeta {u : ι → F} (h : ∀ i, ‖u i‖ ≤ K) (x : Box ι M) : ‖B.zeta u x‖ ≤ 1 + Fintype.card ι * K :=
  norm_add_le_of_le (B.norm_fin _) ((norm_sum_le_of_le _ fun i _ => norm_mul_le_of_le (h i) (B.norm_fin _)).trans_eq (by simp))

variable (F ι) in
theorem exists_reads_zeta (one : 1 ≤ K) : ∃ C : ℝ, ∀ {b M q n : ℕ} (B : Base F b), M = q * b ^ n → 0 < q → 1 ≤ n → ∀ u₀ : ι → F, (∀ i, ‖u₀ i‖ ≤ K) →
    ∃ A A' : ℕ → Var (Box ι M), ∀ (u : ι → F) (yes : Bool), (∀ i, ‖u i‖ ≤ K) →
      (bif yes then ∀ i, ‖u i - u₀ i‖ ≤ 1 / b else ∃ i, K⁻¹ ≤ ‖u i - u₀ i‖) → ∃ D, Reads A A' n (n * logb 2 b) yes D ∧
        extra D (.of fun x => B.cut n (B.zeta u x)) ≤ C * n ∧ extra (.of fun x => B.cut n (B.zeta u x)) D ≤ C * n := by
  obtain ⟨C, c₁, c₂⟩ := exists_ge_ge (2 * K * K) (1 + Fintype.card ι * K)
  have c₀ : 1 ≤ C := by nlinarith
  refine ⟨logb 2 (4 * ((2 * Fintype.card (Option ι) + 1) * C)) + (Fintype.card (Option ι) + 1) * logb 2 (4 * C), fun {b M q n} B hM hq hn u₀ h₀ => ?_⟩
  have pos := B.pos
  let ξ (a : Option ι) (x : Box ι M) : F := a.elim (B.zeta u₀ x) fun i => B.scale M * (x.2 i).1
  have full : Fintype.card (Option ι) * (n * logb 2 b) ≤ (⨆ a, seg (fun j x => B.dig j (ξ a x)) n).H := by
    obtain ⟨f, inj⟩ := B.free hM
    let g (x : Box ι M) : Box ι q := (f x.1, f ∘ x.2)
    have l : ⊤ ≤ (⨆ a, seg (fun j x => B.dig j (ξ a x)) n) ⊔ .of g := by
      simp only [Var.le_def, Var.val_sup, Var.val_iSup, val_seg, Var.val_of, Var.val_top, Prod.ext_iff, funext_iff]
      rintro ⟨x₀, x⟩ ⟨y₀, y⟩ ⟨h, a, b⟩
      obtain rfl : x = y := funext fun i => inj 0 _ _ (b i) (by simp only [add_zero]; exact B.frac_eq (h (some i)))
      exact ⟨inj _ _ _ a (B.frac_eq (h none)), fun _ => rfl⟩
    have a := (Var.H_mono l).trans (Var.H_sup_le ..)
    have c := ent_le_card g
    have e (M) : logb 2 (Fintype.card (Box ι M)) = Fintype.card (Option ι) * logb 2 M := by simp [← pow_succ', logb_pow]
    rw [Nat.card_eq_fintype_card, e] at c
    rw [Var.H_top, Var.H_of, e, show (M : ℝ) = q * b ^ n by exact_mod_cast hM, logb_mul (by positivity) (by positivity), logb_pow] at a
    linarith
  refine ⟨fun i => ⨆ a, seg (fun j x => B.dig j (ξ a x)) i, fun i => ⨆ a, seg (fun j x => B.dig j (ξ a x)) (if a = none then i + 1 else i),
    fun u yes h k => ?_⟩
  let c (a : Option ι) : F := a.elim 1 fun i => u i - u₀ i
  obtain ⟨e, rfl, big⟩ : ∃ e, yes = decide (e = none) ∧ K⁻¹ ≤ ‖c e‖ := by
    cases yes
    exacts [k.elim fun i l => ⟨some i, rfl, l⟩, ⟨none, rfl, by simpa [c] using inv_le_one_of_one_le₀ one⟩]
  have div {z : F} {r : ℝ} (l : ‖z‖ ≤ r) : ‖z / c e‖ ≤ r * K := by
    rw [div_eq_mul_inv]; exact norm_mul_le_of_le l (by rw [norm_inv]; exact inv_le_of_inv_le₀ (by positivity) big)
  have sum (x) : ∑ a, c a / c e * ξ a x = B.zeta u x / c e := by
    simp only [div_mul_eq_mul_div, ← sum_div]; congr 1; simp [c, ξ, Base.zeta, sub_mul]
  obtain ⟨D, r, H, l⟩ := exists_reads B ξ full none e (c · / c e) (div_self (norm_pos_iff.1 (big.trans_lt' (by positivity)))) c₀
    (fun a => (div (r := 2 * K) (by cases a; exacts [norm_one.trans_le (by linarith), two_mul K ▸ norm_sub_le_of_le (h _) (h₀ _)])).trans c₁)
    (by rintro rfl (_ | i) ne; exacts [(ne rfl).elim, by grw [← c₀]; simpa [c] using k i])
    (by rintro (_ | i) x; exacts [(B.norm_zeta h₀ x).trans c₂, (B.norm_fin _).trans c₀]) (.of fun x => B.cut n (B.zeta u x)) fun x y h => by
      rw [Var.val_of] at h; rw [sum, sum, ← sub_div]; refine (div (B.norm_le h)).trans ?_; rw [div_mul_eq_mul_div]; gcongr; nlinarith
  have p : 0 ≤ logb 2 (4 * C) := logb_nonneg one_lt_two (by linarith)
  have p' := le_mul_of_one_le_right (a := (Fintype.card (Option ι) + 1) * logb 2 (4 * C)) (by positivity) (Nat.one_le_cast.2 hn)
  refine ⟨D, by convert r, by linarith, ?_⟩
  rw [extra_swap]; linarith [B.H_le c₀ (fun x : Box ι M => (B.norm_zeta h x).trans c₂) n]

end RamanujanBound.Labels.Digits
