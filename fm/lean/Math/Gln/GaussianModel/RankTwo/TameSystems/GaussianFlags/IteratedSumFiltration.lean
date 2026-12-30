import Gln.GaussianModel.RankTwo.TameSystems.GaussianFlags.IteratedSums

namespace Maass.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Finset

variable {Ω : Lin} [Tensor Ω] {P : Class Ω} {Z B : ℕ → Ω.Sub Unit} {f : Ω.Sub Unit → ℝ} {S T : Set Site} {m N : ℕ}

def conv (Z B : ℕ → Ω.Sub Unit) (r : ℕ) : ℕ → Ω.Sub Unit
  | 0 => Z r
  | k + 1 => conv Z B r k ⊔ Z (r - (k + 1)) ⊓ B k

structure Additive (P : Class Ω) (f : Ω.Sub Unit → ℝ) : Prop where
  bot : f ⊥ = 0
  copy (g X) : f (perm g X) = f X
  sub {X Y} : P X → P Y → f (X ⊔ Y) + f (X ⊓ Y) ≤ f X + f Y
  indep {X Y} : P X → P Y → Indep X Y → f X + f Y ≤ f (X ⊔ Y) + f (X ⊓ Y)

omit [Tensor Ω] in
theorem conv_mem (z : ∀ r, P (Z r)) (b : ∀ k, P (B k)) (r) : ∀ k, P (conv Z B r k)
  | 0 => z r
  | k + 1 => P.sup (conv_mem z b r k) (P.inf (z _) (b k))

omit [Tensor Ω] in
theorem conv_le (z : Antitone Z) (r) : ∀ k, conv Z B r k ≤ Z (r - k)
  | 0 => le_rfl
  | k + 1 => sup_le ((conv_le z r k).trans (z (by omega))) inf_le_left

omit [Tensor Ω] in
theorem antitone_conv (z : Antitone Z) : ∀ k, Antitone (conv Z B · k)
  | 0 => z
  | k + 1 => fun _ _ l => sup_le_sup (antitone_conv z k l) (inf_le_inf_right _ (z (by omega)))

theorem Additive.sum_conv (h : Additive P f) (z : Antitone Z) (b : Antitone B) (pz : ∀ r, P (Z r)) (pb : ∀ k, P (B k)) (i : ∀ r k, Indep (Z r) (B k))
    (top : Z 0 = ⊤) (bot : Z (N + 1 - m) = ⊥) : ∑ r ∈ range N, f (conv Z B (r + 1) m) = ∑ r ∈ range N, f (Z (r + 1)) + ∑ k ∈ range m, f (B k) := by
  induction m with
  | zero => simp [conv]
  | succ m ih =>
    have e r : f (conv Z B (r + 1) (m + 1)) = f (conv Z B (r + 1) m) + (f (Z (r - m) ⊓ B m) - f (Z (r + 1 - m) ⊓ B m)) := by
      rw [conv, Nat.add_sub_add_right, staircase h.sub (pz (r + 1 - m)) (pz _) (pb m) (conv_mem pz pb ..) (z (by omega)) ?_ (conv_le z ..)
        (h.indep (pz _) (pb _) (i ..)), add_sub_assoc]
      cases m
      exacts [inf_le_left, le_sup_of_le_right (inf_le_inf_left _ (b (by omega)))]
    simp only [e, sum_add_distrib, ih (bot_unique (bot ▸ z (by omega))), sum_range_sub' fun r => f (Z (r - m) ⊓ B m)]
    rw [Nat.add_sub_add_right] at bot
    simp [top, bot, h.bot, sum_range_succ, add_assoc]

theorem _root_.Maass.IsCopySum.exists_steps [Complete Ω] {x y : GaussianFoundations.Flag (Ω.Sub Unit)} {d : ℕ} (c : IsCopySum x d y) (x0 : x 0 = ⊤) (b : Antitone B)
    (pb : ∀ k, P (B k)) (pp : ∀ (X : Ω.Sub Unit), P X → ∀ g, P (perm g X)) (l : ∀ k : ℕ, ∃ t ≥ (k / m : ℝ), x t = B k) :
    ∃ Z : ℕ → Ω.Sub Unit, Antitone Z ∧ (∀ r, P (Z r)) ∧ (∀ r : ℕ, Z r ≤ y ((r - d) / m)) ∧
      ∀ f, Additive P f → ∑ r ∈ range (d * m), f (Z (r + 1)) = d * ∑ k ∈ range m, f (B k) := by
  obtain ⟨z, S, c', -, -, Z, a, p, -, -, -, l, e⟩ := IsCopySum.exists_of_sites (x := x) (P := fun d y S => ∃ Z : ℕ → Ω.Sub Unit, Antitone Z ∧ (∀ r, P (Z r)) ∧
      (∀ r, On S (Z r)) ∧ Z 0 = ⊤ ∧ Z (d * m + 1) = ⊥ ∧ (∀ r : ℕ, Z r ≤ y ((r - d) / m)) ∧
        ∀ f, Additive P f → ∀ N ≥ d * m, ∑ r ∈ range N, f (Z (r + 1)) = d * ∑ k ∈ range m, f (B k))
    ⟨fun r => if r = 0 then ⊤ else ⊥, antitone_nat_of_succ_le (by simp), fun r => by cases r <;> simp, fun r => by cases r <;> simp, rfl, rfl,
      fun r => by cases r <;> simp [Flag.zero_apply], fun f h => by simp [h.bot]⟩
    (fun d y S T g n _ o ⟨Z, a, p, s, top, bot, u, e⟩ => by
      have o k : On T (perm g (B k)) := let ⟨t, _, e⟩ := l k; e ▸ o t
      have q k := pp _ (pb k) g
      have z {r} (h : d * m < r) : Z r = ⊥ := bot_unique (bot ▸ a h)
      refine ⟨(conv Z (fun k => perm g (B k)) · m), antitone_conv a m, fun _ => conv_mem p q .., fun _ => conv_mem (fun r => On.inl (s r)) (fun k => On.inr (o k)) ..,
        m.rec top fun k h => by simp_all only [conv, top_sup_eq], bot_unique ((conv_le a ..).trans (z (by grind)).le), fun r => ?_, fun f h N w => ?_⟩
      · refine m.rec (motive := fun k => conv Z (fun k => perm g (B k)) r k ≤ _) ?_ fun k h => sup_le h ?_
        · exact (le_inf (u r) (by simp [x0])).trans (Flag.inf_le_add (b := 0) _ _ (by rw [add_zero]; gcongr; simp))
        obtain ⟨t, v, e⟩ := l k
        refine (inf_le_inf (u _) (by simp [e])).trans (Flag.inf_le_add (b := t) _ _ ?_)
        have : (r : ℝ) ≤ (r - (k + 1) : ℕ) + (k + 1) := by norm_cast; omega
        grw [v, ← add_div]; gcongr ?_ / _; push_cast; linarith
      · rw [h.sum_conv (N := N) (m := m) a (fun _ _ l => (perm g).mono (b l)) p q (fun r k => On.indep (s r) (o k) n) top (z (by grind)), e f h N (by grind)]
        simp [h.copy, add_mul]) d
  obtain ⟨g, rfl⟩ := c'.exists_copy c
  exact ⟨fun r => perm g (Z r), fun _ _ l => (perm g).mono (a l), fun r => pp _ (p r) g, fun r => (perm g).mono (l r), fun f h => by simp [h.copy, e f h]⟩

end Maass.Gauss
