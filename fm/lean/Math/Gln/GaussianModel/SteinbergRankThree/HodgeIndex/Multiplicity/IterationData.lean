import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Multiplicity.MeanRadius

noncomputable section

namespace SteinbergRankThree.Hodge.Letters
open GaussianFoundations GaussianFoundations.Galois Maass Hulls

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {X Y : Sys Ω} {N A A' : Ω.Sub Unit} {T : Set Site} {n n' : ℕ} {s s' σ g o ρ ρ' ξ ξ' a a' : ℝ}

section
variable {P : Points k F} {Z Z' : P.Pt → Ω.Sub Unit}

theorem new_const (n : k N) : IsNew k fun _ : P.Pt => N := ⟨fun _ => n, (exists_on N).imp fun _ h => ⟨h.1, fun _ => h.2⟩⟩

theorem new_inf : IsNew k Z → IsNew k Z' → IsNew k (Z ⊓ Z') := fun ⟨z, _, c, o⟩ ⟨z', _, c', o'⟩ =>
  ⟨fun y => k.inf (z y) (z' y), _, c.union c', fun y => Class.inf _ (On.inl (o y)) (On.inr (o' y))⟩

theorem new_sup : IsNew k Z → IsNew k Z' → IsNew k (Z ⊔ Z') := fun ⟨z, _, c, o⟩ ⟨z', _, c', o'⟩ =>
  ⟨fun y => k.sup (z y) (z' y), _, c.union c', fun y => Class.sup _ (On.inl (o y)) (On.inr (o' y))⟩

variable (P) in
def flaw (s : ℝ) (A : Ω.Sub Unit) (Z : P.Pt → Ω.Sub Unit) : ℝ := if 0 < s then P.defect s A Z else 0

theorem positiveOrderDefect_eq_defect (p : 0 < s) : flaw P s A Z = P.defect s A Z := ite_eq_left p

theorem flaw_eq_zero_of_nonpos (p : s ≤ 0) : flaw P s A Z = 0 := ite_eq_right p.not_gt

theorem positiveOrderDefect_nonneg (a : F A) (z : IsNew k Z) : 0 ≤ flaw P s A Z := by
  unfold flaw; split_ifs with p; exacts [P.nonneg p a z, le_rfl]

theorem flaw_le_flaw_of_le (a : F A) (a' : F A') (z : IsNew k Z) (z' : IsNew k Z') (l : s ≤ s') (i : A' ≤ A) (j : Z ≤ Z') : flaw P s A Z ≤ flaw P s' A' Z' := by
  obtain p | p := le_or_gt s 0
  · rw [flaw_eq_zero_of_nonpos p]; exact positiveOrderDefect_nonneg a' z'
  · simpa [positiveOrderDefect_eq_defect p, positiveOrderDefect_eq_defect (p.trans_le l), excess_eq_zero₂.2 i] using P.mono p l a a' z z' (.of_forall j)

theorem positiveOrderDefect_const_nonpos (le : k ≤ F) (n : k N) (a : F A) (l : N ≤ A) : flaw P s A (fun _ => N) ≤ 0 := by
  refine (flaw_le_flaw_of_le a (le n) (new_const n) (new_const n) le_rfl l le_rfl).trans ?_
  unfold flaw; split_ifs with p; exacts [(P.old p n).le, le_rfl]

theorem positiveOrderDefect_sup_le (a : F A) (z : IsNew k Z) (z' : IsNew k Z') : flaw P s A (Z ⊔ Z') ≤ flaw P s A Z + flaw P s A Z' := by
  unfold flaw; split_ifs with p; exacts [P.sup p a z z', by simp]

theorem positiveOrderDefect_inf_le (a : F A) (a' : F A') (z : IsNew k Z) : flaw P s (A ⊓ A') Z ≤ flaw P s A Z + flaw P s A' Z := by
  unfold flaw; split_ifs with p; exacts [P.inf p a a' z, by simp]

theorem flaw_add_sup_inf_le (a : F A) (a' : F A') (z : IsNew k Z) (z' : IsNew k Z') (oa : On T A) (oz : ∀ y, On T (Z y)) (oa' : On Tᶜ A')
    (oz' : ∀ y, On Tᶜ (Z' y)) : flaw P (s + s') (A ⊔ A') (Z ⊓ Z') ≤ flaw P s A Z * exc ⊤ A' + flaw P s' A' Z' * exc ⊤ A := by
  have one {s s' T A A'} {Z Z' : P.Pt → Ω.Sub Unit} (a : F A) (a' : F A') (z : IsNew k Z) (z' : IsNew k Z') (oa : On T A) (oz : ∀ y, On T (Z y))
      (oa' : On Tᶜ A') (p : s' ≤ 0) : flaw P (s + s') (A ⊔ A') (Z ⊓ Z') ≤ flaw P s A Z * exc ⊤ A' + flaw P s' A' Z' * exc ⊤ A := by
    rw [flaw_eq_zero_of_nonpos p, zero_mul, add_zero]
    refine (flaw_le_flaw_of_le (F.sup a a') (F.sup a a') (new_inf z z') z (add_le_of_nonpos_right p) le_rfl inf_le_left).trans ?_
    unfold flaw; split_ifs with p; exacts [P.multiple p a a' z oa oz oa', by simp]
  obtain p' | p' := le_or_gt s' 0
  · exact one a a' z z' oa oz oa' p'
  obtain p | p := le_or_gt s 0
  · rw [add_comm s, sup_comm, inf_comm, add_comm (_ * _)]; exact one a' a z' z oa' oz' (by rwa [compl_compl]) p
  rw [positiveOrderDefect_eq_defect p, positiveOrderDefect_eq_defect p', positiveOrderDefect_eq_defect (add_pos p p')]; exact P.mul p p' a a' z z' oa oz oa' oz'

end

variable (k F) in
structure Round where
  P : Points k F
  (s C D ε : ℝ)
  m : ℕ
  Letter : Sys Ω → ℝ → Prop
  le : k ≤ F
  s_pos : 0 < s
  D_pos : 0 < D
  ε_nonneg : 0 ≤ ε
  source {Y : Sys Ω} {ρ : ℝ} : Letter Y ρ → k Y.source
  bound {Y : Sys Ω} {ρ : ℝ} : Letter Y ρ → ρ ∈ Set.Icc 0 C

inductive Prods (L : Sys Ω → ℝ → Prop) : ℕ → Sys Ω → ℝ → Prop
  | one : Prods L 0 1 0
  | mul {n : ℕ} {X Y : Sys Ω} {ρ ρ' : ℝ} : L Y ρ' → Prods L n X ρ → Prods L (n + 1) (Y * X) (ρ' + ρ)

namespace Round
variable (R : Round k F)

def tail (n : ℕ) (x : ℝ) : ℝ := (max x 0 ^ 2 + n * R.C ^ 2) / R.D ^ 2

theorem tail_nonneg (n x) : 0 ≤ R.tail n x := by unfold tail; positivity

theorem one_le_tail (h : R.D ≤ ξ) : 1 ≤ R.tail 0 ξ := by
  have := R.D_pos
  rw [tail, one_le_div (by positivity), Nat.cast_zero, zero_mul, add_zero]
  gcongr; exact le_max_of_le_left h

theorem tail_step (n : ℕ) (x : ℝ) : ∃ β ≥ 0, ∀ ξ, -R.C ≤ ξ → ξ ≤ R.C → R.tail n (x + ξ) ≤ R.tail (n + 1) x + β * ξ := by
  refine ⟨2 * max x 0 / R.D ^ 2, by positivity, fun ξ lo hi => ?_⟩
  have : max (x + ξ) 0 ^ 2 ≤ |max x 0 + ξ| ^ 2 :=
    pow_le_pow_left₀ (le_max_right ..) (max_le (le_trans (by simp) (le_abs_self _)) (abs_nonneg _)) 2
  rw [sq_abs] at this
  rw [tail, tail, div_mul_eq_mul_div, ← add_div]
  gcongr 1; push_cast; linarith [sq_le_sq' lo hi]

theorem tail_two (n : ℕ) (x : ℝ) (hs : σ ∈ Set.Icc 0 R.C) (hg : g ∈ Set.Icc (0 : ℝ) 1) (p : 0 ≤ a) (p' : 0 ≤ a') (h : a' ≤ g * (a + a')) :
    a * R.tail n (x + -(g * σ)) + a' * R.tail n (x + (σ - g * σ)) ≤ (a + a') * R.tail (n + 1) x := by
  obtain ⟨β, b, H⟩ := R.tail_step n x
  have h₁ := mul_nonneg hg.1 hs.1
  have h₂ := mul_le_of_le_one_left hs.1 hg.2
  have h₃ := hs.2
  linarith [mul_le_mul_of_nonneg_left (H (-(g * σ)) (by linarith) (by linarith)) p,
    mul_le_mul_of_nonneg_left (H (σ - g * σ) (by linarith) (by linarith)) p', mul_le_mul_of_nonneg_left h (mul_nonneg b hs.1)]

structure IsCut (T : Set Site) (N A A' : Ω.Sub Unit) (Z : R.P.Pt → Ω.Sub Unit) (σ g ρ : ℝ) : Prop where
  order : σ ∈ Set.Icc 0 R.C
  share : g ∈ Set.Icc (0 : ℝ) 1
  radius : ρ ∈ Set.Icc 0 R.C
  countable : T.Countable
  on_N : On T N
  on_A : On T A
  on_A' : On T A'
  on_Z (y) : On T (Z y)
  source : k N
  kernel : F A
  large : F A'
  mem (y) : k (Z y)
  le : A ≤ A'
  sub (y) : Z y ≤ N
  top : exc ⊤ A = exc N A
  cutPositiveOrderDefectLe : flaw R.P (σ * R.s) A' Z ≤ R.ε * exc N A
  grow : exc A' A ≤ g * exc N A
  keep (E : Finset R.P.Pt) : E.card ≤ R.m → ∃ K x x', k K ∧ On T K ∧ K ≤ N ∧ (∀ y ∈ E, K ≤ Z y) ∧ exc N A - exc K A ≤ g * exc N A ∧
    Mean k R.Letter (sys K A) x ∧ Mean k R.Letter (sys N (A ⊔ K)) x' ∧ exc N A * ρ ≤ x + x'

def Cuts (Y : Sys Ω) (o ρ : ℝ) : Prop :=
  ∃ T N A A' Z σ g, R.IsCut T N A A' Z σ g ρ ∧ o = (1 - 2 * g) * σ ∧ 0 < exc N A ∧ Y.Over k F ∧ Sys.Covers k 0 Y (sys N A)

variable {R} {Z : R.P.Pt → Ω.Sub Unit}

theorem IsCut.new (c : R.IsCut T N A A' Z σ g ρ) : IsNew k Z := ⟨c.mem, T, c.countable, c.on_Z⟩

theorem IsCut.copy (c : R.IsCut T N A A' Z σ g ρ) (p : Equiv.Perm Site) :
    R.IsCut (p '' T) (perm p N) (perm p A) (perm p A') (fun y => perm p (Z y)) σ g ρ :=
  { c with
    countable := c.countable.image _
    on_N := On.image c.on_N p
    on_A := On.image c.on_A p
    on_A' := On.image c.on_A' p
    on_Z y := On.image (c.on_Z y) p
    source := k.perm_mem p c.source
    kernel := F.perm_mem p c.kernel
    large := F.perm_mem p c.large
    mem y := k.perm_mem p (c.mem y)
    le := by simpa using c.le
    sub := by simpa using c.sub
    top := by simpa [excess_eq_rank_sub_rank_inf₂, ← Hom.map_inf] using c.top
    cutPositiveOrderDefectLe := by
      refine le_trans ?_ (by simpa using c.cutPositiveOrderDefectLe : Letters.flaw R.P (σ * R.s) A' Z ≤ _)
      unfold Letters.flaw; split_ifs with h; exacts [R.P.copy p h c.large c.new, le_rfl]
    grow := by simpa using c.grow
    keep E e := by
      obtain ⟨K, x, x', m, o, l, z, r, h, h', t⟩ := c.keep E e
      exact ⟨perm p K, x, x', k.perm_mem p m, On.image o p, by simpa using l, by simpa using z, by simpa using r, by rwa [sys_perm],
        by rw [← sys_perm p] at h'; simpa using h', by simpa using t⟩ }

end Round
end SteinbergRankThree.Hodge.Letters
