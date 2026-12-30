import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Multiplicity.IterationData

noncomputable section

namespace SteinbergRankThree.Hodge.Letters.Round
open GaussianFoundations GaussianFoundations.Galois Maass Hulls

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} (R : Round k F) {X Y : Sys Ω} {N A A' N₁ A₁ K W₁ W₂ : Ω.Sub Unit} {T T₁ : Set Site} {n : ℕ}
  {σ g o o' ρ ρ' r t t₁ t₂ : ℝ}

def Counts (n : ℕ) (ρ r t : ℝ) (X : Sys Ω) : Prop := ∀ (M : Sys Ω) (Λ α w : ℝ), k M.source → 0 ≤ Λ → 0 ≤ α →
  (∀ Y ρ', Prods R.Letter n Y ρ' → ρ + w - R.D ≤ ρ' → Y.rank * α ≤ (Y * M).raw k Λ) → r * α * (1 - t - R.tail n w) ≤ (X * M).raw k Λ

structure IsWords (n : ℕ) (o ρ : ℝ) (T : Set Site) (N A : Ω.Sub Unit) (W : ℝ → R.P.Pt → Ω.Sub Unit) (B : ℝ → Ω.Sub Unit) : Prop where
  countable : T.Countable
  on_N : On T N
  on_A : On T A
  on_B (z) : On T (B z)
  on_W (x y) : On T (W x y)
  source : k N
  kernel : F A
  large (z) : F (B z)
  mem (x y) : k (W x y)
  le (z) : A ≤ B z
  top : exc ⊤ A = exc N A
  wordPositiveOrderDefectLe (x z) : flaw R.P ((o + x + z - 2 * R.D) * R.s) (B z) (W x) ≤ 5 ^ n * R.ε * exc N A
  gain (z) : exc N A * (1 - R.tail n z) ≤ exc N (B z)
  counts (E : Finset R.P.Pt) (x) : E.card ≤ R.m → R.Counts n ρ (exc N A) (R.tail n x) (sys (N ⊓ E.inf (W x)) A)

theorem isWords_zero : R.IsWords 0 0 0 ∅ ⊤ ⊥ (fun x _ => if R.D ≤ x then ⊥ else ⊤) fun z => if R.D ≤ z then ⊤ else ⊥ where
  countable := Set.countable_empty
  on_N := by simp
  on_A := by simp
  on_B z := by split_ifs <;> simp
  on_W x y := by split_ifs <;> simp
  source := by simp
  kernel := by simp
  large z := by split_ifs <;> simp
  mem x y := by split_ifs <;> simp
  le _ := bot_le
  top := rfl
  wordPositiveOrderDefectLe x z := by
    refine le_trans ?_ (show 0 ≤ _ by simpa using R.ε_nonneg)
    split_ifs
    on_goal 4 => exact (flaw_eq_zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith) R.s_pos.le)).le
    all_goals exact positiveOrderDefect_const_nonpos R.le (by simp) (by simp) (by simp)
  gain z := by
    split_ifs with h
    exacts [by simpa using R.one_le_tail h, by simpa using R.tail_nonneg 0 z]
  counts E x _ M Λ α w m l a H := by
    have t := R.tail_nonneg 0
    by_cases h : R.D ≤ x ∨ R.D ≤ w
    · refine (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (exc_nonneg ..) a) ?_).trans (Sys.unnormalised_nonneg l)
      obtain h | h := h <;> linarith [R.one_le_tail h, t x, t w]
    rw [not_or] at h
    have := H 1 0 .one (by linarith [not_le.1 h.2])
    simp only [ite_eq_right h.1, Finset.inf_top, inf_idem, ← Sys.rank_sys, ← Sys.one_def, Sys.rank_one] at this ⊢
    linarith [mul_nonneg a (t x), mul_nonneg a (t w)]

variable {R}

theorem Counts.mul {M : Sys Ω} {Λ α β w x : ℝ} (h : R.Counts n ρ r t X) (y : Mean k R.Letter Y x) (s : k X.source) (r0 : 0 ≤ r) (b : ρ' ∈ Set.Icc 0 R.C)
    (m : k M.source) (l : 0 ≤ Λ) (a : 0 ≤ α) (β0 : 0 ≤ β) (step : ∀ ξ, -R.C ≤ ξ → ξ ≤ R.C → R.tail n (w + ξ) ≤ R.tail (n + 1) w + β * ξ)
    (H : ∀ Y ρ₁, Prods R.Letter (n + 1) Y ρ₁ → ρ' + ρ + w - R.D ≤ ρ₁ → Y.rank * α ≤ (Y * M).raw k Λ) :
    r * α * (Y.rank * (1 - t - R.tail (n + 1) w) + β * (x - Y.rank * ρ')) ≤ (Y * X * M).raw k Λ := by
  rw [mul_assoc Y]
  refine le_trans (by linarith) (y (X * M) Λ (r * α * (1 - t - R.tail (n + 1) w - β * ρ')) (r * α * β) (Sys.source_mem_mul s m) l (by positivity) ?_)
  intro Z ρ₁ z
  have ⟨lo, hi⟩ := R.bound z
  have := h (Z * M) Λ (Z.rank * α) (w + (ρ' - ρ₁)) (Sys.source_mem_mul (R.source z) m) l (mul_nonneg Z.rank_nonneg a) fun Y ρ₂ p le => by
    rw [← mul_assoc, ← mul_assoc, ← Sys.rank_mul, mul_comm Y]; exact H _ _ (.mul z p) (by linarith)
  rw [mul_left_comm X] at this
  linarith [mul_le_mul_of_nonneg_left (step (ρ' - ρ₁) (by linarith [b.1]) (by linarith [b.2])) (mul_nonneg r0 (mul_nonneg Z.rank_nonneg a))]

namespace IsWords
variable {W : ℝ → R.P.Pt → Ω.Sub Unit} {B : ℝ → Ω.Sub Unit} {Z : R.P.Pt → Ω.Sub Unit} (h : R.IsWords n o ρ T₁ N₁ A₁ W B)
include h

theorem new (x) : IsNew k (W x) := ⟨h.mem x, T₁, h.countable, h.on_W x⟩

variable (c : R.IsCut T N A A' Z σ g ρ') (d : Disjoint T T₁)
include c d

theorem positiveOrderDefect_succ_le (x z : ℝ) : Letters.flaw R.P (((1 - 2 * g) * σ + o + x + z - 2 * R.D) * R.s)
    ((A' ⊔ B (z + -(g * σ))) ⊓ (A ⊔ B (z + (σ - g * σ)))) (Z ⊓ W (x + -(g * σ)) ⊔ (fun _ => N) ⊓ W (x + (σ - g * σ))) ≤
      5 ^ (n + 1) * R.ε * (exc N A * exc N₁ A₁) := by
  have term {A₂ Z} (ξ ζ e : ℝ) (a : F A₂) (i : IsNew k Z) (oa : On T A₂) (oz : ∀ y, On T (Z y)) (l : A ≤ A₂)
      (f : Letters.flaw R.P (((1 - 2 * g) * σ - ξ - ζ) * R.s) A₂ Z ≤ e) :
      Letters.flaw R.P (((1 - 2 * g) * σ + o + x + z - 2 * R.D) * R.s) (A₂ ⊔ B (z + ζ)) (Z ⊓ W (x + ξ)) ≤
        e * exc N₁ A₁ + 5 ^ n * R.ε * exc N₁ A₁ * exc N A := by
    refine le_trans (le_of_eq (by congr 1; ring)) ((flaw_add_sup_inf_le a (h.large _) i (h.new _) oa oz (On.compl (h.on_B _) d)
      fun y => On.compl (h.on_W _ y) d).trans (add_le_add (mul_le_mul_of_nonneg f ?_ (positiveOrderDefect_nonneg a i) (exc_nonneg ..))
        (mul_le_mul_of_nonneg (h.wordPositiveOrderDefectLe (x + ξ) (z + ζ)) ?_ (positiveOrderDefect_nonneg (h.large _) (h.new _)) (exc_nonneg ..))))
    exacts [(excess_mono₃ le_rfl (h.le _)).trans h.top.le, (excess_mono₃ le_rfl l).trans c.top.le]
  have i := new_const (P := R.P) c.source
  have i₁ := new_inf c.new (h.new (x + -(g * σ)))
  have i₂ := new_inf i (h.new (x + (σ - g * σ)))
  have a₁ := F.sup c.large (h.large (z + -(g * σ)))
  have a₂ := F.sup c.kernel (h.large (z + (σ - g * σ)))
  refine (positiveOrderDefect_inf_le a₁ a₂ (new_sup i₁ i₂)).trans ((add_le_add (positiveOrderDefect_sup_le a₁ i₁ i₂) (positiveOrderDefect_sup_le a₂ i₁ i₂)).trans ?_)
  rw [pow_succ]
  linarith [term (-(g * σ)) (-(g * σ)) _ c.large c.new c.on_A' c.on_Z c.le (le_trans (le_of_eq (by congr 1; ring)) c.cutPositiveOrderDefectLe),
    term (-(g * σ)) (σ - g * σ) 0 c.kernel c.new c.on_A c.on_Z le_rfl (flaw_eq_zero_of_nonpos (by linarith)).le,
    term (σ - g * σ) (-(g * σ)) 0 c.large i c.on_A' (fun _ => c.on_N) c.le (flaw_eq_zero_of_nonpos (by linarith)).le,
    term (σ - g * σ) (σ - g * σ) 0 c.kernel i c.on_A (fun _ => c.on_N) le_rfl (flaw_eq_zero_of_nonpos (by linarith [mul_nonneg c.order.1 R.s_pos.le])).le,
    le_mul_of_one_le_left (mul_nonneg R.ε_nonneg (mul_nonneg (exc_nonneg N A) (exc_nonneg N₁ A₁))) (one_le_pow₀ (n := n) (by norm_num : (1 : ℝ) ≤ 5))]

theorem gain_succ (z : ℝ) : exc N A * exc N₁ A₁ * (1 - R.tail (n + 1) z) ≤ exc (N ⊓ N₁) ((A' ⊔ B (z + -(g * σ))) ⊓ (A ⊔ B (z + (σ - g * σ)))) := by
  have e := excess_inf_eq_add₂ N A' A
  rw [inf_eq_right.2 c.le] at e
  have t := R.tail_two n z c.order c.share (exc_nonneg N A') (exc_nonneg (N ⊓ A') A) (e ▸ (excess_mono₃ inf_le_right le_rfl).trans c.grow)
  have l : exc (N ⊓ A' ⊓ N₁) (A ⊔ B (z + (σ - g * σ))) ≤ exc (N ⊓ N₁ ⊓ (A' ⊔ B (z + -(g * σ)))) (A ⊔ B (z + (σ - g * σ))) := by
    rw [inf_right_comm]; gcongr; exact le_sup_left
  rw [excess_inf_sup_of_on_compl₂ (Class.inf _ c.on_N c.on_A') c.on_A (On.compl h.on_N d) (On.compl (h.on_B _) d)] at l
  rw [excess_inf_eq_add₂, excess_inf_sup_of_on_compl₂ c.on_N c.on_A' (On.compl h.on_N d) (On.compl (h.on_B _) d), e]
  linarith [mul_le_mul_of_nonneg_left t (exc_nonneg N₁ A₁), mul_le_mul_of_nonneg_left (h.gain (z + -(g * σ))) (exc_nonneg N A'),
    mul_le_mul_of_nonneg_left (h.gain (z + (σ - g * σ))) (exc_nonneg (N ⊓ A') A)]

theorem counts_succ (E : Finset R.P.Pt) (x : ℝ) (e : E.card ≤ R.m) : R.Counts (n + 1) (ρ' + ρ) (exc N A * exc N₁ A₁) (R.tail (n + 1) x)
    (sys (N ⊓ N₁ ⊓ E.inf fun y => Z y ⊓ W (x + -(g * σ)) y ⊔ N ⊓ W (x + (σ - g * σ)) y) (A ⊔ A₁)) := by
  intro M Λ α w m l a H
  obtain ⟨K, μ, μ', kK, oK, sub, z, share, h₁, h₂, sum⟩ := c.keep E e
  obtain ⟨β, β0, step⟩ := R.tail_step n w
  have part {N A μ} (x) (y : Mean k R.Letter (sys N A) μ) (on : On T N) (oa : On T A) :=
    ((h.counts E x e).mul y (Sys.source_mem_sys.2 (k.inf h.source (k.finsetInf fun y _ => h.mem x y))) (exc_nonneg ..) c.radius m l a β0 step H).trans_eq
      congr(Sys.raw ($(sys_mul on oa (On.compl (Class.inf _ h.on_N (Class.finsetInf (s := E) _ fun y _ => h.on_W x y)) d) (On.compl h.on_A d)) * M) k Λ)
  have p₁ := part (x + -(g * σ)) h₁ oK c.on_A
  have p₂ := part (x + (σ - g * σ)) h₂ c.on_N (Class.sup _ c.on_A oK)
  refine le_trans (le_trans ?_ (add_le_add p₁ (p₂.trans (Sys.unnormalizedHull_mul_mono l ?_ ?_ M))))
    (Sys.mul_add_quot (k.inf kK (k.inf h.source (k.finsetInf fun y _ => h.mem _ y))) l ?_ _ M)
  · have t := R.tail_two n x c.order c.share (exc_nonneg K A) (exc_nonneg N (A ⊔ K)) (by rw [exc_sup_eq_sub_of_le sub]; linarith)
    have r := mul_nonneg (exc_nonneg N₁ A₁) a
    simp only [Sys.rank_sys, exc_sup_eq_sub_of_le sub] at t ⊢
    linarith [mul_le_mul_of_nonneg_left t r, mul_le_mul_of_nonneg_left sum (mul_nonneg r β0)]
  · exact le_inf (inf_le_inf_left _ inf_le_left) (Finset.le_inf fun y m => le_sup_of_le_right (inf_le_inf_left _ (inf_le_of_right_le (Finset.inf_le m))))
  · exact sup_le (sup_le_sup_right le_sup_left _) (inf_le_of_left_le (le_sup_of_le_left le_sup_right))
  · exact le_inf (inf_le_inf sub inf_le_left) (Finset.le_inf fun y m => le_sup_of_le_left (inf_le_inf (z y m) (inf_le_of_right_le (Finset.inf_le m))))

theorem succ : R.IsWords (n + 1) ((1 - 2 * g) * σ + o) (ρ' + ρ) (T ∪ T₁) (N ⊓ N₁) (A ⊔ A₁)
    (fun x y => Z y ⊓ W (x + -(g * σ)) y ⊔ N ⊓ W (x + (σ - g * σ)) y) fun z => (A' ⊔ B (z + -(g * σ))) ⊓ (A ⊔ B (z + (σ - g * σ))) :=
  have e := excess_inf_sup_of_on_compl₂ c.on_N c.on_A (On.compl h.on_N d) (On.compl h.on_A d)
  { countable := c.countable.union h.countable
    on_N := Class.inf _ (On.inl c.on_N) (On.inr h.on_N)
    on_A := Class.sup _ (On.inl c.on_A) (On.inr h.on_A)
    on_B _ := Class.inf _ (Class.sup _ (On.inl c.on_A') (On.inr (h.on_B _))) (Class.sup _ (On.inl c.on_A) (On.inr (h.on_B _)))
    on_W _ y := Class.sup _ (Class.inf _ (On.inl (c.on_Z y)) (On.inr (h.on_W ..))) (Class.inf _ (On.inl c.on_N) (On.inr (h.on_W ..)))
    source := k.inf c.source h.source
    kernel := F.sup c.kernel h.kernel
    large _ := F.inf (F.sup c.large (h.large _)) (F.sup c.kernel (h.large _))
    mem _ y := k.sup (k.inf (c.mem y) (h.mem ..)) (k.inf c.source (h.mem ..))
    le _ := le_inf (sup_le_sup c.le (h.le _)) (sup_le_sup_left (h.le _) _)
    top := by rw [e, ← c.top, ← h.top, ← excess_inf_sup_of_on_compl₂ (by simp) c.on_A (by simp) (On.compl h.on_A d), inf_idem]
    wordPositiveOrderDefectLe := e ▸ h.positiveOrderDefect_succ_le c d
    gain := e ▸ h.gain_succ c d
    counts := e ▸ h.counts_succ c d }

end IsWords

variable (R) in
def Words (n : ℕ) (X : Sys Ω) (o ρ : ℝ) : Prop := ∃ T N A W B, R.IsWords n o ρ T N A W B ∧ 0 < exc N A ∧ X.Over k F ∧ Sys.Covers k 0 X (sys N A)

theorem Words.one : R.Words 0 1 0 0 := ⟨_, _, _, _, _, R.isWords_zero, by simp, .one, .refl _ _⟩

theorem Words.mul (h : R.Words n X o ρ) (c : R.Cuts Y o' ρ') : R.Words (n + 1) (Y * X) (o' + o) (ρ' + ρ) := by
  obtain ⟨T₁, N₁, A₁, W, B, h, p₁, x, cx⟩ := h
  obtain ⟨T, N, A, A', Z, σ, g, c, rfl, p, y, cy⟩ := c
  obtain ⟨π, d⟩ := Site.exists_disjoint c.countable h.countable
  have e := sys_mul_of_disjoint d.symm (c.copy π).on_N (c.copy π).on_A h.on_N h.on_A
  rw [sys_perm] at e
  refine ⟨_, _, _, _, _, h.succ (c.copy π) d.symm, ?_, y.mul x, e ▸ by simpa using cy.mul cx x (Sys.over_sys.2 ⟨c.source, c.kernel, p⟩)⟩
  rw [← Sys.rank_sys, ← e]; simpa using mul_pos p p₁

theorem Words.mul_pow (h : R.Words n X o ρ) (c : R.Cuts Y o' ρ') (j : ℕ) : R.Words (n + j) (Y ^ j * X) (j * o' + o) (j * ρ' + ρ) := by
  induction j with
  | zero => simpa using h
  | succ j ih => convert ih.mul c using 1 <;> first | rw [pow_succ', mul_assoc] | (push_cast; ring)

end SteinbergRankThree.Hodge.Letters.Round
