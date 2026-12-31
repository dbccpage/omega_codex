import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Multiplicity.IterationData
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.PointWeightCost.Defs

noncomputable section

namespace SteinbergRankThree.Hodge.Letters
open GaussianFoundations GaussianFoundations.Galois Maass Hulls Filter

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {P : Points k F} {Y : Sys Ω} {s σ l Λ c c' e f g γ ε ρ u U : ℝ}

variable (P) in
def Family (Y : Sys Ω) (s c g ε : ℝ) : Prop := ∃ Q N A A' Z, k Q ∧ Q ≠ ⊥ ∧ sys N A = Y * sys Q ⊥ ∧ F A' ∧ IsNew k Z ∧
  (∀ y, exc N (Z y) ≤ c * exc N A) ∧ exc A' A ≤ g * exc N A ∧ flaw P s A' Z ≤ ε * exc N A

theorem Family.zero (y : Y.Over k F) (g0 : 0 ≤ g) (ε0 : 0 ≤ ε) : Family P Y 0 0 g ε :=
  ⟨⊤, Y.source, Y.kernel, Y.kernel, fun _ => Y.source, by simp, fun h => by simpa using congr(rk $h), by simp [← Sys.one_def], y.kernel,
    new_const y.source, by simp, by simpa using mul_nonneg g0 (exc_nonneg ..), (flaw_eq_zero_of_nonpos le_rfl).trans_le (mul_nonneg ε0 (exc_nonneg ..))⟩

theorem Family.mono (h : Family P Y s c g ε) (l : g ≤ γ) : Family P Y s c γ ε :=
  have ⟨Q, N, A, A', Z, q, q0, e, a, z, cor, grow, fl⟩ := h
  ⟨Q, N, A, A', Z, q, q0, e, a, z, cor, grow.trans (mul_le_mul_of_nonneg_right l (exc_nonneg ..)), fl⟩

theorem Family.family_of_not_vanishingCodimGe (h : ¬P.VanishingCodimGe Y s l Λ c) (p : 0 < s) (l0 : 0 < l) (Λ0 : 0 < Λ) (hc : c ≤ c') (hg : c ≤ g * l) (hε : c ≤ ε * Λ) :
    Family P Y s c' g ε := by
  classical
  simp only [Points.VanishingCodimGe, not_forall, ← Ultrafilter.eventually_not, not_le] at h
  obtain ⟨Q, N, A, A', Z, q, q0, e, a, z, h⟩ := h
  obtain ⟨y, hy⟩ := h.exists
  have r := exc_nonneg N A
  have h₁ := mul_nonneg l0.le (exc_nonneg A' A)
  have h₂ := mul_nonneg Λ0.le (P.nonneg p a z)
  have h₃ := exc_nonneg N (Z y)
  have z' : IsNew k fun y => if exc N (Z y) ≤ c * exc N A then Z y else ⊤ :=
    ⟨fun y => by split_ifs <;> simp [z.mem], z.sites.imp fun _ o => ⟨o.1, fun y => by split_ifs <;> simp [o.2]⟩⟩
  refine ⟨Q, N, A, A', _, q, q0, e, a, z', fun x => le_trans ?_ (mul_le_mul_of_nonneg_right hc r),
    le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_right hg r]) l0, ?_⟩
  · split_ifs with i
    exacts [i, by rw [excess_eq_zero₂.2 le_top]; linarith]
  · rw [positiveOrderDefect_eq_defect p]
    refine (P.mono p le_rfl a a z' z (h.mono fun x hx => (ite_eq_left (by linarith)).le)).trans (le_of_mul_le_mul_left ?_ Λ0)
    rw [excess_self₃]; linarith [mul_le_mul_of_nonneg_right hε r]

theorem excess_finsetInf_le₁₂ {α : Type*} {N : Ω.Sub Unit} {Z : α → Ω.Sub Unit} (h : ∀ y, exc N (Z y) ≤ c) (E : Finset α) :
    exc N (E.inf Z) ≤ E.card * c := by
  induction E using Finset.cons_induction with
  | empty => simp [excess_eq_zero₂.2 le_top]
  | cons y E _ ih => rw [Finset.inf_cons, Finset.card_cons]; push_cast; linarith [excess_inf_le₂ N (Z y) (E.inf Z), h y]

variable [Complete Ω] {R : Round k F} {B : Sys Ω → ℝ}

theorem Family.cuts (h : Family R.P Y (σ * R.s) c g R.ε) (rich : k.Rich) (swaps : k.Swaps F) (w : Splits k F B) (L : R.Letter = IsLetter k F B U)
    (y : Y.Over k F) (hσ : σ ∈ Set.Icc 0 R.C) (hρ : ρ ∈ Set.Icc 0 R.C) (g0 : 0 < g) (g1 : g ≤ 1 / 2) (u0 : 0 < u) (uU : u ≤ U) (b : ρ ^ 2 * B Y ≤ u)
    (full : (1 - e) * u ≤ Y.hull k u) (c0 : 0 ≤ c) (cost : R.m * c ≤ γ * u) (small : e + γ ≤ g ^ 2) (f0 : 0 ≤ f) (f1 : f ≤ 1)
    (loss : (1 + g) * (e + γ) + 3 * e ≤ 2 * f) : R.Cuts Y ((1 - 2 * g) * σ) (ρ * (1 - f)) := by
  obtain ⟨Q, N, A, A', Z, q, q0, eq, a', z, cor, grow, fl⟩ := h
  have o := y.mul (Sys.over_const q q0)
  rw [← Sys.hull_mul_const rich y.source (Sys.over_const q q0) u0.le] at full
  rw [← w.const y q q0] at b
  rw [← eq] at o full b
  obtain ⟨n, a, pos⟩ := Sys.over_sys.1 o
  rw [Sys.hull_sys, le_div_iff₀ pos] at full
  obtain ⟨J, j, compl⟩ := rich.exists_isCompl (rich.swaps_iff_le_exchangeable.1 swaps (F.sup (R.le n) a))
  have same {K D} (i : K ≤ N) (d : D ≤ N ⊔ A) : K ⊓ D = K ⊓ (D ⊔ J) := by
    rw [← inf_eq_left.2 (le_sup_of_le_left i : K ≤ N ⊔ A), inf_assoc, inf_assoc, inf_comm _ (D ⊔ J), sup_inf_assoc_of_le _ d,
      compl.symm.inf_eq_bot, sup_bot_eq, inf_eq_right.2 d]
  have rank {K} (i : K ≤ N) : exc K (A ⊔ J) = exc K A := by rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, same i le_sup_right]
  obtain ⟨S, cS, oZ⟩ := z.sites
  obtain ⟨T, cT, sub, oN, oA, oA', oJ⟩ := Site.exists_large ((Site.eventually_subset cS).and <| (eventually_on N).and <| (eventually_on A).and <|
    (eventually_on A').and (eventually_on J))
  have large := F.sup a' (F.sup a (R.le j))
  refine ⟨T, N, A ⊔ J, A' ⊔ (A ⊔ J), fun y => N ⊓ Z y, σ, g, ?_, rfl, by rwa [rank le_rfl], y, fun M m Λ l => ?_⟩
  on_goal 2 =>
    rw [← Sys.hull_mul_congr n m.source l (same le_rfl le_sup_right), eq, mul_right_comm,
      Sys.hull_mul_const rich (Sys.source_mem_mul y.source m.source) (Sys.over_const q q0) l]
    simp
  exact {
    order := hσ
    share := ⟨g0.le, by linarith⟩
    radius := ⟨mul_nonneg hρ.1 (by linarith), (mul_le_of_le_one_right hρ.1 (by linarith)).trans hρ.2⟩
    countable := cT
    on_N := oN
    on_A := Class.sup _ oA oJ
    on_A' := Class.sup _ oA' (Class.sup _ oA oJ)
    on_Z y := Class.inf _ oN (On.mono (oZ y) sub)
    source := n
    kernel := F.sup a (R.le j)
    large
    mem y := k.inf n (z.mem y)
    le := le_sup_right
    sub _ := inf_le_left
    top := by rw [exc, exc, top_sup_eq, ← sup_assoc, compl.sup_eq_top]
    cutPositiveOrderDefectLe := by rw [rank le_rfl]; exact (flaw_le_flaw_of_le large a' (new_inf (new_const n) z) z le_rfl le_sup_left inf_le_right).trans fl
    grow := by rw [rank le_rfl]; linarith [excess_sup_le₂ A' (A ⊔ J) (A ⊔ J), excess_self₃ (A ⊔ J), excess_mono₃ (le_refl A') (le_sup_left : A ≤ A ⊔ J)]
    keep E card := by
      have p : 0 ≤ (1 - g) * u := mul_nonneg (by linarith) u0.le
      have m := isMinimiser (k.inf n (k.finsetInf (s := E) fun y _ => z.mem y)) p A
      have oK := on_minimiser (k := k) p (Class.inf _ oN (Class.finsetInf (s := E) _ fun y _ => On.mono (oZ y) sub)) oA
      generalize minimiser k ((1 - g) * u) (N ⊓ E.inf Z) A = K at m oK
      have i := m.le.trans inf_le_left
      obtain ⟨share, x, x', h, h', sum⟩ := w.mean_minimiser (γ := γ) R.le u0 uU hρ.1 n a g0.le g1 b inf_le_left full
        (by grw [excess_self_inf₃, excess_finsetInf_le₁₂ cor E, ← mul_assoc, card, cost]) m
      rw [L, rank le_rfl]
      refine ⟨K, x, x', m.mem, oK, i, fun y t => m.le.trans (inf_le_inf_left _ (Finset.inf_le t)), le_of_mul_le_mul_left ?_ g0,
        h.congr m.mem (same i le_sup_right), h'.congr n ?_, le_trans ?_ sum⟩
      · rw [rank i]; linarith [mul_le_mul_of_nonneg_right small pos.le]
      · rw [sup_right_comm]; exact same le_rfl (sup_le le_sup_right (le_sup_of_le_left i))
      · linarith [mul_le_mul_of_nonneg_left loss (mul_nonneg pos.le hρ.1)] }

end SteinbergRankThree.Hodge.Letters
