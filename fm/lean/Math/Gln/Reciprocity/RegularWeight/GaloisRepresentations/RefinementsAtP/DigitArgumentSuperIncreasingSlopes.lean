import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.Defs
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.LevelFixedVector
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.IwahoriEigenvectors
section

open scoped BigOperators
set_option linter.unusedVariables false
noncomputable section
namespace SemistableCompatibility.LocalGlobalCompatOfFlag
section dig

theorem list_lo (lo : ℤ) : ∀ L : List ℤ, (∀ x ∈ L, lo ≤ x) → (L.length : ℤ) * lo ≤ L.sum
  | [], _ => by simp
  | a :: L, h => by
    have := list_lo lo L fun x hx => h x (List.mem_cons_of_mem _ hx)
    have ha := h a (List.mem_cons_self)
    simp only [List.length_cons, List.sum_cons, Nat.cast_succ]
    linarith

theorem list_hi (hi : ℤ) : ∀ L : List ℤ, (∀ x ∈ L, x ≤ hi) → L.sum ≤ (L.length : ℤ) * hi
  | [], _ => by simp
  | a :: L, h => by
    have := list_hi hi L fun x hx => h x (List.mem_cons_of_mem _ hx)
    have ha := h a (List.mem_cons_self)
    simp only [List.length_cons, List.sum_cons, Nat.cast_succ]
    linarith

theorem lowSum_lo (M : Multiset ℤ) (lo : ℤ) (i : ℕ) (hi : i ≤ M.card) (h : ∀ x ∈ M, lo ≤ x) :
    (i : ℤ) * lo ≤ SemistableCompatibility.lowSum M i := by
  unfold SemistableCompatibility.lowSum
  have hl : ((M.sort (· ≤ ·)).take i).length = i := by
    rw [List.length_take, Multiset.length_sort]; omega
  have := list_lo lo ((M.sort (· ≤ ·)).take i) fun x hx =>
    h x ((Multiset.mem_sort _).1 (List.mem_of_mem_take hx))
  rwa [hl] at this

theorem lowSum_tot (M : Multiset ℤ) (hi' : ℤ) (i : ℕ) (hi : i ≤ M.card) (h : ∀ x ∈ M, x ≤ hi') :
    M.sum - ((M.card - i : ℕ) : ℤ) * hi' ≤ SemistableCompatibility.lowSum M i := by
  unfold SemistableCompatibility.lowSum
  set L := M.sort (· ≤ ·)
  have hs : M.sum = L.sum := by
    conv_lhs => rw [← Multiset.sort_eq M (· ≤ ·)]
    rw [Multiset.sum_coe]
  have hd : (L.drop i).length = M.card - i := by rw [List.length_drop, Multiset.length_sort]
  have := list_hi hi' (L.drop i) fun x hx => h x ((Multiset.mem_sort _).1 (List.mem_of_mem_drop hx))
  rw [hd] at this
  have e := List.sum_take_add_sum_drop L i
  linarith

theorem gap_mono {N : ℕ} {C : ℝ} (hC : 0 ≤ C) {L : ℕ → ℝ} (hg : ∀ j, j + 1 < N → C * (L j - L 0) < L (j + 1) - L j) :
    ∀ j, j < N → L 0 ≤ L j ∧ ∀ i ≤ j, L i ≤ L j := by
  intro j
  induction j with
  | zero => intro _; exact ⟨le_rfl, fun i hi => by rw [Nat.le_zero.1 hi]⟩
  | succ j ih =>
    intro hj
    obtain ⟨h0, h1⟩ := ih (by omega)
    have g := hg j hj
    have : 0 ≤ C * (L j - L 0) := mul_nonneg hC (by linarith)
    refine ⟨by linarith, fun i hi => ?_⟩
    rcases Nat.lt_or_ge i (j + 1) with h | h
    · have := h1 i (by omega); linarith
    · rw [le_antisymm hi h]

theorem digit {C : ℝ} : ∀ (N : ℕ) (L : ℕ → ℝ) (m : ℕ → ℕ), (N : ℝ) ≤ C →
    (∀ j, j + 1 < N → C * (L j - L 0) < L (j + 1) - L j) → ∑ l ∈ Finset.range N, m l = N →
    ∑ l ∈ Finset.range N, (m l : ℝ) * L l = ∑ l ∈ Finset.range N, L l → ∀ l < N, m l = 1
  | 0, L, m, _, _, _, _ => fun l hl => absurd hl (Nat.not_lt_zero _)
  | K + 1, L, m, hC, hg, hs, hL => by
    have hC0 : (0 : ℝ) ≤ C := le_trans (Nat.cast_nonneg _) hC
    have mono := gap_mono hC0 hg
    rw [Finset.sum_range_succ] at hs hL
    rw [Finset.sum_range_succ] at hL
    set A := ∑ l ∈ Finset.range K, m l with hA
    have hAr : (A : ℝ) = (K : ℝ) + 1 - m K := by
      have : A + m K = K + 1 := hs
      have := congrArg (fun x : ℕ => (x : ℝ)) this
      push_cast at this; linarith
    have hLK0 := (mono K (by omega)).1
    have key : m K = 1 := by
      rcases K.eq_zero_or_pos with hK | hK
      · subst hK; simpa [hA] using hs
      have hK1 := mono (K - 1) (by omega)
      have lo : (A : ℝ) * L 0 ≤ ∑ l ∈ Finset.range K, (m l : ℝ) * L l := by
        rw [hA, Nat.cast_sum, Finset.sum_mul]
        exact Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_left
          (mono l (by simp at hl; omega)).1 (Nat.cast_nonneg _)
      have hi : ∑ l ∈ Finset.range K, (m l : ℝ) * L l ≤ (A : ℝ) * L (K - 1) := by
        rw [hA, Nat.cast_sum, Finset.sum_mul]
        exact Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_left
          ((mono (K - 1) (by omega)).2 l (by simp at hl; omega)) (Nat.cast_nonneg _)
      have tlo : (K : ℝ) * L 0 ≤ ∑ l ∈ Finset.range K, L l := by
        have := Finset.sum_le_sum (s := Finset.range K) fun l hl => (mono l (by simp at hl; omega)).1
        simpa using this
      have thi : ∑ l ∈ Finset.range K, L l ≤ (K : ℝ) * L (K - 1) := by
        have := Finset.sum_le_sum (s := Finset.range K) fun l hl =>
          (mono (K - 1) (by omega)).2 l (show l ≤ K - 1 by simp at hl; omega)
        simpa using this
      have g := hg (K - 1) (by omega)
      rw [Nat.sub_add_cancel hK] at g
      have hCK : (K : ℝ) ≤ C := by
        have : ((K + 1 : ℕ) : ℝ) ≤ C := hC
        push_cast at this; linarith
      have d0 : 0 ≤ L (K - 1) - L 0 := by linarith [hK1.1]
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have hm : m K = 0 := by omega
        rw [hm] at hL hAr
        simp only [Nat.cast_zero, zero_mul, add_zero] at hL
        have h3 : (K : ℝ) * (L (K - 1) - L 0) ≤ C * (L (K - 1) - L 0) := mul_le_mul_of_nonneg_right hCK d0
        rw [hAr] at hi
        simp only [Nat.cast_zero, sub_zero] at hi
        have e1 : ((K : ℝ) + 1) * L (K - 1) = K * L (K - 1) + L (K - 1) := by ring
        have e2 : (K : ℝ) * (L (K - 1) - L 0) = K * L (K - 1) - K * L 0 := by ring
        have e3 : C * (L (K - 1) - L 0) = C * L (K - 1) - C * L 0 := by ring
        linarith
      · have hm : (2 : ℝ) ≤ m K := by exact_mod_cast h
        have e1 : ((m K : ℝ) - 1) * (L K - L 0) ≥ L K - L 0 := by
          have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (m K : ℝ) - 1 by linarith) (sub_nonneg.2 hLK0)
          linarith
        have h3 : (K : ℝ) * (L (K - 1) - L 0) ≤ C * (L (K - 1) - L 0) := mul_le_mul_of_nonneg_right hCK d0
        rw [hAr] at lo
        have e2 : (K : ℝ) * (L (K - 1) - L 0) = K * L (K - 1) - K * L 0 := by ring
        have e3 : C * (L (K - 1) - L 0) = C * L (K - 1) - C * L 0 := by ring
        have e4 : ((m K : ℝ) - 1) * (L K - L 0) = (m K : ℝ) * L K - (m K : ℝ) * L 0 - L K + L 0 := by ring
        have e5 : ((K : ℝ) + 1 - m K) * L 0 = K * L 0 + L 0 - (m K : ℝ) * L 0 := by ring
        have hK1' := hK1.1
        linarith
    rw [key] at hL hs
    simp only [Nat.cast_one, one_mul] at hL
    have hL' : ∑ l ∈ Finset.range K, (m l : ℝ) * L l = ∑ l ∈ Finset.range K, L l := by linarith
    have ih := digit K L m (by push_cast at hC ⊢; linarith) (fun j hj => hg j (by omega)) (by omega) hL'
    intro l hl
    rcases Nat.lt_or_ge l K with h | h
    · exact ih l h
    · rw [show l = K by omega, key]

end dig
end SemistableCompatibility.LocalGlobalCompatOfFlag
end
end
section

open scoped BigOperators Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge
set_option linter.unusedVariables false
noncomputable section
namespace SemistableCompatibility.LocalGlobalCompatOfFlag
section cp
variable {p : ℕ} [Fact p.Prime]

def NegLogNormSequence {N : ℕ} (β : Fin N → Qp p) (l : ℕ) : ℝ := if h : l < N then -Real.log ‖β ⟨l, h⟩‖ else 0

theorem Lf_eq_neg_log_norm {N : ℕ} (β : Fin N → Qp p) (l : Fin N) : NegLogNormSequence β l = -Real.log ‖β l‖ := by
  simp [NegLogNormSequence, l.2]

theorem multiset_eq_of_prod_eq {N : ℕ} (β : Fin N → Qp p) (h0 : ∀ l, β l ≠ 0)
    (hg : ∀ j, j + 1 < N → (N : ℝ) * (NegLogNormSequence β j - NegLogNormSequence β 0) < NegLogNormSequence β (j + 1) - NegLogNormSequence β j) :
    Function.Injective β ∧ ∀ t : Multiset (Qp p), t.card = N → (∀ x ∈ t, x ∈ Finset.univ.val.map β) →
      t.prod = (Finset.univ.val.map β).prod → t = Finset.univ.val.map β := by
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have mono := gap_mono hN0 hg
  have strict : ∀ i j : ℕ, i < j → j < N → NegLogNormSequence β i < NegLogNormSequence β j := by
    intro i j hij hj
    induction j with
    | zero => omega
    | succ j ih =>
      have g := hg j hj
      have h1 : 0 ≤ (N : ℝ) * (NegLogNormSequence β j - NegLogNormSequence β 0) := mul_nonneg hN0 (by linarith [(mono j (by omega)).1])
      rcases Nat.lt_or_ge i j with h | h
      · linarith [ih h (by omega)]
      · rw [show i = j by omega]; linarith
  have inj : Function.Injective β := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · have := strict a b h b.2
      rw [Lf_eq_neg_log_norm, Lf_eq_neg_log_norm, hab] at this; exact lt_irrefl _ this
    · have := strict b a h a.2
      rw [Lf_eq_neg_log_norm, Lf_eq_neg_log_norm, hab] at this; exact lt_irrefl _ this
  refine ⟨inj, fun t hc hmem hprod => ?_⟩
  set m : Fin N → ℕ := fun l => t.count (β l) with hm
  have hsub : t.toFinset ⊆ Finset.univ.image β := fun x hx => by
    obtain ⟨l, -, rfl⟩ := Multiset.mem_map.1 (hmem x (Multiset.mem_toFinset.1 hx))
    exact Finset.mem_image_of_mem _ (Finset.mem_univ l)
  have hsum : ∑ l, m l = N := by
    have e := Multiset.toFinset_sum_count_eq t
    rw [Finset.sum_subset (f := fun a => t.count a) hsub
      (fun x _ hx => Multiset.count_eq_zero.2 (fun h => hx (Multiset.mem_toFinset.2 h))),
      Finset.sum_image fun a _ b _ h => inj h, hc] at e
    exact e
  have hpt : t.prod = ∏ l, β l ^ m l := by
    rw [Finset.prod_multiset_count, Finset.prod_subset (f := fun a => a ^ t.count a) hsub (fun x _ hx => by
      rw [Multiset.count_eq_zero.2 (fun h => hx (Multiset.mem_toFinset.2 h)), pow_zero]),
      Finset.prod_image fun a _ b _ h => inj h]
  have hps : (Finset.univ.val.map β).prod = ∏ l, β l := rfl
  have hlog : ∑ l, (m l : ℝ) * (-Real.log ‖β l‖) = ∑ l, (-Real.log ‖β l‖) := by
    have e := congrArg (fun x : Qp p => Real.log ‖x‖) (hpt.symm.trans (hprod.trans hps))
    simp only [norm_prod, norm_pow] at e
    rw [Real.log_prod (fun l _ => pow_ne_zero _ (norm_ne_zero_iff.2 (h0 l))),
      Real.log_prod (fun l _ => norm_ne_zero_iff.2 (h0 l))] at e
    simp only [Real.log_pow] at e
    simp only [mul_neg, Finset.sum_neg_distrib, e]
  obtain ⟨m', hm'⟩ : ∃ m' : ℕ → ℕ, ∀ l : Fin N, m' l = m l :=
    ⟨fun l => if h : l < N then m ⟨l, h⟩ else 0, fun l => dif_pos l.2⟩
  have e1 : ∑ l ∈ Finset.range N, m' l = N := by
    rw [← Fin.sum_univ_eq_sum_range, Finset.sum_congr rfl fun l _ => hm' l]
    exact hsum
  have e2 : ∑ l ∈ Finset.range N, (m' l : ℝ) * NegLogNormSequence β l = ∑ l ∈ Finset.range N, NegLogNormSequence β l := by
    rw [← Fin.sum_univ_eq_sum_range (fun l => (m' l : ℝ) * NegLogNormSequence β l), ← Fin.sum_univ_eq_sum_range (NegLogNormSequence β)]
    simp only [hm', Lf_eq_neg_log_norm]
    exact hlog
  have one := digit N (NegLogNormSequence β) m' le_rfl hg e1 e2
  have hm1 : ∀ l, m l = 1 := fun l => by
    have := one l l.2
    rwa [hm'] at this
  refine Multiset.ext.2 fun a => ?_
  by_cases ha : ∃ l, β l = a
  · obtain ⟨l, rfl⟩ := ha
    rw [Multiset.count_map_eq_count' _ _ inj, Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ l)]
    exact hm1 l
  · push Not at ha
    rw [Multiset.count_eq_zero.2 (fun h => by
        obtain ⟨l, -, rfl⟩ := Multiset.mem_map.1 (hmem a h); exact ha l rfl),
      Multiset.count_eq_zero.2 (fun h => by
        obtain ⟨l, -, rfl⟩ := Multiset.mem_map.1 h; exact ha l rfl)]

end cp
end SemistableCompatibility.LocalGlobalCompatOfFlag
end
end
section

open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
open ComplexEmbedding (conjugate)
set_option linter.unusedVariables false
noncomputable section
namespace SemistableCompatibility.LocalGlobalCompatOfFlag
section mv
variable {k : Fld} {n : ℕ}

def mvT (τ : Fin n → (k →+* ℂ)) (j : Fin n) (τ' : k →+* ℂ) (i : Fin (n + 1)) : ℤ :=
  (if τ' = τ j ∧ (i : ℕ) < n - j then 1 else 0) - (if τ' = conjugate (τ j) ∧ (i.rev : ℕ) < n - j then 1 else 0)

def mvS (a : (k →+* ℂ) → Fin (n + 1) → ℤ) (τ : Fin n → (k →+* ℂ)) (s : Fin n → ℕ) : (k →+* ℂ) → Fin (n + 1) → ℤ :=
  fun τ' i => a τ' i + ∑ j, (s j : ℤ) * mvT τ j τ' i

theorem weightStep_antitone (τ : Fin n → (k →+* ℂ)) (j : Fin n) (τ' : k →+* ℂ) : Antitone (mvT τ j τ') := by
  intro i i' h
  have h' : (i : ℕ) ≤ i' := h
  have hr : (i'.rev : ℕ) ≤ i.rev := by simp only [Fin.val_rev]; omega
  have a1 : (if τ' = τ j ∧ (i' : ℕ) < n - j then (1 : ℤ) else 0) ≤ (if τ' = τ j ∧ (i : ℕ) < n - j then 1 else 0) := by
    by_cases hτ : τ' = τ j
    · simp only [hτ, true_and]; split_ifs <;> omega
    · simp [hτ]
  have a2 : (if τ' = conjugate (τ j) ∧ (i.rev : ℕ) < n - j then (1 : ℤ) else 0) ≤
      (if τ' = conjugate (τ j) ∧ (i'.rev : ℕ) < n - j then 1 else 0) := by
    by_cases hτ : τ' = conjugate (τ j)
    · simp only [hτ, true_and]; split_ifs <;> omega
    · simp [hτ]
  unfold mvT
  linarith

theorem movedWeight_antitone {a : (k →+* ℂ) → Fin (n + 1) → ℤ} (ha : ∀ τ', Antitone (a τ')) (τ : Fin n → (k →+* ℂ))
    (s : Fin n → ℕ) (τ' : k →+* ℂ) : Antitone (mvS a τ s τ') := by
  intro i i' h
  unfold mvS
  have h1 := ha τ' h
  have h2 : ∑ j, (s j : ℤ) * mvT τ j τ' i' ≤ ∑ j, (s j : ℤ) * mvT τ j τ' i :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (weightStep_antitone τ j τ' h) (Nat.cast_nonneg _)
  linarith

theorem cc (τ : k →+* ℂ) : conjugate (conjugate τ) = τ := star_star τ

theorem weightStep_conjugate (τ : Fin n → (k →+* ℂ)) (j : Fin n) (τ' : k →+* ℂ) (i : Fin (n + 1)) :
    mvT τ j (conjugate τ') i = -mvT τ j τ' i.rev := by
  have e1 : (conjugate τ' = τ j) ↔ (τ' = conjugate (τ j)) :=
    ⟨fun h => by rw [← h, cc], fun h => by rw [h, cc]⟩
  have e2 : (conjugate τ' = conjugate (τ j)) ↔ (τ' = τ j) :=
    ⟨fun h => by rw [← cc τ', h, cc], fun h => by rw [h]⟩
  simp only [mvT, e1, e2, Fin.rev_rev]
  ring

theorem movedWeight_conjugate {a : (k →+* ℂ) → Fin (n + 1) → ℤ} (hc : ∀ τ' i, a (conjugate τ') i = -a τ' i.rev)
    (τ : Fin n → (k →+* ℂ)) (s : Fin n → ℕ) (τ' : k →+* ℂ) (i : Fin (n + 1)) :
    mvS a τ s (conjugate τ') i = -mvS a τ s τ' i.rev := by
  simp only [mvS, hc, weightStep_conjugate, mul_neg, Finset.sum_neg_distrib]
  ring

def firstMoves (s : Fin n → ℕ) (t : ℕ) : Fin n → ℕ := fun j => if (j : ℕ) < t then s j else 0

theorem movedWeight_succ (a : (k →+* ℂ) → Fin (n + 1) → ℤ) (τ : Fin n → (k →+* ℂ)) (s : Fin n → ℕ) (t : Fin n)
    (τ' : k →+* ℂ) (i : Fin (n + 1)) :
    mvS a τ (firstMoves s (t + 1)) τ' i = mvS a τ (firstMoves s t) τ' i + (s t : ℤ) * mvT τ t τ' i := by
  simp only [mvS]
  rw [add_assoc, ← Finset.add_sum_erase _ _ (Finset.mem_univ t), ← Finset.add_sum_erase _ _ (Finset.mem_univ t)]
  have e : ∑ j ∈ Finset.univ.erase t, ((firstMoves s (t + 1) j : ℕ) : ℤ) * mvT τ j τ' i =
      ∑ j ∈ Finset.univ.erase t, ((firstMoves s t j : ℕ) : ℤ) * mvT τ j τ' i := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≠ t := Finset.ne_of_mem_erase hj
    have : (j : ℕ) ≠ t := fun h => hj' (Fin.ext h)
    simp only [firstMoves]
    by_cases h : (j : ℕ) < t
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  rw [e]
  simp only [firstMoves, lt_irrefl, if_false, Nat.lt_succ_self, if_true, Nat.cast_zero, zero_mul]
  ring

theorem weightStep_eq_zero_of_ne {τ : Fin n → (k →+* ℂ)} {t : Fin n} {τ' : k →+* ℂ} (h1 : τ' ≠ τ t) (h2 : τ' ≠ conjugate (τ t))
    (i : Fin (n + 1)) : mvT τ t τ' i = 0 := by
  simp [mvT, h1, h2]

theorem weightStep_self {τ : Fin n → (k →+* ℂ)} {t : Fin n} (h : τ t ≠ conjugate (τ t)) (i : Fin (n + 1)) :
    mvT τ t (τ t) i = if (i : ℕ) < n - t then 1 else 0 := by
  simp [mvT, h]

theorem nearW_movedWeight_succ {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) [NumberField k] (a : (k →+* ℂ) → Fin (n + 1) → ℤ)
    (τ : Fin n → (k →+* ℂ)) (s : Fin n → ℕ) (t : Fin n) (w : Pl k) (M : ℕ)
    (hτ : τ t ≠ conjugate (τ t)) (hd : (Ideal.absNorm w.asIdeal - 1) * p ^ M ∣ s t) :
    NonPolarizableAndCovers.IsNearWeight₂ (mvS a τ (firstMoves s t)) (mvS a τ (firstMoves s (t + 1))) (τ t) w p M := by
  refine ⟨fun τ' h1 h2 => funext fun i => by rw [movedWeight_succ, weightStep_eq_zero_of_ne h1 h2, mul_zero, add_zero], fun i => ?_⟩
  rw [movedWeight_succ, weightStep_self hτ, add_sub_cancel_left]
  exact Dvd.dvd.mul_right (Int.natCast_dvd_natCast.2 hd) _

theorem movedWeight_of_ne_conjugate {a : (k →+* ℂ) → Fin (n + 1) → ℤ} {τ : Fin n → (k →+* ℂ)} (s : Fin n → ℕ) {τ' : k →+* ℂ}
    (h : ∀ j, τ' ≠ conjugate (τ j)) (i : Fin (n + 1)) :
    mvS a τ s τ' i = a τ' i + ∑ j, if τ' = τ j ∧ (i : ℕ) < n - j then (s j : ℤ) else 0 := by
  simp only [mvS, mvT, h, false_and, if_false, sub_zero]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem movedWeight_apply_self {a : (k →+* ℂ) → Fin (n + 1) → ℤ} {τ : Fin n → (k →+* ℂ)} (hi : Function.Injective τ) (s : Fin n → ℕ)
    {t : Fin n} (h : ∀ j, τ t ≠ conjugate (τ j)) (i : Fin (n + 1)) :
    mvS a τ s (τ t) i = a (τ t) i + if (i : ℕ) < n - t then (s t : ℤ) else 0 := by
  rw [movedWeight_of_ne_conjugate s h, Finset.sum_eq_single t]
  · simp
  · intro j _ hj
    have : τ t ≠ τ j := fun e => hj (hi e).symm
    simp [this]
  · simp

theorem movedWeight_eq_of_ne {a : (k →+* ℂ) → Fin (n + 1) → ℤ} {τ : Fin n → (k →+* ℂ)} (s : Fin n → ℕ) {τ' : k →+* ℂ}
    (h : ∀ j, τ' ≠ conjugate (τ j)) (h' : ∀ j, τ' ≠ τ j) : mvS a τ s τ' = a τ' := by
  funext i
  rw [movedWeight_of_ne_conjugate s h]
  simp [h']

end mv
end SemistableCompatibility.LocalGlobalCompatOfFlag
end
end
section

open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
open ComplexEmbedding (conjugate)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SemistableCompatibility.LocalGlobalCompatOfFlag
section it
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {n : ℕ}

def Stage (ι : Ql p ≃+* ℂ) (l : AlgebraicWeight₂ (A0 k n)) (S T : Finset (Pl k)) (α : Pl k → Fin (n + 1) → ℂ) (r : Rep (n + 1) (Ol p))
    (τ : Fin n → (k →+* ℂ)) (D0 g : ℕ) (δ : ℝ) (t : ℕ) : Prop :=
  ∃ s : Fin n → ℕ, (∀ j : Fin n, t ≤ j → s j = 0) ∧
    (∀ j : Fin n, (j : ℕ) < t → D0 ∣ s j ∧ g * (1 + ∑ i ∈ Finset.univ.filter (fun i : Fin n => i < j), s i) ≤ s j) ∧
    ∃ (l' : AlgebraicWeight₂ (A0 k n)) (D' : DefiniteUnitaryForms₂ l') (Y' : Submodule ℂ D'.M.Y) (lam' : Pl k → Multiset ℂ) (α' : Pl k → Fin (n + 1) → ℂ)
      (r' : Rep (n + 1) (Ol p)), l'.a = mvS l.a τ s ∧ NonPolarizableAndCovers.PointWithGaloisRep ι D' S T Y' lam' α' r' ∧
      (∀ g ∈ Gal k, ‖(gen r' g).val.trace - (gen r g).val.trace‖ ≤ t * δ) ∧
      ∀ w ∈ T, ∀ i, ‖NonPolarizableAndCovers.normalisedRefinement ι l'.a w (α' w) i - NonPolarizableAndCovers.normalisedRefinement ι l.a w (α w) i‖ ≤ t * δ ∧
        ‖NonPolarizableAndCovers.normalisedRefinement ι l'.a w (α' w) i‖ = ‖NonPolarizableAndCovers.normalisedRefinement ι l.a w (α w) i‖

theorem movedWeight_zero (a : (k →+* ℂ) → Fin (n + 1) → ℤ) (τ : Fin n → (k →+* ℂ)) : mvS a τ 0 = a := by
  funext τ' i; simp [mvS]

theorem stage_zero {l : AlgebraicWeight₂ (A0 k n)} {D : DefiniteUnitaryForms₂ l} {S T : Finset (Pl k)} {Y : Submodule ℂ D.M.Y} {lam α}
    {r : Rep (n + 1) (Ol p)} (hpt : NonPolarizableAndCovers.PointWithGaloisRep ι D S T Y lam α r) (τ : Fin n → (k →+* ℂ)) (D0 g : ℕ) (δ : ℝ) :
    Stage ι l S T α r τ D0 g δ 0 :=
  ⟨0, fun _ _ => rfl, fun j h => absurd h (Nat.not_lt_zero _), l, D, Y, lam, α, r, (movedWeight_zero _ _).symm, hpt,
    fun g _ => by simp, fun w _ i => by simp⟩

theorem stage_succ (hG : NonPolarizableAndCovers.GaloisWeightInterpolation) {l : AlgebraicWeight₂ (A0 k n)} {S T : Finset (Pl k)} {α : Pl k → Fin (n + 1) → ℂ}
    {r : Rep (n + 1) (Ol p)} {w : Pl k} (hB : IsLargeCMField k (n + 1)) (hP : NonPolarizableAndCovers.IwahoriPlaceSets p S T) (hw : w ∈ T)
    {τ : Fin n → (k →+* ℂ)} (hτw : ∀ t, NonPolarizableAndCovers.OvT ι (τ t) w) (hτc : ∀ t, τ t ≠ conjugate (τ t))
    {D0 g : ℕ} (hD0 : 0 < D0) {δ : ℝ} (hδ : 0 < δ) (t : ℕ) (ht : t < n) (h : Stage ι l S T α r τ D0 g δ t) :
    Stage ι l S T α r τ D0 g δ (t + 1) := by
  obtain ⟨s, hs0, hs1, l', D', Y', lam', α', r', hl', hpt', htr, hnrf⟩ := h
  set tt : Fin n := ⟨t, ht⟩
  obtain ⟨M, hM⟩ := hG k p ι n l' D' S T Y' lam' α' r' (τ tt) w hB hP hw (hτw tt) hpt' δ hδ
  set val := D0 * ((Ideal.absNorm w.asIdeal - 1) * p ^ M) *
    (g * (1 + ∑ i ∈ Finset.univ.filter (fun i : Fin n => i < tt), s i) + 1)
  set s' := Function.update s tt val
  have e0 : firstMoves s' t = s := funext fun j => by
    simp only [firstMoves, s']
    by_cases hj : (j : ℕ) < t
    · rw [if_pos hj, Function.update_of_ne (fun e => by rw [e] at hj; exact lt_irrefl _ hj)]
    · rw [if_neg hj, hs0 j (by omega)]
  have e1 : firstMoves s' (t + 1) = s' := funext fun j => by
    simp only [firstMoves]
    by_cases hj : (j : ℕ) < t + 1
    · rw [if_pos hj]
    · rw [if_neg hj]
      simp only [s']
      rw [Function.update_of_ne (fun e => by rw [e] at hj; exact hj (Nat.lt_succ_self _)), hs0 j (by omega)]
  have hd : (Ideal.absNorm w.asIdeal - 1) * p ^ M ∣ s' tt := by
    simp only [s', Function.update_self, val]
    exact Dvd.dvd.mul_right (Dvd.intro_left _ rfl) _
  have hnear := nearW_movedWeight_succ ι l.a τ s' tt w M (hτc tt) hd
  rw [e0, ← hl', show (tt : ℕ) + 1 = t + 1 from rfl, e1] at hnear
  obtain ⟨l'', D'', Y'', lam'', α'', r'', hl'', hpt'', htr', hnrf'⟩ :=
    hM (mvS l.a τ s') (movedWeight_antitone l.anti τ s') (movedWeight_conjugate l.cj τ s') hnear
  refine ⟨s', fun j hj => ?_, fun j hj => ?_, l'', D'', Y'', lam'', α'', r'', hl'', hpt'', fun g hg => ?_, fun w' hw' i => ?_⟩
  · simp only [s']
    rw [Function.update_of_ne (fun e => by rw [e] at hj; exact absurd hj (by simp [tt])), hs0 j (by omega)]
  · by_cases hjt : j = tt
    · subst hjt
      simp only [s', Function.update_self, val]
      refine ⟨Dvd.dvd.mul_right (Dvd.dvd.mul_right dvd_rfl _) _, ?_⟩
      have e2 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i < tt), Function.update s tt val i =
          ∑ i ∈ Finset.univ.filter (fun i : Fin n => i < tt), s i :=
        Finset.sum_congr rfl fun i hi => Function.update_of_ne (ne_of_lt (Finset.mem_filter.1 hi).2) _ _
      rw [e2]
      have hq : 1 ≤ D0 * ((Ideal.absNorm w.asIdeal - 1) * p ^ M) := by
        have h1 : 1 ≤ D0 := hD0
        have h2 : 1 ≤ Ideal.absNorm w.asIdeal - 1 := by
          have := NumberField.HeightOneSpectrum.one_lt_absNorm w; omega
        have h3 : 1 ≤ p ^ M := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
        exact Nat.one_le_iff_ne_zero.2 (by positivity)
      exact le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ hq)
    · have hj' : (j : ℕ) < t := by
        have : (j : ℕ) ≠ t := fun e => hjt (Fin.ext e)
        omega
      obtain ⟨a1, a2⟩ := hs1 j hj'
      simp only [s']
      rw [Function.update_of_ne hjt]
      refine ⟨a1, ?_⟩
      have e2 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i < j), Function.update s tt val i =
          ∑ i ∈ Finset.univ.filter (fun i : Fin n => i < j), s i :=
        Finset.sum_congr rfl fun i hi => Function.update_of_ne (fun e => by
          have := (Finset.mem_filter.1 hi).2
          rw [e] at this
          exact absurd (Fin.lt_def.1 this) (by simp [tt]; omega)) _ _
      rw [e2]; exact a2
  · have := norm_sub_le_norm_sub_add_norm_sub ((gen r'' g).val.trace) ((gen r' g).val.trace) ((gen r g).val.trace)
    have h1 := htr' g hg
    have h2 := htr g hg
    push_cast
    linarith
  · obtain ⟨a1, a2⟩ := hnrf' w' hw' i
    obtain ⟨b1, b2⟩ := hnrf w' hw' i
    rw [hl'', ← hl'] at *
    refine ⟨?_, a2.trans b2⟩
    have := norm_sub_le_norm_sub_add_norm_sub (NonPolarizableAndCovers.normalisedRefinement ι (mvS l.a τ s') w' (α'' w') i)
      (NonPolarizableAndCovers.normalisedRefinement ι l'.a w' (α' w') i) (NonPolarizableAndCovers.normalisedRefinement ι l.a w' (α w') i)
    push_cast
    linarith

theorem iter (hG : NonPolarizableAndCovers.GaloisWeightInterpolation) {l : AlgebraicWeight₂ (A0 k n)} {D : DefiniteUnitaryForms₂ l} {S T : Finset (Pl k)} {Y : Submodule ℂ D.M.Y} {lam α}
    {r : Rep (n + 1) (Ol p)} {w : Pl k} (hB : IsLargeCMField k (n + 1)) (hP : NonPolarizableAndCovers.IwahoriPlaceSets p S T) (hw : w ∈ T)
    (hpt : NonPolarizableAndCovers.PointWithGaloisRep ι D S T Y lam α r) {τ : Fin n → (k →+* ℂ)} (hτw : ∀ t, NonPolarizableAndCovers.OvT ι (τ t) w)
    (hτc : ∀ t, τ t ≠ conjugate (τ t)) {D0 : ℕ} (hD0 : 0 < D0) (g : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Fin n → ℕ, (∀ j : Fin n, D0 ∣ s j ∧ g * (1 + ∑ i ∈ Finset.univ.filter (fun i : Fin n => i < j), s i) ≤ s j) ∧
    ∃ (l' : AlgebraicWeight₂ (A0 k n)) (D' : DefiniteUnitaryForms₂ l') (Y' : Submodule ℂ D'.M.Y) (lam' : Pl k → Multiset ℂ) (α' : Pl k → Fin (n + 1) → ℂ)
      (r' : Rep (n + 1) (Ol p)), l'.a = mvS l.a τ s ∧ NonPolarizableAndCovers.PointWithGaloisRep ι D' S T Y' lam' α' r' ∧
      (∀ g ∈ Gal k, ‖(gen r' g).val.trace - (gen r g).val.trace‖ ≤ ε) ∧
      ∀ w ∈ T, ∀ i, ‖NonPolarizableAndCovers.normalisedRefinement ι l'.a w (α' w) i - NonPolarizableAndCovers.normalisedRefinement ι l.a w (α w) i‖ ≤ ε ∧
        ‖NonPolarizableAndCovers.normalisedRefinement ι l'.a w (α' w) i‖ = ‖NonPolarizableAndCovers.normalisedRefinement ι l.a w (α w) i‖ := by
  set δ := ε / (n + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hnδ : (n : ℝ) * δ ≤ ε := by
    simp only [δ]
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have all : ∀ t, t ≤ n → Stage ι l S T α r τ D0 g δ t := by
    intro t
    induction t with
    | zero => intro _; exact stage_zero hpt τ D0 g δ
    | succ t ih => intro ht; exact stage_succ hG hB hP hw hτw hτc hD0 hδ t ht (ih (by omega))
  obtain ⟨s, -, hs1, l', D', Y', lam', α', r', hl', hpt', htr, hnrf⟩ := all n le_rfl
  exact ⟨s, fun j => hs1 j j.2, l', D', Y', lam', α', r', hl', hpt', fun g hg => (htr g hg).trans hnδ,
    fun w hw i => ⟨(hnrf w hw i).1.trans hnδ, (hnrf w hw i).2⟩⟩

end it
end SemistableCompatibility.LocalGlobalCompatOfFlag
end
end
section

open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace SemistableCompatibility.SmallestWeightSum

theorem sum_lt (n m : ℕ) (hm : m ≤ n + 1) (s : ℤ) :
    ∑ x : Fin (n + 1), (if (x : ℕ) < m then s else 0) = (m : ℤ) * s := by
  rw [Fin.sum_univ_eq_sum_range (fun x => if x < m then s else 0), Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul]
  congr 2
  have : (Finset.range (n + 1)).filter (· < m) = Finset.range m := by
    ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [this, Finset.card_range]

theorem sum_bd (n C : ℕ) (la : Fin (n + 1) → ℤ) (hC : ∀ x, -(C : ℤ) ≤ la x ∧ la x ≤ C) :
    -((n + 1 : ℕ) : ℤ) * C ≤ ∑ x, NonPolarizableAndCovers.exW la x ∧ ∑ x, NonPolarizableAndCovers.exW la x ≤ ((n + 1 : ℕ) : ℤ) * (C + n) := by
  have h1 : ∑ _x : Fin (n + 1), (-(C : ℤ)) ≤ ∑ x, NonPolarizableAndCovers.exW la x :=
    Finset.sum_le_sum fun x _ => by unfold NonPolarizableAndCovers.exW; have := (hC x).1; have : (0 : ℤ) ≤ ((n - x.val : ℕ) : ℤ) := by positivity
                                    linarith
  have h2 : ∑ x, NonPolarizableAndCovers.exW la x ≤ ∑ _x : Fin (n + 1), ((C : ℤ) + n) :=
    Finset.sum_le_sum fun x _ => by
      unfold NonPolarizableAndCovers.exW
      have := (hC x).2
      have : ((n - x.val : ℕ) : ℤ) ≤ n := by exact_mod_cast Nat.sub_le n x.val
      linarith
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1 h2
  constructor <;> push_cast at * <;> linarith

theorem card_map (n : ℕ) (wt : Fin (n + 1) → ℤ) : (Finset.univ.val.map wt).card = n + 1 := by simp

theorem core0 (n C : ℕ) (wt : Fin (n + 1) → ℤ) (lo : ℤ) (hlo : -(C : ℤ) ≤ lo) (h : ∀ x, lo ≤ wt x) (i : ℕ)
    (hi : i ≤ n + 1) : 0 ≤ SemistableCompatibility.lowSum (Finset.univ.val.map wt) i + ((3 * (n + 1) * (C + n) : ℕ) : ℤ) := by
  have h1 := SemistableCompatibility.LocalGlobalCompatOfFlag.lowSum_lo (Finset.univ.val.map wt) lo i (by rw [card_map]; exact hi) fun y hy => by
    obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 hy
    exact h x
  have h2 : (i : ℤ) * (-(C : ℤ)) ≤ i * lo := mul_le_mul_of_nonneg_left hlo (by positivity)
  have h3 : (i : ℤ) ≤ n + 1 := by exact_mod_cast hi
  have h4 : (i : ℤ) * C ≤ (n + 1) * C := mul_le_mul_of_nonneg_right h3 (by positivity)
  have h5 : (0 : ℤ) ≤ (n + 1) * n := by positivity
  push_cast
  nlinarith

theorem core1 (n C : ℕ) (la : Fin (n + 1) → ℤ) (hC : ∀ x, -(C : ℤ) ≤ la x ∧ la x ≤ C) (s t : ℕ) (ht : t < n)
    (wt : Fin (n + 1) → ℤ)
    (hsum : ∑ x, wt x = ∑ x, NonPolarizableAndCovers.exW (fun x => la x + if (x : ℕ) < n - t then (s : ℤ) else 0) x)
    (hhi : ∀ x, wt x ≤ la 0 + s + n) (i : ℕ) (hi : i ≤ n + 1) (hti : t + 1 ≤ i) :
    (((i - (t + 1)) * s : ℕ) : ℤ) ≤ SemistableCompatibility.lowSum (Finset.univ.val.map wt) i + ((3 * (n + 1) * (C + n) : ℕ) : ℤ) := by
  have e : ∑ x, NonPolarizableAndCovers.exW (fun x => la x + if (x : ℕ) < n - t then (s : ℤ) else 0) x =
      ∑ x, NonPolarizableAndCovers.exW la x + ∑ x : Fin (n + 1), (if (x : ℕ) < n - t then (s : ℤ) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold NonPolarizableAndCovers.exW
    ring
  rw [sum_lt n (n - t) (by omega)] at e
  have hb := sum_bd n C la hC
  have h1 := SemistableCompatibility.LocalGlobalCompatOfFlag.lowSum_tot (Finset.univ.val.map wt) (la 0 + s + n) i (by rw [card_map]; exact hi) fun y hy => by
    obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 hy
    exact hhi x
  rw [card_map] at h1
  have hs : (Finset.univ.val.map wt).sum = ∑ x, wt x := rfl
  rw [hs, hsum, e] at h1
  have c1 : (((n + 1 - i : ℕ)) : ℤ) = n + 1 - i := by push_cast [Nat.cast_sub hi]; ring
  have c2 : (((n - t : ℕ)) : ℤ) = n - t := by push_cast [Nat.cast_sub ht.le]; ring
  have c3 : (((i - (t + 1)) * s : ℕ) : ℤ) = (i - t - 1) * s := by push_cast [Nat.cast_sub hti]; ring
  rw [c1, c2] at h1
  rw [c3]
  have h0 : la 0 ≤ C := (hC 0).2
  have hn : (0 : ℤ) ≤ n + 1 - i := by have : (i : ℤ) ≤ n + 1 := by exact_mod_cast hi
                                      linarith
  have p1 : ((n : ℤ) + 1 - i) * (la 0 + n) ≤ (n + 1 - i) * (C + n) := mul_le_mul_of_nonneg_left (by linarith) hn
  have p2 : ((n : ℤ) + 1 - i) * (C + n) ≤ (n + 1) * (C + n) :=
    mul_le_mul_of_nonneg_right (by have : (0 : ℤ) ≤ i := by positivity
                                   linarith) (by positivity)
  have p3 : ((n + 1 : ℕ) : ℤ) * C ≤ (n + 1) * (C + n) := by push_cast; nlinarith
  push_cast at hb ⊢
  nlinarith

theorem abs_bd {α : Type} [Fintype α] (n : ℕ) (a : α → Fin (n + 1) → ℤ) (τ : α) (x : Fin (n + 1)) :
    -(((∑ τ', ∑ y, (a τ' y).natAbs : ℕ)) : ℤ) ≤ a τ x ∧ a τ x ≤ ((∑ τ', ∑ y, (a τ' y).natAbs : ℕ) : ℤ) := by
  have h1 : (a τ x).natAbs ≤ ∑ y, (a τ y).natAbs :=
    Finset.single_le_sum (f := fun y => (a τ y).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
  have h2 : ∑ y, (a τ y).natAbs ≤ ∑ τ', ∑ y, (a τ' y).natAbs :=
    Finset.single_le_sum (f := fun τ' => ∑ y, (a τ' y).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ τ)
  have h3 : ((a τ x).natAbs : ℤ) ≤ ((∑ τ', ∑ y, (a τ' y).natAbs : ℕ) : ℤ) := by exact_mod_cast h1.trans h2
  constructor <;> cases abs_le.1 (show |a τ x| ≤ _ from (Int.abs_eq_natAbs (a τ x)).symm ▸ h3) <;> assumption

end SemistableCompatibility.SmallestWeightSum
end
end
