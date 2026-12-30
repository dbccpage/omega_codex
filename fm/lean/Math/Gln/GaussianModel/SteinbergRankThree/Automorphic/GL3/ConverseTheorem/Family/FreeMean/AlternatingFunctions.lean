import Mathlib

noncomputable section
namespace AutomorphicGLn.Family.Free
open Finset Function Equiv

variable {n : ℕ} {Φ : (Fin n → ℤ) → ℂ} {ν : Fin n → ℤ}

def Alt (Φ : (Fin n → ℤ) → ℂ) : Prop := ∀ (σ : Perm (Fin n)) ν, Φ (ν ∘ σ) = (Perm.sign σ : ℤ) * Φ ν

theorem Alt.swap (h : Alt Φ) {a b : Fin n} (ne : a ≠ b) (ν) : Φ (ν ∘ Equiv.swap a b) = -Φ ν := by
  simp [h _ ν, Perm.sign_swap ne]

theorem Alt.injective (h : Alt Φ) (ne : Φ ν ≠ 0) : Injective ν := by
  intro a b e
  by_contra hab
  have h1 := h.swap hab ν
  rw [show ν ∘ Equiv.swap a b = ν from funext (Equiv.apply_swap_eq_self e)] at h1
  exact ne (by linear_combination h1 / 2)

theorem existsUnique_sort (h : Injective ν) : ∃! σ : Perm (Fin n), StrictAnti (ν ∘ σ) := by
  have h1 : Antitone (ν ∘ Tuple.sort (-ν)) := fun a b hab => by simpa using Tuple.monotone_sort (-ν) hab
  refine ⟨_, h1.strictAnti_of_injective (h.comp (Equiv.injective _)), fun σ hσ => Equiv.ext fun a => h ?_⟩
  exact congrFun (Tuple.unique_antitone hσ.antitone h1) a

theorem sign_mul_sign (σ : Perm (Fin n)) : ((Perm.sign σ : ℤ) : ℂ) * (Perm.sign σ : ℤ) = 1 := by
  rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]

def mulH (j : ℕ) (Φ : (Fin n → ℤ) → ℂ) (ν : Fin n → ℤ) : ℂ := ∑ d ∈ piAntidiag univ j, Φ fun i => ν i - (d i : ℕ)

def mulPowerSum (j : ℕ) (Φ : (Fin n → ℤ) → ℂ) (ν : Fin n → ℤ) : ℂ := ∑ a, Φ (ν - Pi.single a (j : ℤ))

def mulPowerSumAdjoint (j : ℕ) (Φ : (Fin n → ℤ) → ℂ) (ν : Fin n → ℤ) : ℂ := ∑ a, if 0 ≤ ν a then Φ (ν + Pi.single a (j : ℤ)) else 0

theorem single_comp (σ : Perm (Fin n)) (a : Fin n) (j : ℤ) : (Pi.single (σ a) j : Fin n → ℤ) ∘ σ = Pi.single a j := by
  ext i; simp [Pi.single_apply]

theorem Alt.mulPowerSum_alternating (h : Alt Φ) (j) : Alt (mulPowerSum j Φ) := fun σ ν => by
  simp only [Free.mulPowerSum, mul_sum]
  refine Fintype.sum_equiv σ _ _ fun a => ?_
  rw [← h, Pi.sub_comp, single_comp]

theorem Alt.mulPowerSumAdjoint_alternating (h : Alt Φ) (j) : Alt (mulPowerSumAdjoint j Φ) := fun σ ν => by
  simp only [Free.mulPowerSumAdjoint, mul_sum]
  refine Fintype.sum_equiv σ _ _ fun a => ?_
  rw [mul_ite, ← h, Pi.add_comp, single_comp, mul_zero]; rfl

theorem Alt.mulH (h : Alt Φ) (j) : Alt (mulH j Φ) := fun σ ν => by
  simp only [Free.mulH, mul_sum]
  symm
  refine sum_equiv (σ.symm.arrowCongr (.refl ℕ)) (fun d => ?_) fun d _ => ?_
  · simp [Equiv.arrowCongr, Equiv.sum_comp σ d]
  · rw [← h]; rfl

theorem Alt.pieri (h : Alt Φ) (hν : StrictAnti ν) (j : ℕ) : Free.mulH j Φ ν =
    ∑ d ∈ piAntidiag univ j with ∀ i i' : Fin n, i.1 + 1 = i' → ν i' < ν i - (d i : ℕ), Φ fun i => ν i - (d i : ℕ) := by
  have key (m : ℕ) : Free.mulH j Φ ν = ∑ d ∈ piAntidiag univ j with
      ∀ i i' : Fin n, i.1 < m → i.1 + 1 = i' → ν i' < ν i - (d i : ℕ), Φ fun i => ν i - (d i : ℕ) := by
    induction m with
    | zero => simp [Free.mulH]
    | succ m ih =>
      rw [ih]
      by_cases hm : m + 1 < n
      swap
      · exact sum_congr (filter_congr fun d _ => ⟨fun H i i' _ e => H i i' (by omega) e,
          fun H i i' _ e => H i i' (by omega) e⟩) fun _ _ => rfl
      obtain ⟨a, ha⟩ : ∃ a : Fin n, a.1 = m := ⟨⟨m, by omega⟩, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b : Fin n, b.1 = m + 1 := ⟨⟨m + 1, hm⟩, rfl⟩
      have hab : a < b := by omega
      have lt := hν hab
      rw [← sum_filter_add_sum_filter_not _ fun d : Fin n → ℕ => ν b < ν a - d a]
      refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero _)
      · rw [filter_filter]
        refine sum_congr (filter_congr fun d _ => ⟨fun H i i' hi e => ?_,
          fun H => ⟨fun i i' _ e => H i i' (by omega) e, H a b (by omega) (by omega)⟩⟩) fun _ _ => rfl
        by_cases c : i.1 < m
        · exact H.1 i i' c e
        · rw [show i = a by omega, show i' = b by omega]; exact H.2
      let s (d : Fin n → ℕ) (i : Fin n) : ℕ := (ν i - (ν (Equiv.swap a b i) - d (Equiv.swap a b i))).toNat
      have hs (d : Fin n → ℕ) (hd : ¬ν b < ν a - d a) (i) : (s d i : ℤ) = ν i - (ν (Equiv.swap a b i) - d (Equiv.swap a b i)) := by
        refine Int.toNat_of_nonneg ?_
        rw [swap_apply_def]
        split_ifs with h1 h2 <;> subst_vars <;> omega
      have hs' (d : Fin n → ℕ) (hd : ¬ν b < ν a - d a) : ¬ν b < ν a - s d a := by
        rw [hs d hd, swap_apply_left]; omega
      have neg (d : Fin n → ℕ) (hd : ¬ν b < ν a - d a) : Φ (fun i => ν i - s d i) = -Φ fun i => ν i - d i := by
        rw [← h.swap hab.ne]; congr 1; ext i; simp [hs d hd]
      refine sum_involution (fun d _ => s d) (fun d hd => ?_) (fun d hd ne e => ?_) (fun d hd => ?_) fun d hd => ?_
      · simp [neg d (mem_filter.1 hd).2]
      · have := neg d (mem_filter.1 hd).2
        rw [show s d = d from e] at this
        exact ne (by linear_combination this / 2)
      · simp only [mem_filter, mem_piAntidiag, mem_univ, implies_true, and_true] at hd ⊢
        refine ⟨⟨?_, fun i i' hi e => ?_⟩, hs' d hd.2⟩
        · rw [← hd.1.1]; zify
          simp only [hs d hd.2, sum_sub_distrib]
          rw [Equiv.sum_comp _ ν, Equiv.sum_comp _ fun i => (d i : ℤ)]; ring
        · rw [hs d hd.2, swap_apply_of_ne_of_ne (by omega) (by omega)]
          have := hd.1.2 i i' hi e; omega
      · have hd := (mem_filter.1 hd).2
        ext i; zify
        rw [hs _ (hs' d hd), hs d hd]; simp
  rw [key n]
  exact sum_congr (filter_congr fun d _ => by simp) fun _ _ => rfl

theorem mulCompleteHomogeneous_zero : mulH 0 Φ = Φ := by ext; simp [mulH]

theorem newton (j : ℕ) (Φ : (Fin n → ℤ) → ℂ) (ν) : j * mulH j Φ ν = ∑ i ∈ Icc 1 j, mulPowerSum i (mulH (j - i) Φ) ν := by
  have h1 (i) (hi : i ∈ Icc 1 j) (a) : mulH (j - i) Φ (ν - Pi.single a (i : ℤ)) =
      ∑ d ∈ piAntidiag univ j, if i ≤ d a then Φ fun b => ν b - (d b : ℕ) else 0 := by
    rw [← sum_filter]
    have hi := mem_Icc.1 hi
    refine sum_bij (fun d _ => d + Pi.single a i) (fun d hd => ?_) (fun _ _ _ _ => add_right_cancel) (fun d hd => ?_) fun d _ => ?_
    · have : ∑ b, d b = j - i := (mem_piAntidiag.1 hd).1
      simp [sum_add_distrib, this, hi.2]
    · have hd := mem_filter.1 hd
      have e : d - Pi.single a i + Pi.single a i = d := by
        ext b; by_cases c : b = a <;> simp [c, hd.2]
      refine ⟨d - Pi.single a i, mem_piAntidiag.2 ⟨?_, by simp⟩, e⟩
      have : ∑ b, d b = j := (mem_piAntidiag.1 hd.1).1
      rw [← e] at this
      simp only [Pi.add_apply, sum_add_distrib, Fintype.sum_pi_single'] at this
      exact Nat.eq_sub_of_add_eq this
    · congr 1; ext b; by_cases c : b = a <;> simp [c]; ring
  simp only [mulPowerSum]
  rw [sum_congr rfl fun i hi => (sum_congr rfl fun a _ => h1 i hi a).trans sum_comm, sum_comm, mulH, mul_sum]
  refine sum_congr rfl fun d hd => ?_
  have hd : ∑ b, d b = j := (mem_piAntidiag.1 hd).1
  have h2 (a) : (Icc 1 j).filter (· ≤ d a) = Icc 1 (d a) := by
    have := hd ▸ single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (mem_univ a)
    ext; simp; omega
  rw [sum_comm]
  simp only [← sum_filter, h2]
  simp [← hd, sum_mul]

def height (ν : Fin n → ℤ) : ℤ := ∑ i, ν i - ∑ i ∈ range n, (i : ℤ)

theorem height_add (ν : Fin n → ℤ) (a j) : height (ν + Pi.single a j) = height ν + j := by
  simp [height, sum_add_distrib]; ring

theorem height_sub (ν : Fin n → ℤ) (a j) : height (ν - Pi.single a j) = height ν - j := by
  simp [height]; ring

theorem height_nonneg (inj : Injective ν) (pos : ∀ i, 0 ≤ ν i) : 0 ≤ height ν := by
  have := sum_range_le_sum (s := univ.image ν) (c := 0) (by simpa using pos)
  rw [card_image_of_injective _ inj, sum_image inj.injOn] at this
  simpa [height] using this

theorem filled (inj : Injective ν) (pos : ∀ i, 0 ≤ ν i) {m : ℤ} (h0 : 0 ≤ m) (h : height ν + m < n) : ∃ a, ν a = m := by
  by_contra! H
  have h1 := height_nonneg (ν := fun a => ν a - 1 + if ν a < m then 1 else 0)
    (fun a b e => inj (by have := H a; have := H b; dsimp only at e; split_ifs at e <;> omega))
    (fun a => by have := H a; have := pos a; split_ifs <;> omega)
  have h2 : #{a | ν a < m} ≤ #(Ico 0 m) := card_le_card_of_injOn ν (fun a ha => by simpa [pos a] using ha) inj.injOn
  simp [height, sum_add_distrib] at h1 h2 h
  omega

structure Low (l : ℤ) (Φ : (Fin n → ℤ) → ℂ) : Prop where
  alt : Alt Φ
  nonneg {ν : Fin n → ℤ} : Φ ν ≠ 0 → ∀ i, 0 ≤ ν i
  le {ν : Fin n → ℤ} : Φ ν ≠ 0 → height ν ≤ l

theorem Low.commutator {l : ℤ} (h : Low l Φ) {i : ℕ} (hi : l + i ≤ n) (j : ℕ) (ν) :
    mulPowerSumAdjoint j (mulPowerSum i Φ) ν = mulPowerSum i (mulPowerSumAdjoint j Φ) ν + if i = j then j * Φ ν else 0 := by
  by_cases inj : Injective ν
  swap
  · rw [not_imp_comm.1 ((h.alt.mulPowerSum_alternating i).mulPowerSumAdjoint_alternating j).injective inj, not_imp_comm.1 ((h.alt.mulPowerSumAdjoint_alternating j).mulPowerSum_alternating i).injective inj,
      not_imp_comm.1 h.alt.injective inj]
    simp
  have h1 : mulPowerSumAdjoint j (mulPowerSum i Φ) ν = mulPowerSum i (mulPowerSumAdjoint j Φ) ν +
      ∑ a, if 0 ≤ ν a ∧ ν a < i then Φ (ν + Pi.single a (j : ℤ) - Pi.single a (i : ℤ)) else 0 := by
    simp only [mulPowerSumAdjoint, mulPowerSum]
    rw [sum_comm, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [ite_sum_zero, ← sub_eq_iff_eq_add', ← sum_sub_distrib, Fintype.sum_eq_single a fun b ne => ?_]
    · simp only [sub_add_eq_add_sub, Pi.sub_apply, Pi.single_eq_same]
      split_ifs <;> first | omega | simp
    · simp [sub_add_eq_add_sub, ne.symm]
  rw [h1]; congr 1
  split_ifs with e
  · subst e
    simp only [add_sub_cancel_right, ← sum_filter, sum_const, nsmul_eq_mul]
    by_cases z : Φ ν = 0
    · simp [z]
    rw [card_bij (t := Ico 0 (i : ℤ)) (fun a _ => ν a) (by simp) (fun _ _ _ _ e => inj e)]
    · simp
    intro m hm
    have hm := mem_Ico.1 hm
    obtain ⟨a, rfl⟩ := filled inj (h.nonneg z) hm.1 (by have := h.le z; omega)
    exact ⟨a, by simpa using hm, rfl⟩
  · refine sum_eq_zero fun a _ => ite_eq_right_iff.2 fun ha => ?_
    by_contra z
    obtain ⟨b, hb⟩ := filled (h.alt.injective z) (h.nonneg z) ha.1 (by have := h.le z; omega)
    by_cases c : b = a
    · simp [c] at hb; omega
    · exact c (inj (by simpa [c] using hb))

end AutomorphicGLn.Family.Free
