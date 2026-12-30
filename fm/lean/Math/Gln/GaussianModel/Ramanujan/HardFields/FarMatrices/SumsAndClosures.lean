import Gln.GaussianModel.Ramanujan.HardFields.FarMatrices.NetworkComplexity

noncomputable section
namespace RamanujanBound.HardFields.Far
open Finset

variable {K P α I : Type} [Field K] [Fintype P] [DecidableEq P] [Nonempty P] [Fintype α] (a : P)

lemma builds_add {f g : (P → α) → K} (h : f + g ≠ 0) (m : ℕ) :
    Builds (st (f + g) ^ m) {r | ∃ j ≤ m, r = star K a ^ m * (st f ^ (j + 1) * st g ^ (m - j))} := by
  refine ⟨Fin (m + 1), inferInstance, _, fun j => ⟨j, j.is_le, rfl⟩, fun k => ?_⟩
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h
  simp only [mul_pow, ← pow_mul]
  rw [← st_power]
  have hS (S : Finset (Fin (m * k))) : #S ≤ m * k := card_finset_fin_le S
  let J (S : Finset (Fin (m * k))) : Fin (m + 1) := ⟨#S / k, Nat.lt_succ_of_le (Nat.div_le_of_le_mul (by linarith [hS S]))⟩
  refine splits_of_sum (Function.ne_iff.2 ⟨fun p _ => x p, prod_ne_zero_iff.2 fun _ _ => hx⟩)
    (fun j => ∑ S, if J S = j then fun x => (∏ i ∈ S, f fun p => x p i) * ∏ i ∈ Sᶜ, g fun p => x p i else 0)
    (fun j => st_sum a (by simp) fun S => ?_) fun x => ?_
  · split_ifs with e
    swap; simp
    subst e
    have (f : (P → α) → K) (S : Finset (Fin (m * k))) : st (fun x : P → _ → α => ∏ i ∈ S, f fun p => x p i) ≤ st f ^ #S :=
      prod_const (st f) ▸ st_prod S fun i => st_pull (fun _ x => x i) fun _ => rfl
    refine st_mul ((this f S).trans (Stock.pow_le _ ?_)) ((this g _).trans (Stock.pow_le _ ?_))
    · rcases k.eq_zero_or_pos with rfl | hk
      exacts [hS S, (Nat.lt_mul_div_succ _ hk).le.trans_eq (mul_comm ..)]
    · rw [card_compl, Fintype.card_fin, Nat.sub_mul]
      exact Nat.sub_le_sub_left (Nat.div_mul_le_self _ _) _
  · rw [← Finset.sum_apply, sum_comm]
    simp [power, Fintype.prod_add]

namespace IsMonotoneAdditiveOnTensorsPrice
variable {p : Stock K P → ℝ} (hp : IsMonotoneAdditiveOnTensorsPrice p) {x : ℝ}
include hp

theorem add {f g : (P → α) → K} (hf : p (st f) ≤ x) (hg : p (st g) ≤ x) : p (st (f + g)) ≤ x + p (star K a) := by
  have h0 := hp.nonneg (star K a)
  have hx := (hp.nonneg _).trans hf
  by_cases h : f + g = 0
  · rw [h, st_zero, hp.one]; positivity
  by_contra! k
  obtain ⟨m, hm⟩ := exists_lt_nsmul (sub_pos.2 k) x
  have := hp.le (x := m * (x + p (star K a)) + x) (by positivity) (builds_add a h m) (by
    rintro _ ⟨j, hj, rfl⟩
    simp only [hp.mul, hp.pow]
    grw [hf, hg]; push_cast [hj]; linarith)
  rw [hp.pow] at this; rw [nsmul_eq_mul] at hm; linarith

lemma sum (hx : 0 ≤ x) {f : I → (P → α) → K} (h : ∀ i, p (st (f i)) ≤ x) {j : ℕ} {s : Finset I} (hs : #s ≤ 2 ^ j) :
    p (st (∑ i ∈ s, f i)) ≤ x + j * p (star K a) := by
  classical
  induction j generalizing s with
  | zero =>
    obtain hs | hs := Nat.le_one_iff_eq_zero_or_eq_one.1 hs
    · simpa [card_eq_zero.1 hs, hp.one]
    · obtain ⟨i, rfl⟩ := card_eq_one.1 hs
      simpa using h i
  | succ j ih =>
    obtain ⟨t, ht, e⟩ := exists_subset_card_eq (Nat.div_le_self #s 2)
    rw [← sum_sdiff ht]
    refine (hp.add a (ih ?_) (ih (by omega))).trans (by push_cast; linarith)
    rw [card_sdiff_of_subset ht]; omega

theorem separate [Fintype I] (T : (P → α) → I) (t : I → K) (hx : 0 ≤ x) (ht : x < p (st (t ∘ T))) :
    ∃ F : MvPolynomial I K, F.eval t ≠ 0 ∧ ∀ s, p (st (s ∘ T)) ≤ x → F.eval s = 0 := by
  classical
  obtain ⟨a⟩ := ‹Nonempty P›
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j + 1) * Fintype.card I * p (star K a) < 2 ^ j * (p (st (t ∘ T)) - x) := by
    obtain ⟨j, h⟩ := ((((tendsto_pow_const_div_const_pow_of_one_lt 1 one_lt_two).comp (Filter.tendsto_add_atTop_nat 1)).mul_const
      (2 * Fintype.card I * p (star K a))).eventually_lt_const (u := p (st (t ∘ T)) - x) (by simpa)).exists
    rw [Function.comp, div_mul_eq_mul_div, div_lt_iff₀ (by positivity), pow_succ 2] at h
    exact ⟨j, by push_cast at h; linarith⟩
  let ν (s : I → K) (m : I → Fin (2 ^ (j + 1))) : K := ∏ i, s i ^ (m i).1
  suffices ν t ∉ Submodule.span K (ν '' {s | p (st (s ∘ T)) ≤ x}) by
    obtain ⟨φ, h, k⟩ := Submodule.exists_le_ker_of_notMem this
    obtain ⟨F, e⟩ : ∃ F : MvPolynomial I K, ∀ s, F.eval s = φ (ν s) :=
      ⟨∑ m : I → Fin (2 ^ (j + 1)), (∏ i, .X i ^ (m i).1) * .C (φ fun n => if m = n then 1 else 0), fun s => by
        rw [φ.pi_apply_eq_sum_univ (ν s)]; simp [ν]⟩
    exact ⟨F, by rwa [e], fun s hs => (e s).trans (k (Submodule.subset_span ⟨s, hs, rfl⟩))⟩
  intro h
  obtain ⟨v, hv, e, -⟩ := Submodule.exists_fun_fin_finrank_span_eq K (ν '' {s | p (st (s ∘ T)) ≤ x})
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (e.ge h)
  choose s hs hv using hv
  have e : ∑ i, (fun y => c i * power (2 ^ j) (s i ∘ T) y) = power (2 ^ j) (t ∘ T) := by
    ext y
    obtain ⟨m, e⟩ : ∃ m, ∀ s, power (2 ^ j) (s ∘ T) y = ν s m :=
      ⟨fun i => ⟨#{k | T (fun p => y p k) = i}, (card_finset_fin_le _).trans_lt (Nat.pow_lt_pow_succ one_lt_two)⟩,
        fun s => by simpa [ν, power] using (prod_fiberwise' univ (fun k => T fun p => y p k) s).symm⟩
    simp [e, hv, ← hc]
  have := hp.sum a (x := 2 ^ j * x) (f := fun i y => c i * power (2 ^ j) (s i ∘ T) y) (s := univ)
    (j := (j + 1) * Fintype.card I) (by positivity)
    (fun i => (hp.mono (st_mul (st_const _).le le_rfl)).trans (by simpa [st_power, hp.pow] using hs i))
    (by rw [card_fin]; exact (Submodule.finrank_le _).trans (by simp [pow_mul]))
  rw [e, st_power, hp.pow] at this; push_cast at this; linarith

end IsMonotoneAdditiveOnTensorsPrice

end RamanujanBound.HardFields.Far
