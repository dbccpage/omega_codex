import Gln.GaussianModel.Ramanujan.HardFields.FarMatrices.Wires
import Gln.GaussianModel.Foundations.CostComplexityMeasures.SupportingFunctionalsPrice.FunctionalExistence

noncomputable section
namespace RamanujanBound.HardFields.Far
open Finset
open scoped BigOperators
open GaussianFoundations.Cost.MonotoneAdditiveFunctionalsPrice (Rules IsMonotoneAdditiveFunctionalOfPrice Tariff exists_good)

variable {K P Q R α I : Type} [Field K] [Fintype P] [DecidableEq P] [Nonempty P] [Fintype Q] [DecidableEq Q] [Nonempty Q]
  [Fintype R] [DecidableEq R] [Nonempty R] [Fintype α] [Fintype I] {s t : Stock K P} {r : I → Stock K P}

def Splits (t : Stock K P) (r : I → Stock K P) : Prop :=
  ∀ (α : Type) [Fintype α] (f : (P → α) → K), st f ≤ t → ∃ g : I → (P → α) → K, (∀ i, st (g i) ≤ r i) ∧ ∀ x, f x = ∑ i, g i x

lemma splits_of_sum {f : (P → α) → K} (hf : f ≠ 0) (g : I → (P → α) → K) (h : ∀ i, st (g i) ≤ r i)
    (e : ∀ x, f x = ∑ i, g i x) : Splits (st f) r := fun β _ f' k => by
  obtain ⟨M, k⟩ := res_of_le k hf
  refine ⟨fun i x => contr (fun p => M p (x p)) (g i), fun i => (Res.le ⟨M, fun _ => rfl⟩).trans (h i), fun x => ?_⟩
  simp only [k, contr, e, mul_sum]; exact sum_comm

lemma Splits.mul (h : Splits t r) (s : Stock K P) : Splits (s * t) fun i => s * r i := by
  obtain ⟨α, _, f, hf, rfl⟩ := st_surj t
  obtain ⟨β, _, u, hu, rfl⟩ := st_surj s
  obtain ⟨g, h, e⟩ := h α f le_rfl
  rw [← st_tens hu hf]
  exact splits_of_sum (tens_ne hu hf) (fun i => tens u (g i)) (fun i => st_mul (st_pull (fun _ => Prod.fst) fun _ => rfl)
    ((st_pull (fun _ => Prod.snd) fun _ => rfl).trans (h i))) (by simp [tens, e, mul_sum])

lemma Splits.round {ι : Q → P} {t : Stock K Q} (h : Splits (push ι t) r) (π : I → P → R) {σ : Q → R}
    (e : ∀ i q, π i (ι q) = σ q) : Splits (push σ t) fun i => push (π i) (r i) := by
  obtain ⟨α, _, f, hf, rfl⟩ := st_surj t
  obtain ⟨d, -⟩ := Function.ne_iff.1 hf
  rw [push_st] at h ⊢
  obtain ⟨g, h, k⟩ := h _ _ le_rfl
  refine splits_of_sum (Arr.push σ ⟨f, hf⟩).ne (fun i x => g i fun p q => if ι q = p then x (σ q) q else d q)
    (fun i => le_trans ?_ (push_mono _ (h i))) (by simp [← k, Arr.push])
  rw [push_st]
  refine st_pull (fun _ z p q => if ι q = p then z q else d q) fun x => congrArg _ (funext₂ fun p q => ?_)
  dsimp only
  split_ifs with h
  exacts [by rw [← h, e], rfl]

def Builds (t : Stock K P) (𝓗 : Set (Stock K P)) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (r : I → Stock K P), (∀ i, r i ∈ 𝓗) ∧ ∀ k : ℕ, Splits (t ^ k) fun i => r i ^ k

lemma builds_of_le {𝓗 : Set (Stock K P)} (h : s ≤ t) (ht : t ∈ 𝓗) : Builds s 𝓗 :=
  ⟨Unit, inferInstance, fun _ => t, fun _ => ht, fun k _ _ f hf => ⟨fun _ => f, fun _ => hf.trans (pow_le_pow_left' h k), by simp⟩⟩

theorem rules : Rules (Builds (K := K) (P := P)) where
  refl := builds_of_le le_rfl
  cut := by
    rintro t 𝓗 𝓖 ⟨I, _, r, hr, h⟩ H
    choose J _ s hs H using fun i => H _ (hr i)
    refine ⟨Sigma J, inferInstance, fun i => s i.1 i.2, fun _ => hs _ _, fun k α _ f hf => ?_⟩
    obtain ⟨g, hg, e⟩ := h k α f hf
    choose G hG E using fun i => H i k α _ (hg i)
    exact ⟨fun i => G i.1 i.2, fun _ => hG _ _, by simp [e, E, Fintype.sum_sigma]⟩
  mul := fun u ⟨I, _, r, hr, h⟩ => ⟨I, ‹_›, _, fun i => ⟨_, hr i, rfl⟩, fun k => by simpa only [mul_pow] using (h k).mul (u ^ k)⟩
  pow := fun _ ⟨I, _, r, hr, h⟩ => ⟨I, ‹_›, _, fun i => ⟨_, hr i, rfl⟩, fun k => by simpa only [← pow_mul] using h _⟩
  one t := builds_of_le t.one_le rfl
  fin := fun ⟨I, _, r, hr, h⟩ => ⟨_, Set.range_subset_iff.2 hr, Set.finite_range r, I, ‹_›, r, Set.mem_range_self, h⟩

lemma Builds.round {ι : Q → P} {t : Stock K Q} {𝓗 𝓖} (h : Builds (push ι t) 𝓗) (σ : Q → R)
    (k : ∀ r ∈ 𝓗, ∃ π : P → R, (∀ q, π (ι q) = σ q) ∧ push π r ∈ 𝓖) : Builds (push σ t) 𝓖 := by
  obtain ⟨I, _, r, hr, h⟩ := h
  choose π e k using fun i => k _ (hr i)
  simp only [← map_pow] at h
  exact ⟨I, ‹_›, _, k, fun n => by simpa only [map_pow] using (h n).round π e⟩

structure IsMonotoneAdditiveOnTensorsPrice (p : Stock K P → ℝ) : Prop extends IsMonotoneAdditiveFunctionalOfPrice Builds p

namespace IsMonotoneAdditiveOnTensorsPrice
variable {p : Stock K P → ℝ} (hp : IsMonotoneAdditiveOnTensorsPrice p)
include hp

lemma one : p 1 = 0 := by simpa using hp.mul 1 1

lemma prod {I : Type} (s : Finset I) (r : I → Stock K P) : p (∏ i ∈ s, r i) = ∑ i ∈ s, p (r i) := by
  induction s using Finset.cons_induction <;> simp [hp.one, hp.mul, *]

lemma pow (t : Stock K P) (n : ℕ) : p (t ^ n) = n * p t := by simpa using hp.prod (range n) fun _ => t

lemma mono (h : s ≤ t) : p s ≤ p t := hp.le (𝓗 := {t}) (hp.nonneg t) (builds_of_le h rfl) (by simp)

lemma push (π : Q → P) : IsMonotoneAdditiveOnTensorsPrice fun t => p (push π t) :=
  ⟨fun _ => hp.nonneg _, by simp [hp.mul], fun {t 𝓗 x} hx h k => hp.le (𝓗 := {r | p r ≤ x}) hx
    (Builds.round (ι := id) (𝓗 := 𝓗) (by simpa) π fun r hr => ⟨π, fun _ => rfl, k r hr⟩) fun _ => id⟩

lemma div {c : ℝ} (hc : 0 < c) : IsMonotoneAdditiveOnTensorsPrice fun t => p t / c :=
  ⟨fun _ => div_nonneg (hp.nonneg _) hc.le, by simp [hp.mul, add_div], fun hx h => by
    simpa only [div_le_iff₀ hc] using hp.le (mul_nonneg hx hc.le) h⟩

lemma link (a b : P) (X : Type) [Fintype X] : p (link K a b X) = Real.logb 2 (Fintype.card X) * p (oneBitWire K a b) := by
  cases isEmpty_or_nonempty X
  · simpa [hp.one] using le_antisymm (hp.mono (link_le_oneBitWire_pow (X := X) (k := 0) a b (by simp))) (hp.mono (by simp))
  have key (k : ℕ) : k * |p (Far.link K a b X) - Real.logb 2 (Fintype.card X) * p (oneBitWire K a b)| ≤ p (oneBitWire K a b) := by
    have h1 := hp.mono (oneBitWire_pow_le_link a b (X := Fin k → X) (Nat.pow_log_le_self 2 Fintype.card_ne_zero))
    have h2 := hp.mono (link_le_oneBitWire_pow a b (X := Fin k → X) (Nat.lt_pow_succ_log_self one_lt_two _).le)
    have h3 := Real.natLog_le_logb (Fintype.card (Fin k → X)) 2
    have h4 := Nat.lt_floor_add_one (Real.logb (2 : ℕ) (Fintype.card (Fin k → X)))
    rw [Real.natFloor_logb_natCast] at h4
    rw [← link_pow, hp.pow, hp.pow] at h1 h2
    generalize Nat.log 2 (Fintype.card (Fin k → X)) = n at *
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.logb_pow, Nat.cast_ofNat, Nat.cast_succ] at h2 h3 h4
    have := hp.nonneg (oneBitWire K a b)
    rw [← abs_of_nonneg (k.cast_nonneg (α := ℝ)), ← abs_mul, abs_le]
    constructor <;> nlinarith
  by_contra h
  obtain ⟨k, hk⟩ := exists_lt_nsmul (abs_pos.2 (sub_ne_zero.2 h)) (p (oneBitWire K a b))
  exact (key k).not_gt (by simpa using hk)

theorem extend [Nonempty I] (ι : P → Q) (π : I → Q → P) (e : ∀ i x, π i (ι x) = x) (H : Stock K P) :
    ∃ p', IsMonotoneAdditiveOnTensorsPrice p' ∧ p H ≤ p' (Far.push ι H) ∧ ∀ t, p' t ≤ 𝔼 i, p (Far.push (π i) t) := by
  obtain ⟨f, hf, h1, h2⟩ := exists_good (Ψ := fun t x => 𝔼 i, p (Far.push (π i) t) ≤ x) rules
    ⟨by simp [hp.one], fun h k => by simpa [hp.mul, expect_add_distrib] using add_le_add h k, le_trans, fun _ => ⟨_, le_rfl⟩⟩
  obtain ⟨p', hp', hle, hl⟩ := (hf.marginal rules (Far.push ι H)).exists_functional_le_and_eq_of_mul rules
  refine ⟨p', ⟨hp'⟩, ?_, fun t => (hle t).trans ((hf.marginal_le rules _ t).trans
    (h1 _ _ (expect_nonneg fun _ _ => hp.nonneg _) le_rfl))⟩
  rw [hl _ _ (hf.marginal_self rules _)]
  refine le_of_forall_gt_imp_ge_of_dense fun x hx => ?_
  obtain ⟨n, hn, h⟩ := h2 _ _ hx
  rw [← map_pow] at h
  have := hp.le (𝓗 := {r | p r ≤ n * x}) (mul_nonneg n.cast_nonneg ((hf.nonneg _).trans hx.le))
    (h.round id fun r hr => (exists_le_of_expect_le (f := fun i => p (Far.push (π i) r)) univ_nonempty hr).elim
      fun i h => ⟨π i, e i, h.2⟩) fun _ => id
  simpa [hp.pow, hn] using this

end IsMonotoneAdditiveOnTensorsPrice

end RamanujanBound.HardFields.Far
