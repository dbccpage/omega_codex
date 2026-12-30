import Mathlib

namespace GaussianFoundations.Lines.Tangent
open Filter Topology Set
variable {T S : Set (ℝ × ℝ)} {r : ℝ}

def weight (τ : ℝ) (t : ℝ × ℝ) : ℝ := t.1 + τ * t.2

def face (T : Set (ℝ × ℝ)) (τ : ℝ) : Set (ℝ × ℝ) := {β ∈ T | ∀ γ ∈ T, weight τ β ≤ weight τ γ}

theorem exists_third (hT : IsCompact T) {x} (hx : x ∈ closure (convexHull ℝ T)) :
    ∃ γ ∈ T, ∃ n ∈ closure (convexHull ℝ T), x = (1 / 3 : ℝ) • γ + (2 / 3 : ℝ) • n := by
  classical
  have hN := (isBounded_convexHull.2 hT.isBounded).isCompact_closure
  have hc := (hT.prod hN).image (f := fun p => (1 / 3 : ℝ) • p.1 + (2 / 3 : ℝ) • p.2) (by fun_prop)
  suffices h : convexHull ℝ T ⊆ _ by
    obtain ⟨p, hp, e⟩ := closure_minimal h hc.isClosed hx
    exact ⟨_, hp.1, _, hp.2, e.symm⟩
  intro x hx
  obtain ⟨ι, _, z, w, hz, hi, hw, h1, rfl⟩ := eq_pos_convex_span_of_mem_convexHull hx
  have h3 : (Fintype.card ι : ℝ) ≤ 3 := by
    have h := (vectorSpan ℝ (range z)).finrank_le
    simp only [Module.finrank_prod, Module.finrank_self] at h
    exact_mod_cast hi.card_le_finrank_succ.trans (by omega)
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le (f := fun _ => (1 / 3 : ℝ)) (g := w)
    (Finset.nonempty_of_sum_ne_zero (h1 ▸ one_ne_zero)) (by simp [h1]; linarith)
  refine ⟨(z i, ∑ j, (3 / 2 * w j - if j = i then 1 / 2 else 0) • z j), ⟨hz ⟨i, rfl⟩, subset_closure ?_⟩, ?_⟩
  · refine (convex_convexHull ℝ T).sum_mem (fun j _ => ?_) ?_ fun j _ => subset_convexHull ℝ T (hz ⟨j, rfl⟩)
    · split_ifs with h
      · rw [h]; linarith
      · linarith [hw j]
    · norm_num [← Finset.mul_sum, h1]
  · simp only [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    module

theorem exists_face (hT : IsCompact T) (hQ : T ⊆ Ici 0) (hS : IsCompact S) {ξ β} (hξ : ξ ∈ S) (hβ : β ∈ T)
    (h₁ : 3 * β.1 < ξ.1) (h₂ : 3 * β.2 < ξ.2) :
    ∃ γ ∈ T, ∃ ν : ℝ × ℝ, 0 < ν.1 ∧ 0 < ν.2 ∧ γ + ν ∈ S ∧ ∃ τ, 0 < τ ∧ ∀ β ∈ T, β + ν ∈ S → β ∈ face T τ := by
  have hN := (isBounded_convexHull.2 hT.isBounded).isCompact_closure
  have hC := (convex_convexHull ℝ T).closure
  have hTN := (subset_convexHull ℝ T).trans subset_closure
  let Ψ (u : ℝ × ℝ) := max u.1 0 * max u.2 0
  obtain ⟨⟨x, n⟩, ⟨hx, hn⟩, hm⟩ := (hS.prod hN).exists_isMaxOn ⟨(ξ, β), hξ, hTN hβ⟩
    (f := fun p => Ψ (p.1 - (3 : ℝ) • p.2)) (by fun_prop)
  obtain ⟨u, hu⟩ : ∃ u, x - (3 : ℝ) • n = u := ⟨_, rfl⟩
  replace hm (x) (hx : x ∈ S) (n) (hn : n ∈ closure (convexHull ℝ T)) : Ψ (x - (3 : ℝ) • n) ≤ Ψ u := hu ▸ hm (a := (x, n)) ⟨hx, hn⟩
  have hp : 0 < Ψ u := lt_of_lt_of_le (mul_pos (by simpa) (by simpa)) (hm ξ hξ β (hTN hβ))
  have u₁ : 0 < u.1 := by by_contra! h; simp [Ψ, h] at hp
  have u₂ : 0 < u.2 := by by_contra! h; simp [Ψ, h] at hp
  obtain ⟨γ, hγ, m, hmN, e⟩ := exists_third hT hn
  have m0 : 0 ≤ m := closure_minimal (convexHull_min hQ (convex_Ici 0)) isClosed_Ici hmN
  dsimp only at e hx
  refine ⟨γ, hγ, u + (2 : ℝ) • m, ?_, ?_, ?_, u.1 / u.2, by positivity, fun β hβ h => ⟨hβ, fun β' hβ' => ?_⟩⟩
  · exact add_pos_of_pos_of_nonneg u₁ (mul_nonneg zero_le_two m0.1)
  · exact add_pos_of_pos_of_nonneg u₂ (mul_nonneg zero_le_two m0.2)
  · convert hx using 1; rw [← hu, e]; module
  have key : ∀ᶠ t in 𝓝[>] (0 : ℝ), (β.1 - β'.1) * u.2 + (β.2 - β'.2) * u.1 + t * ((β.1 - β'.1) * (β.2 - β'.2)) ≤ 0 := by
    have ev {a : ℝ} (ha : 0 < a) (d : ℝ) : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < a + t * d :=
      nhdsWithin_le_nhds (continuousAt_const.eventually_lt (by fun_prop) (by simpa))
    filter_upwards [ev u₁ (β.1 - β'.1), ev u₂ (β.2 - β'.2), Ioo_mem_nhdsGT one_pos] with t t₁ t₂ ht
    have := hm _ h _ (hC (hC (hTN hβ) (hTN hβ') (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)) hmN
      (a := 1 / 3) (b := 2 / 3) (by norm_num) (by norm_num) (by norm_num))
    have : Ψ (u + t • (β - β')) ≤ Ψ u := by convert this using 2; module
    simp [Ψ, t₁.le, t₂.le, u₁.le, u₂.le] at this
    exact le_of_mul_le_mul_left (by linarith) ht.1
  have := le_of_tendsto ((Continuous.tendsto (by fun_prop) _).mono_left nhdsWithin_le_nhds) key
  unfold weight; field_simp; linarith

theorem exists_gap {f g : ℝ × ℝ → ℝ} (hT : IsCompact T) (hf : Continuous f) (hg : Continuous g) (h0 : ∀ β ∈ T, 0 ≤ f β)
    (h : ∃ β ∈ T, f β = 0) (hr : 0 < r) : ∃ γ ∈ T, f γ = 0 ∧ ∃ ρ, 0 < ρ ∧ ρ ≤ r ∧ ∀ β ∈ T, f β < ρ → g β < g γ + r := by
  obtain ⟨γ, hγ, hm⟩ := (hT.inter_right (isClosed_eq hf (continuous_const (y := 0)))).exists_isMaxOn h hg.continuousOn
  obtain ⟨ρ, hρ, h⟩ := (hT.inter_right (isClosed_le (continuous_const (y := g γ + r)) hg)).exists_forall_le' hf.continuousOn (a := 0)
    fun β hβ => (h0 β hβ.1).lt_of_ne' fun e => by
      have h₁ : g β ≤ g γ := hm ⟨hβ.1, e⟩
      have h₂ : g γ + r ≤ g β := hβ.2
      linarith
  exact ⟨γ, hγ.1, hγ.2, min ρ r, by positivity, min_le_right .., fun β hβ l =>
    not_le.1 fun h' => (h β ⟨hβ, h'⟩).not_gt (lt_min_iff.1 l).1⟩

theorem slope_le (hT : IsCompact T) (hQ : T ⊆ Ici 0) (h : ∃ β ∈ T, β.2 = 0) (hr : 0 < r) :
    ∃ K, 0 < K ∧ ∀ τ, ∀ β ∈ face T τ, ∀ γ ∈ face T τ, r ≤ dist β γ → τ ≤ K := by
  obtain ⟨n, hn, n0, ρ, hρ, hρr, h⟩ := exists_gap (g := fun β => -β.1) hT continuous_snd (by fun_prop) (fun β h => (hQ h).2) h hr
  have n1 : 0 ≤ n.1 := (hQ hn).1
  refine ⟨(n.1 + 1) / ρ, by positivity, fun τ β hβ γ hγ hd => not_lt.1 fun hτ => hd.not_gt ?_⟩
  have τ0 : 0 < τ := lt_trans (by positivity) hτ
  rw [div_lt_iff₀ hρ] at hτ
  have key {β} (hβ : β ∈ face T τ) : 0 ≤ β.2 ∧ β.2 < ρ ∧ β.1 ≤ n.1 ∧ -β.1 < -n.1 + r := by
    have l := hβ.2 n hn
    have b₁ : 0 ≤ β.1 := (hQ hβ.1).1
    have b₂ : 0 ≤ β.2 := (hQ hβ.1).2
    simp only [weight, n0] at l
    have : β.2 < ρ := by nlinarith
    exact ⟨b₂, this, by nlinarith, h β hβ.1 this⟩
  have := key hβ; have := key hγ
  simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff, abs_lt]; grind

theorem slope_mem (hT : IsCompact T) (hQ : T ⊆ Ici 0) (h₁ : ∃ β ∈ T, β.1 = 0) (h₂ : ∃ β ∈ T, β.2 = 0) (hr : 0 < r) :
    ∃ k K, 0 < k ∧ ∀ τ, 0 < τ → ∀ β ∈ face T τ, ∀ γ ∈ face T τ, r ≤ dist β γ → τ ∈ Icc k K := by
  obtain ⟨K, -, hK⟩ := slope_le hT hQ h₂ hr
  obtain ⟨n, hn, n0⟩ := h₁
  obtain ⟨k, k0, hk⟩ := slope_le (hT.image continuous_swap) (by rintro _ ⟨β, h, rfl⟩; exact (hQ h).symm) ⟨_, ⟨n, hn, rfl⟩, n0⟩ hr
  refine ⟨k⁻¹, K, by positivity, fun τ hτ β hβ γ hγ hd => ⟨inv_le_of_inv_le₀ hτ ?_, hK τ β hβ γ hγ hd⟩⟩
  have key {β} (hβ : β ∈ face T τ) : β.swap ∈ face (Prod.swap '' T) τ⁻¹ := by
    refine ⟨⟨β, hβ.1, rfl⟩, ?_⟩
    rintro _ ⟨γ, hγ, rfl⟩
    have := hβ.2 γ hγ
    simp only [weight, Prod.fst_swap, Prod.snd_swap] at this ⊢
    field_simp; linarith
  exact hk _ _ (key hβ) _ (key hγ) (by rwa [Prod.dist_eq, max_comm])

end GaussianFoundations.Lines.Tangent
