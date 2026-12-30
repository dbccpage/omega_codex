import Gln.GaussianModel.QuaternionForms.ModularCurves.CuspForms.EtaProductNotOldform
import Gln.GaussianModel.QuaternionForms.ModularCurves.CuspForms.EigenvalueBound

namespace QuaternionForms.Modular
open CongruenceSubgroup UpperHalfPlane Forms

namespace Forms
variable {N p : ℕ} {W : Mat} {f : ℍ → ℂ}

theorem exists_new_eigenform [NeZero N] (hp : p.Prime) (hN : p ∣ N) (hW : IsAtkinLehnerMatrix N p W) (hf : f ∈ cusp N) (h0 : f ≠ 0)
    (h1 : hecke N p f + sl W f = 0) (h2 : hecke N p (sl W f) + sl W (sl W f) = 0) :
    ∃ f ∈ cusp N, f ≠ 0 ∧ ∃ a : ℕ → ℂ, (∀ q, q.Prime → hecke N q f = a q • f) ∧ sl W f = -a p • f ∧ ‖a p‖ = 1 := by
  let T := hecke N p + sl W
  let V := cusp N ⊓ (T.ker ⊓ (T ∘ₗ sl W).ker)
  have hV (f) : f ∈ V ↔ f ∈ cusp N ∧ hecke N p f + sl W f = 0 ∧ hecke N p (sl W f) + sl W (sl W f) = 0 := .rfl
  have hT (q : ℕ) (hq : q.Prime) (f) (h : f ∈ V) : hecke N q f ∈ V := by
    obtain ⟨hf, h1, h2⟩ := (hV f).1 h
    refine (hV _).2 ⟨hecke_mem hq hf, ?_⟩
    rcases eq_or_ne q p with rfl | ne
    · rw [eq_neg_of_add_eq_zero_left h1]
      simp only [map_neg, ← neg_add, neg_eq_zero]
      exact ⟨h2, by rwa [hW.sl_sl hN hp.pos hf]⟩
    have hg : sl W f ∈ cusp N := eq_neg_of_add_eq_zero_right h1 ▸ neg_mem (hecke_mem hp hf)
    have c {f} := hW.sl_hecke (f := f) hN hq (by rwa [Nat.prime_dvd_prime_iff_eq hq hp])
    simp only [c hf, c hg, hecke_comm hp hq hf, hecke_comm hp hq hg, ← map_add, h1, h2, map_zero, and_self]
  obtain ⟨f, hf, h0, a, ha⟩ := exists_eigenform V inf_le_left (V.ne_bot_iff.2 ⟨f, ⟨hf, h1, h2⟩, h0⟩) hT
  obtain ⟨hf, h1, -⟩ := (hV f).1 hf
  have e : sl W f = -a p • f := by rw [eq_neg_of_add_eq_zero_right h1, ha p hp, _root_.neg_smul]
  refine ⟨f, hf, h0, a, ha, e, ?_⟩
  have : a p * a p = 1 := smul_left_injective ℂ h0 (by simpa [e, smul_smul] using hW.sl_sl hN hp.pos hf)
  rcases mul_self_eq_one_iff.1 this with h | h <;> simp [h]

theorem exists_newform (hp : p.Prime) : ∃ N, ∃ f ∈ cusp N, f ≠ 0 ∧ ∃ a : ℕ → ℂ,
    (∀ q, q.Prime → hecke N q f = a q • f) ∧ Cone.WeightTwo a N ∧ p ∣ N ∧ ‖a p‖ = 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  by_cases! h : ∃ f ∈ cusp p, f ≠ 0
  · obtain ⟨f, hf, h0⟩ := h
    have tr {f} := trace_mem (M := 1) (W := fricke p) (f := f) hp
    rw [one_mul] at tr
    obtain ⟨f, hf, h0, a, ha, hw, h1⟩ := exists_new_eigenform hp dvd_rfl (atkinLehner_fricke p) hf h0 (cusp_one (tr (atkinLehner_fricke p) hf))
      (cusp_one (tr (atkinLehner_fricke p) (fricke_mem hp.pos hf)))
    exact ⟨p, f, hf, h0, a, ha, weightTwo hf h0 ha hw, dvd_rfl, h1⟩
  have h23 : Nat.Prime 23 := by decide
  have ne : p ≠ 23 := by rintro rfl; exact etaFour_ne one_pos I (congrFun (h _ (etaFour_mem one_pos)) I)
  have n1 := (Nat.prime_dvd_prime_iff_eq hp h23).not.2 ne
  obtain ⟨W, hW⟩ := exists_atkinLehner hp n1
  obtain ⟨X, hX⟩ := exists_atkinLehner h23 ((Nat.prime_dvd_prime_iff_eq h23 hp).not.2 ne.symm)
  obtain ⟨ε, f, hf, h0, hε, h1⟩ := exists_new hp n1 hW
  obtain ⟨f, hf, h0, a, ha, hw, h1⟩ := exists_new_eigenform hp (by simp) hW hf h0 h1 (by rw [hε, map_smul, map_smul, ← smul_add, h1, smul_zero])
  have e := eq_neg_of_add_eq_zero_right (h _ (trace_mem (f := f) h23 hX (by rwa [mul_comm])))
  rw [mul_comm] at e hX
  refine ⟨_, f, hf, h0, a, ha, weightTwo (w := -a 23 * -a p) hf h0 ha ?_, by simp, h1⟩
  rw [(atkinLehner_fricke _).sl_congr (hX.mul hW) dvd_rfl (NeZero.pos _) hf, sl_mul hX.pos (hW.pos hp.pos), e, ha 23 h23, ← _root_.neg_smul, map_smul, hw, smul_smul]

end Forms

theorem exists_eigenclass {p : ℕ} (hp : p.Prime) : ∃ (a : ℕ → ℂ) (N : ℕ), Cone.WeightTwo a N ∧ p ∣ N ∧ ‖a p‖ = 1 ∧
    (∃ᶠ q : ℕ in .atTop, q.Prime ∧ ‖a q‖ < q - 1) ∧ ∃ φ ∈ classes N ℂ, φ ≠ 0 ∧
    ∀ (q : ℕ) (t : Gamma0 N → Option (Fin q) → Gamma0 N), q.Prime → ¬ q ∣ N → IsHecke t → ∀ γ, ∑ i, φ (t γ i) = a q * φ γ := by
  obtain ⟨N, f, hf, h0, a, ha, hw, hN, h1⟩ := exists_newform hp
  have : NeZero N := ⟨hw.pos.ne'⟩
  exact ⟨a, N, hw, hN, h1, frequently_small hf h0 ha, period f, period_mem hf, fun h => h0 (eq_zero_of_period hf (congrFun h)),
    fun q t hq hN ht => period_hecke hf hq hN ht (ha q hq)⟩

end QuaternionForms.Modular
