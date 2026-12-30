import Gln.GaussianModel.Varieties.PointCounts.Degrees
import Gln.GaussianModel.Varieties.PointCounts.FrobeniusFixedPoints
import Gln.GaussianModel.Varieties.Statement
import Gln.GaussianModel.Varieties.Pascal.Main

noncomputable section

namespace GaussianVarieties.Count
open Filter Module Finset Setting Ground Statement Young GaussianFoundations.Integers

variable [Ground] {γ : Germs F R} {σ} (T : EquivariantWeilCohomology γ modulus σ fun z => actOp z)

theorem theorem2_of (H : ∀ X, ∃ P : End ℂ (T.H X), (∀ j, ∀ x ∈ T.deg X j, P x = (-1 : ℂ) ^ j • x) ∧ ∀ m > 0, ∀ (c : Equiv.Perm (Fin m) → ℝ) (W : ℕ),
    (∀ f : _ → Σ j, Fin (finrank ℂ (T.deg X j)), W ≤ ∑ k, (f k).1 → Kills Sigma.fst c f) →
      (fun x : (PrimePlace L × Z) × ℕ => ∑ σ, c σ • (cyc (fun n => (count X x.1.1.1 (x.2 * n) : ℂ)) σ - cyc (fun n => (P * (T.act (x.1.2 ^ x.2)).toLinearMap ^ n).trace ℂ _) σ))
        =o[Ground.frobenius ×ˢ 𝓟 (.Ioi 0)] fun x => ∑ v ∈ range W, √(modulus (x.1.2 ^ x.2)) ^ v) : Statement.FrobeniusCountsPoints T := fun X => by
  obtain ⟨P, par, H⟩ := H X
  have := T.eventually_traces X par (J := {x : PrimePlace L × Z // 9 ≤ modulus x.2}) (l := .comap (↑) Ground.frobenius) (z := (·.1.2)) (N := fun x n => count X x.1.1.1 n) (·.2)
    fun e p m m0 c W k => by
      have t : Tendsto (fun x => (x.1, e x)) (.comap (↑) Ground.frobenius) (Ground.frobenius ×ˢ 𝓟 (.Ioi 0)) := tendsto_comap.prodMk (tendsto_principal.2 (.of_forall p))
      simpa only [Function.comp_def] using (H m m0 c W k).comp_tendsto t
  rw [eventually_comap, Ground.frobenius, eventually_inf_principal, eventually_comap] at this
  refine (likely_iff (Q := fun x => (∃ z, modulus z = x.1 ∧ Fixes z x.2) ∧ ∀ z, modulus z = x.1 → Fixes z x.2 → T.Counts X x.1 z)).1 ?_
  filter_upwards [this, Ground.exists_frobenius, tendsto_fst_likely.eventually (Nat.Primes.coe_nat_injective.tendsto_cofinite.eventually (Nat.cofinite_eq_atTop ▸ eventually_ge_atTop 9))] with x h e l
  refine ⟨e, fun z m f K _ _ n c => ?_⟩
  rw [(count_eq X c).2]
  exact h (x, z) rfl ⟨m, f⟩ ⟨(x, z), by rw [m]; exact_mod_cast l⟩ rfl n (count_eq X c).1

end GaussianVarieties.Count
