import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Jets.Existence
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests

noncomputable section
namespace RankTwoForms.Integers.Orbits.Row
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Topology MeasureTheory ValuedField
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {Q : Width τ} {R : (τ → Qbar) → Prop} {κ α : Type} [Finite κ] {K : Lin} [Tensor K] [ValuedField K]
  {𝒜 : Ordinary Q R K} {a b m σ θ η : ℝ} {A : α → K.Sub Unit} {D : α →₀ ℝ} [PolyClosed R] [Q.Linear] (x : Row α 𝒜)

theorem eventually_relations (z : 0 ≤ D) (l : mass D ≤ Nat.card κ) (e : 0 < η) : ∀ᶠ θ in atTop, ∀ (X : K.Sub Unit) A ω, (∀ k, On 𝒜.sitesᶜ (A k)) →
    (∀ k, excMod θ X (A k) ≤ ω) → excMod θ (X.pow κ) (x.relations κ A D) ≤ D.support.card * (Nat.card κ * ω + η) := by
  classical
  induction D using Finsupp.induction with
  | zero => simp [relations, excMod_of_le]
  | single_add k ε D n o ih =>
  have n' := Finsupp.notMem_support_iff.1 n
  have p : 0 ≤ Finsupp.single k ε := by simpa [n'] using z k
  have q : 0 ≤ D := fun j => by by_cases h : k = j; exacts [h ▸ n'.ge, by simpa [h] using z j]
  have s := Finsupp.support_single_add n o
  have r A : x.relations κ A (.single k ε + D) = x.relations κ A (.single k ε) ⊓ x.relations κ A D := by
    simp only [relations, s, Finsupp.support_single _ o, Finset.inf_cons, Finset.inf_singleton]
    exact congrArg₂ _ (by simp [n']) (Finset.inf_congr rfl fun j h => by simp [ne_of_mem_of_not_mem h n])
  have l₁ := (mass_mono (le_add_of_nonneg_right q)).trans l
  have l₂ := (mass_mono (le_add_of_nonneg_left p)).trans l
  have c {D} (z : 0 ≤ D) (l : mass D ≤ Nat.card κ) : rk (x.relations κ ⊥ D) = Nat.card κ - mass D := by simpa [mass] using x.rk_relations (κ := κ) (A := ⊥) (fun _ => by simp) z l
  have t := c z l
  rw [r, mass_add] at t
  filter_upwards [ih q l₂, eventually_gt_atTop 0,
    (tendsto_excMod_atTop (x.relations κ ⊥ (.single k ε)) (x.relations κ ⊥ D)).eventually_const_le (sub_lt_self _ e)] with θ ih pos loss X A ω off h
  have u : excMod θ (X.pow κ) (x.relations κ A (.single k ε)) ≤ Nat.card κ * ω := by
    have : (A k).pow κ ≤ x.relations κ A (.single k ε) := fun y m => x.mem_relations.2 fun j e => by
      obtain rfl := ((Finsupp.mem_support_single ..).1 e).1
      exact 𝒜.oper_mem (x.isMonic_root j (p j)).rem (𝒜.stable (off j)) m
    grw [← this, ← h k]; simp [excMod_eq_excess _ _ pos]
  have v := rk_mono (sup_le_sup ((redMod θ).mono (x.relations_mono (κ := κ) (D := .single k ε) (bot_le (a := A))))
    ((redMod θ).mono (x.relations_mono (κ := κ) (D := D) (bot_le (a := A)))))
  rw [excess_eq_rank_sub_rank_inf₂, t, c p l₁] at loss
  grw [r, excMod_inf_le _ _ _ pos, u, ih X A ω off h, s, Finset.card_cons]
  simp only [excMod_eq_excess _ _ pos, exc, Spec.rk_eq, c q l₂] at loss ⊢
  push_cast; linarith [rk_le_card (x.relations κ A (.single k ε) ⊔ x.relations κ A D)]

theorem exists_steady [Infinite α] (z : 0 ≤ D) (e : 0 < η) : ∃ θ > 0, ∃ ω > 0, ∀ (X : K.Sub Unit) A a, On 𝒜.sitesᶜ X → x.HasJets A (1 - rk X) →
    (∀ k, excMod θ X (A k) ≤ ω) →
      dist (x.jets κ A (Nat.card κ)) ((ValuedField.red X).pow κ) ≤ η + 2 * dist (x.window κ A D a (Nat.card κ)) (x.jets κ A (Nat.card κ)) := by
  obtain ⟨ω, o, l⟩ := exists_pos_mul_lt e (2 * D.support.card * (Nat.card (Fin ⌈mass D⌉₊) + 1))
  obtain ⟨θ, p, H⟩ := ((eventually_gt_atTop 0).and (x.eventually_relations z (le_card_ceil _) o)).exists
  refine ⟨θ, p, ω, o, fun X A a off j h => ?_⟩
  have u := (red_le_excMod _ _ p).trans (H X A ω j.on h)
  have v : exc ((ValuedField.red X).pow κ) (x.window κ A D a (Nat.card κ)) ≤ exc (ValuedField.red (X.pow _)) (x.fibre A D) := by
    refine le_trans (excess_mono₃ (fun y m => Lin.Map.mem_preimage.2 ?_) ?_) (Lin.Map.excess_preimage_le₄ (f := 𝒜.res.raise κ _ a) ..)
    · rw [ValuedField.red.map_pow]; exact 𝒜.res.oper_mem (.mul (.X_pow (Q.short_len a))) (𝒜.stable_res (ValuedField.red.on off)) m
    · unfold window Acts.window; gcongr; exact le_sup_left
  have c := Nat.cast_nonneg (α := ℝ) (Nat.card κ)
  grw [dist_comm, dist_eq_two_mul_excess, j.rk_jets c le_rfl, excess_triangle₄ _ (x.window κ A D a (Nat.card κ)), v.trans u, excess_le_dist₂]
  simp only [rk_pow, Spec.rk_eq]; linarith

end RankTwoForms.Integers.Orbits.Row
