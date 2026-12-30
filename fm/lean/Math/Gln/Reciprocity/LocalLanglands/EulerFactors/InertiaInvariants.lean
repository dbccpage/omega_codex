import Gln.Reciprocity.LocalLanglands.Compatibility.GroupPropositions
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.BrauerInduction

open NumberField Filter Matrix Complex
open scoped Classical ComplexConjugate Pointwise
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace LocalLanglandsTheory.InertiaInvariants₂
open WeilDeligneTheory

@[to_additive]
theorem prod_filter {α β : Type} [CommMonoid β] (M : Multiset α) (p : α → Prop) [DecidablePred p] (f : α → β) :
    ((M.filter p).map f).prod = (M.map fun a => if p a then f a else 1).prod := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih => by_cases h : p a <;> simp [h, ih]

theorem mean {D : Datum} (W : WeilFacts D) {K : Type} [Field K] [NumberField K] {ε : K →+* Qb} {n : ℕ} {ρ : D.Z → LocalLanglandsTheory.Mat n}
    (hρ : D.IsRep ε ρ) {v b} (hb : D.Factor ε ρ v b) {p x} {S U : Subgroup GQ} (hS : ∀ τ, τ ∈ S ↔ D.Weil ε v p x τ 0)
    (hU : ∀ u ∈ S, u ∈ U → ρ (D.loc p x u 1) = 1) {T : Type} [Fintype T] {r : T → GQ} (hr : Reps S U r)
    {σ} {j : ℕ} {c t} (hσ : D.Weil ε v p x σ (-(j + 1 : ℕ))) (hc : Diag c t) {z : ℂ}
    (hz : ∑ τ, (ρ (D.loc p x (σ * r τ) c)).trace = Fintype.card T * z) :
    z = (b.map fun y => y.1 ^ (j + 1) * ∑ i ∈ Finset.range (y.2 + 1), t ^ i * conj t ^ (y.2 - i)).sum := by
  have hT : (Fintype.card T : ℂ) ≠ 0 := by
    obtain ⟨t, -⟩ := hr.ex 1 (one_mem _)
    have : Nonempty T := ⟨t⟩
    simp
  have mul : ∀ σ m c, D.Weil ε v p x σ m → ∀ τ ∈ S, ρ (D.loc p x (σ * τ) c) = ρ (D.loc p x σ c) * ρ (D.loc p x τ 1) :=
    fun σ m c h τ hτ => by
      have a := W.inW K ε v p x σ m h
      have a' := W.inW K ε v p x τ 0 ((hS τ).1 hτ)
      have := W.mul p x σ τ c 1 a.1 a'.1
      rw [mul_one] at this
      rw [this, hρ.mul _ _ (a.2 c) (a'.2 1)]
  obtain ⟨E, hE⟩ : ∃ E : LocalLanglandsTheory.Mat n, E = (Fintype.card T : ℂ)⁻¹ • ∑ τ, ρ (D.loc p x (r τ) 1) := ⟨_, rfl⟩
  have h1 : ∀ g ∈ S, ρ (D.loc p x g 1) * E = E := fun g hg => by
    have := hr.sum_eq (hr.mul_left hg) (fun g => ρ (D.loc p x g 1)) fun s hs u hu hu' => by
      simp only [mul s 0 1 ((hS s).1 hs) u hu, hU u hu hu', mul_one]
    simp only [fun τ => mul g 0 1 ((hS g).1 hg) (r τ) (hr.mem τ), ← Finset.mul_sum] at this
    rw [hE, Matrix.mul_smul, ← this]
  have av : ∀ (F : T → LocalLanglandsTheory.Mat n) (X : LocalLanglandsTheory.Mat n), (∀ τ, F τ * X = X) → ((Fintype.card T : ℂ)⁻¹ • ∑ τ, F τ) * X = X := fun F X h => by
    rw [Matrix.smul_mul, Finset.sum_mul]
    simp only [h]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hT, one_smul]
  have h2 : ∀ X : LocalLanglandsTheory.Mat n, (∀ g ∈ S, ρ (D.loc p x g 1) * X = X) → E * X = X := fun X h => by
    rw [hE]; exact av _ X fun τ => h _ (hr.mem τ)
  have h3 : Eᴴ * E = E := by
    have e : Eᴴ = (Fintype.card T : ℂ)⁻¹ • ∑ τ, (ρ (D.loc p x (r τ) 1))ᴴ := by
      rw [hE, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]; simp
    rw [e]
    refine av _ E fun τ => ?_
    conv_lhs => rw [← h1 _ (hr.mem τ)]
    rw [← Matrix.mul_assoc, hρ.unitary _ ((W.inW K ε v p x _ 0 ((hS _).1 (hr.mem τ))).2 1), Matrix.one_mul]
  have h4 : Eᴴ = E := by
    conv_lhs => rw [← h3]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, h3]
  rw [← hb.2 p x E h4 (h2 E h1) (fun X => ⟨fun h τ hτ => by
    rw [← h, ← Matrix.mul_assoc, h1 τ ((hS τ).2 hτ)], fun h => h2 X fun g hg => h g ((hS g).1 hg)⟩) σ j c t hσ hc]
  simp only [fun τ => mul σ _ c hσ (r τ) (hr.mem τ)] at hz
  rw [hE, Matrix.mul_smul, Finset.mul_sum, Matrix.trace_smul, Matrix.trace_sum, hz, smul_eq_mul, inv_mul_cancel_left₀ hT]

variable {x : Pt}
theorem triv_mem {g} (h : g ∈ x.W) : WeilDeligneTheory.triv x.W g = 1 := subgroupExtendByZero_of_mem₂ (fun _ : x.W => (1 : ℂ)) h
theorem mul_triv (a : BoundedIrreducibleWeilCharacter x.k x.P) (f f' : GQ → ℂ) : a.1 * f * (WeilDeligneTheory.triv x.W * f') = a.1 * (f * f') := by
  funext g
  by_cases h : g ∈ x.W
  · simp [triv_mem h, mul_assoc]
  · simp [BoundedIrreducibleWeilCharacter.not_mem _ h]
theorem triv_iff (a : BoundedIrreducibleWeilCharacter x.k x.P) (z : ℂ) :
    a.1 * nrm x.k x.P z = WeilDeligneTheory.triv x.W ↔ IsUnramifiedIrreducible a ∧ (x.q : ℂ) ^ z = a.1 (Phi x.k x.P) := by
  have hq : (x.q : ℂ) ^ z ≠ 0 := fun e => q_ne weil x ((cpow_eq_zero_iff _ _).1 e).1
  have hn : ∀ g, nrm x.k x.P z g = ((x.q : ℂ) ^ z) ^ deg x.k x.P g := fun g => cpow_int_mul _ _ _
  refine ⟨fun h => ⟨fun g hg => ?_, ?_⟩, fun h => funext fun g => ?_⟩
  · have := congrFun h g
    rwa [Pi.mul_apply, nrm_I weil x z hg, mul_one, triv_mem ((weil.le x).1 hg)] at this
  · have := congrFun h (Phi x.k x.P)
    rw [Pi.mul_apply, hn, (weil.phi x).2.1, triv_mem (weil.phi x).1, _root_.zpow_neg_one] at this
    exact ((mul_inv_eq_one₀ hq).1 this).symm
  · by_cases hg : g ∈ x.W
    · rw [Pi.mul_apply, hn, triv_mem hg, h.1.val weil x hg, ← h.2, _root_.zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ hq)]
    · rw [Pi.mul_apply, BoundedIrreducibleWeilCharacter.not_mem _ hg, zero_mul]; exact (subgroupExtendByZero_of_not_mem _ hg).symm
theorem pow_iff (u s w : ℂ) : (x.q : ℂ) ^ (w + s) = u ↔ ((x.q : ℝ) : ℂ) ^ s = u * ((x.q : ℝ) : ℂ) ^ (-w) := by
  have hq : (x.q : ℂ) ^ w ≠ 0 := fun e => q_ne weil x ((cpow_eq_zero_iff _ _).1 e).1
  rw [ofReal_natCast, cpow_add _ _ (q_ne weil x), cpow_neg, eq_mul_inv_iff_mul_eq₀ hq, mul_comm]
theorem q_gt : (1 : ℝ) < x.q := Nat.one_lt_cast.2 (weil.phi x).2.2.1

end LocalLanglandsTheory.InertiaInvariants₂
