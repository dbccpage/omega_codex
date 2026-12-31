import Gln.GaussianModel.MaassForms.Descent.Basic
import Gln.GaussianModel.MaassForms.RichFields.RichSubfields
import Gln.GaussianModel.Foundations.Nullstellensatz.Shadow.Lattice

noncomputable section
namespace Maass.Descent
open GaussianFoundations GaussianFoundations.Galois Lin.Sub

section
variable {L L' : Lin} [Ranked L] [Ranked L'] {Λ : ℝ}

@[simp] theorem cost_hullFunctional_map (σ : Emb L L') (A K : L.Sub Unit) (Λ : ℝ) : cost (σ A) Λ (σ K) = cost A Λ K := by simp [cost]

theorem cost_hullFunctional_nonneg (A K : L.Sub Unit) (l : 0 ≤ Λ) : 0 ≤ cost A Λ K :=
  add_nonneg (sub_nonneg.2 (rk_le_one K)) (mul_nonneg l (exc_nonneg ..))

theorem cost_hullFunctional_submodular (A X Y : L.Sub Unit) (l : 0 ≤ Λ) : cost A Λ (X ⊔ Y) + cost A Λ (X ⊓ Y) ≤ cost A Λ X + cost A Λ Y := by
  have a := rk_sup_add_inf (X ⊔ A) (Y ⊔ A)
  have b : rk (X ⊓ Y ⊔ A) ≤ rk ((X ⊔ A) ⊓ (Y ⊔ A)) := rk_mono (by order)
  rw [← sup_sup_distrib_right] at a
  simp only [cost, exc]
  nlinarith [rk_sup_add_inf X Y]
end

variable {Ω : Lin} [World Ω] {A B K K' X : Ω.Sub Unit} {Λ Λ' C : ℝ}

theorem cost_hull_le_hullFunctional (A : Ω.Sub Unit) (l : 0 ≤ Λ) (n : Neutral K) : hull A Λ ≤ cost A Λ K :=
  ciInf_le (f := fun K : {K : Ω.Sub Unit // Neutral K} => cost A Λ K) ⟨0, by rintro _ ⟨K, rfl⟩; exact cost_hullFunctional_nonneg _ _ l⟩ ⟨K, n⟩

theorem le_hull (h : ∀ K, Neutral K → C ≤ cost A Λ K) : C ≤ hull A Λ :=
  have : Nonempty {K : Ω.Sub Unit // Neutral K} := ⟨⊤, Neutral.top⟩
  le_ciInf fun K => h K K.2

theorem hull_nonneg (A : Ω.Sub Unit) (l : 0 ≤ Λ) : 0 ≤ hull A Λ := le_hull fun _ _ => cost_hullFunctional_nonneg _ _ l

theorem hull_le_one (A : Ω.Sub Unit) (l : 0 ≤ Λ) : hull A Λ ≤ 1 := by
  simpa [cost, exc, rk_bot] using cost_hull_le_hullFunctional A l Neutral.bot

theorem hull_le_mul (A : Ω.Sub Unit) (l : 0 ≤ Λ) : hull A Λ ≤ Λ * (1 - rk A) := by
  simpa [cost, exc] using cost_hull_le_hullFunctional A l Neutral.top

theorem hull_mono (A : Ω.Sub Unit) (l : 0 ≤ Λ) (h : Λ ≤ Λ') : hull A Λ ≤ hull A Λ' :=
  le_hull fun K n => (cost_hull_le_hullFunctional A l n).trans (by unfold cost; gcongr; simp)

theorem hull_anti (h : A ≤ B) (l : 0 ≤ Λ) : hull B Λ ≤ hull A Λ :=
  le_hull fun K n => (cost_hull_le_hullFunctional B l n).trans (by unfold cost; gcongr)

theorem concaveOn_hull (A : Ω.Sub Unit) : ConcaveOn ℝ (.Ici 0) (hull A) :=
  ⟨convex_Ici 0, fun x hx y hy a b ha hb e => le_hull fun K n => by
    have u := mul_le_mul_of_nonneg_left (cost_hull_le_hullFunctional A hx n) ha
    have v := mul_le_mul_of_nonneg_left (cost_hull_le_hullFunctional A hy n) hb
    simp only [cost, smul_eq_mul] at *
    linear_combination u + v + (1 - rk K) * e⟩

@[simp] theorem hull_perm (g : Equiv.Perm Site) (A : Ω.Sub Unit) : hull (perm g A) = hull A := by
  ext Λ
  let f (K : {K : Ω.Sub Unit // Neutral K}) : {K : Ω.Sub Unit // Neutral K} := ⟨perm g K.1, by simpa using K.2⟩
  exact (Function.Surjective.iInf_congr f (fun K => ⟨⟨perm g⁻¹ K.1, by simpa using K.2⟩, by simp [f]⟩) fun K => by simp [f]).symm

structure IsMinimiser (A : Ω.Sub Unit) (Λ : ℝ) (K : Ω.Sub Unit) : Prop where
  nonneg : 0 ≤ Λ
  neutral : Neutral K
  valueEqHullCost : cost A Λ K = hull A Λ

theorem exists_minimiser (A : Ω.Sub Unit) (l : 0 ≤ Λ) : ∃ K, IsMinimiser A Λ K := by
  obtain ⟨K, n, h⟩ := Nullstellensatz.Shadow.exists_max (P := fun K : Ω.Sub Unit => Neutral K) (d := fun K => -cost A Λ K) (b := 0)
    (by constructor <;> intros <;> in_class) (closed_neutral Unit) (by unfold cost; fun_prop)
    (fun K _ => by simpa using cost_hullFunctional_nonneg A K l) fun X Y _ _ => by linarith [cost_hullFunctional_submodular A X Y l]
  exact ⟨K, l, n, (le_hull fun X x => by simpa using h X x).antisymm (cost_hull_le_hullFunctional A l n)⟩

namespace IsMinimiser
variable (k : IsMinimiser A Λ K)
include k

theorem le (n : Neutral X) : cost A Λ K ≤ cost A Λ X := k.valueEqHullCost ▸ cost_hull_le_hullFunctional A k.nonneg n

protected theorem perm (g : Equiv.Perm Site) : IsMinimiser (perm g A) Λ (perm g K) :=
  ⟨k.nonneg, by simpa using k.neutral, by simpa using k.valueEqHullCost⟩

theorem hull_le (l : 0 ≤ Λ') : hull A Λ' ≤ hull A Λ + (Λ' - Λ) * exc K A := by
  have := cost_hull_le_hullFunctional A l k.neutral
  rw [← k.valueEqHullCost]; unfold cost at *; linarith

theorem corank_le : 1 - rk K ≤ hull A Λ := k.valueEqHullCost ▸ le_add_of_nonneg_right (mul_nonneg k.nonneg (exc_nonneg ..))

theorem excess_le_mul_excess_sup (n : Neutral X) : exc X K ≤ Λ * exc X (K ⊔ A) := by
  have := k.le (Neutral.sup n k.neutral)
  simp only [cost, exc, sup_assoc] at *; linarith

theorem excess_le_mul_excess_of_neutral (n : Neutral X) : exc X K ≤ Λ * exc X A :=
  (k.excess_le_mul_excess_sup n).trans (mul_le_mul_of_nonneg_left (excess_mono₃ le_rfl le_sup_right) k.nonneg)

theorem mul_sub_le_excess (n : Neutral X) : Λ * (exc K A - exc (K ⊓ X) A) ≤ exc K X := by
  have := k.le (Neutral.inf k.neutral n)
  rw [excess_eq_rank_sub_rank_inf₂ K X]; unfold cost at this; linarith

theorem anti (k' : IsMinimiser A Λ' K') (l : Λ < Λ') : K' ≤ K := by
  have a := k.le (Neutral.sup k'.neutral k.neutral)
  have b := k'.mul_sub_le_excess k.neutral
  have c := cost_hullFunctional_submodular A K' K k.nonneg
  have d : exc (K' ⊓ K) A ≤ exc K' A := excess_mono₃ inf_le_left le_rfl
  have e : exc K' K ≤ Λ * (exc K' A - exc (K' ⊓ K) A) := by rw [excess_eq_rank_sub_rank_inf₂ K' K]; unfold cost at a c; linarith
  rw [show exc K' A - exc (K' ⊓ K) A = 0 by nlinarith, mul_zero] at e
  exact excess_eq_zero₂.1 (e.antisymm (exc_nonneg ..))

end IsMinimiser

theorem exists_minimiser_off {T : Set Site} (c : T.Countable) (o : On Tᶜ A) (l : 0 ≤ Λ) : ∃ K, IsMinimiser A Λ K ∧ On Tᶜ K := by
  obtain ⟨K, k⟩ := exists_minimiser A l
  obtain ⟨g, e, h⟩ := exists_perm_off c o K
  exact ⟨_, e ▸ k.perm g, h⟩

theorem HasMultiplicity.perm {ε m : ℝ} (h : HasMultiplicity ε A m) (g : Equiv.Perm Site) : HasMultiplicity ε (perm g A) m :=
  ⟨by simpa using h.le_hull, by simpa using h.hull_le⟩

namespace IsRealisation
variable {k₀ R Ω' : Lin} [Tensor k₀] [Complete k₀] [Tensor R] [World Ω'] {c : SitedFieldEmbedding k₀ R} {ρ : SitedFieldEmbedding R Ω} {ρ' : SitedFieldEmbedding R Ω'} (h : IsRealisation c ρ)
include h

theorem exists_minimiser (A : R.Sub Unit) (l : 0 ≤ Λ) : ∃ K, IsMinimiser (ρ A) Λ (ρ (c K)) :=
  (h.minimiser A l).imp fun K e => ⟨l, h.neutral K, (cost_hullFunctional_map ρ.toEmb ..).trans e⟩

theorem hull_eq (h' : IsRealisation c ρ') (A : R.Sub Unit) (l : 0 ≤ Λ) : hull (ρ A) Λ = hull (ρ' A) Λ := by
  obtain ⟨K, e⟩ := h.minimiser A l
  obtain ⟨K', e'⟩ := h'.minimiser A l
  exact ((cost_hull_le_hullFunctional _ l (h.neutral K')).trans ((cost_hullFunctional_map ρ.toEmb ..).trans e').le).antisymm
    ((cost_hull_le_hullFunctional _ l (h'.neutral K)).trans ((cost_hullFunctional_map ρ'.toEmb ..).trans e).le)

end IsRealisation
end Maass.Descent
