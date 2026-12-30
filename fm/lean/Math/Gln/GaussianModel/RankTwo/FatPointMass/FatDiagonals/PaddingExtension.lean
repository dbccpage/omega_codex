import Gln.GaussianModel.RankTwo.FatPointMass.FatDiagonals.GenericQuotient
import Gln.GaussianModel.RankTwo.Descent.Frames.Hall
import Gln.GaussianModel.RankTwo.TameSystems.GeneralSubspaces.Submodularity
import Gln.GaussianModel.RankTwo.Descent.Frames.RoofEmbedding
import Gln.GaussianModel.MaassForms.Variety.StableHull.Main

noncomputable section
namespace RankTwoForms.Diagonals
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Tails Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k : SubField Ω} {N N' K K' B C U V J b : Ω.Sub Unit} {X Y M : Sys Ω} {ρ η δ v Λ : ℝ}

variable (k) in
def Spans (ρ η δ : ℝ) (X Y : Sys Ω) : Prop := ∀ ⦃N A N' A'⦄ (S T R : Set Site), sys N A = X → sys N' A' = Y → S.Countable → T.Countable → R.Countable →
  Disjoint S T → Disjoint R (S ∪ T) → On S N → On S A → On T N' → On T A' → ∃ P U J, (k P ∧ k U ∧ k J) ∧ (P ≤ N ∧ U ≤ N' ∧ J ≤ N ⊓ N') ∧
    (On S P ∧ On (S ∪ R)ᶜ U ∧ On Rᶜ J) ∧ P ⊓ N' ≤ N ⊓ U ⊔ J ∧ rk U ≤ (1 + η) * ρ * exc N' A' ∧ (1 - η) * exc N A ≤ exc P A ∧
      exc J (A ⊔ A') ≤ δ * (exc N A * exc N' A')

theorem spans_of_hull {F} (r : k.Rich) (x : X.Over k F) (y : Y.Over k F) (ρ0 : 0 < ρ) (η0 : 0 < η) (η1 : η ≤ 1) (δ0 : 0 < δ) (δ1 : δ ≤ η ^ 2 / 4) (v0 : 0 < v)
    (few : (X * Y).hull k (4 * v / δ) ≤ (1 + η ^ 2 / 4) * v) (many : ∀ K : Sys Ω, K.IsSub k X →
      (1 - η ^ 2 / 4) * v ≤ K.rank / X.rank * (Y * K).hull k v + ρ * ((X.size - K.size) / X.rank)) : Spans k ρ η δ X Y := by
  rintro N A N' A' S T R rfl rfl s t c _ _ _ _ n' _
  have ⟨kN, _, p⟩ := Sys.over_sys.1 x
  have ⟨kN', _, p'⟩ := Sys.over_sys.1 y
  have l : 0 ≤ 4 * v / δ := by positivity
  have m := isMinimiser (k.inf kN kN') l (A ⊔ A')
  have o : On (S ∪ T) _ := on_minimiser (k := k) (N := N ⊓ N') (A := A ⊔ A') l (by sites) (by sites)
  generalize minimiser k _ (N ⊓ N') (A ⊔ A') = J at *
  rw [Cut.sys_mul (by sites), Sys.hull_sys, Cut.excess_inf_sup_of_indep (by sites), div_le_iff₀ (by positivity), m.eq] at few
  have small : exc J (A ⊔ A') ≤ δ / 2 * (exc N A * exc N' A') := by
    have := (le_add_of_nonneg_left (exc_nonneg ..)).trans few
    grw [η1] at this
    field_simp at this
    linarith [mul_pos (mul_pos δ0 p) p']
  obtain ⟨P, U, kP, kU, lP, lU, rU, oU, oP, best, span⟩ := exists_spanning (u := (1 + η) * ρ * exc N' A') (δ := δ / 2 * (exc N A * exc N' A')) r t (s.union c) (by sites)
    kN kN' m.mem (by sites) n' (by sites) (by positivity) (by positivity)
  replace oP := oP S ‹_› o
  have kE := Class.sup _ (k.inf kP kU) m.mem
  obtain ⟨D, kD, oD, lD, disj, sum⟩ : ∃ D, k D ∧ On Rᶜ D ∧ D ≤ P ⊓ N' ∧ rk D = exc (P ⊓ N') (P ⊓ U ⊔ J) ∧ P ⊓ N' ≤ P ⊓ U ⊔ J ⊔ D := by
    obtain ⟨D, a, b, c, d, e⟩ := Descent.Frames.exists_section r (k.inf kP kN') (le_baseConstantPart kE) c (by sites) (by sites) (exc_nonneg ..) le_rfl
    exact ⟨D, a, c, b, d, Basis.span ⟨⟨a, b, e.trans d.symm⟩, d⟩⟩
  have lJ := m.le
  refine ⟨P, U, J ⊔ D, ⟨kP, kU, Class.sup _ m.mem kD⟩, ⟨lP, lU, by order⟩, ⟨oP, oU, by sites⟩, by order, rU.trans_le (min_le_left ..), ?_,
    by linarith [excess_sup_le₂ J D (A ⊔ A'), excess_le_rk₂ D (A ⊔ A')]⟩
  have many := many (sys P A) ⟨P, N, A, kP, lP, rfl, rfl⟩
  rw [div_mul_eq_mul_div, mul_comm (sys N' A'), Sys.rank_sys, Sys.excess_mul_hull_mul kP y v0.le, Cut.sys_mul (by sites)] at many
  simp only [Sys.raw_sys_eq_unnormalisedHull, Sys.rank_sys, Sys.size_sys, ← excess_of_ge₂ lP] at many
  have a := rawHull_le (N := P ⊓ N') (A := A ⊔ A') v0.le m.mem
  have b := unnormalisedHull_le_mul (A := A ⊔ A') (k.inf kP kN') v0.le
  rw [Cut.excess_inf_sup_of_indep (by sites)] at b
  replace few := (le_add_of_nonneg_right (mul_nonneg l (exc_nonneg ..))).trans few
  replace many : (1 - η ^ 2 / 4) * v * (exc N A * exc N' A') ≤ rawHull k v (P ⊓ N') (A ⊔ A') + ρ * exc N' A' * exc N P := by
    grw [many]; exact le_of_eq (by field_simp)
  grw [δ1] at small
  refine le_of_mul_le_mul_left ?_ (show 0 < η * v * exc N' A' by positivity)
  have : 0 ≤ η ^ 2 / 8 * v * exc N A * exc N' A' := by positivity
  linear_combination (1 + η) * many + a + η * b + best + few + v * small + η ^ 2 / 4 * v * exc N A * exc N' A' * η1 + this

theorem excess_le_of_span₃ (l : C ≤ N) (u : Indep N U ∧ Indep K U ∧ Indep C U ∧ Indep B U ∧ Indep N B ∧ Indep K B ∧ Indep V B) :
    rk U * exc C (K ⊔ B) ≤ exc (C ⊓ U) (V ⊔ B) + (rk U * exc N K - exc (N ⊓ U) V + exc (K ⊓ U) V) * exc ⊤ B := by
  have ⟨_, _, _, _, _, _, _⟩ := u
  have a := exc_sup_add_exc_le (Y' := ⊥) (sup_le_sup_right (le_sup_right (a := V) (b := K ⊓ U)) B) (inf_le_inf_right U l) bot_le
  have e {X} (i : Indep X B) : exc (N ⊓ U) (X ⊔ B) = exc (N ⊓ U) X * exc ⊤ B := by rw [← Cut.excess_inf_sup_of_indep (by sites), inf_top_eq]
  rw [sup_bot_eq, sup_bot_eq, e (by sites), e (by sites), exc_inf_inf_of_indep (by sites) (by sites)] at a
  rw [← exc_inf_inf_of_indep (by sites) (by sites), ← Hulls.excess_inf_right_of_le₂ (c := U) inf_le_right]
  rw [← Hulls.excess_inf_right_of_le₂ (c := U) inf_le_right, inf_comm U, sup_inf_assoc_of_le _ inf_le_right, ← Indep.sup_inf (by sites) (by sites)] at a
  rw [inf_of_le_right (inf_le_right (b := U))]
  linarith [excess_mono₃ (le_refl (C ⊓ U)) (sup_le_sup_right (le_sup_left (a := V) (b := K ⊓ U)) B),
    mul_le_mul_of_nonneg_right (excess_le_excess_sup_add₂ (N ⊓ U) (K ⊓ U) V) (exc_nonneg ⊤ B)]

theorem ruzsa_covering_le_of_span (r : k.Rich) (m : k M.source) (l : 0 ≤ Λ) (n : k N) (n' : k N') (kb : k b) (kU : k U) (kJ : k J) (i : Indep (N.prod K) b)
    (j : Indep (N'.prod K') U) (le : N ⊓ b ≤ N' ⊓ U ⊔ J) : rk b * (sys N K * M).raw k Λ ≤ rk U * (sys N' K' * M).raw k Λ +
      Λ * M.rank * (exc (N ⊓ b ⊓ V) K + exc J V + exc (N' ⊓ U ⊓ K') V) := by
  have const {N K b} (n : k N) (c : k b) (i : Indep (N.prod K) b) : rk b * (sys N K * M).raw k Λ = (sys (N ⊓ b) K * M).raw k Λ := by
    have := Sys.unnormalizedHull_mul_const (X := sys N K * M) (Y := sys b ⊥) r (Sys.source_mem_mul (by simpa) m) (by simpa) (by simp) l
    rw [mul_right_comm, Cut.sys_mul (by sites)] at this
    simpa [mul_comm] using this.symm
  rw [const n kb i, const n' kU j]
  have := Sys.raw_le_mul_rank (X := sys J V * M) (Sys.source_mem_mul (by simpa) m) l
  rw [Sys.rank_mul, Sys.rank_sys] at this
  linarith [Sys.mul_le_add_inf (k.inf n kb) m l K V, Sys.mul_le_add_inf (k.inf n' kU) m l V K', Sys.unnormalizedHull_mul_mono (k := k) l le (le_refl V) M,
    Sys.preHull_mul_submodular (k := k) (K := N' ⊓ U) (R := J) l bot_le V M, Sys.unnormalised_nonneg (k := k) (X := sys ⊥ V * M) l]

end RankTwoForms.Diagonals
