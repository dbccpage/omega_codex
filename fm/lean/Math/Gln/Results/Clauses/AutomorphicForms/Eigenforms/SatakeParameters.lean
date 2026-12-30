import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Statement

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.Eigen
open RamanujanSelberg

variable {K : Type} [Field K] [NumberField K] {n : ℕ} {φ : G K n → ℂ} {v : Pl K}

theorem hecke_zero (fix : ∀ κ ∈ KO v n, ∀ g, φ (g * finitePlaceEmbedding v κ) = φ g) (ϖ) (g) : hecke v (blockScalarDiagonal 0 ϖ) φ g = φ g := by
  have one : (blockScalarDiagonal 0 ϖ : GL (Fin n) (v.adicCompletion K)) = 1 := Units.ext (by simp [blockScalarDiagonal])
  have orb : MulAction.orbit (KO v n) ((1 : GL (Fin n) (v.adicCompletion K)) : _ ⧸ KO v n) = {((1 : GL (Fin n) (v.adicCompletion K)) : _ ⧸ KO v n)} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨MulAction.mem_orbit_self _, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact QuotientGroup.eq.2 (by simp)
  rw [hecke, one, orb, finsum_mem_singleton]
  obtain ⟨x, e⟩ := QuotientGroup.mk_out_eq_mul (KO v n) 1
  rw [e, one_mul, fix _ x.2]

theorem sat_iff {α : Fin n → ℂ} : ((∀ κ ∈ KO v n, ∀ g, φ (g * finitePlaceEmbedding v κ) = φ g) ∧ ∀ ϖ, Unif v ϖ → ∀ j, 1 ≤ j → j ≤ n → ∀ g,
    hecke v (blockScalarDiagonal j ϖ) φ g = (√(q v) ^ (j * (n - j)) * ∑ s ∈ Finset.powersetCard j Finset.univ, ∏ i ∈ s, α i) * φ g) ↔ Sat v φ (Finset.univ.val.map α) := by
  simp only [Sat, Finset.esymm_map_val]
  refine ⟨fun ⟨a, b⟩ => ⟨by simp, a, fun ϖ u j le g => ?_⟩, fun ⟨_, a, b⟩ => ⟨a, fun ϖ u j _ => b ϖ u j⟩⟩
  rcases Nat.eq_zero_or_pos j with rfl | pos
  · simp [hecke_zero a]
  · exact b ϖ u j pos le g

theorem exists_family {a : Multiset ℂ} (h : a.card = n) : ∃ α : Fin n → ℂ, Finset.univ.val.map α = a := by
  subst h
  induction a using Quotient.inductionOn with
  | h l => exact ⟨l.get, (Fin.univ_val_map l.get).trans (congrArg _ (List.ofFn_get l))⟩

end MainClauses.ArithmeticGeometry.Eigen
