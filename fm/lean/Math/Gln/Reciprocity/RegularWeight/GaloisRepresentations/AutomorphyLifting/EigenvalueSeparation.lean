import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.PatchedHeckeAlgebra
import Gln.Reciprocity.RegularWeight.Algebra.Polynomials.LinearFactorResultants
section

open Filter

noncomputable section
namespace FramedDeformation.EigenvalueSeparation

def Sep : Prop := ∀ (l : ℕ) [Fact l.Prime] (m q : ℕ) (δ : ℝ) (U : Ultrafilter ℕ)
  (A : ℕ → Fin q → Matrix (Fin m) (Fin m) (AutomorphyLiftingStatement.Ql l)) (c₀ : Fin q × Fin m → AutomorphyLiftingStatement.Ql l), 0 < δ →
  (∀ n i, IsUnit (A n i)) → (∀ n i j k, ‖A n i j k‖ ≤ 1) → (∀ n i j k, ‖(A n i)⁻¹ j k‖ ≤ 1) →
  (∀ n i, δ ≤ ‖(A n i).charpoly.discr‖) →
  (∀ s : Fin q × Fin m, Tendsto (fun n => (-1 : AutomorphyLiftingStatement.Ql l) ^ (s.2.val + 1) *
    ((A n s.1)⁻¹).charpoly.coeff (m - 1 - s.2.val)) (U : Filter ℕ) (nhds (c₀ s))) →
  ∃ ε' > (0 : ℝ), ∀ t : Fin q × Fin m → AutomorphyLiftingStatement.Ql l,
    (∀ s : Fin q × Fin m, ‖NormFunctor.elementarySymmetricValue (fun j => t (s.1, j)) (s.2.val + 1) - c₀ s‖ ≤ ε') →
    ∀ i, Function.Injective fun j => t (i, j)

end FramedDeformation.EigenvalueSeparation
end
end
section

open Polynomial Filter Topology

namespace FramedDeformation.EigenvalueSeparationLimitBound

open FramedDeformation.LinearFactorReversal FramedDeformation.CharpolyInverseLinearFactors FramedDeformation.CharpolyInverseBound

variable {K : Type} [NormedField K]

lemma limit_bound {m : ℕ} (U : Ultrafilter ℕ) (e : ℕ → Fin m → K) (c : Fin m → K) (δ₁ : ℝ)
    (he : Tendsto e (U : Filter ℕ) (𝓝 c)) (hb : ∀ n, δ₁ ≤ ‖phi m (pol (e n))‖) :
    δ₁ ≤ ‖phi m (pol c)‖ := by
  have h1 : Tendsto (fun n => ‖phi m (pol (e n))‖) (U : Filter ℕ) (𝓝 ‖phi m (pol c)‖) :=
    ((continuous_norm.comp (phi_pol_cont m)).tendsto c).comp he
  exact ge_of_tendsto h1 (Eventually.of_forall hb)

lemma inj_of_phi {m : ℕ} (t : Fin m → K)
    (h : phi m (pol (fun k : Fin m => NormFunctor.elementarySymmetricValue t (k.val + 1))) ≠ 0) : Function.Injective t := by
  classical
  set S : Multiset K := Finset.univ.val.map t with hSdef
  have hS : Multiset.card S = m := by simp [S]
  have hesy : (fun k : Fin m => NormFunctor.elementarySymmetricValue t (k.val + 1)) = fun k => S.esymm (k.val + 1) := by
    funext k
    rw [hSdef, Finset.esymm_map_val]
    rfl
  rw [hesy, ← lin_eq_pol S hS] at h
  have h2 := phi_lin S
  rw [hS] at h2
  rw [phi, h2] at h
  intro a b hab
  by_contra hne
  apply h
  apply dp_eq_zero
  intro hnd
  exact hne (Multiset.inj_on_of_nodup_map hnd a (Finset.mem_val.mpr (Finset.mem_univ a)) b
    (Finset.mem_val.mpr (Finset.mem_univ b)) hab)

end FramedDeformation.EigenvalueSeparationLimitBound

open FramedDeformation.LinearFactorReversal FramedDeformation.CharpolyInverseLinearFactors FramedDeformation.CharpolyInverseBound FramedDeformation.EigenvalueSeparationLimitBound in
theorem FramedDeformation.EigenvalueSeparation.sep_holds : FramedDeformation.EigenvalueSeparation.Sep := by
  intro l _ m q δ U A c₀ hδ hU hint _hinv hdisc hlim
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨1, one_pos, fun t _ i => Function.injective_of_subsingleton _⟩
  set δ₁ := δ / (m.factorial : ℝ) ^ (2 * (m - 1)) with hδ₁def
  have hδ₁ : 0 < δ₁ := div_pos hδ (pow_pos (by exact_mod_cast Nat.factorial_pos m) _)
  have hlimb : ∀ i : Fin q, δ₁ ≤ ‖phi m (pol (fun k : Fin m => c₀ (i, k)))‖ := by
    intro i
    apply limit_bound U
      (fun n (k : Fin m) => (-1) ^ (k.val + 1) * ((A n i)⁻¹).charpoly.coeff (m - 1 - k.val)) _ δ₁
    · rw [tendsto_pi_nhds]
      intro k
      exact hlim (i, k)
    · intro n
      have h1 := phi_inv_bound (A n i) (hU n i) (hint n i) δ hδ (hdisc n i) hm
      rwa [eq_pol ((A n i)⁻¹.charpoly) (Matrix.charpoly_monic _)
        (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin])] at h1
  have hev : ∀ i : Fin q, ∀ᶠ c in 𝓝 c₀, phi m (pol (fun k : Fin m => c (i, k))) ≠ 0 := by
    intro i
    have hc : Continuous fun c : Fin q × Fin m → AutomorphyLiftingStatement.Ql l => phi m (pol (fun k : Fin m => c (i, k))) :=
      (phi_pol_cont m).comp (continuous_pi fun k => continuous_apply (i, k))
    have hne : phi m (pol (fun k : Fin m => c₀ (i, k))) ≠ 0 := by
      intro h0
      have h3 := hlimb i
      rw [h0, norm_zero] at h3
      linarith
    exact hc.continuousAt.eventually_ne hne
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (Filter.eventually_all.mpr hev)
  refine ⟨ε / 2, half_pos hε, fun t ht i => ?_⟩
  apply inj_of_phi
  have hd : dist (fun s : Fin q × Fin m => NormFunctor.elementarySymmetricValue (fun j => t (s.1, j)) (s.2.val + 1)) c₀ < ε := by
    rw [dist_pi_lt_iff hε]
    intro s
    rw [dist_eq_norm]
    linarith [ht s]
  exact hball hd i

end
