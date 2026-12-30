import Gln.GaussianModel.MaassForms.Variety.Hull.Basic
import Gln.GaussianModel.MaassForms.AnchoredMultipliers.Sheaves.Subsystems
import Gln.GaussianModel.MaassForms.Subsystems.Compactness.RankOneRescaling

namespace SteinbergRankThree.Descent.Relations
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hulls

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k : SubField Ω} {U : Set Site} {P K M Y Z Q : Ω.Sub Unit} {φ : Ω.Map Unit Unit} {Λ a : ℝ}
  (p : k P) (oP : On U P) (oK : On U K) (oZ : On Uᶜ Z) (l : 0 ≤ Λ) (full : a ≤ rawHull k Λ P K)
include p oP oK oZ l full

theorem part_le (r : k.Rich) (m : k M) (q : k Q) (f : k φ.graph) (oM : On Uᶜ M) (oY : On Uᶜ Y) (oQ : On Uᶜ Q) (o : On Uᶜ φ.graph) (i : Indep Z Q)
    (le : φ.image Q ≤ M) (e : Z ⊓ Q = φ.preimage Y ⊓ Q) :
    (rawHull k Λ P (K ⊔ Z) - a * exc ⊤ Z) * rk Q ≤ rawHull k Λ (P ⊓ M) (K ⊔ Y) - a * exc M Y := by
  obtain ⟨R, x, y⟩ := i
  rw [inf_comm Z, inf_comm _ Q] at e
  have rank : exc (φ.image Q) Y = exc ⊤ Z * rk Q := by
    rw [← excess_inf_eq_mul_rk₂ (Class.top _) x y, top_inf_eq, ← excess_self_inf₃ Q Z, e, excess_self_inf₃, Ladder.Compact.excess_image_eq_excess_preimage₂]
  have sub : rawHull k Λ P (K ⊔ Z) * rk Q ≤ rawHull k Λ (P ⊓ φ.image Q) (K ⊔ Y) := by
    have u : φ.preimage (K ⊔ Y) = K ⊔ φ.preimage Y := by
      simpa [sup_comm] using Anchored.preimage_sup_pow (On.indep_compl oK o).symm (On.indep_compl oK oY).symm
    have w : φ.image P ≤ P := Lin.Map.image_le_iff.2 (by simpa using (Anchored.preimage_pow (On.indep_compl oP o).symm).ge.trans' le_sup_right)
    rw [← unnormalisedHull_inf_const (S := U ∪ R) r l p q (On.inl oP) (Class.sup _ (On.inl oK) (On.inr x)) (Set.compl_union .. ▸ On.inter oQ y),
      unnormalisedHull_congr (Class.inf _ p q) l (A' := K ⊔ φ.preimage Y)
        (by rw [kernel_inf_sup oP oK oQ oZ, kernel_inf_sup (B := φ.preimage Y) oP oK oQ (Class.relPreimage _ o oY), e]), ← u,
      ← Ladder.Compact.unnormalisedHull_image f l]
    exact unnormalisedHull_mono l le_rfl (le_inf (by grw [inf_le_left, w]) (by grw [inf_le_right])) le_rfl
  have quot := (le_unnormalisedHull_inf_sup (B := Y ⊔ φ.image Q) r l p m oP oK oM (Class.sup _ oY (Class.relImage _ o oQ))).trans
    (unnormalisedHull_mono (A' := K ⊔ Y ⊔ P ⊓ φ.image Q) l le_rfl le_rfl (by order))
  grw [← full, exc_sup_eq_sub_of_le le, rank] at quot
  · linarith [unnormalisedHull_add_quot (X := P ⊓ φ.image Q) (k := k) (Class.inf _ p (Class.relImage _ f q)) l (inf_le_inf_left P le) (K ⊔ Y)]
  · exact exc_nonneg ..

theorem exists_fill (le : K ≤ P) : ∃ X, k X ∧
    Λ * dist (X ⊔ K) ((K ⊔ Z) ⊓ P) ≤ rawHull k (2 * Λ) P (K ⊔ Z) - a * exc ⊤ Z + (Λ * exc P K - a) := by
  obtain ⟨X, -, -, x, u, h⟩ : ∃ X, IsMinimiser k (2 * Λ) P (K ⊔ Z) X := ⟨_, isMinimiser p (by positivity) _⟩
  refine ⟨X, x, ?_⟩
  have d : dist (X ⊔ K) ((K ⊔ Z) ⊓ P) = 2 * exc X (K ⊔ Z) + exc P K * (1 - exc ⊤ Z) - exc X K := by
    have a : exc (X ⊔ K) ((K ⊔ Z) ⊓ P) = exc X (K ⊔ Z) := by
      rw [inf_comm, Hulls.excess_inf_right_of_le₂ (sup_le u le), exc, exc, sup_assoc, sup_left_idem]
    have b := excess_inf_sup_of_on_compl₂ oP oK (Class.top _) oZ
    rw [inf_top_eq, excess_eq_rank_sub_rank_inf₂ P, inf_comm] at b
    have c := excess_eq_rank_sub_rank_inf₂ P K
    rw [inf_eq_right.2 le] at c
    linarith [dist_eq_excess_add_excess (X ⊔ K) ((K ⊔ Z) ⊓ P), excess_swap₂ (X ⊔ K) ((K ⊔ Z) ⊓ P), show exc X K = rk (X ⊔ K) - rk K from rfl]
  rw [d]
  linarith [full.trans (rawHull_le l x), mul_le_mul_of_nonneg_right (full.trans (unnormalisedHull_le_mul p l)) (exc_nonneg ⊤ Z)]

end SteinbergRankThree.Descent.Relations
