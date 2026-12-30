import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.Kernel.Induction

namespace SteinbergRankThree.Descent.Walls
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms RankTwoForms.Surf

theorem exists_kernel_filtration : ∃ c : ℝ, ∀ {K F : RankTwoForms.Ground} (e : K.Hom F) {R A : (Fun K.k).Sub Unit} {C} {μ ε : ℝ}, 0 < μ → 0 < ε →
    K.S.V.const R → K.S.V.Subsheaf A → A ≤ R → 0 < exc R A → K.S.SlopeBound (1, 0) A R μ →
    (∀ N J, K.S.V.const N → N ≤ R → K.S.V.Subsheaf J → J ≤ N ⊓ A → exc N J ≤ 2 * exc R A →
      μ * exc R A * (rk N / rk R - ε) ≤ dot (1, 0) (K.S.chern J)) →
    F.S.V.const C → C ≤ Fun.map e.emb R → (1 - ε) * rk R ≤ rk C →
      ∃ l, Filters ⊥ A l ∧ (∀ p ∈ l, p.slope ∈ Set.Icc (-μ) 0) ∧ total e C l id ≤ -(μ * exc R A * (1 - c * ε)) :=
  ⟨17, fun _ _ _ _ _ _ m p r a l x b h => Kernel.IsNearlyBox.reach ⟨m, p, r, a, l, x, b, h⟩⟩

end SteinbergRankThree.Descent.Walls
