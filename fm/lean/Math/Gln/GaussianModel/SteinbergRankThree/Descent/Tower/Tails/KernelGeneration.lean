import Gln.GaussianModel.RankTwo.Multipliers.Jets.Sections

namespace SteinbergRankThree.Descent.Tower.Tails
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Stable Lin.Sub Filter Topology

structure Spans {Ω : Lin} [Tensor Ω] (k : SubField Ω) (ε : ℝ) (M D N A R : Ω.Sub Unit) : Prop where
  const : k R
  le : R ≤ M ⊓ N
  inside : exc R (D ⊔ A) ≤ ε * (exc M D * rk N)
  spans : exc (M ⊓ (N ⊓ A)) (D ⊔ R) ≤ ε * (exc M D * rk N)

theorem spans_of_hull {Ω : Lin} [Tensor Ω] [Complete Ω] {k : SubField Ω} {M D N A R : Ω.Sub Unit} {S : Set Site} {v ε : ℝ} (rich : k.Rich) (v0 : 0 < v)
    (e0 : 0 < ε) (e1 : ε ≤ 1) (km : k M) (kn : k N) (m : On S M) (d : On S D) (n : On Sᶜ N) (a : On Sᶜ A) (r : IsMinimiser k (ε⁻¹ * v) (M ⊓ N) (D ⊔ A) R)
    (many : (1 - ε) * v * exc M D ≤ rawHull k v M D) (few : rawHull k (ε⁻¹ * v) (M ⊓ N) (D ⊔ A) ≤ (1 + ε) * v * exc (M ⊓ N) (D ⊔ A)) :
    Spans k (2 * ε) M D N A R := by
  have size : exc (M ⊓ N) (D ⊔ A) ≤ exc M D * rk N := by
    rw [Maass.excess_inf_sup_of_on_compl₂ m d n a]; exact mul_le_mul_of_nonneg_left (excess_le_rk₂ N A) (exc_nonneg ..)
  rw [r.eq] at few
  refine ⟨r.mem, r.le, ?_, le_of_mul_le_mul_left ?_ v0⟩
  · rw [mul_right_comm, ← inv_mul_le_iff₀' e0]
    refine le_of_mul_le_mul_left ?_ v0
    have := exc_nonneg (M ⊓ N) (D ⊔ A)
    linear_combination few + exc_nonneg (M ⊓ N) R + 2 * v * size + v * exc (M ⊓ N) (D ⊔ A) * e1
  have quot := RankTwoForms.Jets.mul_excess_quot_le rich v0.le km kn r.mem m d n
  have more : exc (M ⊓ N) (D ⊔ A ⊔ R) ≤ exc (M ⊓ N) (D ⊔ R ⊔ M ⊓ (N ⊓ A)) := excess_mono₃ le_rfl (by order)
  rw [Cut.excess_sup_of_le₄ r.le, Cut.excess_sup_of_le₄ (C := M ⊓ (N ⊓ A)) (by order)] at more
  linear_combination quot + few + mul_le_mul_of_nonneg_right many (rk_nonneg N) +
    v * more + ε * v * size + v * le_mul_of_one_le_left (exc_nonneg R (D ⊔ A)) ((one_le_inv₀ e0).2 e1)

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {G : ∀ n, Sys (Ω n)} {ε : ℝ}

variable (𝓕) in
def Spanned (ε : ℝ) (Z G : ∀ n, Sys (Ω n)) : Prop := ∀ᶠ n in 𝓕.𝒰, ∀ (S T : Set Site) (M D N A), sys M D = Z n → sys N A = G n → Disjoint S T →
  On S M → On S D → On T N → On T A → ∃ R, On (S ∪ T) R ∧ Spans (𝓕.const n) ε M D N A R

theorem exists_spanned (g : 𝓕.Rational G) (e0 : 0 < ε) (e1 : ε ≤ 1) : ∃ Z b, 𝓕.Box Z b ∧ Spanned 𝓕 (2 * ε) Z G := by
  obtain ⟨δ, d0, few⟩ := exists_hullIn_lt_one_add_mul_prod 𝓕 (inv_pos.2 e0) e0
  obtain ⟨x, x0, deg⟩ := ((eventually_gt_atTop (0 : ℝ)).and (eventually_all.2 fun i => (tendsto_id.const_mul_atTop d0).eventually_ge_atTop (𝓕.deg G i))).exists
  obtain ⟨F, f⟩ := exists_box 𝓕 (a := fun _ => x) fun _ => x0.le
  obtain ⟨T, late, thin⟩ := ((eventually_absorbed_sys_mul .univ (f.even.over.mul g.over)).and (eventually_width_le_of_mem .univ (mul_pos d0 x0))).exists
  have z := T.box.mul f
  replace few : 𝓕.hullIn (T.sys * F * G) T.κ (ε⁻¹ * x ^ 2) < (1 + ε) * x ^ 2 := by
    simpa using few (b := fun _ => x) (mul_assoc _ F G ▸ late) T.κ_pos z.even g fun i => ⟨x0, by dsimp; linarith [thin i (by simp)], deg i⟩
  have many : (1 - ε) * x ^ 2 < 𝓕.hullIn (T.sys * F) T.κ (x ^ 2) := by
    refine lt_of_lt_of_le ?_ (T.isPad.hull_le f.even.over (sq_nonneg x))
    simpa [f.hull_eq (sq_nonneg x), x0]
  refine ⟨_, _, z, ?_⟩
  filter_upwards [z.even.over, z.even.over.mul g.over, eventually_le_hull z.even.over T.κ_pos (sq_nonneg x) many,
    Stable.eventually_hull_le (z.even.over.mul g.over) T.κ_pos (by positivity) few, g.over] with n oZ o many few oG S U M D N A eZ eG _ m d _ _
  have ⟨on, oa⟩ : On Sᶜ N ∧ On Sᶜ A := ⟨by sites, by sites⟩
  rw [Pi.mul_apply _ G, ← eZ, ← eG, Maass.sys_mul m d on oa] at o few
  simp only [← eZ, ← eG, Sys.over_sys, Sys.hull_sys] at oZ oG o many few
  have := T.κ_pos n
  rw [le_div_iff₀ oZ.2.2, mul_assoc (1 - ε)] at many
  rw [div_le_iff₀ o.2.2, mul_assoc (1 + ε), mul_assoc ε⁻¹] at few
  have r := isMinimiser (Λ := ε⁻¹ * (x ^ 2 * T.κ n)) o.1 (by positivity) (D ⊔ A)
  exact ⟨_, on_minimiser (by positivity) (by sites) (by sites), spans_of_hull (𝓕.term n).rich (by positivity) e0 e1 oZ.1 oG.1 m d on oa r many few⟩

end SteinbergRankThree.Descent.Tower.Tails
