import Gln.Reciprocity.FontaineMazur.FineMarks.Trace.HahnBadPlaces
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Cover.Filtration

noncomputable section

open Set Filter Real FontaineMazurTheory.Monodromy
open scoped RealInnerProductSpace

namespace FontaineMazurTheory.Fine

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {K : Type} [Group K] [CompactGroup K] {V : Frobenius P K}
  {𝓠 : Filter ℕ}

theorem exists_code (h : V.Generates 𝓠) {y : K → ℝ → RealFiltration G.Sub} (hy : V.IsCoverFilt y) :
    ∃ Y : K → ℝ → G.Sub, V.IsCoverFun Y ∧ ∃ c > (0 : ℝ), ∃ r > (0 : ℝ), ∀ k u δ, 0 < δ →
      size δ ≤ defect δ (y 1 u) (y k u) → c * size δ ≤ dist ((Y 1 u).red (r • δ)) ((Y k u).red (r • δ)) := by
  obtain ⟨Y, hY, C, hC, r, hr, le⟩ := hy.exists_code h one_half_pos
  refine ⟨Y, hY, (2 * C)⁻¹, by positivity, r, hr, fun k u δ pos far => ?_⟩
  rw [inv_mul_le_iff₀ (by positivity)]
  linarith [le 1 u k u δ pos.le]

theorem separates_of_pairing_le_imp_le_defect (h : V.Generates 𝓠) {p : ℕ} {N : Set K} (a z : ℕ → ℝ → RealFiltration G.Sub) {E ε : ℕ → ℝ}
    (hp : p.Prime) (pos : ∀ j, 0 < E j) (nonneg : ∀ j, 0 ≤ ε j) (summable : Summable ε)
    (mean : ∀ j u, ∀ θ > (0 : ℝ), pairing (θ • P p) (a j u) (z j u) ≤ θ * log p * (⟪a j u, z j u⟫ + ε j * E j))
    (apart : ∀ k ∈ N, ∃ᶠ j in atTop, ∃ y : K → ℝ → RealFiltration G.Sub, V.IsCoverFilt y ∧ ∀ u δ, 0 < δ →
      pairing δ (a j u) (z j u) ≤ size δ * (⟪a j u, z j u⟫ + E j) → size δ ≤ defect δ (y 1 u) (y k u)) :
    V.Separates G p N := by
  intro η hη
  have total : size (P p) = log p := by simpa using P.size_sum_smul (s := {p}) (by simpa) 1
  obtain ⟨s, hs⟩ := Hahn.exists_good (E := G.toBundle) (P.pos hp).le pos nonneg summable hη
  choose e mem most good using fun u => hs (a · u) (z · u) fun j t ht => by
    rw [Hahn.excess, size_smul, total]
    linarith [mean j u t ht]
  refine ⟨e, fun u => ⟨mem u, total ▸ most u⟩, fun k hk => ?_⟩
  obtain ⟨j, ⟨y, hy, far⟩, hj⟩ := ((apart k hk).and_eventually (Nat.cofinite_eq_atTop ▸ s.eventually_cofinite_notMem)).exists
  obtain ⟨Y, hY, c, hc, r, hr, code⟩ := exists_code h hy
  refine ⟨Y, hY, c / r, by positivity, fun u t ht d hd => ?_⟩
  obtain rfl | lt := hd.1.eq_or_lt
  · simp
  have depth : 0 < (t / r) • d := Depth.pos_of_size_pos (smul_nonneg (by positivity) hd.1)
    (by have := size_pos lt; rw [size_smul]; positivity)
  have := code k u _ depth <| far u _ depth <| by
    have := good u j hj d hd (t / r) (by positivity)
    rw [Hahn.excess] at this
    linarith
  rw [smul_smul, mul_div_cancel₀ _ hr.ne', size_smul] at this
  exact le_trans (le_of_eq (by ring)) this

end FontaineMazurTheory.Fine
