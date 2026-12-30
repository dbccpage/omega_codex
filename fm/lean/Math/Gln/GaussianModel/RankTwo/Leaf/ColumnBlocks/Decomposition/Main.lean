import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.Decomposition.PowerFactors
import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.Frames.Defs
import Gln.GaussianModel.RankTwo.Points.Values.LangtonTheorem

noncomputable section
namespace RankTwoForms.Leaf.Near
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter Topology Points MeasureTheory
variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f}
  {w v : Weight Q.P} {plane : Q.P → Lattices.Lat} {X X' B : Samp K Q.P} {b b' c c' d Λ Θ H δ ε ζ ζ' ξ ξ' t : ℝ} {U : Set Lattices.Lat}

theorem InProduct.mono (h : InProduct Q b X) (l : b ≤ b') : InProduct Q b' X := h.imp fun _ => .imp_left (·.trans l)

theorem HasSection.weaken {V} (h : HasSection w X V H δ) (l : δ ≤ ε) : HasSection w X V H ε :=
  have := X.mean_rank_nonneg w
  h.imp fun _ ⟨y, a, b⟩ => ⟨y, by grw [a, l], by grw [b, l]⟩

theorem Spans.weaken (h : Spans w X B H δ) (l : δ ≤ ε) (p : 0 ≤ H) : Spans w X B H ε :=
  have := (X * B).mean_rank_nonneg w
  let ⟨T, N, M, A, C, a, c, n, m, o, x, y, J, j, r, s⟩ := h; ⟨T, N, M, A, C, a, c, n, m, o, x, y, J, j, by grw [r, l], by grw [s, l]⟩

theorem eventually_add_mul_le (l : b < b') (c : ℝ) : ∀ᶠ ε : ℝ in 𝓝[>] 0, b + c * ε ≤ b' :=
  (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) 0 b (by simp))).eventually_le_const l

section
variable (g : Q.IsGeneric w)
include g

theorem spanned_inProduct (h : ∀ ξ > 0, Spanned w (InPiece Q w ξ) B ζ) (e : Even w B) (l : ζ < ζ') (p : 0 ≤ ζ := by positivity) :
    Spanned w (InProduct Q) B ζ' := fun θ t => by
  obtain ⟨ε, n : 0 < ε, a, b⟩ := (eventually_mem_nhdsWithin.and <| (eventually_add_mul_le l 1).and (eventually_add_mul_le l (1 + ζ + 1 / w B.rank))).exists
  obtain ⟨ξ, x, k⟩ := (eventually_mem_nhdsWithin.and (eventually_like g one_pos n)).exists
  obtain ⟨R, r, s⟩ := h ξ x θ t
  obtain ⟨R', r, k⟩ := k r
  exact ⟨R', r.mono (by linarith), (k.spans s e.hasRank ⟨t.1.le, t.2⟩ le_rfl p e.pos).weaken b t.1.le⟩

theorem counts_inProduct {n Θ} (h : ∀ ξ > 0, Counts w (InPiece Q w ξ) plane B U b Λ ζ c d n Θ δ) (e : Even w B) (t : ∀ θ ∈ Θ, θ ∈ Set.Ioc 0 1)
    (lb : b' < b) (lζ : ζ < ζ') (lc : c < c') (lδ : δ < ε) (δ₀ : 0 < δ := by positivity) (Λ₀ : 0 ≤ Λ := by positivity) (d₀ : 0 ≤ d := by positivity) :
    Counts w (InProduct Q) plane B U b' Λ ζ' c' d n Θ ε := by
  have := g.isMean
  have ε₀ := δ₀.trans lδ
  have H : 0 ≤ d / (1 - volume.real U) := div_nonneg d₀ (by simp)
  obtain ⟨ι, p : 0 < ι, l₁, l₂, l₃, l₄, l₅⟩ := (eventually_mem_nhdsWithin.and <| (eventually_add_mul_le lζ 1).and <| (eventually_add_mul_le lδ 1).and <|
    (eventually_add_mul_le lδ (1 + δ + (d / (1 - volume.real U) + 1))).and <| (eventually_add_mul_le lb (2 * Λ)).and <|
    eventually_add_mul_le lc ((1 / ε + n * d) * (2 + 2 * n))).exists
  obtain ⟨ξ, x, k⟩ := (eventually_mem_nhdsWithin.and (eventually_like g (add_pos_of_nonneg_of_pos H one_pos) p)).exists
  obtain ⟨F, T, μ, m, a, a', s, h⟩ := h ξ x
  obtain ⟨⟨F', r, k⟩, T', r', k'⟩ := And.intro (k a) (k a')
  have u := (k.sameHulls (a.even g) (r.even g)).mul (.refl e)
  have v := u.mul ((k'.sameHulls (a'.even g) (r'.even g)).pow n)
  refine ⟨F', T', μ, m, r.mono (by linarith), r'.mono (by linarith), fun V i => (k'.hasSection (s V i) ⟨H, by simp⟩).weaken l₃, fun θ i => ?_⟩
  obtain ⟨⟨lo, hi⟩, θ₀, θ₁⟩ := And.intro (h θ i) (t θ i)
  have j : θ ∈ Set.Ioc 0 (d / (1 - volume.real U) + 1) := ⟨θ₀, by linarith⟩
  have l := w.restrict_le (plane ⁻¹' U)
  replace hi := (Samp.hullAt_mono _ _ le_rfl (show μ / ε ≤ μ / δ by gcongr)).trans hi
  rw [← le_div_iff₀ u.left.pos] at lo
  rw [← sub_le_iff_le_add', ← div_le_iff₀ v.left.pos, sub_div] at hi
  rw [← le_div_iff₀ u.right.pos, ← sub_le_iff_le_add', ← div_le_iff₀ v.right.pos, sub_div]
  exact ⟨by linear_combination lo + (abs_le.1 (u.abs_le l j (Λ * μ))).1 + μ * l₄,
    by linear_combination hi + (abs_le.1 (v.abs_le l j (n * d * μ))).1 + (abs_le.1 (v.abs_le l j (μ / ε))).2 + μ * l₅⟩

end

end RankTwoForms.Leaf.Near
