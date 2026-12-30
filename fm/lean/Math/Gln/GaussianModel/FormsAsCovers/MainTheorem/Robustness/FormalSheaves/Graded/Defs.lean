import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.Defs
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Scale
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Graded.ReductionToConstants

noncomputable section
namespace FormsAsCovers.Summit.Robustness
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.True Set
open FormsAsCovers.Blur.ModuleRanks.Layer (relationSites berth mult)
open GaussianFoundations.TestsBoundedBy (even odd)
open QuaternionForms (Gauge consts moveHom)
open scoped ENNReal NNReal

theorem exists_paritySiteEmbedding : ∃ χ : Site ↪ Site, (∀ s, χ (even s) = odd (even s)) ∧ (∀ s, χ (odd (even s)) = even s) ∧ ∀ s, χ (odd (odd s)) = odd (odd s) := by
  obtain ⟨g, a, b, c⟩ := FormsAsCovers.Blur.True.exists_swap even (even.trans odd) (by simp)
  exact ⟨g.toEmbedding, a, b, fun s => c _ (by simp) (by simp)⟩

def paritySiteEmbedding : Site ↪ Site := exists_paritySiteEmbedding.choose

@[simp] theorem paritySiteEmbedding_even (s) : paritySiteEmbedding (even s) = odd (even s) := exists_paritySiteEmbedding.choose_spec.1 s
@[simp] theorem paritySiteEmbedding_shared (s) : paritySiteEmbedding (odd (even s)) = even s := exists_paritySiteEmbedding.choose_spec.2.1 s
@[simp] theorem paritySiteEmbedding_odd (s) : paritySiteEmbedding (odd (odd s)) = odd (odd s) := exists_paritySiteEmbedding.choose_spec.2.2 s

variable {Λ : Type} [Ring Λ] {k : ℕ}

abbrev Row.direct {R R₂ : Type} [Sections R] (Φ : ℚ × ℚ → ℚ × ℚ → R₂ → R) (T : ℚ) (src : Option (Fin k)) (D : ℚ × ℚ) (f : Fin k → R₂) : Row R k Unit :=
  ⟨src, D.1, fun _ i => moveHom paritySiteEmbedding (moveHom berth (Φ ((0, T) - D) (0, T) (f i)))⟩

def Formal.blur {R R₂ : Type} [Sections R] [OpField R₂] (x : R → R₂) (Φ : ℚ × ℚ → ℚ × ℚ → R₂ → R) (M : Presentation R Λ k) (a : ℚ) (θ : R) (T : ℚ)
    (E : Set ((ℚ × ℚ) × R₂)) : Formal R k :=
  ⟨0, {.direct Φ (T + a) none (0, a) fun _ => x θ}, (range fun r => .direct Φ (T + a) (some r) (0, M.deg r) fun i => moveHom relationSites (x (M.q r i))) ∪
    (fun p => .direct Φ (T + a) none ((0, a) + p.1) fun _ => x θ * p.2) '' E⟩

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] (c : Setup L n)

abbrev blur (Φ : ℚ × ℚ → ℚ × ℚ → c.square.R → c.R) (M : Presentation c.R Λ k) (a T : ℚ) (E : Set ((ℚ × ℚ) × c.square.R)) : Formal c.R k :=
  .blur (fun s : c.R => c.square.snd s) Φ M a (c.Θ a) T E

structure IsGraded (M : Presentation c.R Λ k) (G : Gauge Λ) (β : Set c.𝔾) (𝓓 : Finset ℚ) (a b : ℚ) (N : ℕ) (r ε e : ℝ) (B B' : Formal c.R k) : Prop where
  rank ⦃𝓔 u σ⦄ : 𝓔 ⊆ 𝓓 → 3 * b ≤ u → IsBracket M G 𝓔 u σ → ∀ i μ,
    (∀ g ∈ β, let P := ((interior c M a).along (c.act g)).twist (2 * b + a); P.mass M G 𝓔 + σ i P ≤ μ) → N * (B.mass M G 𝓔 + σ i B) ≤ r * ((1 + ε) * μ + 𝓔.card * e)
  mixed : ∀ t ∈ 𝓓, N * B'.len M G t ≤ r * e

def Grades : Prop := ∃ A : ℕ, ∀ ε > (0 : ℝ), ∃ Λ₀ : ℚ, ∀ Λ₁ : ℚ, ∃ C > (0 : ℝ), ∀ β ∈ 𝓝 (1 : c.𝔾), ∀ᶠ κ in c.small, ∀ᶠ b : ℚ in atTop,
  ∀ 𝓓 : Finset ℚ, 𝓓.Nonempty → (∀ t ∈ 𝓓, t ∈ Icc (Λ₀ * b) (Λ₁ * b)) → ∀ (ν : ℝ) (m : ℝ≥0) (k : ℕ), ∀ τ ≥ Λ₁ * b, ∀ ε' > (0 : ℝ), ∃ η > 0,
  ∀ ⦃a v K : ℚ⦄, a ∈ Icc 0 v → K ∈ Icc (A * v) b → ∀ ⦃Λ : Type⦄ [Ring Λ] (G : Gauge Λ) (M : Presentation c.R Λ (k + 1)), IsSlow c G b m η M →
  ∀ᶠ l in atTop, ∀ i, ∀ᶠ F : Finset ((ℚ × ℚ) × c.square.R) in atTop, ∀ᶠ 𝓢 in c.square.graded.large, ∀ Φ, IsDirect c.Q c.mem false ν τ 𝓢 Φ →
    let E := {p ∈ mult c.square (c.square.rels (κ.𝓒.coset l i)) ∩ F | 0 ≤ p.1.1}
    IsGraded c M G β 𝓓 a b (κ.𝓒.index l) (κ.ρ * ν / c.square.vol) ε (ε * (interior c M a).len M G b + C * ((interior c M a).cut K (c.Θ K)).len M G (3 * b) + ε')
      (blur c Φ M a (5 * b) E) (blur c Φ M a (5 * b) (insert ((v, v), c.square.theta (v, v)) E))

end FormsAsCovers.Summit.Robustness
