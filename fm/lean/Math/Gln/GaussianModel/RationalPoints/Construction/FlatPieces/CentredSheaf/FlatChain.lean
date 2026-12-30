import Gln.GaussianModel.RationalPoints.Construction.FlatPieces.CentredSheaf.Realisation
import Gln.GaussianModel.RationalPoints.Construction.GradedFibre.Main

noncomputable section
namespace GaussianFoundations.Points.Construction.GaussianMixingBounds
open Finset Recording MeasureTheory Filter SlopeInstability Plane
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] {C K : ℝ} {e : c.spectrum.N}

structure Term {Ω I : Type} [Fintype Ω] [Fintype I] [DecidableEq I] {α : Ω → Type} [∀ ρ, Lattice (α ρ)] [∀ ρ, BoundedOrder (α ρ)] [∀ ρ, RankLattice (α ρ)]
    (M : ∀ ρ, Member e I (α ρ)) (m β ε : ℝ) : Prop where
  rank : ∑ ρ, rk (⊤ : α ρ) = m
  sumLeMulEpsilon : ∑ ρ, (M ρ).warmth ≤ m * ε
  forgets : m * β ≤ ∑ ρ, (M ρ).gauss (M ρ).forgets
  moments (σ k) : ∑ ρ, (M ρ).gauss ((M ρ).moment σ k) ≤ m * (exists_moment_le k).choose

variable (e) in
theorem exists_term [Halves L] (b : WeightedConfiguration.Bond c.spectrum) (hC : 0 < C) (hK : 0 ≤ K) : ∃ β > 0, ∀ ε > 0, ∃ N, ∀ K' : ℝ, ∃ η > 0,
    ∀ {n} {s : Setup b C n N} {P : Type} {l : Filter P} [l.NeBot] {lines : P → Lines c s.h.R} {α : Rec N s.h.R → Type} [∀ ρ, Lattice (α ρ)] [∀ ρ, BoundedOrder (α ρ)]
      [∀ ρ, RankLattice (α ρ)] [∀ ρ, CompleteSpace (α ρ)] {M : ∀ ρ, Member e (Bool × Fin s.h.R) (α ρ)} {F₁ : ∀ ρ, Flag (α ρ)}
      {φ : ∀ ρ p, α ρ → (s.fibre (lines p)).Member ρ},
      0 < n → (∀ ρ, Realises s l lines ρ (M ρ) (F₁ ρ) (φ ρ) K) → (∀ᶠ p in l, s.Binomial (lines p) ∧ (s.fibre (lines p)).Recorded η) →
      -(K' * η * √s.h.R * Nat.card s.ι) ≤ ∑ ρ, ∑ σ, ∑ v, flagDeg ((M ρ).V.along (entry σ (Pi.single v 1) (Pi.single v 1))) (F₁ ρ) →
      ∃ (W : ∀ ρ, Chain (M ρ).V.Fin) (f : ∀ ρ, (M ρ).V.FiniteMeanSquareSlope (W ρ)), Term (fun ρ => (M ρ).withChain (W ρ) (f ρ) (scale s.h.R)) (Nat.card s.ι) β ε := by
  obtain ⟨η₀, p₀, β, pβ, forget⟩ := Recording.forgets hC
  refine ⟨β / 4, by positivity, fun ε pε => ?_⟩
  obtain ⟨θ, pθ, hθ⟩ := exists_pos_mul_lt (lt_min pε (lt_min p₀ pβ)) 8
  obtain ⟨θ₁, θ₂, θ₃⟩ := lt_min_iff.1 hθ |>.imp_right lt_min_iff.1
  obtain ⟨t, large, ht⟩ := ((eventually_ge_atTop (4 : ℝ)).and ((tendsto_id.const_div_atTop 4).eventually_le_const pθ)).exists
  obtain ⟨ε₁, p₁, h₁⟩ := exists_pos_mul_lt pθ (t * K + K + 1)
  obtain ⟨N, many⟩ := Setup.exists_many b (half_pos p₁)
  refine ⟨N, fun K' => ?_⟩
  obtain ⟨η, pη, hη⟩ := exists_pos_mul_lt pθ (max K' 1)
  refine ⟨η, pη, fun {n s P l _ lines α _ _ _ _ M F₁ φ} pn h gen loss => ?_⟩
  obtain ⟨δ, pδ, hδ⟩ := exists_pos_mul_lt (lt_min pθ (by positivity : 0 < C ^ 2 / n)) 136
  rw [lt_min_iff] at hδ
  choose W f d k₁ k₂ k₃ using fun ρ => (h ρ).exists_chain pn pδ large
  obtain ⟨p, ⟨B, rec⟩, k⟩ := (gen.and <| eventually_all.2 fun ρ =>
    (h ρ).rk_top.and <| ((h ρ).mismatch (W ρ) (f ρ)).and <| ((h ρ).fibres.chain (W ρ).isChain).and (k₃ ρ)).exists
  choose top mis chain F sub near moves using k
  have pR : (0 : ℝ) < s.h.R := by have := pn.trans_le s.h.le; positivity
  have pm : (0 : ℝ) ≤ Nat.card s.ι := by positivity
  have mul {x y} (h : x ≤ y) := mul_le_mul_of_nonneg_left h pm
  have rank : ∑ ρ, rk (⊤ : α ρ) = Nat.card s.ι := by simpa only [top] using B.sum_one
  have scarce : ∑ ρ, rk (⊤ : α ρ) * scarcity ρ ≤ Nat.card s.ι * ε₁ := by
    simp only [scarcity, ← mul_div_assoc, ← sum_div, mul_sum, ← top]
    grw [sum_comm, sum_le_sum fun v _ => many B v, div_le_iff₀ pR]
    exact le_of_eq (by simp [-Nat.card_eq_fintype_card]; ring)
  have ⟨a₁, a₂, a₃⟩ : t * K * ε₁ ≤ θ ∧ K * ε₁ ≤ θ ∧ ε₁ ≤ θ := by
    have : 0 ≤ t * K * ε₁ := by positivity
    refine ⟨?_, ?_, ?_⟩ <;> linarith only [h₁, p₁, this, mul_nonneg hK p₁.le]
  have total : ∑ ρ, d ρ ≤ Nat.card s.ι * (3 * θ) := by
    grw [sum_le_sum fun ρ _ => k₁ ρ]
    simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, rank]
    grw [scarce, ← loss, show 4 / t ≤ θ from ht]
    rw [show (√s.h.R)⁻¹ * -(K' * η * √s.h.R * Nat.card s.ι) = -(Nat.card s.ι * (K' * η)) by field_simp]
    linarith only [mul a₁, mul pθ.le, mul (show K' * η ≤ θ by grw [← hη, ← le_max_left])]
  refine ⟨W, f, rank, ?_, ?_, fun σ k => by rw [← rank, sum_mul]; exact sum_le_sum fun ρ _ => (h ρ).moment_le ..⟩
  · grw [sum_le_sum fun ρ _ => k₂ ρ, sum_add_distrib, ← mul_sum, ← mul_sum, scarce, total]
    linarith only [mul a₂, mul θ₁.le, mul pθ.le]
  have bad : ∑ ρ, rk (⊤ : α ρ) * (#(good ρ)ᶜ / s.h.R) ≤ Nat.card s.ι * θ := by grw [← a₃, ← scarce]; exact sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left (bad_le ρ) (rk_nonneg _)
  have le : η ≤ η₀ := by nlinarith only [hη, pη, θ₂, pθ, le_max_right K' 1]
  have := forget (s.fibre (lines p)) F pn (fun G f a b => by grw [rec G f a b, le]) ?_ (fun a b => ?_) _ _ (fun ρ => ⟨chain ρ, sub ρ⟩) good
    (by simp only [top]; linarith only [bad, mul θ₂.le, mul pθ.le])
  · rw [sum_congr rfl fun ρ _ => mis ρ, sum_add_distrib, ← mul_sum] at this
    linarith only [this, bad, mul θ₃.le, mul pθ.le]
  · grw [sum_le_sum fun ρ _ => near ρ, sum_add_distrib, ← mul_sum, ← mul_sum, total, rank]
    linarith only [mul θ₂.le, mul hδ.1.le, mul pθ.le]
  · grw [sum_le_sum fun ρ _ => moves ρ _, sum_add_distrib, ← mul_sum, ← mul_sum, Fibre.moves_F₁, rank]
    simp only [mul_div_assoc]; linarith only [mul hδ.2.le]

end GaussianFoundations.Points.Construction.GaussianMixingBounds
