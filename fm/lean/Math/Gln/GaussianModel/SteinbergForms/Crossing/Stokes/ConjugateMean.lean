import Gln.GaussianModel.SteinbergForms.Crossing.Stokes.Main
import Gln.GaussianModel.SteinbergForms.Crossing.Gauge.MeanOfNumbers

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms Filter Topology Lifting Finset
open SteinbergRankThree (Bop)

variable [SteinbergRankThree.Datum] {n q : ℕ} [n.AtLeastTwo] [NeZero q] {D E : Divisor n} {Λ : Type} {l : Filter Λ} {α : Λ → Type} [∀ j, Fintype (α j)] {S : Λ → Set Site} {ε : Λ → ℝ}

theorem Fibre.exists_mix {K : Λ → Lin} [∀ j, Tensor (K j)] [∀ j, ValuedField (K j)] [∀ j, HasRationals (K j)] {Y : ∀ j, Fibre n (K j)} {Z : ∀ j, (Y j).Pt → Bool}
    (cut : ∀ j, (Y j).HasCut (Z j) q) (s : ∀ j, (S j).Countable) (le : ∀ j, (Y j).sites ⊆ S j) {Q : ∀ j, Partition (K j) (α j)} (o : ∀ j i, On (S j)ᶜ (Q j i))
    {a : ∀ j, α j → (Y j).Pt → Bop (K j)} (p : ∀ j i, (Y j).Acts D E (a j i)) {A : ∀ j, α j → (Y j).Pt → (K j).Sub Unit}
    (oa : ∀ j i, (Y j).CutsOn (S j) (A j i) (ε j) (a j i))
    (reg : ∀ W, Tendsto (fun j => ∑ i, rk (Q j i) * (Y j).defect (Z j) q D E (a j i) W) l (𝓝 0)) : ∃ b : ∀ j, (Y j).Pt → Bop (K j), (∀ j, (Y j).Acts D E (b j)) ∧
    (∀ j, ∃ u, (Y j).CutsOut (fun y => (Q j).mix (A j · y)) (ε j) u (b j)) ∧ (∀ W, Tendsto (fun j => (Y j).defect (Z j) q D E (b j) W) l (𝓝 0)) ∧
      Tendsto (fun j => (Y j).number (Z j) q D E (b j) - ∑ i, rk (Q j i) * (Y j).number (Z j) q D E (a j i)) l (𝓝 0) := by
  choose b m k ker small near using fun j => (cut j).exists_meters (s j) (le j) (o j) (p j) (oa j)
  simp only [ImageMeasurementData.defect_eq] at small near
  have r (W) := squeeze_zero (fun j => (m j).defect_eq W ▸ div_nonneg (Piece.defect_nonneg ..) (Y j).unit_pos.le) (small · W) (reg W)
  obtain ⟨C, h⟩ := ImageMeasurementData.exists_near n q
  have x := squeeze_zero_norm (fun j => (Real.norm_eq_abs _).trans_le (near j)) (by simpa using (reg _).const_mul (3 * Scheme.Cut.bound n q : ℝ))
  have y : Tendsto (fun j => ∑ i, rk (Q j i) * ((k j i).number - (Y j).number (Z j) q D E (a j i))) l (𝓝 0) :=
    squeeze_zero_norm (fun j => norm_sum_le_of_le _ fun i _ => norm_mul_le_of_le (Real.norm_of_nonneg (rk_nonneg _)).le (h (k j i)).2)
      (by simpa [ImageMeasurementData.defect_eq, mul_sum, mul_left_comm] using (reg C).const_mul (C : ℝ))
  exact ⟨b, fun j => (m j).acts, ker, r, by simpa [mul_sub] using (x.add y).sub (ImageMeasurementData.tendsto_number m r)⟩

namespace Annulus

theorem Cuts.hasCut {K : Fin 2 → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {Y : ∀ i, Fibre n (K i)} {𝒜 : Annulus Y} {Z} (h : 𝒜.Cuts Z q) (i) : (Y i).HasCut (Z i) q :=
  fun S s le => let ⟨A, P, F, _, G, long, _⟩ := h ∅ _ Set.countable_empty (s.union (Set.countable_iUnion fun i => (Y i).countable)) fun i _ m => .inr (Set.mem_iUnion_of_mem i m)
    ⟨Gauge.narrow ⟨⟨A, P⟩, G i⟩ le Set.subset_union_left, F, long⟩

variable {K : Λ → Fin 2 → Lin} [∀ j i, Tensor (K j i)] [∀ j i, ValuedField (K j i)] [∀ j i, HasRationals (K j i)] {Y : ∀ j i, Fibre n (K j i)}
  {𝒜 : ∀ j, Annulus (Y j)} {Z : ∀ j i, (Y j i).Pt → Bool}

theorem tendsto_mean (q : ℕ) [NeZero q] (d E) (stokes : ∀ j, (𝒜 j).DeepStokes) (rich : ∀ j, (𝒜 j).Rich) (pos : ∀ j, ε j ∈ Set.Ioc 0 1) (t : Tendsto ε l (𝓝 0)) :
    ∀ {α : Λ → Type} [∀ j, Fintype (α j)] {Z : ∀ j i, (Y j i).Pt → Bool} {S : Λ → Fin 2 → Set Site} {Q : ∀ j i, Partition (K j i) (α j)}
    {a : ∀ j i, α j → (Y j i).Pt → Bop (K j i)} {A : ∀ j i, α j → (Y j i).Pt → (K j i).Sub Unit}, (∀ j, (𝒜 j).Cuts (Z j) q) →
    (∀ j i, (S j i).Countable ∧ (Y j i).sites ⊆ S j i ∧ ∀ k, On (S j i)ᶜ (Q j i k) ∧ (Y j i).Acts (.std n d) E (a j i k) ∧ (Y j i).CutsOn (S j i) (A j i k) (ε j) (a j i k)) →
    (∀ j, (𝒜 j).Meets (fun i y => (Q j i).mix (A j i · y)) (ε j)) → (∀ i W, Tendsto (fun j => ∑ k, rk (Q j i k) * (Y j i).defect (Z j i) q (.std n d) E (a j i k) W) l (𝓝 0)) →
    letI x (j i) := ∑ k, rk (Q j i k) * (Y j i).number (Z j i) q (.std n d) E (a j i k); Tendsto (fun j => x j 0 - x j 1) l (𝓝 0) := by
  intro α _ Z S Q a A cuts k meets reg
  choose s le o p oa using k
  choose b acts ker r near using fun i => Fibre.exists_mix (fun j => (cuts j).hasCut i) (s · i) (le · i) (o · i) (p · i) (oa · i) (reg i)
  convert ((tendsto_number q d E stokes rich pos t (b := fun j i => b i j) cuts (fun j i => acts i j) meets (fun j => (ker · j)) r).add (near 1)).sub (near 0) using 2 <;> ring

end Annulus
end SteinbergForms.Filling
