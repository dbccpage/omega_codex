import Gln.GaussianModel.RankTwo.Congruence.Counting.SequenceOfPrimes
import Gln.GaussianModel.RankTwo.Descent.Modules.Ultralimits
import Gln.GaussianModel.RankTwo.Descent.Module
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.ChangeOfBasis

noncomputable section
namespace RankTwoForms.Congruence.Count
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points ValuedField Filter Topology MeasureTheory Leaf
open RankTwoForms.Lattices (G)
open RankTwoForms.Descent (plain late blocksOf)

theorem eventually_fst_pos_and_snd_pos : ∀ᶠ p in late, 0 < p.1 ∧ 0 < p.2 := eventually_curry_iff.2 (eventually_mem_nhdsWithin.mono fun _ p => (eventually_gt_atTop 0).mono fun _ => .intro p)

theorem blocksOf_add (p a b) : blocksOf p 0 b + blocksOf p a 0 = blocksOf p a b := by simp [blocksOf, blocks, add_comm]

theorem plain_add {K : Lin} [Tensor K] {P : Type} (v : P → Member → K.Sub Unit) (s t) : plain v (s + t) = plain v s * plain v t := by simp [plain]

variable {I : Type} {τ : I → Scale} {F K : I → Lin} [∀ i, Tensor (F i)] [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {𝒜 : ∀ i, Leaf.Line (τ i) (F i)}
  {𝓛 : ∀ i, Leaf (𝒜 i)} {l : Filter I} {n₁ ν : ℝ} (S : Primes K 𝓛 l n₁ ν) (v : ∀ i, G × Pt → Member → (K i).Sub Unit)

variable (l) in
structure Near.IsNearBlockOfDegree (V : Near K) (rel : ∀ i, Samp (K i) (G × Pt) → Samp (K i) (G × Pt) → Prop) (d : ℝ) (s : Multiset Member) : Prop where
  degree : V.degree = d
  rank : V.rank = 1 / 2 ^ s.card
  samp : ∀ᶠ i in l, rel i (plain (v i) s) (sampledSystem₂ ⊤ (V.kernel i))

namespace Primes

structure HasBlocks : Prop where
  row {a θ η} : 0 < a → θ ∈ Set.Ioc 0 1 → 0 < η → ∀ᶠ p in late, ∃ V, S.IsRow V θ η ∧ V.IsNearBlockOfDegree l v (fun _ => Eq) (a / ν) (blocksOf p 0 a)
  column {a η} : 0 < a → 0 < η → ∀ᶠ p in late, ∃ C, S.IsColumn C .univ η ∧ C.IsNearBlockOfDegree l v (fun _ => Eq) (a / ν) (blocksOf p a 0)
  cell {U a η} : Splits U → 0 < a → 0 < η → ∃ C s, S.IsColumn C U η ∧ C.IsNearBlockOfDegree l v (fun _ => Samp.Iso) (a / ν) s ∧ Member.degree s 0 ≤ a * volume.real U + η

variable (N : ∀ i, Bool → Samp (K i) (G × Pt)) (κ r : I → ℝ)

def Absorbs : Prop := ∀ ⦃η Λ : ℝ⦄, 0 < η → 0 ≤ Λ → ∃ γ > 0, ∀ a ≥ γ⁻¹, ∀ b ≥ γ⁻¹, ∀ᶠ p in late, ∀ s, Member.degree s 0 ≤ b → Member.degree s 1 ≤ γ * a →
  ∀ᶠ i in l, ∀ j, (N i j * plain (v i) (blocksOf p 0 a + s)).hull (S.w i) (Λ * (a * b * κ i)) ≤ (1 + η) * (a * b * κ i * r i / 2 ^ (blocksOf p 0 a + s).card)

variable {S v N κ r} (h : S.Absorbs v N κ r)
include h

theorem Absorbs.blocks (k : S.HasBlocks v) (ν0 : 0 < ν) (κ0 : ∀ i, 0 < κ i) (r0 : ∀ i, 0 < r i) (U) (sp : Splits U) (θ) (θ0 : θ ∈ Set.Ioc 0 1) (η) (η0 : 0 < η)
    (Λ : ℝ) (Λ1 : 1 ≤ Λ) : ∃ V, S.IsRow V θ η ∧ ∀ U' ∈ [U, Uᶜ], ∃ C, S.IsColumn C U' η ∧ ∀ j, ∀ᶠ i in l,
      (N i j * sampledSystem₂ ⊤ (V.kernel i) * sampledSystem₂ ⊤ (C.kernel i)).hull (S.w i) (Λ * (ν ^ 2 * κ i * V.degree * C.degree)) ≤
        (1 + η) * volume.real U' * (ν ^ 2 * κ i * V.degree * C.degree * (r i * V.rank * C.rank)) := by
  have compl := probReal_compl_eq_one_sub (μ := volume) sp.measurable
  replace sp : ∀ b, Splits (cond b U Uᶜ) := Bool.rec ⟨sp.measurable.compl, compl ▸ sub_pos.2 sp.lt, compl ▸ sub_lt_self _ sp.pos⟩ sp
  have u0 b := (sp b).pos
  obtain ⟨Λ', le⟩ := Finite.exists_le fun b => Λ / volume.real (cond b U Uᶜ)
  obtain ⟨γ, γ0, h⟩ := h (half_pos η0) (le_trans (by positivity) (le true))
  have D0 : 0 < γ⁻¹ + (2 + η) := by positivity
  choose C s col is deg using fun b => k.cell (sp b) (div_pos D0 (u0 b)) η0
  obtain ⟨a, a0, big, small⟩ := ((eventually_gt_atTop 0).and <| (eventually_ge_atTop γ⁻¹).and <|
    eventually_all.2 fun b => (tendsto_id.const_mul_atTop γ0).eventually_ge_atTop (Member.degree (s b) 1)).exists
  obtain ⟨_, p⟩ := (eventually_curry_iff.1 ((h a big (γ⁻¹ + (2 + η) + η) (by linarith)).and (k.row a0 θ0 η0))).exists
  obtain ⟨_, h, V, row, is'⟩ := p.exists
  refine ⟨V, row, fun U' m => ?_⟩
  obtain ⟨b, rfl⟩ : ∃ b, U' = cond b U Uᶜ := by simpa [or_comm] using m
  refine ⟨C b, col b, fun j => ?_⟩
  filter_upwards [h (s b) ((deg b).trans_eq (by rw [div_mul_cancel₀ _ (u0 b).ne'])) (small b), (is b).samp, is'.samp] with i h iso eq
  have := κ0 i; have := r0 i; have := u0 b
  simp only [(is b).degree, (is b).rank, is'.degree, is'.rank]
  rw [← eq, mul_assoc, ← Samp.Iso.hull_eq ((Samp.Iso.refl (N i j)).mul ((Samp.Iso.refl (plain (v i) _)).mul iso)) (S.w i), ← plain_add]
  have : 0 < γ⁻¹ := by positivity
  have le' : 2 + η ≤ γ⁻¹ + (2 + η) := by linarith
  generalize γ⁻¹ + (2 + η) = D at *
  refine le_trans (Samp.hull_mono _ _ ?_) ((h j).trans ?_)
  · grw [← le b, ← le_add_of_nonneg_right η0.le]; apply le_of_eq; field_simp
  · rw [Multiset.card_add, pow_add]; field_simp; nlinarith

theorem Absorbs.box {η Λ : ℝ} (η0 : 0 < η) (Λ0 : 0 ≤ Λ) : ∀ᶠ z in atTop, ∀ᶠ p in late, ∀ᶠ i in l, ∀ j,
    (N i j * plain (v i) (blocksOf p z z)).hull (S.w i) (Λ * (z * z * κ i)) ≤ (1 + η) * (z * z * κ i * r i / 2 ^ (blocksOf p z z).card) := by
  obtain ⟨γ, γ0, h⟩ := h η0 Λ0
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop γ⁻¹] with z z0 big
  filter_upwards [h z big z big, eventually_fst_pos_and_snd_pos, (eventually_curry_iff.2 (.of_forall fun _ => eventually_ge_atTop γ⁻¹) : ∀ᶠ p in late, γ⁻¹ ≤ p.2)] with p h ⟨δ0, r0⟩ le
  have : ⌊z / p.1⌋₊ * p.1 ≤ z := (le_div_iff₀ δ0).1 (Nat.floor_le (by positivity))
  refine blocksOf_add p z z ▸ h _ (by simpa [blocksOf, Points.blocks, Member.degree, δ0]) ?_
  suffices ⌊z / p.1⌋₊ * (p.1 / p.2) ≤ γ * z by simpa [blocksOf, Points.blocks, Member.degree, δ0, r0]
  grw [← mul_div_assoc, this, ← le, div_inv_eq_mul, mul_comm]

end Primes
end RankTwoForms.Congruence.Count
