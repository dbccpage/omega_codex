import Gln.GaussianModel.RankTwo.Congruence.FibreToQuadrics.Types.NearBlocks
import Gln.GaussianModel.RankTwo.Congruence.Rows.Block.EventualRowBlocks
import Gln.GaussianModel.RankTwo.Points.Legs.ScalingInvariantBalance

noncomputable section
namespace RankTwoForms.Congruence.Leaves
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Filter Topology MeasureTheory Leaf RankTwoForms.Congruence.Count
open RankTwoForms.Descent (plain late blocksOf)

variable {τ τ' : Scale} {L E : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} [Tensor E] {𝒜 : Leaf.Line τ' E} {F : Far W} {Y : Rules W}
  {Φ : Frame W (.N τ)} {𝓛 : Leaf 𝒜} (𝒯 : Leaves F Y Φ 𝓛) (n₁ n₂ : ℝ)

structure HasColumns : Prop where
  plain (t) {D η} : 0 < D → 0 < η → ∀ᶠ p in late, ∃ C, (𝒯.primes n₁ n₂).IsColumn C .univ η ∧
    C.IsNearBlockOfDegree F.𝒰 (fun i z m => (𝒯.T i).V.tube (𝒯.member i m) z) (fun _ => Eq) (D / n₂) ((blocksOf p 0 D).map (·.turn t))
  cell {U D η} : Splits U → 0 < D → 0 < η → ∃ C s, (𝒯.primes n₁ n₂).IsColumn C U η ∧
    C.IsNearBlockOfDegree F.𝒰 (fun i z m => (𝒯.T i).V.tube (𝒯.member i m) z) (fun _ => Samp.Iso) (D / n₂) s ∧ Member.degree s 1 ≤ D * volume.real U + η

theorem hasBlocks_turn {ν w : ℝ} (t) (w0 : 0 < w) (h : 𝒯.HasColumns (ν * w) ν)
    (row : ∀ D > 0, ∀ θ ∈ Set.Ioc 0 1, ∀ η > 0, ∀ᶠ p in late, ∃ V, (𝒯.primes (ν * w) ν).IsRow V θ η ∧ V.degree = D / (ν * w) ∧ V.rank = 1 / 2 ^ ⌊D / p.1⌋₊ ∧
      ∀ i, sampledSystem₂ ⊤ (V.kernel i) = sampledSystem₂ ⊤ ((𝒯.T i).V.tube (𝒯.member i ((skew p.1 p.2).turn t))) ^ ⌊D / p.1⌋₊) :
    (𝒯.primes (ν * w) ν).HasBlocks fun i z m => (𝒯.T i).V.tube (𝒯.member i ((m.mirror * .of w 1).turn t)) z where
  row {a θ η} a0 θ0 η0 := by
    have k := eventually_blocksAt (eventually_curry_iff.1 (row _ (mul_pos w0 a0) θ θ0 η η0)) w0 one_pos
    refine eventually_curry_iff.2 ((k.and self_mem_nhdsWithin).mono fun δ ⟨k, (δ0 : 0 < δ)⟩ => ?_)
    filter_upwards [k, eventually_gt_atTop 0] with r ⟨V, row, degree, rank, eq⟩ r0
    have e : skew δ r * .of w 1 = skew (w * δ) (w * r) := by ext : 1 <;> simp [funext_iff, skew, Leg.real_mul w0 δ0, mul_div_mul_left _ _ w0.ne', mul_comm (Leg.real δ)]
    rw [mul_div_mul_left _ _ w0.ne'] at rank eq
    exact ⟨V, row, by rw [degree]; field_simp, by simp [rank, blocksOf, blocks], .of_forall fun i => by simp [eq, blocksOf, blocks, plain, ← e]⟩
  column {a η} a0 η0 := by
    have k := eventually_blocksAt (eventually_curry_iff.1 (h.plain t a0 η0)) one_pos w0
    refine eventually_curry_iff.2 ((k.and self_mem_nhdsWithin).mono fun δ ⟨k, (δ0 : 0 < δ)⟩ => ?_)
    filter_upwards [k, eventually_gt_atTop 0] with r ⟨C, col, degree, rank, eq⟩ r0
    have e : (skew δ r).mirror * .of w 1 = (skew δ (1 / w * r)).mirror := by
      ext : 1 <;> simp [funext_iff, skew, ← Leg.real_mul (div_pos δ0 r0) w0]; field_simp
    refine ⟨C, col, degree, by simp [rank, blocksOf, blocks], eq.mono fun i h => .trans ?_ h⟩
    simp only [blocksOf, blocks, plain, zero_div, Nat.floor_zero, Multiset.replicate_zero, add_zero, zero_add, Multiset.map_replicate, e, one_mul]
  cell sp a0 η0 := by
    obtain ⟨C, s, col, ⟨degree, rank, iso⟩, le⟩ := h.cell sp a0 η0
    refine ⟨C, s.map fun m => (m * ((Member.of w 1).turn t)⁻¹).mirror, col, ⟨degree, by simp [rank], ?_⟩, by simpa [Member.degree] using le⟩
    simpa only [plain, Multiset.map_map, Function.comp, Member.mirror_mirror, Member.turn, mul_assoc, inv_mul_cancel, mul_one] using iso
theorem hasBlocks {ν : ℝ} (ξ : LogLeg) (h : 𝒯.HasColumns (ν * ξ.1.exp) ν)
    (row : ∀ D > 0, ∀ θ ∈ Set.Ioc 0 1, ∀ η > 0, ∀ᶠ p in late, ∃ V, (𝒯.primes (ν * ξ.1.exp) ν).IsRow V θ η ∧ V.degree = D / (ν * ξ.1.exp) ∧ V.rank = 1 / 2 ^ ⌊D / p.1⌋₊ ∧
      ∀ i, sampledSystem₂ ⊤ (V.kernel i) = sampledSystem₂ ⊤ ((𝒯.T i).V.tube (𝒯.member i ((skew p.1 p.2).turn ξ.2))) ^ ⌊D / p.1⌋₊) :
    (𝒯.primes (ν * ξ.1.exp) ν).HasBlocks fun i z m => (𝒯.T i).V.tube (𝒯.member i (m.mirror * .ofLegs (.exp ξ) 1)) z := by
  have e : Member.of ξ.1.exp 1 * .ofLegs (.exp (0, ξ.2)) 1 = .ofLegs (.exp ξ) 1 := by ext : 1 <;> simp [funext_iff, Leg.ext_iff]
  simpa only [Member.turn, mul_assoc, e] using 𝒯.hasBlocks_turn ξ.2 ξ.1.exp_pos h row

end RankTwoForms.Congruence.Leaves
