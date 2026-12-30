import Gln.Reciprocity.FontaineMazur.FineMarks.Limit.PassageToInfinity
import Gln.Reciprocity.FontaineMazur.FineMarks.Trace.ReadingTheorem

noncomputable section

open Filter Topology Real FontaineMazurTheory.Registers FontaineMazurTheory.Boxes

namespace FontaineMazurTheory.Fine

variable {Λ Λ' : DepthSpace} {G : Ground Λ} {G' : Ground Λ'} [Registers G] [Registers G'] {ι A C : Type}
  [AddCommGroup A] [Finite A] [AddCommGroup C] [Finite C] {φ : DepthHom Λ Λ'} {l : Filter ι} [l.NeBot] {s : ι → ℝ}
  {L : Passage G G' φ l s} {e : ℝ}

namespace Passage.PointLim

variable {x : ι → Point G A} {x' : Point G' A} {y : ι → Point G C} {y' : Point G' C}

theorem subgroupPointNoise (K : AddSubgroup A) : L.PointLim (fun _ => G.points.subgroupPointNoise K) (G'.points.subgroupPointNoise K) := noise_pointLim_fibrePoint _

theorem shearDist_sq_le (h : L.PointLim x x') (k : L.PointLim y y') {θ : A → C}
    (le : ∀ᶠ i in l, G.points.shearDist θ (x i) (y i) ^ 2 ≤ e) : G'.points.shearDist θ x' y' ^ 2 ≤ e :=
  le_of_tendsto ((((h.sum k).relabel _).tendsto_dist (h.sum k)).pow 2) le

theorem isApproxSubgroupUpTo_of_pointLim (h : L.PointLim y y') {d : ℝ} {j : A →+ C} (k : ∀ᶠ i in l, IsCrudeSubgroupUpTo (P := G.points) e d j (y i)) :
    IsCrudeSubgroupUpTo (P := G'.points) e d j y' :=
  ⟨zero.shearDist_sq_le h (k.mono fun _ h => h.zero), h.shearDist_sq_le h (k.mono fun _ h => h.self),
    h.shearDist_sq_le (block _) (k.mono fun _ h => h.neg),
    ge_of_tendsto ((subgroupPointNoise _).tendsto_inner h) (k.mono fun _ h => h.large)⟩

theorem tendsto_pair_exp {y : ι → Point G A} {y'} (h : L.PointLim x x') (k : L.PointLim y y') {δ : Λ} (hδ : 0 ≤ δ)
    {θ : ℝ} (hθ : 0 < θ) (u : ℝ) : Tendsto (fun i => (G.pairingAt ((θ * exp (u + s i)) • δ)).pair (x i) (y i)) l
      (𝓝 ((G'.pairingAt ((θ * exp u) • φ δ)).pair x' y')) := by
  simpa only [map_smul, smul_smul, exp_add, mul_comm, mul_left_comm, mul_assoc] using
    h.tendsto_pair k (smul_nonneg (mul_pos hθ (exp_pos u)).le hδ)

end Passage.PointLim

open Passage.PointLim in
theorem Member.Reads.carry {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {bad : Finset ℕ} {V : Places Λ} {B : Base}
    {W : FrobeniusSetting Gal(Ω/ℚ)} {T : Member B W} {w} {t n : ℕ} {x : ℝ → Point G (T.Reg n × B.Digits t)} {f x' f'}
    (h : T.Reads (G := G) bad V w atTop e x f) (far : Tendsto s l atTop)
    (hx : ∀ u, L.PointLim (fun i => x (u + s i)) (x' u)) (hf : ∀ u, L.PointLim (fun i => f (u + s i)) (f' u)) :
    T.Reads (G := G') bad (V.map φ) w ⊤ e x' f' := by
  have far (u : ℝ) := tendsto_atTop_add_const_left _ u far
  refine ⟨.of_forall fun u => (hx u).isApproxSubgroupUpTo_of_pointLim ((far u).eventually h.vector),
    .of_forall fun u => (hf u).isApproxSubgroupUpTo_of_pointLim ((far u).eventually h.form), fun {p} hp good θ pos => .of_forall fun u => ?_,
    fun {p} hp good i => (h.agrees hp good i).mono fun U h => .of_forall fun u => ?_⟩
  · obtain ⟨h1, h2⟩ := eventually_and.1 ((far u).eventually (h.pole hp good θ pos))
    exact ⟨le_of_tendsto ((subgroupPointNoise _).tendsto_pair_exp (hx u) (V.primes.nonneg p) pos u) h1,
      le_of_tendsto ((subgroupPointNoise _).tendsto_pair_exp (hf u) (V.primes.nonneg p) pos u) h2⟩
  refine le_of_tendsto (tendsto_finset_sum _ fun v _ => ?_) ((far u).eventually h)
  have eq : spotDepth (V.map φ) v = φ (spotDepth V v) := by rw [spotDepth, Places.galoisIn_map]; rfl
  rw [eq, φ.size_map]
  refine (Tendsto.const_sub _ ?_).const_mul _
  have := fun K (Z : _ → B.Digits t) => (subgroupPointNoise K).tendsto_pair_exp ((hx (u + i * log p)).sum ((hf u).sum
    (noise_pointLim_fibrePoint (Ω := B.Digits t × B.Digits t) Z))) ((V.galoisIn Ω (fieldOf U)).nonneg p v.1) one_pos u
  simp only [one_mul, add_right_comm u (i * log p)] at this
  exact this _ _

end FontaineMazurTheory.Fine
