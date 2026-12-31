import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.Defs
import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Filters.Basic
import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Filters.Generic.AlgebraicLattices
import Gln.GaussianModel.RankTwo.Heights.GaussPoints.DegreeBound
import Gln.GaussianModel.RankTwo.Points.Cuts.Yomdin

noncomputable section
namespace RankTwoForms.Congruence.Fibre
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Component Heights Filter Topology Samp Points
variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f}
  {𝓢 : Surface K Q.P} {X V : Samp K Q.P} {a b a' b' a'' b'' d d' g v γ γ' ν Λ : ℝ}

theorem FibreCutGainLE.mono {w} (h : FibreCutGainLE w X V d γ) (l : d ≤ d') (k : γ ≤ γ' := by rfl) : FibreCutGainLE w X V d' γ' := fun M i => (h M i).mono l k

variable (𝓢) in
def Supplied (deg : Samp K Q.P → ℝ → ℝ → Prop) : Prop := ∀ ⦃a b a' b' ε : ℝ⦄, 0 < a → 0 < b → a < a' → b < b' → 0 < ε → ∃ᶠ N in ExactFrameFilter.pads 𝓢 ![b, a],
  (1 - ε) * (a * b * N.2) * 𝓢.w N.1.rank ≤ (N.1.map red).hull 𝓢.g (a * b * N.2) ∧ deg N.1 a' b'

variable (F : 𝓢.Fits Q)
include F

theorem eventually_hull_mul_le (lt : (a + a') * (b + b') < d) (l : 0 < Λ) (pa : 0 ≤ a := by positivity) (pb : 0 ≤ b := by positivity)
    (pa' : 0 ≤ a' := by positivity) (pb' : 0 ≤ b' := by positivity) : ∀ᶠ X in ExactFrameFilter.under 𝓢 ![b, a], ∀ᶠ N in ExactFrameFilter.pads 𝓢 ![b', a'],
      (X * N.1).hull 𝓢.g (Λ * N.2) ≤ d * (N.2 * (𝓢.w X.rank * 𝓢.w N.1.rank)) := by
  refine ExactFrameFilter.of_small <| (ExactFrameFilter.small (fun ε => (b + b' + ε) * (a + a' + ε) + ε * Λ) d (by linarith)).mono fun ε lt e => ?_
  filter_upwards [ExactFrameFilter.eventually_isAlg, eventually_curry_iff.1 <| (ExactFrameFilter.tendsto_mul_pads (𝓢 := 𝓢) (a := ![b, a]) (b := ![b', a'])
    (Fin.forall_fin_two.2 ⟨pb', pa'⟩)).eventually <| ExactFrameFilter.eventually_absorbs (y := ![b + b' + ε, a + a' + ε]) {1} e (by simpa [Fin.forall_fin_two])] with X x h
  filter_upwards [h] with N h
  have := h.pos; have := h.isAlg.pos
  grw [h.isAlg.hull_gauss F, h.hull_le (by simp) (by simp [Fin.forall_fin_two]; constructor <;> positivity) (by positivity), ← x.mean_mul, ← lt]
  apply le_of_eq; simp; ring

variable {deg : Samp K Q.P → ℝ → ℝ → Prop} (supply : Supplied 𝓢 deg)
include supply

theorem eventually_fibreCutGainLE (knife : IsCuttingBlock V v) (lt : (a + a') * (b + b') < d * ν) (la : a' < a'') (lb : b' < b'')
    (wears : ∀ N, ExactFrameFilter.IsAlg 𝓢 N → deg N a'' b'' → (N.map red).SampledCutSharesBounded 𝓢.g (V.map red) ((1 + g ^ 2 / 2) * (a' * b' / ν)) (g ^ 4))
    (high : ∀ᶠ N in ExactFrameFilter.pads 𝓢 ![b', a'], (N.1 * V).hull 𝓢.g (2 * ν * N.2) ≤ (1 + g ^ 2) * ν * (N.2 * (𝓢.w N.1.rank * v)))
    (pa : 0 < a := by positivity) (pb : 0 < b := by positivity) (pa' : 0 < a' := by positivity) (pb' : 0 < b' := by positivity)
    (g0 : 0 < g := by positivity) (ν0 : 0 < ν := by positivity) : ∀ᶠ X in ExactFrameFilter.late 𝓢 ![b, a], FibreCutGainLE 𝓢.g X.1 V d (8 * g) := by
  filter_upwards [ExactFrameFilter.tendsto_fst_under.eventually (ExactFrameFilter.eventually_isAlg.and (eventually_hull_mul_le F lt ν0))] with X ⟨x, both⟩ M i
  obtain ⟨N, ⟨flat, deg⟩, ⟨⟨n, κ0⟩, high⟩, both⟩ := ((supply pa' pb' la lb (half_pos (pow_pos g0 2))).and_eventually ((ExactFrameFilter.eventually_pos.and high).and both)).exists
  have := n.pos
  have r := (n.hasRank 𝓢.g).map red
  have rank (z) : (V.map red).rank z = v := by simpa using knife.rank z
  have key := (wears _ n deg).yomdin rank (ν := ν * N.2)
  rw [(r.mul (.of_forall rank)).mean_eq, r.mean_eq, Weight.IsMean.mass_eq, one_mul, one_mul,
    show (1 + g ^ 2 / 2) * (a' * b' / ν) * (ν * N.2) = (1 + g ^ 2 / 2) * (a' * b' * N.2) by field_simp, ← mul_assoc 2] at key
  refine Gauss.wears (Λ := ν * N.2) (((x.hasRank 𝓢.g).congr i.rank_eq.symm).map red) r (.of_forall rank) (by simpa using knife.size) (key ?_ ?_) ?_
  · refine le_trans ?_ (flat.trans (hull_mono _ _ (le_mul_of_one_le_left (by positivity) (by nlinarith))))
    linarith [show 0 ≤ g ^ 4 * (a' * b') * (N.2 * 𝓢.w N.1.rank) by positivity]
  · rw [← Samp.map_mul]; exact (hull_map_le ..).trans (high.trans_eq (by ring))
  · rw [← Samp.map_mul, mul_comm N.1]; rw [(i.mul_right _).hull_eq _] at both
    exact (hull_map_le ..).trans (both.trans_eq (by ring))

theorem fibreCutGainLE_first {α : Type} {l : Filter α} {V : ℝ → α → Samp K Q.P} (knife : ∀ A s, ∃ v, IsCuttingBlock (V A s) v)
    (under : ∀ A > 0, Tendsto (V A) l (ExactFrameFilter.under 𝓢 ![0, A]))
    (wears : ∀ γ > 0, ∃ C, ∀ a b A : ℝ, 1 ≤ b → C * b ≤ a → a ≤ A → ∀ᶠ s in l, ∀ N, deg N a b → (N.map red).SampledCutSharesBounded 𝓢.g ((V A s).map red) ((1 + γ) * a / A) γ)
    (γ0 : 0 < γ) : ∃ C, ∀ {a b A : ℝ}, 1 ≤ b → C * b ≤ a → 0 < a → a ≤ A →
      ∀ᶠ s in l, ∀ᶠ X in ExactFrameFilter.late 𝓢 ![b, a], FibreCutGainLE 𝓢.g X.1 (V A s) ((1 + γ) * a / A) γ := by
  obtain ⟨g, g0, small⟩ := exists_between (lt_min (by positivity : 0 < γ / 8) (by positivity : (0 : ℝ) < 1 / 3))
  rw [lt_min_iff] at small
  obtain ⟨t, t0, e⟩ : ∃ t > 0, g ^ 2 = 2 * t := ⟨g ^ 2 / 2, by positivity, by ring⟩
  have tg : 6 * t < g := by nlinarith
  obtain ⟨C, wears⟩ := wears (g ^ 4) (by positivity)
  refine ⟨2 * C / t ^ 2, fun {a b A} b1 big pa le => ?_⟩
  have pb : 0 < b := by positivity
  have pA := pa.trans_le le
  have la : t * a < (1 + t / 2) * t * a := by linarith [show 0 < t * t * a by positivity]
  have lb : b / t < 2 * (b / t) := by linarith [div_pos pb t0]
  filter_upwards [wears _ _ A (((one_le_div t0).2 (by linarith)).trans lb.le) (le_trans (by grw [← big]; apply le_of_eq; field_simp) la.le)
    ((mul_le_of_le_one_left pa.le (by nlinarith)).trans le), (under A pA).eventually <| eventually_hull_mul_le F (a := A) (b := 0) (a' := t * a) (b' := b / t)
      (Λ := 2 * (A * (b / t))) (d := (1 + g ^ 2) * (A * (b / t))) (by rw [← mul_assoc, zero_add, e]; gcongr; nlinarith) (by positivity)] with s wears high
  obtain ⟨v, k⟩ := knife A s
  refine (eventually_fibreCutGainLE F supply (a := a) (b := b) (ν := A * (b / t)) (g := g) k ?_ la lb (fun N _ h => (wears N h).mono ?_) (high.mono fun N h => ?_)).mono
    fun _ h => h.mono le_rfl (by linarith)
  · field_simp; nlinarith
  · rw [show g ^ 4 = (g ^ 2) ^ 2 by ring, e]; field_simp; nlinarith [mul_pos t0 t0]
  · simpa [funext k.rank, mul_comm N.1, mul_comm v] using h

end RankTwoForms.Congruence.Fibre
