import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.FrameBounds.BlockTransfer
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.NearScales.CastelnuovoBound
import Gln.GaussianModel.RankTwo.Points.Cuts.ExactBlocks

noncomputable section
namespace RankTwoForms.Congruence.Fibre
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Component Heights Heights.Complete Filter Topology Samp Points
variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f}
  {𝓢 : Surface K Q.P} {a b γ Λ : ℝ}

theorem isCuttingBlock_plain (s) : IsCuttingBlock (Q.plain s) ((1 / 2) ^ s.card) := ⟨by simp, by positivity, by simp⟩

theorem isCuttingBlock_pow (m : Member) (n : ℕ) : IsCuttingBlock (Q.member m ^ n) ((1 / 2) ^ n) := ⟨by simp, by positivity, by simp⟩

variable (F : 𝓢.Fits Q)
include F

theorem hull_mul_pow (γ0 : 0 < γ) (l : 0 < Λ) : ∃ η > 0, ∀ᶠ n : ℕ in atTop, ∀ (m : Member), ∀ B > 0, n * m.scale 0 = B → ∀ᶠ a in atTop, ∀ b < η * B,
    ∀ᶠ X in ExactFrameFilter.pads 𝓢 ![b, a], (X.1 * Q.member m ^ n).hull 𝓢.g (Λ * (X.2 * a * B)) ≤ (1 + γ) * (X.2 * a * B) * (𝓢.w X.1.rank * (1 / 2) ^ n) := by
  obtain ⟨ε, e, small⟩ := exists_between (lt_min (half_pos γ0) (inv_pos.2 l))
  rw [lt_min_iff, lt_inv_comm₀ e l] at small
  obtain ⟨η, η0, bound⟩ := Near.hull_le S e
  refine ⟨η, η0, (S.even_member η0).mono fun n even m B B0 deg => ?_⟩
  filter_upwards [eventually_gt_atTop 0, (tendsto_id.const_mul_atTop (half_pos η0)).eventually_ge_atTop (n * m.scale 1)] with a pa (big : _ ≤ _ * a) b lt
  have pos : ∀ i, 0 < ![η * B, (1 + η / 2) * a] i := Fin.forall_fin_two.2 ⟨mul_pos η0 B0, mul_pos (by positivity) pa⟩
  specialize @bound (.replicate n m) 1 _ ![B, a] (fun i => by simpa using even i m) .one pos (Fin.forall_fin_two.2 ⟨B0, pa⟩)
    (by simp [Fin.forall_fin_two]; constructor <;> linarith)
    (fun i Λ p => (show _ ≤ (0 : ℝ) by simpa using (Near.Small.one S).tilt 1 i Λ p).trans (by fin_cases i <;> simp <;> positivity))
  filter_upwards [ExactFrameFilter.eventually_absorbs (y := ![η * B, (1 + η / 2) * a]) {S.prod (.replicate n m)} (pow_pos e 2) <|
    Fin.forall_fin_two.2 ⟨lt, lt_mul_of_one_lt_left pa (by simpa)⟩] with X h
  have := h.pos; have := h.isAlg.pos; have := (S.over_prod (.replicate n m)).pos
  have key := h.hull (Λ := B * a / ε) (Finset.mem_singleton_self _) (S.over_prod _) (Q.isLattice_plain ..) (by positivity)
  rw [one_mul] at bound
  grw [show S.hull _ _ (B * a / ε) < (1 + ε) * (B * a) from bound, ← (h.isAlg.mul (ExactFrameFilter.isAlg_plain 𝓢 _)).hull_gauss F, Q.plain_replicate] at key
  refine (hull_mono _ _ ?_).trans (key.le.trans ?_)
  · grw [small.2]; exact le_of_eq (by ring)
  · grw [← show 2 * ε ≤ γ by linarith]; apply le_of_eq; simp; field_simp; ring

theorem fibreCutGainLE_second {deg low} (supply : Supplied 𝓢 deg) (sharp : Q.Sharp 𝓢.g (.of · ·) low) (imp : ∀ X a b, deg X a b → low X b) (γ0 : 0 < γ) (l : 0 < Λ) :
    ∃ C, ∀ {b B : ℝ}, 0 < b → 0 < B → ∃ W v, IsCuttingBlock W v ∧ ∀ᶠ a in atTop,
      (∀ᶠ X in ExactFrameFilter.late 𝓢 ![b, a], FibreCutGainLE 𝓢.g X.1 W ((1 + γ) * b / B) γ) ∧ ∀ b' > 0, C * b' ≤ B →
        ∀ᶠ X in ExactFrameFilter.late 𝓢 ![b', a], (X.1 * W).hull 𝓢.g (Λ * (X.2 * a * B)) ≤ (1 + γ) * (X.2 * a * B) * (𝓢.w X.1.rank * v) := by
  obtain ⟨g, g0, small⟩ := exists_between (lt_min (by positivity : 0 < γ / 8) one_pos)
  obtain ⟨η, η0, high⟩ := hull_mul_pow F γ0 l
  obtain ⟨η', η0', high'⟩ := hull_mul_pow F (pow_pos g0 2) two_pos
  refine ⟨2 / η, fun {b B} pb B0 => ?_⟩
  obtain ⟨b', pb', lt⟩ := exists_between (lt_min (mul_pos g0 pb) (mul_pos η0' B0))
  rw [lt_min_iff] at small lt
  obtain ⟨ε, (e : 0 < ε), e4, fine⟩ := (eventually_mem_nhdsWithin.and <| (ExactFrameFilter.small id (g ^ 4) (pow_pos g0 4)).and <|
    ExactFrameFilter.small (fun ε => (1 + ε) * ((b' + ε) / B) + ε) ((1 + g ^ 2 / 2) * (b' / B)) (by simp [*])).exists
  obtain ⟨n, n0, sharp, high, high'⟩ := ((eventually_gt_atTop 0).and ((sharp ε e).and (high.and high'))).exists
  have d : 0 < B / n := by positivity
  have eq : n * (B / n) = B := by field_simp
  obtain ⟨r, sharp⟩ := (sharp (max (B / n) (B / n)⁻¹) (by positivity)).exists
  specialize sharp (B / n) ⟨inv_le_of_inv_le₀ d (le_max_right ..), le_max_left ..⟩
  rw [eq] at sharp; rw [← Member.of_zero (b := r) d] at eq
  refine ⟨_, _, isCuttingBlock_pow (.of (B / n) r) n, ?_⟩
  filter_upwards [eventually_gt_atTop 0, high _ B B0 eq] with a pa high
  refine ⟨?_, fun c p h => ExactFrameFilter.frameFilter_le_pads (high c (by field_simp at h; linarith))⟩
  obtain ⟨a', pa', (big : a < g * a'), high⟩ := ((eventually_gt_atTop 0).and (((tendsto_id.const_mul_atTop g0).eventually_gt_atTop a).and (high' _ B B0 eq))).exists
  refine (eventually_fibreCutGainLE F supply (a := a) (b := b) (ν := a' * B) (g := g) (isCuttingBlock_pow ..) ?_ (lt_add_one a') (lt_add_of_pos_right b' e)
    (fun N n h => ?_) ?_).mono fun _ h => h.mono le_rfl (by linarith)
  · grw [big, lt.1]; field_simp; nlinarith
  · exact (sharp (by positivity) (n.hasRank _) (imp _ _ _ h)).mono (fine.le.trans_eq (by field_simp)) e4.le
  · filter_upwards [high b' lt.2] with N h
    convert h using 1 <;> ring_nf

end RankTwoForms.Congruence.Fibre
