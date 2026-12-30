import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.FrameBounds.CountableFrameFamily
import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Filters.Generic.AlgebraicLattices
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.Operators

namespace RankTwoForms.Congruence.Fibre
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Component Heights Filter Topology Samp Points
variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f}
  {𝓢 : Surface K Q.P} {A : Q.P → K.Sub Unit} {B : Ω.Sub Unit}

theorem evaluates_top {w} [HasLim A] (v : Q.Values w (fnOver S f B) A) : Q.Evaluates w (sysOver S f (sys ⊤ B)) (sampledSystem₂ ⊤ A) := by
  simpa [← fnEmb_apply S f ⊤] using Sample.evaluates_sys v ⊤

variable (F : 𝓢.Fits Q)
include F

theorem exists_both_values (B : Ω.Sub Unit) : ∃ (A : _) (_ : HasLim A), Q.Values (𝓢.w + 𝓢.g) (fnOver S f B) A ∧ ∀ z, rk (A z) = rk B := by
  obtain ⟨A, a⟩ := (ExactFrameFilter.type_add F).exists_values (fnOver_mem S f B)
  obtain ⟨T, c, o⟩ := exists_on (fnOver S f B)
  obtain ⟨u, i, d⟩ := Site.exists_new ℕ c
  obtain ⟨A, a, k⟩ := (ExactFrameFilter.type_add F).exists_values_rk a (M := ⊥) (N := ⊤) (Class.bot _) (Class.top _) bot_le le_top c
    (show (Set.range u \ T).Infinite from Set.infinite_of_injective_forall_mem i fun n => ⟨⟨n, rfl⟩, d n⟩) o (Class.bot _) (Class.top _)
  exact ⟨A, .of_on (c.union (Set.countable_range u)) (k · |>.1), a, fun z => (k z).2.2.2.trans ((fnEmb S f).rk_eq B)⟩

theorem IsGround.exists_basis {a y ε t κ} (h : IsGround S a ε t (sys ⊤ B) κ) (steady : Q.Steady 𝓢.g) [HasLim A]
    (v : Q.Values (𝓢.w + 𝓢.g) (fnOver S f B) A) (rank : ∀ z, rk (A z) = rk B) (p : 0 ≤ a 0 * a 1) (le : ∀ i, a i + ε ≤ y i) :
    ∃ φ : K.Map Unit Unit, Function.Bijective φ ∧ φ.act (ball 0) ≤ ball 0 ∧ ball 0 ≲ φ.act (ball 0) ∧ ∃ M, sampledSystem₂ ⊤ (φ.preimage <| A ·) = M ∧
      ExactFrameFilter.Absorbs 𝓢 y ε t M κ ∧ (1 - ε) * (a 0 * a 1 * κ) * 𝓢.w M.rank ≤ (M.map red).hull 𝓢.g (a 0 * a 1 * κ) := by
  have := h.pos; have o := h.alg.over; have := o.pos
  have g : Q.Values 𝓢.g _ A := Tracks.of_le v ExactFrameFilter.ae_right
  have e := (evaluates_top g).isLattice.hull_sysOver F.gauss o (Λ := a 0 * a 1 * κ)
  rw [hull_sampled ..] at e
  obtain ⟨θ, θ0, deep⟩ := ((eventually_gt_atTop 0).and <| (Weight.tendsto_hullAt_atTop (F.gauss.smallLosses g) (a 0 * a 1 * κ) ⊤).eventually_const_le <|
    (mul_lt_mul_of_pos_left h.lower o.pos).trans_eq e.symm).exists
  obtain ⟨J, up, down, flat, -⟩ := 𝓢.g.exists_flat θ (a 0 * a 1 * κ) (ball 0) A
  obtain ⟨φ, b, act⟩ := exists_act_lat (M := J) (A := ⊤) (core_eq_bot (by within)) <| by
    rw [show span J = ⊤ by simpa using Within.span_le ⟨_, down⟩]
  rw [lat_top] at act deep
  have iso : GraphIso φ.graph ⊥ ⊤ ⊥ ⊤ := by
    constructor <;> ext x
    · rw [Lin.Sub.mem_map_fst]; simp
    · rw [mem_comap_inl]; simp [map_eq_zero_iff _ b.1]
    · rw [Lin.Sub.mem_map_snd]; simpa using b.2 x
    · rw [mem_comap_inr]; simp [eq_comm]
  have i : (sampledSystem₂ ⊤ A).Iso (sampledSystem₂ ⊤ (φ.preimage <| A ·)) := by convert iso_sampled_relImage iso.symm A using 3; ext; simp
  have l := (evaluates_top v).isLattice.iso i
  have w := l.of_le ExactFrameFilter.ae_left
  have r := (w.mean_rank F.generic).trans (rank_sysOver ..)
  refine ⟨φ, b, act ▸ up, act ▸ ⟨_, down⟩, _, rfl, ⟨.of_isLattice l (by rw [← i.rank_eq]; simp [excess_of_ge₂ le_top, rank]) o.pos, h.pos,
    fun {Z Y Λ} m z k q => ?_⟩, ?_⟩
  · have := z.pos
    grw [Sample.IsLattice.hull_sysOver F.generic (sysOver_mul S f .. ▸ w.mul k) (o.mul z), Sys.rank_mul, h.upper m z le q, r]
    exact le_of_eq (by ring)
  refine ((steady_sampled_of_steadyUnderRelations (steady.allSteady g)).iso i).le_hull_fibre fun s q => ?_
  rw [r, mul_comm, hullAt_sampled, lat_top, ← 𝓢.g.hullAt_relImage iso s _ (by simp), ← act_eq_relImage, act]
  convert deep.trans (flat s q) using 3
  exact (φ.image_preimage _).trans (by simp [φ.surjective_iff.1 b.2])

end RankTwoForms.Congruence.Fibre
