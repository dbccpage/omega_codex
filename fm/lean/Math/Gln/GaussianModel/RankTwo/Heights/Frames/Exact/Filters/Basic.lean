import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Filters.Defs
import Gln.GaussianModel.RankTwo.Heights.Frames.BalancedLatticeSections
import Gln.GaussianModel.RankTwo.Points.Values.SystemLattices

noncomputable section
namespace RankTwoForms.Heights.ExactFrameFilter
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Points Component ValuedField

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f}
  {𝓢 : Surface K Q.P} {X Y T : Samp K Q.P} {a b : Fin 2 → ℝ} {y y' y'' : Fin 2 → ℝ} {t t' : Finset (Sys Ω)} {ξ ξ' ε ε' κ θ Λ : ℝ} {α : Type*} {l : Filter α}

theorem small (φ : ℝ → ℝ) (c : ℝ) (h : φ 0 < c := by simpa) (k : ContinuousAt φ 0 := by fun_prop) : ∀ᶠ η in 𝓝[>] 0, φ η < c :=
  (k.eventually (gt_mem_nhds h)).filter_mono nhdsWithin_le_nhds

theorem of_small {p : Prop} (h : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η → p) : p := (h.and self_mem_nhdsWithin).exists.elim fun _ h => h.1 h.2

namespace IsAlg

theorem hasRank (x : IsAlg 𝓢 X) (v : Weight Q.P) : X.HasRank v (𝓢.w X.rank) := .of_forall x.rank

theorem mean_mul (x : IsAlg 𝓢 X) (Y) : 𝓢.w (X * Y).rank = 𝓢.w X.rank * 𝓢.w Y.rank := by
  rw [← 𝓢.w.const_mul]; exact 𝓢.w.congr fun z => by simp [x.rank z]

protected theorem one : IsAlg 𝓢 1 := by
  have : 𝓢.w (1 : Samp K Q.P).rank = 1 := by rw [𝓢.w.congr (g := fun _ => 1) (by simp)]; simp
  exact ⟨one_mem _, fun _ => by rw [this]; simp, by rw [this]; simp⟩

protected theorem mul (x : IsAlg 𝓢 X) (y : IsAlg 𝓢 Y) : IsAlg 𝓢 (X * Y) :=
  ⟨mul_mem x.mem y.mem, fun z => by rw [x.mean_mul, ← x.rank z, ← y.rank z]; simp, x.mean_mul Y ▸ mul_pos x.pos y.pos⟩

end IsAlg

theorem Absorbs.mono (h : Absorbs 𝓢 y ξ t T κ) (l : ξ ≤ ξ') (i : t' ⊆ t := by rfl) : Absorbs 𝓢 y ξ' t' T κ :=
  ⟨h.isAlg, h.pos, fun m o e p => (h.hull (i m) o e p).trans (by have := h.pos; have := h.isAlg.pos; have := o.pos; gcongr)⟩

theorem Absorbs.hull_le (h : Absorbs 𝓢 y ξ t T κ) (m : 1 ∈ t) (p : ∀ i, 0 < y i) (l : 0 ≤ Λ) : T.hull 𝓢.w Λ ≤ (y 0 * y 1 * κ + ξ * Λ) * 𝓢.w T.rank := by
  have := h.pos; have := h.isAlg.pos
  have k := h.hull (Y := 1) (Λ := Λ / κ) m .one (by simpa using Q.isLattice_plain 𝓢.w 0) (by positivity)
  grw [Sys.rank_one, S.hull_one p (by positivity), min_le_left, mul_one, div_mul_cancel₀ _ h.pos.ne', Fin.prod_univ_two] at k
  exact k.trans_eq (by field_simp)

theorem Adds.mono (h : Adds 𝓢 y y' ε X) (l : ε ≤ ε') : Adds 𝓢 y y' ε' X := fun t => (h t).imp fun _ h _ _ _ k => (h k).mono (by gcongr)

protected theorem Adds.mul (h : Adds 𝓢 y' y'' ε X) (k : Adds 𝓢 y y' ε' Y) : Adds 𝓢 y y'' (ε' + ε) (X * Y) := fun t =>
  have ⟨t, h⟩ := h t; (k t).imp fun _ k _ _ _ a => by rw [← add_assoc, mul_assoc]; exact h (k a)

theorem tendsto_under {X : α → Samp K Q.P} : Tendsto X l (under 𝓢 a) ↔
    (∀ᶠ n in l, IsAlg 𝓢 (X n)) ∧ ∀ y y', ∀ ε > 0, (∀ i, 0 < y i ∧ y i + a i < y' i) → ∀ᶠ n in l, Adds 𝓢 y y' ε (X n) := by
  simp only [under, tendsto_inf, tendsto_iInf, tendsto_principal]; rfl

theorem tendsto_pads {X : α → _} : Tendsto X l (pads 𝓢 a) ↔ ∀ y, ∀ ξ > 0, ∀ t, (∀ i, a i < y i) → ∀ᶠ n in l, Absorbs 𝓢 y ξ t (X n).1 (X n).2 := by
  simp only [pads, tendsto_iInf, tendsto_principal]; rfl

theorem tendsto_limitFilter_iff {X : α → _} : Tendsto X l (late 𝓢 a) ↔ Tendsto X l (pads 𝓢 a) ∧ Tendsto (fun n => (X n).1) l (under 𝓢 a) ∧
    ∀ θ > 0, ∀ ε > 0, ∀ᶠ n in l, (X n).1.BalancedAt 𝓢.w θ ε (a 0 * a 1 * (X n).2) := by
  simp only [late, tendsto_inf, tendsto_iInf, tendsto_principal, tendsto_comap_iff, and_assoc]; rfl

theorem eventually_isAlg : ∀ᶠ X in under 𝓢 a, IsAlg 𝓢 X := (tendsto_under.1 tendsto_id).1

theorem eventually_adds (e : 0 < ε) (h : ∀ i, 0 < y i ∧ y i + a i < y' i) : ∀ᶠ X in under 𝓢 a, Adds 𝓢 y y' ε X := (tendsto_under.1 tendsto_id).2 _ _ _ e h

theorem eventually_absorbs (t) (e : 0 < ξ) (h : ∀ i, a i < y i) : ∀ᶠ X in pads 𝓢 a, Absorbs 𝓢 y ξ t X.1 X.2 := tendsto_pads.1 tendsto_id _ _ e _ h

theorem frameFilter_le_pads : late 𝓢 a ≤ pads 𝓢 a := (tendsto_limitFilter_iff.1 tendsto_id).1

theorem tendsto_fst_under : Tendsto Prod.fst (late 𝓢 a) (under 𝓢 a) := (tendsto_limitFilter_iff.1 tendsto_id).2.1

theorem eventually_balanced (p : 0 < θ) (e : 0 < ε) : ∀ᶠ X in late 𝓢 a, X.1.BalancedAt 𝓢.w θ ε (a 0 * a 1 * X.2) :=
  (tendsto_limitFilter_iff.1 tendsto_id).2.2 _ p _ e

theorem eventually_pos : ∀ᶠ X in pads 𝓢 a, IsAlg 𝓢 X.1 ∧ 0 < X.2 :=
  (eventually_absorbs (y := (a · + 1)) ∅ one_pos (by simp)).mono fun _ h => ⟨h.isAlg, h.pos⟩

section
variable (i : Fin 2) (e : 0 < ε)
include e

private theorem cuttingBlockFilter_spec : ((∀ᶠ V in cuttingBlockFilter 𝓢 i, IsCuttingBlock 𝓢 i ε V.1 V.2) ∧
    ∀ y, (∀ k, 0 < y k) → ∀ᶠ V in cuttingBlockFilter 𝓢 i, Adds 𝓢 y (fun k => y k + (Pi.single i V.2 : _ → ℝ) k + ε) ε V.1) ∧
      ∀ c > 0, ∀ᶠ V in cuttingBlockFilter 𝓢 i, HasWideGeneratingCuts 𝓢 i V c ε := by
  have : Tendsto id (cuttingBlockFilter 𝓢 i) (cuttingBlockFilter 𝓢 i) := tendsto_id
  nth_rw 2 [cuttingBlockFilter] at this
  simp only [tendsto_inf, tendsto_iInf, tendsto_principal] at this
  exact this ε e

theorem eventually_isCuttingBlock : ∀ᶠ V in cuttingBlockFilter 𝓢 i, IsCuttingBlock 𝓢 i ε V.1 V.2 := (cuttingBlockFilter_spec i e).1.1

theorem eventually_knife_adds (p : ∀ k, 0 < y k) : ∀ᶠ V in cuttingBlockFilter 𝓢 i, Adds 𝓢 y (fun k => y k + (Pi.single i V.2 : _ → ℝ) k + ε) ε V.1 :=
  (cuttingBlockFilter_spec i e).1.2 y p

theorem eventually_rulers {c} (p : 0 < c) : ∀ᶠ V in cuttingBlockFilter 𝓢 i, HasWideGeneratingCuts 𝓢 i V c ε := (cuttingBlockFilter_spec i e).2 c p

end

theorem eventually_large (i) (c : ℝ) : ∀ᶠ V in cuttingBlockFilter 𝓢 i, c ≤ V.2 :=
  (eventually_isCuttingBlock (ε := (max c 1)⁻¹) i (by positivity)).mono fun _ h => le_trans (by simp) h.large

theorem tendsto_mul_under (p : ∀ i, 0 ≤ b i) : Tendsto (fun p => p.1 * p.2) (under 𝓢 a ×ˢ under 𝓢 b) (under 𝓢 (a + b)) := by
  refine tendsto_under.2 ⟨(eventually_isAlg.prod_mk eventually_isAlg).mono fun _ h => h.1.mul h.2, fun y y' ε e h => ?_⟩
  let m i := (y i + b i + y' i - a i) / 2
  refine ((eventually_adds (y := m) (half_pos e) ?_).prod_mk (eventually_adds (y' := m) (half_pos e) ?_)).mono fun _ h => add_halves ε ▸ h.1.mul h.2
  all_goals intro i; have ⟨k, l⟩ := h i; rw [Pi.add_apply] at l; constructor <;> (try simp only [m]) <;> linarith [p i]

theorem tendsto_mul_pads (p : ∀ i, 0 ≤ b i) : Tendsto (fun p => (p.1 * p.2.1, p.2.2)) ((under 𝓢 a).curry (pads 𝓢 b)) (pads 𝓢 (a + b)) := by
  refine tendsto_pads.2 fun y ξ e t h => eventually_curry_iff.2 ?_
  simp only [Pi.add_apply] at h
  filter_upwards [eventually_adds (y := fun i => (b i + y i - a i) / 2) (y' := y) (half_pos e) fun i => by constructor <;> linarith [h i, p i]] with X k
  obtain ⟨t', k⟩ := k t
  exact (eventually_absorbs t' (half_pos e) fun i => by linarith [h i]).mono fun _ h => add_halves ξ ▸ k h

theorem bind_frameFilter_le_of_tendsto {c : α → Fin 2 → ℝ} (p : ∀ i, 0 < a i) (h : ∀ i, Tendsto (c · i) l (𝓝 (a i))) : l.bind (fun n => late 𝓢 (c n)) ≤ late 𝓢 a := by
  refine tendsto_id'.1 <| tendsto_limitFilter_iff.2 ⟨tendsto_pads.2 fun y ξ e t k => ?_, tendsto_under.2 ⟨?_, fun y y' ε e k => ?_⟩, fun θ t ε e => ?_⟩ <;> rw [eventually_bind]
  · exact (eventually_all.2 fun i => (h i).eventually_lt_const (k i)).mono fun _ k => frameFilter_le_pads (eventually_absorbs t e k)
  · exact .of_forall fun _ => tendsto_fst_under.eventually eventually_isAlg
  · exact (eventually_all.2 fun i => ((h i).const_add _).eventually_lt_const (k i).2).mono fun _ l =>
      tendsto_fst_under.eventually (eventually_adds e fun i => ⟨(k i).1, l i⟩)
  have q := mul_pos (p 0) (p 1)
  filter_upwards [((h 0).mul (h 1)).eventually_const_lt (show (1 - ε / 2) * (a 0 * a 1) < _ by nlinarith), ((h 0).mul (h 1)).eventually_const_lt q] with n k _
  filter_upwards [eventually_balanced t (half_pos e), frameFilter_le_pads eventually_pos] with X b ⟨_, z⟩
  exact add_halves ε ▸ b.raise (by rw [id, ← mul_assoc]; gcongr) (l' := mul_pos q z)

end RankTwoForms.Heights.ExactFrameFilter
