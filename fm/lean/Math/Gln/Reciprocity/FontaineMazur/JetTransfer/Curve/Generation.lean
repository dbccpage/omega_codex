import Gln.Reciprocity.FontaineMazur.JetTransfer.Curve.Family
import Gln.Reciprocity.FontaineMazur.JetTransfer.FamilyGeneratesFibres

open Finset Filter Topology MetricLattice CompleteMetricLattice RealFiltration
open Real (exp log)
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Transfer
open Cover

variable {Λ : DepthSpace} {G : Ground Λ} {K : Type} [Group K] [SheetGroup K] [Fintype K] {P : PrimeDepths Λ}
  {law : FrobeniusLaw K} {V : Cover.Places P law} {Q : Form K}

variable {a b ε κ : ℝ} {w m : Pt K → RealFiltration G.Sub} {δ : Λ} {p : ℕ} (h : IsMoving V κ w) (Q)
include h

theorem IsMoving.eventually_generates (ν : ℝ) (ha : 0 < a) (hδ : 0 < δ) (le : δ ≤ b • P p) (pos : 0 < ε) :
    ∀ᶠ η in 𝓝[>] 0, ∀ᶠ i in choices V Q fun x => (w x).step 0,
      Generates δ a (Short.unit ⟨η, i.d, i.S⟩) ε univ (Short.jets ⟨η, i.d, i.S⟩ ν) i.Γ fun γ => (w ⟨log ν, γ⟩).step 0 := by
  classical
  obtain ⟨ε, hε, rfl⟩ : ∃ e > 0, 2 * Fintype.card K * (Fintype.card K + 1) * a * e = ε :=
    ⟨ε / (2 * Fintype.card K * (Fintype.card K + 1) * a), by positivity, mul_div_cancel₀ _ (by positivity)⟩
  obtain ⟨C, thin⟩ := exists_thin G V Q (log ν) a
  have := size_pos hδ
  filter_upwards [h.eventually_pairs (half_pos hε), Ioc_mem_nhdsGT one_pos] with η pairs ⟨η0, η1⟩
  obtain ⟨N, σ, σ0, eq, ση, small⟩ : ∃ (N : ℕ) (σ : ℝ), 0 < σ ∧ N * σ = a ∧ σ ≤ η ∧ C * σ ≤ size δ * (η / Fintype.card K) * ε := by
    have lim := tendsto_const_div_atTop_nhds_zero_nat a
    obtain ⟨N, pos, le⟩ := ((eventually_gt_atTop 0).and ((lim.eventually_le_const η0).and ((lim.const_mul C).eventually_le_const
      (show _ < size δ * (η / Fintype.card K) * ε by rw [mul_zero]; positivity)))).exists
    exact ⟨N, _, by positivity, mul_div_cancel₀ _ (by positivity), le⟩
  have room {k} (lt : k < N) : k * σ + σ ≤ a := by nlinarith [show (k + 1 : ℝ) ≤ N from mod_cast lt]
  filter_upwards [choices_of_degree V Q _ (thin.and (eventually_gt_atTop (η * (Fintype.card K * a)))),
    h.eventually_relVal_le Q (θ := σ * (ε / 2)) (log ν) η0 ha (by positivity),
    (range N).eventually_all.2 fun k _ => h.eventually_le_lengthMod Q (t := k * σ + σ) (log ν) η0 (by positivity) hδ le (mul_pos σ0 hε)]
    with i ⟨hS, thin, lt⟩ inside onto
  refine generates_of_layers hδ (Short.isJets hS.toIsPrecurve ν η0 lt) σ0 hε.le eq
    (fun γ _ => ⟨le_rfl, by linarith [h.half ⟨log ν, γ⟩]⟩) (fun k hk s _ s' _ apart => ?_) (fun k hk γ _ => ?_) fun k hk => ?_ <;>
    have k0 : 0 ≤ k * σ := by positivity
  · simp only [Short.inf_jets hS.toIsPrecurve ν fun _ => add_nonneg k0 (ite_nonneg le_rfl σ0.le)]
    rw [Short.unit, ← div_div, div_mul_eq_mul_div, ← mul_div_assoc, le_div_iff₀ hS.pos]
    linear_combination thin _ hS hδ.le ⟨η0.le, η1⟩ k0 σ0.le (room hk) s s' apart + σ * small
  · have := inside γ _ _ (mark_mem σ0.le k0 (room hk) _) ((pairs σ ⟨σ0, ση⟩ (log ν) γ).translate h.half _)
    rw [condition_mark hS.toIsPrecurve (isDivisor_cell ..) σ0.le k0] at this
    simp only [Short.jets, max_eq_left k0, max_eq_left (add_nonneg k0 σ0.le)]
    linarith
  · rw [Short.inf_jets hS.toIsPrecurve ν fun _ => add_nonneg k0 σ0.le]
    exact onto k (mem_range.2 hk)

theorem IsMoving.eventually_follows (hm : IsFunction V m) (zero : ∀ x r, weight ((m x).truncate r) ((w x).step 0) = 0) (ν : ℝ)
    (ha : 0 < a) (hε : 0 < ε) : ∀ᶠ η in 𝓝[>] 0, ∀ᶠ i in choices V Q fun x => (w x).step 0, ∀ γ,
      Follows a (Short.unit ⟨η, i.d, i.S⟩) ε (Short.jets ⟨η, i.d, i.S⟩ ν γ) i.Γ ((w ⟨log ν, γ⟩).step 0) (m ⟨log ν, γ⟩) := by
  filter_upwards [hm.eventually_pairs zero (half_pos hε), self_mem_nhdsWithin] with η pairs η0
  filter_upwards [h.eventually_relVal_le Q (log ν) η0 ha (half_pos hε)] with i inside γ r t h1 h2
  refine (relVal_mono le_rfl ?_).trans ((inside γ _ _ ?_ ((pairs (log ν) γ r).translate h.half t)).trans_eq (by rw [zero]; ring))
  · refine iSup₂_le fun s hs => le_trans ?_ (G.tensor.le_along _ _ (t - s))
    rw [step_translate, neg_sub_neg, sub_sub_cancel, Short.jets, max_eq_left hs]
  · constructor <;> refine RealFiltration.le_def.2 fun s => ?_ <;> simp only [step_translate, step_truncate, step_const] <;>
      split_ifs <;> first | exact le_top | exact bot_le | (exfalso; linarith [r.coe_nonneg])

end FontaineMazurTheory.Transfer
