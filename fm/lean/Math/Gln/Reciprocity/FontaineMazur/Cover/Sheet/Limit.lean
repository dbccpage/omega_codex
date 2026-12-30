import Gln.Reciprocity.FontaineMazur.Cover.Sheet.Defs
import Gln.Reciprocity.FontaineMazur.Cover.Sheet.Limit.Tower
import Gln.Reciprocity.FontaineMazur.Cover.Sheet.Limit.ShortIntervals

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover.Sheet

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {E W T : Bundle Λ}

theorem IsTower.exists_weakCurve {G : Ground Λ} {d S} {Z : ℕ → (Pt K → ℝ) → G.Sub} (h : IsTower V d S Z) :
    ∃ (Λ' : DepthSpace) (G' : Ground Λ') (φ : DepthHom Λ Λ'), G.IsIteratedLimit G' φ ∧ HasWeakCurve G' (V.map φ) := by
  obtain ⟨Λ', G', φ, later, ⟨A⟩⟩ := exists_spreadLimit G towerScales (fun i => (h.isPrecurve i.1).pos)
    fun i => val_shiftSub (h.isPrecurve i.1) (h.one_le _) zero_le_one
  obtain ⟨B, hB, limB⟩ := A.exists_baseCurve h.isPrecurve h.one_le
  have lim D (hD : IsBump D) : ∃ U, A.Lim (fun i => h.cut i.1 i.2 D) U :=
    A.exists_lim (fun _ => inf_le_right) fun ε pos => (h.cut_approx hD pos).imp fun _ k => eventually_tower k
  choose! Z' lim using lim
  have bumps : IsBumpCurve (V.map φ) B Z' := by
    refine ⟨G'.dim_eq, hB, fun hc h0 => ?_, fun a b => ?_, fun a b => ?_, fun {p j δ g L D D'} good hj hδ a b c adm dom ε pos => ?_⟩
    · exact A.eq (lim _ (isBump_base h0 hc.continuous hc.hasCompactSupport)) (limB (.of_isTest hc h0))
        fun ε pos => eventually_tower (h.cut_base hc h0 pos)
    · exact A.dist_le (lim _ a) (lim _ b) fun ε pos => eventually_tower (h.dist_cut_le a b pos)
    · exact A.eq (lim _ (a.sup b)) (A.inf (lim _ a) (lim _ b)) fun ε pos => eventually_tower (h.cut_sup a b pos)
    · obtain ⟨ρ, hρ, k⟩ := h.cut_fermat good hj hδ a b c adm dom pos
      refine ⟨ρ, hρ, fun s hs sub => le_of_forall_pos_le_add fun η hη => ?_⟩
      rw [Places.map_above, ← map_smul, φ.size_map]
      exact le_of_tendsto (A.tendsto_lengthMod (smul_nonneg hδ.le (V.above_nonneg p hs)) (lim _ (a.add b)) (lim _ (a.add c)))
        (eventually_tower (k s hs sub η hη))
  obtain ⟨S', hS', eq⟩ := bumps.exists_precurve
  have near {D ε a} (hD : IsBump D) (k : ∀ᶠ n in atTop, ∀ᶠ u in atTop, NearHeight (d n) (h.cut n u D) ε (a * exp u)) (v : ℝ) :
      ∃ Y : G'.Sub, dist Y (S' (left (.central v) D)) ≤ ε ∧ Y.DegGE (-(a * exp v)) := by
    rw [eq (hD.left _)]
    refine A.exists_near (lim _ (hD.left _)) (eventually_tower (k.mono fun n k => ?_))
    filter_upwards [(tendsto_atTop_add_const_right _ v tendsto_id).eventually k] with u k
    simpa only [IsTower.cut, left_left, id, Pt.central_add, exp_add, towerScales_factor, mul_assoc, mul_comm (exp u)] using k
  have thin {χ} : IsBump χ → ThinHeight S' χ (wt χ) := .of_short hS' fun η hη => by
    obtain ⟨θ, hθ, k⟩ := h.cut_thin hη
    refine ⟨θ, hθ, fun c hc h0 lives χ hχ le ε pos => ?_⟩
    filter_upwards [k c hc h0 lives χ hχ le ε pos, self_mem_nhdsWithin] with t k (ht : 0 < t) v
    exact (near (hχ.smul ht.le) k v).imp fun _ k => ⟨k.1, k.2.mono (by linarith)⟩
  refine ⟨Λ', G', φ, later, S', hS', fun hD ε pos => (h.cut_approx hD pos).imp fun _ k => .of_forall (near hD k),
    fun hχ ε pos => ?_⟩
  filter_upwards [thin hχ ε pos, self_mem_nhdsWithin] with t k (ht : 0 < t)
  exact .of_forall fun v => (k v).imp fun _ k => ⟨k.1, k.2.mono (by linarith [mul_pos ht pos])⟩

end FontaineMazurTheory.Cover.Sheet
