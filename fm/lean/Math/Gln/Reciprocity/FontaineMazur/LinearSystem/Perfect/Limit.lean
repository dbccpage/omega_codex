import Gln.Reciprocity.FontaineMazur.LinearSystem.Perfect.Defs
import Gln.Reciprocity.FontaineMazur.LinearSystem.Perfect.LimitDegree

noncomputable section

open Filter Topology ValuedModule MetricLattice

namespace FontaineMazurTheory.System

variable {Λ : DepthSpace}

namespace Ultraproduct

variable {J : Type 1} {ι κ : Type} [Fintype ι] [Fintype κ] {U : Ultrafilter J} {M : J → System Λ}
  (P : Ultraproduct U M) (top : Bounded U fun j => (⊤ : (M j).Sub Unit)) {Z : ∀ j, (M j).Sub κ}

theorem lim_left (A : ∀ j, (M j).Sub ι) : P.lim (fun j => (M j).left κ (A j)) = (P.system top).left κ (P.lim A) :=
  (P.lim_onFst _).trans (congrArg _ (P.lim_act ..))

theorem lim_right (A : ∀ j, (M j).Sub ι) : P.lim (fun j => (M j).right κ (A j)) = (P.system top).right κ (P.lim A) :=
  (P.lim_onSnd _).trans (congrArg _ (P.lim_act ..))

theorem le_deg {δ : κ → Λ} {c} (h : ∀ᶠ j in U, (M j).FinDeg (Z j) ∧ c ≤ (M j).deg δ (Z j)) :
    (P.system top).FinDeg (P.lim Z) ∧ c ≤ P.deg δ (P.lim Z) := by
  have bounded := Bounded.of_le h
  obtain ⟨g, nonneg, eq⟩ := P.exists_gap bounded
  exact ⟨⟨_, P.rep_even bounded⟩, by linarith [eq δ, ge_of_tendsto (bounded.tendsto δ) (h.mono fun _ => And.right)]⟩

theorem independent (h : ∀ᶠ j in U, (M j).Independent (Z j)) : (P.system top).Independent (P.lim Z) := by
  rintro ι _ T ⟨A, hA⟩
  have := tendsto_nhds_unique_of_eventuallyEq (P.tendsto_val fun j => (M j).left κ (A j) ⊓ (M j).right ι (Z j))
    (hA.tendsto_val.mul (P.tendsto_val Z)) ((h.and hA.bounded.finDeg).mono fun _ h => h.1 h.2)
  rw [lim_inf, P.lim_left top, P.lim_right top, hA.eq] at this
  rwa [← val_hom_app (_ ⊓ _) ((P.system top).act (Move.rename IndexRelabelling.even).first), Hom.app_inf, first_left, first_right]

theorem exists_tendsto_degOn (hZ : Bounded U Z) (δ : ι → Λ) {T' T : P.W.Sub ι} (hT' : (P.system top).FinDeg T')
    (hT : (P.system top).FinDeg T) (le : T' ≤ T) : ∃ A' A, P.Rep A' T' ∧ P.Rep A T ∧ A' ≤ A ∧ ∃ g ≥ 0, ∀ γ,
      Tendsto (fun j => (M j).degOn δ γ (A' j) (A j) (Z j)) U (𝓝 ((P.system top).degOn δ γ T' T (P.lim Z) - g)) := by
  obtain ⟨A', A, h', h, nested, deg', deg⟩ := hT'.choose_spec.exists_nested δ hT.choose_spec le
  have bounded := h'.bounded.left.sup (h.bounded.left.inf hZ.right)
  obtain ⟨g, nonneg, gap⟩ := P.exists_gap bounded
  refine ⟨A', A, h', h, nested, g, nonneg, fun γ => ?_⟩
  have left := (((h'.bounded.tendsto δ).const_mul (Fintype.card κ : ℝ)).add
    (h'.tendsto_val.const_mul (∑ k, size (γ k)))).congr' (h'.bounded.finDeg.mono fun _ h => (deg_left δ γ h).symm)
  refine (((bounded.tendsto (prodTwist δ γ)).sub left).sub
    ((P.tendsto_val Z).mul ((h.bounded.tendsto δ).sub (h'.bounded.tendsto δ)))).trans_eq (congrArg 𝓝 ?_)
  rw [← degOn_act_left (.rename IndexRelabelling.even) δ γ hT' hT ⟨_, P.rep_even hZ⟩, degOn, deg_left δ γ (FinDeg.act hT' _),
    (P.system top).deg_act _ δ hT', (P.system top).deg_act _ δ hT, val_hom_app, gap, deg', deg, lim_sup, lim_inf,
    P.lim_left top, P.lim_left top, P.lim_right top, h'.eq, h.eq, between]
  ring

theorem bound {γ γ' : κ → Λ} {c w} (h : ∀ᶠ j in U, (M j).Bound γ γ' c w (Z j)) :
    (P.system top).Bound γ γ' c w (P.lim Z) := by
  have hZ : Bounded U Z := .of_tendsto γ (((P.tendsto_val Z).mul (top.tendsto 0)).const_add c) <| h.mono fun j h => by
    have := h.le (0 : Unit → Λ) .bot .top bot_le
    simp only [degOn, between, left_bot, left_top, top_inf_eq, bot_sup_eq, deg_right _ _ h.finDeg] at this
    exact ⟨h.finDeg, by simpa [le_sub_iff_add_le] using this⟩
  refine ⟨⟨_, P.rep_even hZ⟩, P.independent top (h.mono fun _ => Bound.independent), ?_, ?_⟩ <;>
    intro ι _ δ T' T hT' hT le <;>
    obtain ⟨A', A, rep', rep, nested, g, nonneg, lim⟩ := P.exists_tendsto_degOn top hZ δ hT' hT le <;>
    have dim := rep.tendsto_val.sub rep'.tendsto_val <;>
    have all := h.and (rep'.bounded.finDeg.and rep.bounded.finDeg)
  · exact (le_of_tendsto_of_tendsto (dim.mul_const c) (lim γ)
      (all.mono fun j h => h.1.le δ h.2.1 h.2.2 (nested j))).trans (sub_le_self _ nonneg)
  · linarith [tendsto_nhds_unique_of_eventuallyEq (lim γ') ((lim γ).add (dim.mul_const w))
      (all.mono fun j h => h.1.eq δ h.2.1 h.2.2 (nested j))]

end Ultraproduct

theorem exists_limit {J : Type 1} (U : Ultrafilter J) (M : J → System Λ)
    (h : Tendsto (fun j => (M j).deg 0 (⊤ : (M j).Sub Unit)) U (𝓝 0)) :
    ∃ N : System Λ, N.IsNeutral ∧ N.IsComplete ∧ Nonempty (Limit U M N) := by
  obtain ⟨V, le⟩ := Ultrafilter.exists_le ((U : Filter J) ×ˢ (atTop : Filter ℕ))
  have fst : Tendsto Prod.fst (V : Filter (J × ℕ)) U := tendsto_fst.mono_left le
  obtain ⟨P⟩ := Ultraproduct.nonempty V (fun p => M p.1) (tendsto_snd.mono_left le)
  have top : Ultraproduct.Bounded V fun p => (⊤ : (M p.1).Sub Unit) :=
    .of_tendsto 0 (h.comp fst) (.of_forall fun _ => ⟨.top, le_rfl⟩)
  have rep : P.Rep (fun _ => ⊤) (⊤ : P.W.Sub Unit) := ⟨top, by simp [P.lim_top]⟩
  exact ⟨P.system top, rep.nonpos.antisymm ((h.comp fst).limUnder_eq.ge.trans (rep.le_deg 0)), P.isComplete top,
    ⟨{ lim A := P.lim fun p => A p.1
       tendsto_val A := by
         rw [← U.unique fst]
         exact P.tendsto_val fun p => A p.1
       lim_mapSup _ _ _ := P.lim_mapSup ..
       mem_hom h := P.mem_hom (fst.eventually h)
       lim_act _ _ := P.lim_act ..
       le_deg h := P.le_deg top (fst.eventually h)
       independent h := P.independent top (fst.eventually h)
       bound h := P.bound top (fst.eventually h) }⟩⟩

end FontaineMazurTheory.System
