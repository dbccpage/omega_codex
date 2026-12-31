import Gln.GaussianModel.SteinbergRankThree.Generation.Transfer.StepProfiles
import Gln.GaussianModel.SteinbergRankThree.Generation.Transfer.Sections
import Gln.GaussianModel.SteinbergRankThree.Generation.Transfer.TestChoice.Main
import Gln.GaussianModel.SteinbergRankThree.Generation.Transfer.GenericPoints.TestTransfer
import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.Frame
import Gln.GaussianModel.SteinbergRankThree.Lamination.FrameRank.FundamentalDomain

namespace SteinbergRankThree.CoordinateGeneration
open GaussianFoundations Lin.Sub Maass RankTwoForms Half Lam Filter Topology Function

variable [Datum] {σ : Scale}

local instance locallyFree_self : LocallyFree 𝔾 𝔾 := ⟨.of_forall fun _ _ => mul_eq_right.1⟩

variable (σ) in
theorem exists_isNef_translate {Q : Set Gt} (c : IsCompact Q) : ∃ C ≥ (0 : ℝ), ∀ ψ, IsSimple ψ → support ψ ⊆ Q → ∀ t w, (∀ u, ψ u ≤ t) → C * t ≤ w →
    ∀ g x, IsNef (metric w * cellWeight (σ := σ) x fun v => ψ (g * v)) := by
  obtain ⟨B, C, p, h⟩ := IsSimple.exists_isNef (σ := σ)
  obtain ⟨V, v, s⟩ := (eventually_sparse B).exists_mem_of_smallSets
  obtain ⟨F, l⟩ := compact_covered_by_mul_left_translates c ⟨1, mem_interior_iff_mem_nhds.2 v⟩
  refine ⟨C * F.card, by positivity, fun ψ a b t w top wide g => h F.card _ _ (a.mul_left g)
    (fun k => s.translate (F.equivFin.symm k * g) 1) (fun u m => ?_) t w (fun _ => top _) (by rwa [← mul_assoc])⟩
  obtain ⟨f, m, k⟩ := Set.mem_iUnion₂.1 (l (b m))
  exact Set.mem_iUnion.2 ⟨F.equivFin ⟨f, m⟩, by simpa [mul_assoc] using k⟩

variable (K : Lin) [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {t : Fin m → Trial} {s v w : ℝ} {x : Point} {A B : Profile 𝔾}

variable {K} in
theorem killsAll_of_steps (T : DisjointFramings K (Factor m)) (g : Factor m → 𝔾) (p : 0 < s) (e : ∀ a, (T a).w = widths t s w a + s) (v₀ : 0 ≤ v) (v₁ : v < w)
    (h : ∀ᶠ ε in 𝓝[>] 0, IsNef (metric v * cellWeight (σ := σ) x fun u => above ε B ((g none)⁻¹ * u)) ∧
      ∃ A', IsSimple A' ∧ (∀ u, A u ≤ A' u) ∧ LeafKills σ x (widths t s w) A' (above ε B) (fun k => (t k).step s) fun k => (t k).step s) :
    KillsAll (fun k => (t k).test rate) x (fun k => s • (t k).profile) A B fun a => (T a).frame.translate (g a) := by
  classical
  have Z : (T none).frame.space ⊓ Finset.univ.inf (fun k => (T (some (.inl k))).frame.space ⊓ (T (some (.inr k))).frame.space) = T.source.space := by
    simp [T.space_eq, Finset.inf_eq_iInf, iInf_option, iInf_sum, iInf_inf_eq]
  have l (k u y) : (s • (t k).profile).about (G.toGt ((t k).move u) : 𝔾) y ≤ (t k).step s u y := by
    rw [Divisor.about_group_apply]
    refine le_trans (by simpa [p.le] using mul_le_mul_of_nonneg_left ((t k).profile_le (y * (G.toGt ((t k).move u))⁻¹)) p.le) (le_of_eq ?_ : s * (t k).V.indicator 1 (y * (G.toGt ((t k).move u))⁻¹) ≤ _)
    simp [Trial.step, Trial.cell, Set.indicator_apply]
  let B' : Profile 𝔾 := (fun (H : HaarGroup) (g : H) (ψ : Profile H) => g • ψ) 𝔾 (g none) B
  simp only [KillsAll, Kills, Frame.translate_space, Z]
  refine pow_le_iff.2 fun u => excess_eq_zero₂.1 <| le_antisymm (ge_of_tendsto ((T none).tendsto_excess_steps x B') ?_) (exc_nonneg ..)
  filter_upwards [h, eventually_mem_nhdsWithin] with ε ⟨nef, A', a, le, h⟩ q
  have k (k) := (t k).isEdge_step p.le
  refine le_trans (excess_mono₃ le_rfl ((le_sub_ideal_cellOn T (isSimple_above q B') none x).trans (pow_le_iff.1 ?_ u))) ?_
  · refine (h.translate g).pow_le T p (fun a => ?_) e v₀ v₁ nef (a.mul_left _) (fun _ u => (k _ u).1.mul_left _)
      (fun _ u => ((k _ u).1.mul_left _).mul_right _) (le_inf (T.source.sub_le _) ?_) (fun n u => le_sup_of_le_left (le_inf (T.source.sub_le _) ?_))
      (N := fun n u => T.source.space ⊓ ((T (some (.inl n))).frame.translate _).K x ((s • (t n).profile).about (G.toGt ((t n).move u) : 𝔾)) ⊔
        T.source.space ⊓ Frame.D _ ((T (some (.inr n))).frame.translate _) ((s • (t n).profile).about (G.toGt ((t n).move u) : 𝔾)))
      fun n u => le_sup_of_le_right ?_
    · cases a
      exacts [v₀.trans_lt v₁, mul_pos (Nat.cast_pos.2 (Trial.wide _).pos) p]
    · exact (sub_ideal_cellOn_le T (a.mul_left _) ..).trans (Label.Source.sub_mono _ (Cuts.cellKer_anti fun _ => le _))
    · exact (sub_ideal_cellOn_le T ((k n u).1.mul_left _) ..).trans (Label.Source.sub_mono _ (Cuts.cellKer_anti fun _ => l n u _))
    rw [Frame.D_translate]
    refine le_trans (T.source.sub_mono fun f o => ?_) (T.sub_graphKer_le_D (by simp) _)
    have edge : IsEdge fun y => (t n).step s u ((g (some (.inr n)))⁻¹ * (y * g none)) := ⟨((k n u).1.mul_left _).mul_right _,
      ((k n u).sparse.translate (g (some (.inr n)))⁻¹ (g none)).mono le_rfl (by simp [mul_assoc])⟩
    have μ : IsWeight T.metric := .pi fun _ => (isMetric_metric _).1
    obtain ⟨-, c, o⟩ := (Label.mem_T (μ.mul (edge.isWeight_graphWeight ..))).1 o
    simp only [← mul_assoc (size _ _)] at o
    exact Cuts.graphKer_anti (fun y => (Divisor.about_group_apply ..).trans_le (by exact l n u _))
      (o.mem_graphKer ((IsMetric.size c).1.mul μ) (by simp) edge)
  · grw [← Cuts.cellKer_anti (below_le q B')]
    exact (excess_inf_inf ..).trans (by simp [B'])

theorem exists_isolates (R W) : ∃ (m : ℕ) (t : Fin m → Test 𝔾) (E : Profile 𝔾), (∀ i, (t i).IsLarge (Set.range G.toGt) W) ∧
    tsupport E ⊆ Set.range G.toGt ∧ ∀ j, ∃ w, ∀ z ∈ region Hs R, Isolates t (frames K) (point z) E j w := by
  obtain ⟨m, t, S, b, large, c, sub, h⟩ := exists_trials rate_pos R W
  obtain ⟨w, h⟩ := h.leafKills σ
  obtain ⟨E, low, sub⟩ : ∃ E : Profile 𝔾, (∀ u ∈ S, b ≤ E u) ∧ tsupport E ⊆ Set.range G.toGt := by
    have o := G.isOpenEmbedding_toGt.isOpen_range
    obtain ⟨E, e, l, -⟩ := exists_profile (G := 𝔾) c o sub
    exact ⟨(b : ℝ) • E, fun u m => by simp [e u m], closure_minimal (fun u n => l fun e => n (by simp [e])) (G.toGt.range.isClosed_of_isOpen o)⟩
  obtain ⟨C, C₀, nef⟩ := exists_isNef_translate σ E.hasCompactSupport
  refine ⟨m, _, E, large, sub, fun j => ⟨rate * (C * ((j + 1) * E.peak + 1) + w + 2), fun z r => isolates_iff.2 fun s p M mem d e wide => ?_⟩⟩
  choose F g k using mem
  obtain rfl := funext k
  have E₀ := (E.nonneg 1).trans (E.le_peak 1)
  set D := (j + 1) * s * E.peak + s
  obtain ⟨v, v₁, root⟩ : ∃ v > C * D, (F none).w = v + w * s + s := ⟨(F none).w - w * s - s, by
    have := le_of_mul_le_mul_left ((mul_left_comm ..).trans_le wide) rate_pos
    simp only [D]; linarith, by ring⟩
  have v₀ : 0 ≤ C * D := by positivity
  refine killsAll_of_steps (w := v + w * s) ⟨F, d⟩ g p (fun a => ?_) v₀ (lt_add_of_lt_of_nonneg v₁ (by positivity)) ?_
  · cases a with
    | none => exact root
    | some a => exact mul_left_cancel₀ rate_pos.ne' ((e a).trans (by simp [widths]; ring))
  filter_upwards [Ioo_mem_nhdsGT p] with ε ⟨q, small⟩
  set B := ((j + 1) * s) • E
  have val (u) : B u = (j + 1) * s * E u := by simp [B, show 0 ≤ (j + 1) * s by positivity]
  have top (u) : above ε B u ≤ D := by grw [above_lt_add q B u, val, E.le_peak, small]
  have supp : support (above ε B) ⊆ tsupport E := support_above.trans fun u n => subset_closure fun e => n (by simp [val, e])
  have a := isSimple_above q B
  refine ⟨nef _ a supp D _ top le_rfl _ _, ?_⟩
  obtain ⟨ψ, a, e⟩ : ∃ ψ, IsSimple ψ ∧ above ε B = ((j + 1 : ℕ) : ℝ) • ψ := ⟨_, a.smul (by positivity), (smul_inv_smul₀ (by positivity) _).symm⟩
  have l (u) : s * E u ≤ ψ u := le_of_mul_le_mul_left (a := (j + 1 : ℝ)) (by simpa [e, val, mul_assoc] using le_above q B u) (by positivity)
  have a' := a.smul j.cast_nonneg
  refine ⟨_, a', fun u => by simp [show 0 ≤ j * s by positivity]; grw [mul_assoc, l], h z r s p v (v₀.trans v₁.le) _ _ ?_ ?_⟩
  · simpa only [one_mul] using nef _ a' (fun u n => supp (by rw [e]; exact mul_ne_zero (by positivity) (right_ne_zero_of_mul n))) D v
      (fun u => le_trans (by simp [e, add_mul, a.nonneg]) (top u)) v₁.le 1 (point z)
  have k : IsSimple (S.indicator fun _ => b * s) := .const (by positivity) c.measurableSet c.closure
  filter_upwards [cellWeight_nat_smul a j (point z), cellWeight_nat_smul a (j + 1) (point z), eventually_exponent_nat_mul b s,
    cellWeight_anti k a (Set.indicator_le' (fun u m => by grw [low u m, mul_comm, l]) fun u _ => a.nonneg u) (point z)] with i e₁ e₂ e₃ le g y
  rw [e, e₁, e₂, pow_succ, ← pow_mul, ← e₃, ← cellWeight_indicator k]
  exact mul_le_mul' le_rfl (le g y)

end SteinbergRankThree.CoordinateGeneration
