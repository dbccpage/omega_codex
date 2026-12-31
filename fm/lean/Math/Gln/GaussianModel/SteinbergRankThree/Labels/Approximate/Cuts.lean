import Gln.GaussianModel.SteinbergRankThree.Adic.OperatorNorm
import Gln.GaussianModel.SteinbergRankThree.Labels.CutAxioms
import Gln.GaussianModel.Foundations.Galois.Label.Haar

noncomputable section

namespace SteinbergRankThree.Near
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField MeasureTheory MeasurableSpace Lin.Sub

variable {K : Lin} [Tensor K] {H : Type} [m : MeasurableSpace H] {Z Z' : Set H}

theorem exists_label [Complete K] [CountablyGenerated H] {k : SubField K} (p : k.HasPackings) (μ : Measure H) [IsProbabilityMeasure μ] :
    ∃ u : Label K H, u.law = μ ∧ u.In k.toClass := by
  classical
  have f := measurable_mapNatBool H
  have : IsProbabilityMeasure (μ.map (mapNatBool H)) := ⟨by simp [Measure.map_apply f]⟩
  obtain ⟨u, -, law, mem, -⟩ := p.exists_label (μ.map (mapNatBool H)) Set.countable_empty
  have le : m ≤ MeasurableSpace.comap (mapNatBool H) inferInstance := (generateFrom_natGeneratingSequence H).ge.trans <| generateFrom_le <| by
    rintro _ ⟨n, rfl⟩; exact ⟨(· n) ⁻¹' {true}, measurable_pi_apply n trivial, by ext; simp [mapNatBool]⟩
  choose! V v e using show ∀ Z, MeasurableSet Z → ∃ V, MeasurableSet V ∧ mapNatBool H ⁻¹' V = Z from le
  refine ⟨⟨fun Z => if MeasurableSet Z then u (V Z) else ⊥, μ, ‹_›, fun {Z Z'} h h' => ?_, fun {Z} h => ?_, fun h => ite_eq_right h⟩, rfl, fun Z => ?_⟩
  · simp only [h, h', h.union h', ite_true]
    have a := v _ (h.union h'); have b := (v _ h).union (v _ h')
    rw [← u.union (v _ h) (v _ h'), ← dist_eq_zero, u.dist_eq a b, law, map_measureReal_apply f (a.symmDiff b)]
    simp [e, h, h', h.union h']
  · rw [ite_eq_left h, u.rk_eq (v _ h), law, map_measureReal_apply f (v _ h), e _ h]
  · dsimp only; split; exacts [mem _, k.toClass.bot]

variable (u : Label K H)

open Classical in
def proj (Z : Set H) : K.Map Unit Unit := if h : MeasurableSet Z then projAlong (u.isCompl h) else 0

theorem proj_eq (h : MeasurableSet Z) : proj u Z = projAlong (u.isCompl h) := dite_eq_left h

theorem hasMap_proj {C : Class K} (h : u.In C) (Z) : C.HasMap (proj u Z) := by
  unfold proj; split; exacts [hasMap_projAlong _ (h _) (h _), .zero]

theorem isCut_proj : IsCut (fun a : K.Map Unit Unit => rk a.range) u.law (proj u) where
  univ := by ext1; simp [proj_eq u .univ]
  inter {Z Z'} h h' := by
    ext1 x
    rw [proj_eq u h, proj_eq u h', proj_eq u (h.inter h'), projAlong_eq_iff, u.inter h h', Set.compl_inter, u.union h.compl h'.compl]
    refine ⟨⟨by simp, u.in_inv Z' Z h _ (mem_pow.2 fun _ => projAlong_mem (u.isCompl h) (projAlong (u.isCompl h') x)) _ (mem_pow.2 fun _ =>
      sub_projAlong_mem (u.isCompl h) (projAlong (u.isCompl h') x)) (by simp)⟩, Lin.Sub.mem_sup.2
      ⟨_, sub_projAlong_mem (u.isCompl h) (projAlong (u.isCompl h') x), _, sub_projAlong_mem (u.isCompl h') x, by simp⟩⟩
  union {Z Z'} h h' d := by
    ext1 x
    rw [proj_eq u h, proj_eq u h', proj_eq u (h.union h'), projAlong_eq_iff, u.union h h', Set.compl_union, u.inter h.compl h'.compl,
      Lin.Map.add_apply, mem_inf]
    refine ⟨Lin.Sub.mem_sup.2 ⟨_, by simp, _, by simp, rfl⟩, ?_, ?_⟩
    · rw [← sub_sub]; exact sub_mem (by simp) (u.mono h.compl d.subset_compl_left (by simp))
    · rw [add_comm, ← sub_sub]; exact sub_mem (by simp) (u.mono h'.compl d.subset_compl_right (by simp))
  rank_eq h := by simp [proj_eq u h, image_projAlong, u.rk_eq h]

variable [ValuedField K]

theorem divisible_proj (c : u.In Data.const.toClass) (Z) : Divisible 0 (proj u Z) := by
  unfold proj; split
  next h =>
    refine (act_projAlong _ ?_).trans_le inf_le_left
    simpa [lat, inf_comm, (u.isCompl h).sup_eq_top] using (lat_sup (red_sup_const (c Z) (c Zᶜ))).symm
  exact .zero

end SteinbergRankThree.Near
