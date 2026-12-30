import Gln.GaussianModel.Varieties.Descent.StateOverlap
import Gln.GaussianModel.Cohomology.CommutingProjectors.Cocycle.OrthogonalCocycle
noncomputable section
namespace GaussianVarieties.Descent
open Set Function Filter MeasureTheory GaussianCohomology Formula GaussianFoundations.Laurent Spin.Cocycle
open scoped RealInnerProductSpace
variable {F κ : Type} [OpField F] [AlgClosed F] [Fintype κ] {s t : ℝ}

theorem part_apart {α : Type} [MulAction Sym α] {a : Frame} {z : α} {i} (h : z ⫫ a) : z ⫫ part i a := (h.symm.hom _).symm

theorem exists_event (o : Spin.Overlap F s t) (p : 0 < s) (ne : t ≠ 0) : ∃ B : Frame →[Sym] F, (∀ a, B a * B a = B a) ∧
    (∀ a b, a ⫫ b → Spin.moment (B a * B b) [o.g (part 0 a) (part 0 b)] ≠ 0) ∧
    ∀ (a) (z : Frame × Frame × Frame) (K : Subring F), IsClosed (K : Set F) → (∀ y, z ⫫ y → y ∈ K) → (∀ c : Frame, c ⫫ z → (o.g (part 0 a) c).In K) → B a ∈ K := by
  obtain ⟨n, rfl⟩ := exists_nat o p
  obtain ⟨v, g, -⟩ := exists_vector o p
  have joint {a : ℕ → Frame} (sep : Pairwise (a · ⫫ a ·)) : ∃ P : Label F (ℕ → EuclideanSpace ℝ (Fin n)), (∀ i, P.map (· i) = v (a i)) ∧ ∀ᵐ w ∂P.law, Ample √s⁻¹ w := by
    obtain ⟨P, e⟩ := Spin.exists_joint (fun i => v (a i)) fun i j => by
      obtain rfl | d := eq_or_ne i j; · simp
      have : a i ⫫ a j := sep d
      exact Apart.labels (by apart)
    have sep' : Pairwise fun i j => part 0 (a i) ⫫ part 0 (a j) := fun _ _ d => part_apart ((sep d).hom _)
    refine ⟨P, e, ae_spans sep' o p (fun i j => ?_) injective_id⟩
    obtain rfl | d := eq_or_ne i j; · simp [Spin.Cocycle.off, Label.map_const]
    simp [label_eq₂ o (sep' d), g _ _ (sep d), ← e, Spin.Cocycle.off, d]
  obtain ⟨c, sep, -⟩ := Frame.exists_family ℕ (default : Frame)
  obtain ⟨μ, _, law⟩ : ∃ μ, IsProbabilityMeasure μ ∧ ∀ a, (v a).law = μ := ⟨(v (c 0)).law, inferInstance, fun a => by
    obtain ⟨γ, rfl⟩ := Frame.exists_smul_eq (c 0) a; simp⟩
  obtain ⟨S, k, z⟩ : ∃ S, IsCompact S ∧ ∫ x in S, x ∂μ ≠ 0 := by
    by_contra! z
    have z := ae_eq_zero_of_forall_setIntegral_isCompact_eq_zero' continuous_id'.locallyIntegrable z
    obtain ⟨P, e, spans⟩ := joint sep
    have z i : ∀ᵐ w ∂P.law, w i = 0 := ae_of_ae_map (μ := P.law) (f := (· i)) (p := (· = 0)) (Measurable.aemeasurable (by fun_prop)) <| by
      rwa [← law (c i), ← e, Label.law_map] at z
    obtain ⟨w, s, z⟩ := (spans.and (ae_all_iff.2 z)).exists
    simpa using s.1 (.single ⟨0, Nat.pos_of_ne_zero (by simpa using ne)⟩ 1) 0 (by simp [z])
  refine ⟨⟨(v · S), by simp⟩, fun _ => Label.idem .., fun a b h => ?_, fun a z K cl far near => ?_⟩
  · have d : v a ⫫ v b := by apart
    have m := k.measurableSet
    have := Spin.moment_map ((v a).pair (v b)) (f := fun (_ : Unit) p => ⟪p.1, p.2⟫) (by fun_prop)
      (fun _ => Spin.small_map.1 (g _ _ h ▸ o.small (by apart))) [()] (m.prod m)
    rw [d.labels.pair_apply m m, ← g _ _ h, Label.law_pair d, law, law] at this
    refine this.trans_ne ?_
    simp only [List.map_singleton, List.prod_singleton]
    rw [setIntegral_prod _ (ContinuousOn.integrableOn_compact (k.prod k) (by fun_prop))]
    simpa only [integral_inner (continuous_id'.continuousOn.integrableOn_compact (μ := μ) k), real_inner_comm (∫ x in S, x ∂μ), inner_self_ne_zero]
  obtain ⟨c, sep, ap⟩ := Frame.exists_family ℕ (a, z)
  simp only [apart_prod (x := a)] at ap
  obtain ⟨P, e, spans⟩ := joint (a := fun i => i.casesOn a c) <| by
    rintro (_ | i) (_ | j) n
    exacts [(n rfl).elim, (ap j).1.symm, (ap i).1, sep (by simpa using n)]
  let π (w : ℕ → EuclideanSpace ℝ (Fin n)) (j : ℕ) := (w (j + 1), ⟪w 0, w (j + 1)⟫)
  obtain ⟨σ, m, sec⟩ := exists_section (compact_ball √s⁻¹) π
  have : v a = (P.map π).map (σ · 0) := by
    rw [Label.map_map]
    refine (e 0).symm.trans (P.map_congr (spans.mono fun w h => h.1 _ _ ((eventually_ge_atTop 1).mono fun j l => ?_)))
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one.2 l
    obtain ⟨x, y⟩ := Prod.mk.inj (congrFun (sec w h.2).2 j)
    rw [real_inner_comm, ← y, x, real_inner_comm]
  refine show v a S ∈ K from this ▸ Label.In.map (Spin.in_pi cl fun j => ?_) S
  have := Label.In.pair (u := v (c j)) (fun B => far _ (Label.apply_apart ((ap j).2.hom v)).symm) (near _ ((ap j).2.hom (part 0))) cl
  rw [g _ _ (ap j).1.symm, ← show _ = v a from e 0, ← show _ = v (c j) from e (j + 1)] at this
  simpa using this
end GaussianVarieties.Descent
