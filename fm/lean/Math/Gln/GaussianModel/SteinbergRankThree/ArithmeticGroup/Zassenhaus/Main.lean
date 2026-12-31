import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Normed
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Approximation.SL3AlmostSimple
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Zassenhaus.LieAlgebra

noncomputable section

namespace SteinbergRankThree.Zassenhaus

open Filter Topology Subgroup
open scoped MatrixGroups commutatorElement Matrix.Norms.Operator Classical

variable {ι : Type*}

def matrices : (ι → SL(3, ℝ)) →* ι → Matrix (Fin 3) (Fin 3) ℝ := ⟨⟨fun g w => g w, rfl⟩, fun _ _ => rfl⟩

theorem isClosedEmbedding_matrices : IsClosedEmbedding (matrices (ι := ι)) := .piMap fun _ => Matrix.SpecialLinearGroup.isClosedEmbedding_val

variable [Fintype ι] {H : Subgroup (ι → SL(3, ℝ))}

open Matrix.SpecialLinearGroup in
theorem mem_of_nhds (h : ∀ᶠ g in 𝓝 1, g ∈ H) (g) : g ∈ H := pi_mem_of_mulSingle_mem g fun w => by
  refine (SL3.eq_top_of_transvection (N := H.comap (.mulSingle (fun _ => SL(3, ℝ)) w)) fun i j p c => ?_).ge (mem_top (g w))
  have o := H.isOpen_of_mem_nhds h
  have t : Continuous fun c : ℝ => transvection p c := continuous_induced_rng.2 <| continuous_matrix fun r s => by
    simp only [Function.comp, SL3.transvection_apply]; split_ifs <;> fun_prop
  exact ((IsClopen.preimage ⟨H.isClosed_of_isOpen o, o⟩ ((continuous_mulSingle w).comp t)).eq_univ ⟨0, by simp⟩).ge (Set.mem_univ c)

theorem mulSingle_mem [n : H.Normal] {X w} (m : X ∈ tangent matrices H) (ne : X w ≠ 0) (g) : Pi.mulSingle w g ∈ H := by
  obtain ⟨c, p, d⟩ := m
  obtain ⟨t, k⟩ : ∃ t, (c t).1 w ∉ center _ := by
    by_contra! no
    have t : ContinuousAt (fun t => (c t).1) 0 := isClosedEmbedding_matrices.isInducing.continuousAt_iff.2 d.continuousAt
    rw [ContinuousAt, p] at t
    exact ne ((hasDerivAt_pi.1 d w).unique ((hasDerivAt_const _ 1).congr_of_eventuallyEq
      (((t.apply_nhds w).eventually SL3.eventually_center).mono fun t h => congrArg Subtype.val (h (no t)))))
  have := n.map (Pi.evalMonoidHom _ w) (Function.surjective_eval w)
  have top := SL3.eq_top_of_normal (mem_map_of_mem (Pi.evalMonoidHom _ w) (c t).2) k
  refine (commutator_le (H₃ := H.comap (.mulSingle _ w))).2 (fun a i b _ => ?_) (SL3.commutator_eq_top.ge (mem_top g))
  obtain ⟨x, m, rfl⟩ := top.ge i
  rw [Subgroup.mem_comap]
  convert commutator_le_left H ⊤ (commutator_mem_commutator m (mem_top (Pi.mulSingle w b))) using 1
  funext u
  obtain rfl | e := eq_or_ne u w <;> simp [commutatorElement_def, *]

theorem eventually_eq_top : ∃ U ∈ 𝓝 1, ∀ H : Subgroup (ι → SL(3, ℝ)), IsClosed (H : Set (ι → SL(3, ℝ))) →
    (∀ g, ∀ X ∈ tangent matrices H, matrices g * X * matrices g⁻¹ ∈ tangent matrices H) →
    (∀ x, (∀ h ∈ H, h ∈ U → Commute h x) → ∀ w, x w ∈ center _) → H = ⊤ := by
  obtain ⟨U, u, z⟩ := exists_commuting (isClosedEmbedding_matrices (ι := ι)).isInducing
    (eventually_all.2 fun w => ((continuous_apply w).tendsto 1).eventually SL3.eventually_center)
  refine ⟨U ∩ {h | ∀ T : Set ι, T.mulIndicator h ∈ U}, inter_mem u (eventually_all.2 fun T => ?_), fun H cl ad ce => ?_⟩
  · exact (continuous_pi fun w => (continuous_apply w).if_const (w ∈ T) continuous_one).tendsto' 1 1 (by funext w; simp) u
  let T := {w | ¬ ∀ g, Pi.mulSingle w g ∈ H}
  have all (x) (h : ∀ w ∈ T, x w = 1) : x ∈ H := pi_mem_of_mulSingle_mem x fun w => by
    by_cases m : w ∈ T
    exacts [by simp [h w m], not_not.1 m _]
  refine eq_top_iff.2 fun x _ => all x fun w m => False.elim ?_
  obtain ⟨x, ⟨⟨n, m, s⟩, v⟩, k⟩ := z {x | x ≠ 1 ∧ x ∈ H ⊓ Subgroup.pi Tᶜ fun _ => ⊥} (by
    by_contra no
    obtain ⟨X, ⟨c, p, d⟩, n⟩ := exists_tangent (H := H ⊓ Subgroup.pi Tᶜ fun _ => ⊥) isClosedEmbedding_matrices
      (cl.inter (isClosed_set_pi fun _ _ => isClosed_singleton)) no
    obtain ⟨w, n⟩ := Function.ne_iff.1 n
    have t := tangent_le_normalCore isClosedEmbedding_matrices cl ad ⟨fun t => ⟨c t, (c t).2.1⟩, by simp [p], d⟩
    exact n ((hasDerivAt_pi.1 d w).unique ((hasDerivAt_const _ 1).congr_of_eventuallyEq (.of_forall fun i =>
      congrArg (fun g : SL(3, ℝ) => g.1) (mem_bot.1 ((c i).2.2 w (not_not.2 fun g => H.normalCore_le (mulSingle_mem t n g)))))))) (by
    obtain ⟨h, a, b, n⟩ : ∃ h ∈ H, (∀ T : Set ι, T.mulIndicator h ∈ U) ∧ h w ≠ 1 := by
      by_contra! no
      have ab (g : SL(3, ℝ)) : g ∈ center _ := by
        simpa using ce (Pi.mulSingle w g) (fun h a b => .pi fun u => by obtain rfl | e := eq_or_ne u w; exacts [by simp [no h a b.2], by simp [e]]) w
      exact m fun g => (commutator_le (H₃ := H.comap (.mulSingle _ w))).2
        (fun a _ b _ => commutatorElement_eq_one_iff_mul_comm.2 (mem_center_iff.1 (ab b) a) ▸ one_mem _) (SL3.commutator_eq_top.ge (mem_top g))
    exact ⟨_, ⟨fun e => n (by simpa [m] using congrFun e w), (mul_mem_cancel_left (inv_mem a)).1 (all _ fun u i => by simp [i]),
      fun u i => Set.mulIndicator_of_notMem i h⟩, b T⟩)
  refine n (funext fun w => v w (ce x (fun h a b => commutatorElement_eq_one_iff_commute.1 ?_) w))
  by_contra no
  exact k h b.1 ⟨no, mul_mem (mul_mem (mul_mem a m) (H.inv_mem a)) (H.inv_mem m), fun u i => by simp [commutatorElement_def, mem_bot.1 (s u i)]⟩

theorem exists_generators {O : Set (ι → SL(3, ℝ))} (h : O ∈ 𝓝 1) : ∃ s : Finset (ι → SL(3, ℝ)), ↑s ⊆ O ∧ ∃ W ∈ 𝓝 1,
    ∀ H : Subgroup (ι → SL(3, ℝ)), IsClosed (H : Set (ι → SL(3, ℝ))) → (∀ g ∈ s, ∃ h ∈ H, g⁻¹ * h ∈ W) → H = ⊤ := by
  obtain ⟨U, u, top⟩ := eventually_eq_top (ι := ι)
  obtain ⟨s, sub, W, w, k⟩ := exists_dense (ρ := matrices (ι := ι)) isClosedEmbedding_matrices.continuous (fun _ => mem_of_nhds) (inter_mem h u)
  refine ⟨s, fun _ m => (sub m).1, W, w, fun H cl near => top H cl ((k H near).1 _ fun _ m _ => conj_mem_tangent m) fun x c w => mem_center_iff.2 fun g => ?_⟩
  exact Subtype.ext (congrFun ((k H near).2 _ (fun h a b => (c h a b.2).map matrices) fun _ => g) w)

end SteinbergRankThree.Zassenhaus
