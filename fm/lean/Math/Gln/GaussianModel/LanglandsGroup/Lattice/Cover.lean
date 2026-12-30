import Gln.GaussianModel.LanglandsGroup.Lattice.Maps
import Gln.GaussianModel.Foundations.Integers.Main

namespace LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub
open GaussianFoundations.Probe (Separate)

variable {L L' : Lin} [World L] [World L'] {ι α : Type} [Finite ι] [Fintype α] {X : L.Sub ι} {Y : α → L.Sub ι} {J J' : α → L.Div}

theorem excessLength_map {F : SubField L} {σ : PartialFieldEmb F L'} {V V'} {c : ℝ} {Y : L.Sub ι}
    (scale : ∀ ⦃κ : Type⦄ [Finite κ] ⦃B : L.Sub κ⦄, F B → Bdl B → Bdl (σ B) ∧ ht (σ B) = c * ht B) (mem : F Y) (y : Neutral Y) (p : 0 ≤ V) (p' : 0 ≤ V')
    (h : DivMap σ V V') (m : F X) (x : Bdl X) : excessLength V' (σ X) (σ Y) = c * excessLength V X Y := by
  have := latDeg_map (α := Unit) scale (fun _ => mem) (fun _ => y) ⟨fun _ => p, Subsingleton.pairwise⟩ ⟨fun _ => p', Subsingleton.pairwise⟩ (fun _ => h) m x
  simp only [latDeg, Fintype.sum_unique, (scale m x).2] at this; linarith

variable [Integers.Large L] {Θ : Integers.Theta L} {Z : Flow} (N : Cover Θ Z) {u : Z}

theorem ht_act (m : N.field X) (x : Bdl X) (u : Z) : Bdl (N.act u X) ∧ ht (N.act u X) = Z.exp u * ht X := by
  obtain ⟨L', _, _, _, ⟨R⟩⟩ := CoversAreCurves.out N
  have := R.curve.bundle_translate_and_height (R.alg m) (R.ext.bdl_iff.2 x) u
  rw [R.tr_ext m, R.ext.bdl_iff, R.ext.ht_eq x] at this
  exact ⟨this.1, (R.ext.ht_eq this.1).symm.trans this.2⟩

theorem stepsIn_cover : StepsIn N.field N.field := fun ι _ Y' Y m' m q a => by
  obtain ⟨L', _, _, _, ⟨R⟩⟩ := CoversAreCurves.out N
  refine R.ext.mem_of_above R.keeps R.swaps (R.alg_le_above (R.curve.reg_le_alg ?_))
  rw [← step_ext R.ext R.keeps.slopes q]
  exact Constants.regular_step (R.ext.isSubbundlePair_map q) (R.curve.reg_of_alg (R.alg m')) (R.curve.reg_of_alg (R.alg m)) a

theorem latDeg_act (y : ∀ k, Neutral (Y k)) (p : ∀ k, 0 ≤ J k) (p' : ∀ k, 0 ≤ J' k) (h : ∀ k, DivMap (N.act u) (J k) (J' k)) (m : N.field X) (x : Bdl X) :
    latDeg Y J' (N.act u X) = Z.exp u * latDeg Y J X := by
  have e k := excessLength_map (fun _ _ _ m b => ht_act N m b u) (N.act.constants_le (y k)) (y k) (p k) (p' k) (h k) m x
  simp only [N.act.const u (y _)] at e
  simp only [latDeg, e, (ht_act N m x u).2, ← Finset.mul_sum]; ring

theorem latStep_act (y : ∀ k, Neutral (Y k)) (s : Separate J) (s' : Separate J') (h : ∀ k, DivMap (N.act u) (J k) (J' k)) (a : ℝ) :
    N.field (latStep Y J a) ∧ N.act u (latStep Y J a) = latStep Y J' (Z.exp u * a) := by
  have b k := (y k).1
  have m := (stepsIn_cover N).latStep_mem (fun k => N.act.constants_le (y k)) y s fun k => (h k).divOver
  have m' := (stepsIn_cover N).latStep_mem (fun k => N.act.constants_le (y k)) y s' fun k ε e =>
    let ⟨_, _, f, B, i, _, n⟩ := h k ε e; ⟨_, _, f, _, N.act.mem u i, n⟩
  refine ⟨m a, eq_latStep (X := fun t => N.act u (latStep Y J t)) b s b s' (Z.exp_pos u) (fun t => ?_) fun t => (N.act u).dist_eq (m t) (m a)⟩
  obtain ⟨z, best⟩ := latBest_latStep b s t
  obtain ⟨z', best'⟩ := latBest_latStep b s' (Z.exp u * t)
  refine ⟨(ht_act N (m t) z u).1, fun X x => (best' X x).trans ?_⟩
  obtain ⟨S, i, d, e⟩ : ∃ S, N.field S ∧ Bdl S ∧ N.act u S = latStep Y J' (Z.exp u * t) :=
    ⟨_, N.act.mem u⁻¹ (m' _), (ht_act N (m' _) z' _).1, by rw [N.act.apply_apply _ _ (m' _), inv_mul_cancel, N.act.one_apply (m' _)]⟩
  rw [← e, latDeg_act N y s.nonneg s'.nonneg h i d, latDeg_act N y s.nonneg s'.nonneg h (m t) z, (N.act u).rk_eq i, (N.act u).rk_eq (m t)]
  linarith [mul_le_mul_of_nonneg_left (best S d) (Z.exp_pos u).le]

end LanglandsGroupTheory
