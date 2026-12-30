import Gln.GaussianModel.Foundations.Motives.FlagGeometry.Stack
import Gln.GaussianModel.Foundations.Motives.Reductions.Basic

namespace GaussianFoundations.Flag
open Set Filter Topology Motives Integers
variable {L : Lin} [World L] [Sheaves L] [Places L] [Locals L] {I : Type*} {S : Set Site} {v : L.Place} {a ε : ℝ}

theorem factors_redAt (v : L.Place) (a : ℝ) (S : Set Site) :
    Factors (fun Z : (Loc v a).Sub Unit => On S Z) fun Z => ∃ Q : L.Sub Unit, (Neutral Q ∧ On Sᶜ Q) ∧ redAt v a Q = Z := by
  refine ⟨isLat_class _, ⟨⟨⊥, by simp⟩, ⟨⊤, by simp⟩, ?_, ?_⟩, On.closed S _, ?_, ?_⟩
  · rintro _ _ ⟨X, x, rfl⟩ ⟨Y, y, rfl⟩; exact ⟨_, ⟨Neutral.inf x.1 y.1, (On _).inf x.2 y.2⟩, redAt_inf x.1 y.1⟩
  · rintro _ _ ⟨X, x, rfl⟩ ⟨Y, y, rfl⟩; exact ⟨_, ⟨Neutral.sup x.1 y.1, (On _).sup x.2 y.2⟩, redAt_sup x.1 y.1⟩
  · have : CompleteSpace {Q : L.Sub Unit // Neutral Q ∧ On Sᶜ Q} := ((closed_neutral Unit).and (On.closed Sᶜ Unit)).completeSpace_coe
    simpa [range] using (Isometry.of_dist_eq (f := fun Q : {Q : L.Sub Unit // Neutral Q ∧ On Sᶜ Q} => redAt v a Q.1) fun X Y => by
      simp [Subtype.dist_eq, dist_eq_rk, ← redAt_inf X.2.1 Y.2.1, ← redAt_sup X.2.1 Y.2.1]).isClosedEmbedding.isClosed_range
  · rintro Z _ z ⟨Q, q, rfl⟩; simpa using rk_inf_redAt z q.2

namespace IndependentSpectators
variable (K : IndependentSpectators L S I) {y y' : L.SubspaceFlag}

theorem redAt_stack (h : y.In fun X => On S X) : redAt v a (stack K.gauss y) = stack (K.gauss.map (redMap v a)) (y.map (redMap v a)) :=
  DFunLike.congr_fun ((isSpec_redMap v a).scales.map_add fun s t => redAt_inf_indep (On.indep (h s) (K.on_gauss t) K.disjoint)) 0

theorem locDist_stack_le (r : RegularPlace v) (p : 0 < a) (h : y.In fun X => On S X) (h' : y'.In fun X => On S X) :
    locDist v a (stack K.gauss y) (stack K.gauss y') ≤ flagDist v a y y' := by
  rw [r.locDist_eq p, r.flagDist_eq p, K.redAt_stack h, K.redAt_stack h']
  exact (factors_redAt v a S).dist_stack_le (fun t => on_redAt (h t)) (fun t => on_redAt (h' t))
    (fun t => ⟨_, ⟨K.neutral_gauss t, On.compl (K.on_gauss t) K.disjoint⟩, rfl⟩) (((isSpec_redMap v a).law _).trans_le K.law_le)

theorem redAt_sup {X : I → L.Sub Unit} (h : ∀ i, On (S ∪ K.sites) (X i)) (s : Finset I) :
    redAt v a (s.sup fun i => X i ⊓ K.part i) = s.sup fun i => redAt v a (X i) ⊓ redAt v a (K.part i) := by
  have le (s : Finset I) (X : I → L.Sub Unit) : (s.sup fun i => redAt v a (X i)) ≤ redAt v a (s.sup X) :=
    Finset.sup_le fun _ m => (redAt v a).mono (Finset.le_sup m)
  have k : s.SupIndep fun i => redAt v a (K.part i) := fun t l i m n => Disjoint.mono_right (le ..) <| by
    rw [_root_.disjoint_iff, ← redAt_inf (K.neutral_part i) (Neutral.finsetSup fun j _ => K.neutral_part j), (K.supIndep s l m n).eq_bot, Lax.map_bot]
  simp only [← redAt_inf_indep (On.indep_compl (h _) (K.on_part _))]
  refine (eq_of_le_of_rk_le (le ..) ?_).symm
  rw [Spec.rk_eq, rk_sup_of_supIndep ((K.supIndep s).antitone_fun fun _ _ => inf_le_right),
    rk_sup_of_supIndep (k.antitone_fun fun _ _ => (redAt v a).mono inf_le_right)]; simp

theorem eventually_locDist (e : 0 < ε) : ∀ᶠ s : Finset I in atTop, ∀ v, RegularPlace v → ∀ a > 0, ∀ y y' : I → L.SubspaceFlag, (∀ i, (y i).In fun X => On S X) →
    (∀ i, (y' i).In fun X => On S X) → locDist v a (K.sum y) (K.sum y') ≤ ε + ∑ i ∈ s, flagDist v a (y i) (y' i) := by
  filter_upwards [eventually_directSum K.supIndep (half_pos e)] with s h v r a p y y' o o'
  have k {y : I → L.SubspaceFlag} (o : ∀ i, (y i).In fun X => On S X) :=
    K.redAt_sup (v := v) (a := a) (fun i => K.on_stack (o i)) s ▸ ((redAt v a).dist_le _ _).trans (h fun i => stack K.gauss (y i))
  have := Finset.sum_le_sum fun i (_ : i ∈ s) => K.locDist_stack_le r p (o i) (o' i)
  simp only [r.locDist_eq p] at this ⊢
  exact (dist_triangle4 ..).trans ((add_le_add_three ((dist_comm ..).trans_le (k o)) (dist_sup_inf_le ..) (k o')).trans (by linarith))

end IndependentSpectators
end GaussianFoundations.Flag
