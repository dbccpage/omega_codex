import Gln.GaussianModel.RationalPoints.SharpPoints.Subrepresentation
import Gln.GaussianModel.RationalPoints.Smearing.SmearedPointClass
import Gln.GaussianModel.RationalPoints.Smearing.ReturnToConstants
import Gln.GaussianModel.RationalPoints.TestFunctions.ZeroCountGrowth
import Gln.GaussianModel.Foundations.Limit.Swaps
import Gln.GaussianModel.RationalPoints.Elliptic.CommutingPairs.Defs

noncomputable section
namespace GaussianFoundations.Points.H1
open Integers Smear Filter TopologicalSpace Point
variable {k : Type} [Field k] [Ground k] {L L' : Lin} [World L] [World L'] [Large L] [Module k L.M] [Scalars k L] [Module k L'.M] [Scalars k L']
  {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (h : H1 k N H)
  (C : CurveOf k N) (Λ : Flat C.c L') [Λ.emb.KeepsScalars k] [C.c.Spectral] (lie : Z.Lie) (d : (Λ.rep k).Discrete)
include lie d

theorem exists_pair {u : Λ.H k} (n : u ≠ 0) {ε : ℝ} (pos : 0 < ε) :
    ∃ P ∈ rational k N, (∃ x y, P.HasCoords x y) ∧ ‖h.embed C Λ (h.cls P) - u‖ ≤ ε := by
  have := C.c.solved.gives.growth lie; have := d.separable
  obtain ⟨P, s, c, rfl⟩ := Λ.exists_sharp d u
  obtain ⟨R, b, m, z, near⟩ := exists_near s c (by simpa [← c.coe_cls] using n) pos
  let φ := Λ.emb.comp C.φ
  have := φ.neBot_exactCopies (fun _ _ _ _ _ _ _ a b l m => Λ.keeps.slopes (C.φ.bdl_iff.2 a) (C.φ.bdl_iff.2 b) (C.φ.le_iff.2 l) (C.keeps a b l m))
    (Λ.hasSwaps_neutral fun _ => C.neutral_swaps)
  have const := φ.neutral_le_above (F := N.field.toClass) N.act.constants_le
  have alg : C.c.Alg ≤ (φ.above N.field.toClass).preimage Λ.emb.toHom := C.c.alg_le ((φ.closed_above N.field.closed).preimage Λ.emb.toEmb)
    (fun _ _ _ m => const (Λ.emb.neutral_iff.2 (C.c.C.neutral m))) fun g z => by
      rw [C.code, ← C.φ.map_perm]; exact φ.above_self (N.field.perm_mem g (C.field_A z))
  replace alg : C.c.Alg.image Λ.emb.toHom ≤ φ.above N.field.toClass := by rintro _ _ _ ⟨_, a, rfl⟩; exact alg a
  replace m := sup_le (Λ.C_le_neutral.trans const) alg m
  have sep : IsSeparable ((fun Q : Point k L => (Q.hom φ.toHom).cls) '' {Q | Q.Over N.field.toClass}) :=
    (isSeparable_range (continuous_subtype_val (p := (· ∈ Λ.H k)))).mono <| Set.image_subset_iff.2 fun Q q =>
      ⟨_, (C.continuous_up Λ q).coe_cls.trans (congrArg Point.cls (Point.ext (by simp only [hom_apply]; rfl)))⟩
  obtain ⟨f, e, o, p, dom⟩ := ((eventually_cls φ sep b m).and ((eventually_over φ b m).and ((eventually_back φ R pencil).and (φ.exact_dom (R pencil))))).exists
  refine ⟨back f R, o, exists_coords_of_inj fun v m q => ?_, ?_⟩
  · have := congrArg (f ·) z
    simp only [f.emb.map_inf dom (f.dom.comap f.dom.bot), f.emb.map_comap _ f.dom.bot, PHom.map_bot, ← p] at this
    exact Lin.Sub.mem_bot.1 (this.le ⟨m, by simpa [funext_iff] using q⟩)
  · rw [h.embed_cls C Λ o, ← Submodule.norm_coe, Submodule.coe_sub, c.coe_cls, (C.continuous_up Λ o).coe_cls]
    rwa [show C.up Λ (back f R) = (back f R).hom φ.toHom from Point.ext (by simp only [hom_apply]; rfl), e]

theorem dense_pairs : Dense (h.embed C Λ ''
    Submodule.span ℂ (h.cls '' {P ∈ rational k N | ∃ x y, Commute x y ∧ y ^ 2 = x ^ 3 - x ∧ P.HasCoords x y})) := fun u => by
  obtain rfl | n := eq_or_ne u 0
  · exact subset_closure ⟨0, Submodule.zero_mem _, map_zero _⟩
  refine Metric.mem_closure_iff.2 fun ε pos => ?_
  obtain ⟨P, m, ⟨x, y, c⟩, l⟩ := h.exists_pair C Λ lie d n (half_pos pos)
  exact ⟨_, ⟨_, Submodule.subset_span ⟨P, ⟨m, x, y, c.commute, c.equation, c⟩, rfl⟩, rfl⟩, by rw [dist_eq_norm']; linarith⟩

theorem embed_surjective : Function.Surjective (h.embed C Λ) := fun u =>
  have := h.complete
  closure_minimal (Set.image_subset_range ..) (h.embed C Λ).isometry.isClosedEmbedding.isClosed_range (h.dense_pairs C Λ lie d u)

theorem pairsSpan : h.PairsSpan := (h.embed C Λ).isometry.isEmbedding.isInducing.dense_iff.2 fun _ => h.dense_pairs C Λ lie d _

end GaussianFoundations.Points.H1
