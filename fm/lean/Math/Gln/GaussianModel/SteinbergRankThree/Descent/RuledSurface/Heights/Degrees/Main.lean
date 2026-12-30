import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Heights.Degrees.Generation
import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Heights.Degrees.NefHeight
import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Heights.Product.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Heights.Flow
import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Identification

namespace SteinbergRankThree.Descent.Base
open GaussianFoundations GaussianFoundations.Galois Maass Hodge Hodge.Variety Heights
variable {G : HaarGroup} {B : Base G} {Φ : B.Flow} {N : B.SurfaceClass}

theorem dense_sheaves {ι : Type} [Finite ι] {Y : B.Ω.Sub ι} (y : B.V.field Y) : Y ∈ closure {X | B.V.sheaves X} := Metric.mem_closure_iff.2 fun _ e =>
  (B.v.exists_near_exprAt B.v.tower.small (B.v.tower.field_eq.le y) e).imp fun _ => And.imp_left fun x => Class.adjoin_le.2 ⟨Class.le_adjoin _ _, fun i => by
    have := Sheaf.of_finite (Surface.Var.Stage.Fits.finite (s := B.v.tower) ⟨i.mem, i.fits, i.fixes, i.ne_zero⟩)
    rwa [inf_eq_right.2 (Frame.K_le ..), sheaf_iff] at this⟩ x

private theorem le_skewHt {L : Lin} [World L] {Y : L.Sub Unit} {u v m : ℝ} (p : 0 < u) (q : 0 < v) :
    m ≤ skewHt u v Y ↔ ∀ X, Bdl X → m ≤ ht X + u * exc X Y + v * exc Y X :=
  have : Nonempty {X : L.Sub Unit // Bdl X} := ⟨⊤, Class.top _⟩
  (le_ciInf_iff ⟨0, Set.forall_mem_range.2 fun ⟨X, x⟩ => by
    have := ht_nonneg x; have := exc_nonneg X Y; have := exc_nonneg Y X; positivity⟩).trans Subtype.forall

theorem Flow.IsNull.exists_height (h : Φ.IsNull N) (s : Variety.Semicontinuous N) (pads : HasPads N) : ∃ h : Height B.V.const B.V.field, Measures h N ∧
    ∀ (s u v : ℝ) (Y : B.Ω.Sub Unit), B.v.field Y → 0 < u → 0 < v →
      skewHt (Real.exp s * u) (Real.exp s * v) (h.emb ((Φ.fn s).emb Y)) = Real.exp s * skewHt u v (h.emb Y) := by
  let P := s.preheight h.nef dense_sheaves
  let σ (s) : SitedFieldEmbedding B.V.field.lin B.V.field.lin := B.V.field.toLin.after (Φ.fn s).emb.toSitedFieldEmbedding fun _ _ X => (Φ.fn s).field (B.V.field.incl_mem X)
  have e (s) (X : B.V.field.lin.Sub Unit) : B.V.field.incl (σ s X) = (Φ.fn s).emb (B.V.field.incl X) :=
    B.V.field.incl_toLin ((Φ.fn s).field (B.V.field.incl_mem X))
  have fin {X} : P.fin X ↔ B.V.Sheaf (B.V.field.incl X) := sheaf_iff.symm
  have val (X) : P.c X = N ⬝ B.V.poles (B.V.field.incl X) := rfl
  have d (s) : P.IsDilation (σ s) (Real.exp s) := by
    refine ⟨fun x => by rw [fin, e]; exact sheaf_map _ (fin.1 x), fun {Y} y => ?_, fun {X} x => ?_⟩
    · have z := sheaf_map (Φ.inv s) (fin.1 y)
      obtain ⟨X, x⟩ := B.V.field.exists_incl z.field
      exact ⟨X, fin.2 (x ▸ z), B.V.field.incl.eq_iff.1 (by rw [e, x, Φ.fn_inv s (B.V.field.incl_mem Y)])⟩
    have := (Φ.fn s).towerHom.cl_dot N (B.V.poles (B.V.field.incl X))
    rw [← Flow.cl, h.scales, smul_dot, show (Φ.fn s).towerHom.scale = Real.exp s * Real.exp s by simp [sq], mul_assoc] at this
    rw [val, val, e, Φ.poles_fn s (fin.1 x), mul_left_cancel₀ (Real.exp_ne_zero s) this]
  let _ : World B.V.field.lin := letI := P.degrees
    (Preheight.Computes.padded (P := P) Preheight.computes (s.hasPads _ _ pads) (fun r p => ⟨_, Real.exp_log p ▸ d _⟩)
      fun _ => Subtype.ext (funext fun p : Empty => p.elim)).world
  have H : P.Computes := Preheight.computes
  have key {M A} (x : B.V.Finite (Maass.sys M A)) : P.fin (B.V.field.toLin (M ⊓ A)) ∧ P.c (B.V.field.toLin (M ⊓ A)) = N ⬝ B.V.chern (Maass.sys M A) := by
    rw [fin, val, B.V.field.incl_toLin (Sheaf.of_finite x).field, chern_eq_poles_of_finite x]; exact ⟨.of_finite x, rfl⟩
  refine ⟨⟨B.V.field.lin, B.V.field.toLin, B.V.le, fun c => H.neutral (by rwa [SubField.preimage_apply, B.V.field.incl_toLin (B.V.le c)])⟩,
    ⟨fun x => H.bundle_of_finite (key x).1, fun x => (H.ht_eq (key x).1).trans (key x).2⟩, fun s u v Y y p q => eq_of_forall_le_iff fun m => ?_⟩
  obtain ⟨Y, rfl⟩ := B.V.field.exists_incl y
  have r := Real.exp_pos s
  obtain ⟨m, rfl⟩ : ∃ n, Real.exp s * n = m := ⟨_, mul_div_cancel₀ m r.ne'⟩
  dsimp only
  rw [mul_le_mul_iff_right₀ r, le_skewHt p q, le_skewHt (mul_pos r p) (mul_pos r q), SubField.toLin_incl]
  exact H.tilted_iff (d s) r Y

end SteinbergRankThree.Descent.Base
