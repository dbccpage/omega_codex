import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Comparison.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Packings.CellClass.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Boxes.NearlyConstantJets.ThickCellIdeal
import Gln.GaussianModel.RankTwo.Multipliers.Jets.MovingSubspacesLeak

noncomputable section
namespace SteinbergRankThree.Descent.Tower.Steady
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Divisor Filter Topology Hodge Hodge.Variety Surface.Var
open RankTwoForms (Fun SubsystemClass subsystemClassMk Centre)

variable {G : HaarGroup} {B : Base G} {ζ : Profile G}

theorem exists_class (E : B.Over) (z : PartialFieldEmb B.v.field E.Ω) (const : ∀ {ι : Type} [Finite ι] (X : B.Ω.Sub ι), E.v.const (z X))
    (agree : ∀ X : B.Ω.Sub Unit, B.v.const X → z X = E.ground.emb X) (s : tsupport ζ ⊆ interior B.S.nhd) :
    ∃ e : E.SurfaceClass, ∀ T ∈ B.v.frames, ∀ t ≥ (0 : ℝ), B.S.Fits T (t • ζ) → letI X α := sys (z (T.K B.v.pt (t • ζ))) ((E.ground.frame T).K E.v.pt α)
      (∀ᶠ α in thin G, E.V.Finite (X α) ∧ (X α).rank = T.unit * α.area) ∧ Tendsto (fun α => E.V.cls (X α)) (thin G) (𝓝 (T.width • E.H - t • e)) := by
  obtain ⟨Ω, _, _, _, P, _, S, e, w, c, all, -⟩ := B.S.exists_var
  let F := B.v.enlarge B.v.field B.v.const_le B.v.rich_field
  have le : B.v.toGround.GroundLe F := B.v.le_enlarge ..
  let v : S.Var := ⟨e.ground F, w.pt, w.generic.anti ⟨by rintro _ _ _ ⟨X, -, rfl⟩; exact c.ge (e.emb.range_self X), all ▸ (e.ground F).subset⟩⟩
  have : v.Pointed := (e.isChange F).pointed le.pointed
  let j : PartialFieldEmb B.v.field Ω := e.emb.toPartialFieldEmb _
  let σ : PartialFieldEmb v.const E.Ω := z.comp j.symm fun _ _ _ => j.symm_mem
  have inv {X : B.Ω.Sub Unit} (x : B.v.field X) : σ (e.emb X) = z X := congrArg (z ·) (j.symm_apply_apply x)
  obtain ⟨h : v.toGround.Hom _, emb, frame⟩ := ((e.toHom F).restrict le).exists_between E.ground e.bound_eq e.nhd_eq rfl σ (fun _ => const _)
    fun x => (inv (B.v.const_le x)).trans (agree _ x)
  let φ : v.Map E.v := .ofHom h (E.bound_eq.trans e.bound_eq.symm).le
  have r : v.Rational (e.pt B.v.pt) := e.rational_iff.2 fun _ m => B.v.field_K m
  refine ⟨φ.towerHom.cl (v.cell (e.pt B.v.pt) ζ), fun T m t n f => ?_⟩
  have m' : e.frame T ∈ v.frames := ⟨T, m, rfl⟩
  have costs := hasProductCorankLeCost_K r m' (e.fits f)
  have a : φ.emb ((e.frame T).K (e.pt B.v.pt) (t • ζ)) = z (T.K B.v.pt (t • ζ)) := by
    rw [Map.ofHom_const _ _ costs.const, emb, e.K_eq f.mem]; exact inv (B.v.field_K m _)
  have b (α) : φ.emb ((e.frame T).K v.pt α) = (E.ground.frame T).K E.v.pt α := by rw [Map.ofHom_K _ _ m', ← frame T m, Scaling.one_app]; rfl
  have eq (α) := (Sys.map_sys φ.emb.toPPoint (v.const_le costs.const) (v.field_K m' α)).trans (congrArg₂ sys a (b α))
  constructor
  · filter_upwards [costs.finite, costs.generates] with α x g
    exact ⟨eq α ▸ φ.finite (s' := E.v.tower) (by simp) x,
      by rw [Sys.rank_sys, ← a, ← b, φ.emb.exc_apply_apply (v.const_le costs.const) (v.field_K m' α), g, e.unit_eq f.mem]⟩
  have lim := (φ.towerHom.cl.continuous.tendsto _).comp <| tendsto_cell r (e.nhd_eq ▸ s) m' n <| by
    simpa [e.bound_eq, e.width_eq f.mem, n, mul_assoc, mul_comm t] using f.wide
  rw [map_sub, map_smul, map_smul, φ.cl_H, Scaling.one_scale, one_smul, e.width_eq f.mem] at lim
  exact lim.congr' (costs.finite.mono fun α x => (φ.cl_cls _ x).trans (congrArg _ (eq α)))

variable (R : B.Ruling) {M : RankTwoForms.Ground} (w : Centre R.ground M)

def frozen : Frozen M.S.V.const M.S.V.field B.v where
  lift := (Fun.map w.emb).compPartialFieldEmb R.emb
  value := (Fun.const M.k).compPartialFieldEmb (w.value.comp R.emb fun _ _ _ x => R.field_iff.2 ⟨_, x, rfl⟩)
  agree c := by
    obtain ⟨X, -, rfl⟩ := B.const_eq.le c
    exact w.const_value (R.surf.const_eq.ge ⟨X, trivial, (R.emb_const X).symm⟩)
  const _ := M.S.const_eq.ge (SitedFieldEmbedding.range_self _ _)
  field x := RankTwoForms.Jets.field_map w.toHom (R.field_iff.2 ⟨_, x, rfl⟩)

theorem exists_linear (s : tsupport ζ ⊆ interior B.S.nhd) : ∃ e, (frozen R w).Linear ζ e := by
  let E := B.extend w.emb
  let f : B.self.Hom E := E.incl
  let z := E.const.compPartialFieldEmb (w.value.comp R.emb fun _ _ _ x => R.field_iff.2 ⟨_, x, rfl⟩)
  obtain ⟨σ, σc, σf⟩ : ∃ σ : Same E.V M, (∀ X : B.Ω.Sub Unit, σ.emb (z X) = (frozen R w).value X) ∧
      ∀ X : B.Ω.Sub Unit, B.v.field X → σ.emb (f.fn.emb X) = (frozen R w).lift X :=
    (R.exists_same (B := B.self) f w.change).imp fun _ h => ⟨fun _ => h.1 .., h.2 _⟩
  have const {ι : Type} [Finite ι] (X : B.Ω.Sub ι) : E.v.const (z X) := E.const_eq.ge (SitedFieldEmbedding.range_self _ _)
  obtain ⟨e, h⟩ := exists_class E z const (fun X c => by
    obtain ⟨X, -, rfl⟩ := B.const_eq.le c
    exact congr(E.const $(congr(w.value $(R.emb_const X)).trans (w.value_const X))).trans (E.ground_const X).symm) s
  refine ⟨σ.cl e, fun T m t n fit => ?_⟩
  have zero : (0 : ℝ) • ζ = 0 := by ext; simp
  obtain ⟨a, lim⟩ := h T m t n fit
  obtain ⟨b, lim'⟩ := h T m 0 le_rfl (zero ▸ B.S.fits_zero fit.mem)
  rw [zero, T.K_zero] at b lim'
  have eq (X α) : _ = sys ((frozen R w).value X) ((frozen R w).lift (T.K B.v.pt α)) :=
    (Sys.map_sys σ.emb.toPPoint (E.v.const_le (const X)) (E.v.field_K (E.ground.mem m) α)).trans
    (congrArg₂ sys (σc X) (congr(σ.emb $((f.fn_K m α).symm)).trans (σf _ (B.v.field_K m α))))
  have ideal : ∀ᶠ α in thin G, M.S.Ideal ((frozen R w).cell T (t • ζ) α) := by
    filter_upwards [a, b, B.S.thin_fits fit.mem, thin_ne_zero] with α a b fit n
    refine ⟨⟨Frozen.over_cell _ m fit n _, ?_⟩, ?_⟩
    · rw [Frozen.cell, SubsystemClass.whole_subsystemClassMk, ← eq]; exact (σ.fixed b.1.over).2 b.1
    · rw [Frozen.cell, SubsystemClass.share_subsys, Frozen.exc_value_space _ m fit, ← σc, ← σf _ (B.v.field_K m α), div_eq_one_iff_eq (mul_pos T.unit_pos (area_pos.2 n)).ne',
        ← a.2, Sys.rank_sys, ← f.fn_K m]
      exact σ.emb.exc_apply_apply (E.v.const_le (const _)) (f.fn.field (B.v.field_K m α))
  replace lim := (σ.cl.continuous.tendsto _).comp (lim'.sub lim)
  rw [zero_smul, sub_zero, sub_sub_cancel, map_smul] at lim
  refine ⟨ideal, lim.congr' ?_⟩
  filter_upwards [a, b, ideal] with α a b i
  rw [i.div_eq, Frozen.cell, SubsystemClass.whole_subsystemClassMk, SubsystemClass.sub_subsystemClassMk, ← eq, ← eq, ← σ.cl_cls a.1, ← σ.cl_cls b.1]
  exact map_sub ..

end SteinbergRankThree.Descent.Tower.Steady
