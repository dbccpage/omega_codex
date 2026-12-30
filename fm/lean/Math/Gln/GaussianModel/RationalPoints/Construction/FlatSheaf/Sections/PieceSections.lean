import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.ValueSheaf
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.OddPointDivisors
import Gln.GaussianModel.RationalPoints.Construction.Peeling.QuotientSections

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat.Spot
open Lin.Sub Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] {U ι : Type} [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] [Finite ι] {σ : Spot c U} {X Y : L.Sub ι} {T : Set Site} {a : ℝ}

abbrev H (σ : Spot c U) (a : ℝ) (X : L.Sub ι) : L.Sub ι := σ.sec X ⊓ (σ.van a).pow ι

theorem movingSubsheaf_bot (σ : Spot c U) : σ.movingSubsheaf (σ.P.bot : L.Sub ι) = σ.P.vars.ev σ.D σ.P.bot := sup_inf_self

variable [c.spectrum.Growth]

namespace Has
variable (h : σ.Has X)
include h

theorem off_pole (h' : σ.Has Y) : σ.pole.Off σ.P.vars X Y := ⟨_, σ.subset, h.on, h'.on, σ.pole_off⟩

theorem movingSubsheaf_mono (h' : σ.Has Y) (l : X ≤ Y) : σ.movingSubsheaf X ≤ σ.movingSubsheaf Y := sup_le_sup_left (inf_le_inf_right _ (PHom.mono _ h.moves h'.moves l)) _

theorem H_mono (h' : σ.Has Y) (l : X ≤ Y) (a) : σ.H a X ≤ σ.H a Y := inf_le_inf_right _ (inf_le_inf_right _ (σ.F.Γ.mono (h.movingSubsheaf_mono h' l)))

theorem on_movingSubsheaf (l : σ.S ⊆ T) (o : On T σ.pole.B) : On T (σ.movingSubsheaf X) :=
  Class.sup _ (On.mono (σ.lifts.fits.on_ev σ.has_bot.moves σ.subset σ.has_bot.on) l)
    (Class.inf _ (On.mono (σ.lifts.fits.on_ev h.moves σ.subset h.on) l) (Class.pow _ o))

theorem alg_ev : c.Alg (σ.P.vars.ev σ.D X) := Vars.alg_of_moving (σ.lifts.fits.moving_eval h.moves)

theorem off_movingSubsheaf : σ.F.Off (σ.movingSubsheaf X) :=
  ⟨Class.sup _ σ.has_bot.alg_ev (Class.inf _ h.alg_ev (Class.pow _ σ.pole.alg)), h.on_movingSubsheaf σ.disjoint.subset_compl_right σ.pole_on⟩

theorem ev_le : σ.P.vars.ev σ.D X ≤ σ.wide.amb.pow ι := by
  have m := Vars.moving_of_subsheaf σ.P.vars.subsheaf_ambient
  refine (PHom.mono _ h.moves (Class.pow _ m) (h.le_top.trans fun x k => mem_pow.2 fun i => ?_)).trans ?_
  · exact mem_pow.1 ((σ.P.subq 0).le_ambient_pow (mem_pow.1 k i)) ()
  · rw [PHom.map_pow _ m]; exact fun x k => mem_pow.2 fun i => σ.lifts.fits.eval_ambient_le_wide (mem_pow.1 k i)

theorem sec_le : σ.sec X ≤ σ.vars.amb.pow ι := by
  have l := (σ.F.Γ.mono (X := σ.movingSubsheaf X) (sup_le σ.has_bot.ev_le (inf_le_left.trans h.ev_le))).trans_eq
    (σ.F.Γ_const (Class.pow _ (Vars.const_of_sh σ.wide.subsheaf_ambient)) (Class.pow _ σ.off_wide))
  rw [σ.new.newVars_ambient]; exact fun x m => mem_pow.2 fun i => ⟨mem_pow.1 m.2 i, mem_pow.1 (l m.1) i⟩

theorem on_H (l : σ.S ⊆ T) (l' : σ.F.sites ⊆ T) (o : On T σ.pole.B) : On T (σ.H a X) :=
  Class.inf _ (Class.inf _ (σ.F.on_Γ l' (h.on_movingSubsheaf l o)) (Class.pow _ (σ.F.on_T l'))) (Class.pow _ (σ.F.on_value l'))

theorem rk_H (l : σ.width a ≤ σ.w) : σ.F.width * rk (σ.H a X) = h0 ⊥ (σ.movingSubsheaf X) (σ.width a) := by
  convert (σ.ideal_van l).rk_eq h.off_movingSubsheaf .zero σ.w_lt.le using 2
  · congr 1; ext; simp [sec, forall_and]; tauto
  · simp [Rules.mass]

theorem val_movingSubsheaf_eq_translate : ∀ᶠ g in Grid.thin c, ∀ k, g.val k (σ.movingSubsheaf X) =
    σ.P.vars.tr g.y (Grid.list k σ.D) σ.P.bot ⊔ σ.P.vars.tr g.y (Grid.list k σ.D) X ⊓ (g.val k σ.pole.B).pow ι := by
  have b := σ.has_bot (ι := ι)
  filter_upwards [Grid.tendsto_y.eventually ((σ.lifts.fits.val_ev h.sh).and ((σ.lifts.fits.val_ev b.sh).and (c.eventually_dom σ.pole.alg)))]
  rintro g ⟨⟨d₁, e₁⟩, ⟨d₂, e₂⟩, d₃⟩ k
  have := g.y.dom_tr (Grid.offset Z k) d₁; have := g.y.dom_tr (Grid.offset Z k) d₂; have := g.y.dom_tr (Grid.offset Z k) d₃
  have := h.alg_ev; have := b.alg_ev; have := σ.pole.alg
  simp (disch := in_class) only [Grid.val, movingSubsheaf, Pole.sheaf, PHom.map_sup, PHom.map_inf, PHom.map_pow (Q := σ.pole.B)]
  exact congrArg₂ _ (e₂ _) (congrArg₂ _ (e₁ _) (PHom.map_pow _ ‹_›))

variable (f : σ.P.vars.Fin (σ.P.probe σ.x) X)
include f

theorem isSubbundlePair_piece_bot : σ.P.vars.IsFiniteDegreeSubquotient (σ.P.probe σ.x) σ.P.bot X :=
  ⟨Class.pow _ (σ.P.subq _).1, f, h.bot_le, h.le_top.trans fun _ k => mem_pow.2 fun i => mem_pow.1 ((σ.P.subq 0).le_ambient_pow (mem_pow.1 k i)) ()⟩

theorem bundle_movingSubsheaf : Bdl (σ.movingSubsheaf X) := (σ.lifts.moving_and_subquotient_poleSheaf (h.isSubbundlePair_piece_bot f) (σ.has_bot.off_pole h)).2.2

theorem sh_H (a) : σ.vars.SubsheafClass (σ.H a X) := by
  have s := σ.new.sh_sections (σ.lifts.moving_and_subquotient_poleSheaf (h.isSubbundlePair_piece_bot f) (σ.has_bot.off_pole h)).1 h.off_movingSubsheaf.2 (h.bundle_movingSubsheaf f)
  have v := Vars.sh_value (V := σ.vars) σ.good.general (Finset.mem_insert_self σ.F _) (σ.good.smooth_odd (σ.w - σ.width a)).profile
  convert Class.inf _ s (Class.pow _ v) using 1
  ext; simp [sec, movingSubsheaf, van, forall_and]; tauto

theorem h0_movingSubsheaf_bounds (a) : 2 * (h0 ⊥ (σ.movingSubsheaf X) (σ.width a) - h0 ⊥ (σ.movingSubsheaf (σ.P.bot : L.Sub ι)) (σ.width a)) ∈ Set.Icc
    (σ.P.h0 σ.x σ.P.bot X a - 2 * σ.P.vars.h1 (σ.P.probe σ.x) ⊥ (σ.P.bot : L.Sub ι) (a - σ.P.form σ.x + σ.pole.order)) (σ.P.h0 σ.x σ.P.bot X a) := by
  have := σ.lifts.h0_pole_mem (h.isSubbundlePair_piece_bot f) (σ.has_bot.off_pole h) (a - σ.P.form σ.x)
  rw [Vars.h0.eq_1 _ _ ⊥, PHom.map_bot] at this
  rw [movingSubsheaf_bot]; exact this

theorem subquotient_movingSubsheaf_top : IsSubbundlePair (σ.movingSubsheaf X) (σ.movingSubsheaf σ.P.top) := ⟨h.bundle_movingSubsheaf f, σ.has_top.bundle_movingSubsheaf (Class.pow _ (σ.P.subq _).2), h.movingSubsheaf_mono σ.has_top h.le_top⟩

theorem two_mul_h0_movingSubsheaf_top_le (a) : 2 * h0 (σ.movingSubsheaf X) (σ.movingSubsheaf σ.P.top) (σ.width a) ≤ σ.P.h0 σ.x X σ.P.top a := by
  have t := (σ.has_top (ι := ι)).isSubbundlePair_piece_bot (Class.pow _ (σ.P.subq _).2)
  have q : σ.P.vars.IsFiniteDegreeSubquotient (σ.P.probe σ.x) X σ.P.top := ⟨f, t.2, h.le_top, t.4⟩
  have l := (σ.P.vars.ev σ.D).mono σ.has_bot.moves h.moves h.bot_le
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_left ?_ zero_le_two) (σ.lifts.h0_pole q (h.off_pole σ.has_top) _)
  refine h0_le_of_inf (h.subquotient_movingSubsheaf_top f) (σ.lifts.moving_and_subquotient_poleSheaf q (h.off_pole σ.has_top)).2 (sup_le_sup_right l _) ?_ _
  rw [movingSubsheaf, Pole.sheaf, sup_inf_assoc_of_le _ l, inf_right_comm, inf_eq_right.2 (PHom.mono _ h.moves σ.has_top.moves h.le_top)]; rfl

end Has
end GaussianFoundations.Points.Construction.Flat.Spot
